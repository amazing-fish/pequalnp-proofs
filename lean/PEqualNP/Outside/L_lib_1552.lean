import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1552

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover
open PEqualNP.NotBracket

private def evalWires (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

private lemma evalWires_append_singleton (gs : List Gate) (g : Gate) (x : List Bool) :
    evalWires (gs ++ [g]) x =
      evalWires gs x ++ [g.op.eval (g.inputs.map fun i => (evalWires gs x).getD i false)] := by
  simp [evalWires, List.foldl_append]

private lemma evalWires_length (gs : List Gate) (x : List Bool) :
    (evalWires gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [evalWires]
  | append_singleton gs g ih =>
    rw [evalWires_append_singleton, List.length_append, List.length_singleton, ih,
      List.length_append, List.length_singleton]
    omega

private lemma getD_append_left {α : Type*} (l₁ l₂ : List α) (k : ℕ) (d : α)
    (hk : k < l₁.length) : (l₁ ++ l₂).getD k d = l₁.getD k d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private lemma getD_append_right {α : Type*} (l₁ l₂ : List α) (k : ℕ) (d : α)
    (hk : l₁.length ≤ k) : (l₁ ++ l₂).getD k d = l₂.getD (k - l₁.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hk]

private lemma evalWires_getD_take (gs : List Gate) (x : List Bool) (k j : ℕ)
    (hk : k < x.length + j) :
    (evalWires gs x).getD k false = (evalWires (gs.take j) x).getD k false := by
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    by_cases hle : j ≤ gs.length
    · rw [List.take_append_of_le_length hle]
      rw [evalWires_append_singleton, getD_append_left]
      · exact ih
      · rw [evalWires_length]; omega
    · rw [show (gs ++ [g]).take j = gs ++ [g] by
        rw [List.take_of_length_le]; simp; omega]

private lemma evalWires_getD_input (gs : List Gate) (x : List Bool) (k : ℕ)
    (hk : k < x.length) : (evalWires gs x).getD k false = x.getD k false := by
  have h := evalWires_getD_take gs x k 0 (by omega)
  simpa [evalWires] using h

private lemma evalWires_getD_gate (gs : List Gate) (x : List Bool) (j : ℕ)
    (hj : j < gs.length) :
    (evalWires gs x).getD (x.length + j) false =
      (gs.getD j ⟨GateOp.or, []⟩).op.eval
        ((gs.getD j ⟨GateOp.or, []⟩).inputs.map fun i => (evalWires (gs.take j) x).getD i false) := by
  induction gs using List.reverseRecOn with
  | nil => simp at hj
  | append_singleton gs g ih =>
    rw [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < gs.length
    · rw [evalWires_append_singleton, getD_append_left _ _ _ _ (by rw [evalWires_length]; omega)]
      rw [ih hlt]
      rw [getD_append_left _ _ _ _ hlt, List.take_append_of_le_length (by omega)]
    · have heq : j = gs.length := by omega
      subst heq
      rw [evalWires_append_singleton, getD_append_right _ _ _ _ (by rw [evalWires_length])]
      rw [evalWires_length, Nat.sub_self]
      rw [getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]
      rw [List.take_append_of_le_length (le_refl _), List.take_length]
      rfl

private lemma wires_getD_gate (C : Circuit) (x : List Bool)
    (hrb : ReadsBack x.length C) (j : ℕ) (hj : j < C.gates.length) :
    (C.wires x).getD (x.length + j) false =
      (gateAt C j).op.eval
        ((gateAt C j).inputs.map fun i => (C.wires x).getD i false) := by
  change (evalWires C.gates x).getD (x.length + j) false = _
  rw [evalWires_getD_gate C.gates x j hj]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hlt : i < x.length + j := hrb j hj i hi
  exact (evalWires_getD_take C.gates x i j hlt).symm

private lemma wires_getD_input (C : Circuit) (x : List Bool) (k : ℕ) (hk : k < x.length) :
    (C.wires x).getD k false = x.getD k false :=
  evalWires_getD_input C.gates x k hk

private def pairGates (m : ℕ) : List Gate :=
  List.ofFn (fun j : Fin m => ⟨GateOp.and, [j.val, m + j.val]⟩)

private def andChain (m : ℕ) : List Gate :=
  List.ofFn (fun k : Fin (m - 1) =>
    ⟨GateOp.and, [if k.val = 0 then 2 * m + 2 else 3 * m + 1 + k.val, 2 * m + 3 + k.val]⟩)

private def orChain (m : ℕ) : List Gate :=
  List.ofFn (fun k : Fin (m - 1) =>
    ⟨GateOp.or, [if k.val = 0 then 2 * m + 2 else 4 * m + k.val, 2 * m + 3 + k.val]⟩)

private def upperCirc (m : ℕ) : Circuit :=
  ⟨pairGates m ++ andChain m ++ orChain m, 0⟩

private lemma upperCirc_size (m : ℕ) (hm : 2 ≤ m) : (upperCirc m).size = 3 * m - 2 := by
  simp [Circuit.size, upperCirc, pairGates, andChain, orChain]
  omega

private lemma upperCirc_fanInTwo (m : ℕ) : FanInTwo (upperCirc m) := by
  intro g hg
  simp only [upperCirc, pairGates, andChain, orChain, List.mem_append, List.mem_ofFn] at hg
  rcases hg with (⟨j, rfl⟩ | ⟨k, rfl⟩) | ⟨k, rfl⟩
  · exact ⟨by simp, by simp⟩
  · exact ⟨by simp, by simp⟩
  · exact ⟨by simp, by simp⟩

private lemma upperCirc_notCount (m : ℕ) : notCount (upperCirc m) = 0 := by
  rw [notCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro g hg
  simp only [upperCirc, pairGates, andChain, orChain, List.mem_append, List.mem_ofFn] at hg
  rcases hg with (⟨j, rfl⟩ | ⟨k, rfl⟩) | ⟨k, rfl⟩ <;> simp

private lemma upperCirc_gateAt_pair (m j : ℕ) (hj : j < m) :
    gateAt (upperCirc m) j = ⟨GateOp.and, [j, m + j]⟩ := by
  unfold gateAt upperCirc
  rw [List.append_assoc, getD_append_left _ _ _ _ (by simp [pairGates, hj])]
  simp [pairGates, List.getD_eq_getElem?_getD, hj]

private lemma upperCirc_gateAt_and (m k : ℕ) (hk : k < m - 1) :
    gateAt (upperCirc m) (m + k) =
      ⟨GateOp.and, [if k = 0 then 2 * m + 2 else 3 * m + 1 + k, 2 * m + 3 + k]⟩ := by
  unfold gateAt upperCirc
  rw [List.append_assoc, getD_append_right _ _ _ _ (by simp [pairGates])]
  simp only [pairGates, List.length_ofFn, Nat.add_sub_cancel_left]
  rw [getD_append_left _ _ _ _ (by simp [andChain, hk])]
  simp [andChain, List.getD_eq_getElem?_getD, hk]

private lemma upperCirc_gateAt_or (m k : ℕ) (hm : 2 ≤ m) (hk : k < m - 1) :
    gateAt (upperCirc m) (2 * m - 1 + k) =
      ⟨GateOp.or, [if k = 0 then 2 * m + 2 else 4 * m + k, 2 * m + 3 + k]⟩ := by
  unfold gateAt upperCirc
  rw [getD_append_right _ _ _ _ (by simp [pairGates, andChain]; omega)]
  have hlen : (pairGates m ++ andChain m).length = 2 * m - 1 := by
    simp [pairGates, andChain]; omega
  rw [hlen, Nat.add_sub_cancel_left]
  simp [orChain, List.getD_eq_getElem?_getD, hk]

private lemma upperCirc_readsBack (m : ℕ) (hm : 2 ≤ m) : ReadsBack (2 * m + 2) (upperCirc m) := by
  intro j hj i hi
  have hj' : j < 3 * m - 2 := by
    have hsz := upperCirc_size m hm
    simp only [Circuit.size] at hsz
    omega
  by_cases h1 : j < m
  · rw [upperCirc_gateAt_pair m j h1] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> omega
  · by_cases h2 : j < 2 * m - 1
    · have hk : j - m < m - 1 := by omega
      have hjeq : m + (j - m) = j := by omega
      rw [← hjeq, upperCirc_gateAt_and m (j - m) hk] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · split_ifs <;> omega
      · omega
    · have hk : j - (2 * m - 1) < m - 1 := by omega
      have hjeq : 2 * m - 1 + (j - (2 * m - 1)) = j := by omega
      rw [← hjeq, upperCirc_gateAt_or m (j - (2 * m - 1)) hm hk] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · split_ifs <;> omega
      · omega

private def mkInp (m : ℕ) (x y : Fin m → Bool) : List Bool :=
  List.ofFn x ++ List.ofFn y ++ [false, true]

private lemma mkInp_length {m : ℕ} (x y : Fin m → Bool) : (mkInp m x y).length = 2 * m + 2 := by
  simp [mkInp]; omega

private lemma mkInp_getD_x {m : ℕ} (x y : Fin m → Bool) (i : Fin m) :
    (mkInp m x y).getD i.val false = x i := by
  unfold mkInp
  rw [List.append_assoc, getD_append_left _ _ _ _ (by simp)]
  simp [List.getD_eq_getElem?_getD]

private lemma mkInp_getD_y {m : ℕ} (x y : Fin m → Bool) (i : Fin m) :
    (mkInp m x y).getD (m + i.val) false = y i := by
  unfold mkInp
  rw [List.append_assoc, getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_ofFn, Nat.add_sub_cancel_left]
  rw [getD_append_left _ _ _ _ (by simp)]
  simp [List.getD_eq_getElem?_getD]

private lemma mkInp_getD_false {m : ℕ} (x y : Fin m → Bool) :
    (mkInp m x y).getD (2 * m) false = false := by
  unfold mkInp
  rw [getD_append_right _ _ _ _ (by simp; omega)]
  have h : (List.ofFn x ++ List.ofFn y).length = 2 * m := by simp; omega
  rw [h, Nat.sub_self]; rfl

private lemma mkInp_getD_true {m : ℕ} (x y : Fin m → Bool) :
    (mkInp m x y).getD (2 * m + 1) false = true := by
  unfold mkInp
  rw [getD_append_right _ _ _ _ (by simp; omega)]
  have h : (List.ofFn x ++ List.ofFn y).length = 2 * m := by simp; omega
  rw [h, show 2 * m + 1 - 2 * m = 1 by omega]; rfl

private lemma upperCirc_pair_val (m : ℕ) (hm : 2 ≤ m) (x y : Fin m → Bool) (j : Fin m) :
    ((upperCirc m).wires (mkInp m x y)).getD (2 * m + 2 + j.val) false = (x j && y j) := by
  have hlen := mkInp_length x y
  have hj : j.val < (upperCirc m).gates.length := by
    have := upperCirc_size m hm; simp [Circuit.size] at this; omega
  have hrb : ReadsBack (mkInp m x y).length (upperCirc m) := by
    rw [hlen]; exact upperCirc_readsBack m hm
  have h := wires_getD_gate (upperCirc m) (mkInp m x y) hrb j.val hj
  rw [hlen] at h
  rw [h, upperCirc_gateAt_pair m j.val j.isLt]
  simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq,
    Bool.and_true]
  rw [wires_getD_input _ _ j.val (by rw [hlen]; omega), mkInp_getD_x]
  rw [wires_getD_input _ _ (m + j.val) (by rw [hlen]; omega), mkInp_getD_y]

private lemma upperCirc_and_val (m : ℕ) (hm : 2 ≤ m) (x y : Fin m → Bool) :
    ∀ k (hk : k < m - 1),
      ((upperCirc m).wires (mkInp m x y)).getD (3 * m + 2 + k) false =
        decide (∀ j : Fin m, j.val ≤ k + 1 → x j = true ∧ y j = true) := by
  intro k
  induction k with
  | zero =>
    intro hk
    have hlen := mkInp_length x y
    have hrb : ReadsBack (mkInp m x y).length (upperCirc m) := by
      rw [hlen]; exact upperCirc_readsBack m hm
    have hj : m + 0 < (upperCirc m).gates.length := by
      have := upperCirc_size m hm; simp [Circuit.size] at this; omega
    have h := wires_getD_gate (upperCirc m) (mkInp m x y) hrb (m + 0) hj
    rw [hlen] at h
    have hidx : 2 * m + 2 + (m + 0) = 3 * m + 2 + 0 := by omega
    rw [← hidx, h, upperCirc_gateAt_and m 0 hk]
    simp only [↓reduceIte, List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil,
      id_eq, Bool.and_true]
    have h0 := upperCirc_pair_val m hm x y ⟨0, by omega⟩
    have h1 := upperCirc_pair_val m hm x y ⟨1, by omega⟩
    simp only [Nat.add_zero] at h0 h1 ⊢
    rw [h0, h1]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hx0, hy0⟩, ⟨hx1, hy1⟩⟩ j hjle
      by_cases hj0 : j.val = 0
      · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hjeq]; exact ⟨hx0, hy0⟩
      · have hjeq : j = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hjeq]; exact ⟨hx1, hy1⟩
    · intro hall
      exact ⟨hall ⟨0, by omega⟩ (by simp), hall ⟨1, by omega⟩ (by simp)⟩
  | succ k ih =>
    intro hk
    have hlen := mkInp_length x y
    have hrb : ReadsBack (mkInp m x y).length (upperCirc m) := by
      rw [hlen]; exact upperCirc_readsBack m hm
    have hj : m + (k + 1) < (upperCirc m).gates.length := by
      have := upperCirc_size m hm; simp [Circuit.size] at this; omega
    have h := wires_getD_gate (upperCirc m) (mkInp m x y) hrb (m + (k + 1)) hj
    rw [hlen] at h
    have hidx : 2 * m + 2 + (m + (k + 1)) = 3 * m + 2 + (k + 1) := by omega
    rw [← hidx, h, upperCirc_gateAt_and m (k + 1) hk]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, List.map_cons, List.map_nil,
      GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true]
    have hprev : 3 * m + 1 + (k + 1) = 3 * m + 2 + k := by omega
    have hnext : 2 * m + 3 + (k + 1) = 2 * m + 2 + (k + 2) := by omega
    rw [hprev, hnext, ih (by omega)]
    have hpair := upperCirc_pair_val m hm x y ⟨k + 2, by omega⟩
    rw [hpair]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hall, hx, hy⟩ j hjle
      by_cases hlt : j.val ≤ k + 1
      · exact hall j hlt
      · have hjeq : j = ⟨k + 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hjeq]; exact ⟨hx, hy⟩
    · intro hall
      exact ⟨fun j hjle => hall j (by omega), hall ⟨k + 2, by omega⟩ (by simp)⟩

private lemma upperCirc_or_val (m : ℕ) (hm : 2 ≤ m) (x y : Fin m → Bool) :
    ∀ k (hk : k < m - 1),
      ((upperCirc m).wires (mkInp m x y)).getD (4 * m + 1 + k) false =
        decide (∃ j : Fin m, j.val ≤ k + 1 ∧ x j = true ∧ y j = true) := by
  intro k
  induction k with
  | zero =>
    intro hk
    have hlen := mkInp_length x y
    have hrb : ReadsBack (mkInp m x y).length (upperCirc m) := by
      rw [hlen]; exact upperCirc_readsBack m hm
    have hj : 2 * m - 1 + 0 < (upperCirc m).gates.length := by
      have := upperCirc_size m hm; simp [Circuit.size] at this; omega
    have h := wires_getD_gate (upperCirc m) (mkInp m x y) hrb (2 * m - 1 + 0) hj
    rw [hlen] at h
    have hidx : 2 * m + 2 + (2 * m - 1 + 0) = 4 * m + 1 + 0 := by omega
    rw [← hidx, h, upperCirc_gateAt_or m 0 hm hk]
    simp only [↓reduceIte, List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil,
      id_eq, Bool.or_false]
    have h0 := upperCirc_pair_val m hm x y ⟨0, by omega⟩
    have h1 := upperCirc_pair_val m hm x y ⟨1, by omega⟩
    simp only [Nat.add_zero] at h0 h1 ⊢
    rw [h0, h1]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨hx0, hy0⟩ | ⟨hx1, hy1⟩)
      · exact ⟨⟨0, by omega⟩, by simp, hx0, hy0⟩
      · exact ⟨⟨1, by omega⟩, by simp, hx1, hy1⟩
    · rintro ⟨j, hjle, hxj, hyj⟩
      by_cases hj0 : j.val = 0
      · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hjeq] at hxj hyj; exact Or.inl ⟨hxj, hyj⟩
      · have hjeq : j = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hjeq] at hxj hyj; exact Or.inr ⟨hxj, hyj⟩
  | succ k ih =>
    intro hk
    have hlen := mkInp_length x y
    have hrb : ReadsBack (mkInp m x y).length (upperCirc m) := by
      rw [hlen]; exact upperCirc_readsBack m hm
    have hj : 2 * m - 1 + (k + 1) < (upperCirc m).gates.length := by
      have := upperCirc_size m hm; simp [Circuit.size] at this; omega
    have h := wires_getD_gate (upperCirc m) (mkInp m x y) hrb (2 * m - 1 + (k + 1)) hj
    rw [hlen] at h
    have hidx : 2 * m + 2 + (2 * m - 1 + (k + 1)) = 4 * m + 1 + (k + 1) := by omega
    rw [← hidx, h, upperCirc_gateAt_or m (k + 1) hm hk]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, List.map_cons, List.map_nil,
      GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false]
    have hprev : 4 * m + (k + 1) = 4 * m + 1 + k := by omega
    have hnext : 2 * m + 3 + (k + 1) = 2 * m + 2 + (k + 2) := by omega
    rw [hprev, hnext, ih (by omega)]
    have hpair := upperCirc_pair_val m hm x y ⟨k + 2, by omega⟩
    rw [hpair]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨j, hjle, hx, hy⟩ | ⟨hx, hy⟩)
      · exact ⟨j, by omega, hx, hy⟩
      · exact ⟨⟨k + 2, by omega⟩, by simp, hx, hy⟩
    · rintro ⟨j, hjle, hx, hy⟩
      by_cases hlt : j.val ≤ k + 1
      · exact Or.inl ⟨j, hlt, hx, hy⟩
      · have hjeq : j = ⟨k + 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hjeq] at hx hy
        exact Or.inr ⟨hx, hy⟩

private lemma upper_bound (m : ℕ) (hm : 2 ≤ m) :
    ∃ C : Circuit,
      (FanInTwo C ∧ ReadsBack (2 * m + 2) C ∧
        ∃ p q : Fin (2 * m + 2 + C.size), ∀ x y : Fin m → Bool,
          let z := C.wires (List.ofFn x ++ List.ofFn y ++ [false, true])
          z.getD p.val false = decide (∀ i, x i = true ∧ y i = true) ∧
          z.getD q.val false = decide (∃ i, x i = true ∧ y i = true)) ∧
      notCount C = 0 ∧ C.size = 3 * m - 2 := by
  refine ⟨upperCirc m, ⟨upperCirc_fanInTwo m, upperCirc_readsBack m hm, ?_⟩,
    upperCirc_notCount m, upperCirc_size m hm⟩
  have hsz := upperCirc_size m hm
  refine ⟨⟨4 * m, by omega⟩, ⟨5 * m - 1, by omega⟩, ?_⟩
  intro x y
  constructor
  · have h := upperCirc_and_val m hm x y (m - 2) (by omega)
    have hidx : 3 * m + 2 + (m - 2) = 4 * m := by omega
    rw [hidx] at h
    rw [show List.ofFn x ++ List.ofFn y ++ [false, true] = mkInp m x y from rfl, h]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun hall i => hall i (by omega), fun hall i _ => hall i⟩
  · have h := upperCirc_or_val m hm x y (m - 2) (by omega)
    have hidx : 4 * m + 1 + (m - 2) = 5 * m - 1 := by omega
    rw [hidx] at h
    rw [show List.ofFn x ++ List.ofFn y ++ [false, true] = mkInp m x y from rfl, h]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun ⟨j, _, hx, hy⟩ => ⟨j, hx, hy⟩, fun ⟨j, hx, hy⟩ => ⟨j, by omega, hx, hy⟩⟩

private lemma list_filter_length_eq_card {α : Type*} (l : List α) (P : α → Bool) (d : α) :
    (l.filter P).length =
      ((Finset.range l.length).filter (fun j => P (l.getD j d))).card := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.filter_append, List.length_append, List.length_append, List.length_singleton,
      Finset.range_add_one, Finset.filter_insert]
    have hget : (l ++ [a]).getD l.length d = a := by
      rw [getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]; rfl
    have hfilt :
        (Finset.range l.length).filter (fun j => P ((l ++ [a]).getD j d)) =
          (Finset.range l.length).filter (fun j => P (l.getD j d)) := by
      apply Finset.filter_congr
      intro j hj
      rw [Finset.mem_range] at hj
      rw [getD_append_left _ _ _ _ hj]
    rw [hget, hfilt]
    have hnotmem : l.length ∉ (Finset.range l.length).filter (fun j => P (l.getD j d)) := by
      simp
    cases hPa : P a
    · simp [hPa, ih]
    · simp [hPa, ih]

private def isBinAnd (g : Gate) : Bool :=
  match g.op with
  | .and => g.inputs.length == 2
  | _ => false

private def isBinOr (g : Gate) : Bool :=
  match g.op with
  | .or => g.inputs.length == 2
  | _ => false

private def isNotGate (g : Gate) : Bool :=
  match g.op with
  | .not => true
  | _ => false

private lemma notCount_eq_filter (C : Circuit) :
    notCount C = (C.gates.filter isNotGate).length := by
  unfold notCount
  congr 1
  apply List.filter_congr
  intro g _
  cases hg : g.op <;> simp [isNotGate, hg]

private lemma disjoint_gate_counts (C : Circuit) :
    (C.gates.filter isBinAnd).length +
    (C.gates.filter isBinOr).length +
    notCount C ≤ C.size := by
  rw [notCount_eq_filter]
  change (C.gates.filter isBinAnd).length +
    (C.gates.filter isBinOr).length +
    (C.gates.filter isNotGate).length ≤ C.gates.length
  induction C.gates with
  | nil => simp
  | cons g gs ih =>
    simp only [List.filter_cons, List.length_cons]
    cases hop : g.op <;> simp [isBinAnd, isBinOr, isNotGate, hop] <;> (try split_ifs) <;>
      (try simp only [List.length_cons]) <;> omega

private lemma notCount_lt_means_earlier_no_not (C : Circuit) (hnot : notCount C ≤ 1)
    (j : ℕ) (hj : j < C.gates.length) (hgj : (gateAt C j).op = GateOp.not) :
    ∀ j' < j, (gateAt C j').op ≠ GateOp.not := by
  intro j' hj' hgj'
  have hcard :
      notCount C =
        ((Finset.range C.gates.length).filter (fun k => isNotGate (gateAt C k))).card := by
    rw [notCount_eq_filter]
    exact list_filter_length_eq_card C.gates isNotGate ⟨GateOp.or, []⟩
  have hsub : ({j', j} : Finset ℕ) ⊆
      (Finset.range C.gates.length).filter (fun k => isNotGate (gateAt C k)) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    simp only [Finset.mem_filter, Finset.mem_range]
    rcases hk with rfl | rfl
    · exact ⟨by omega, by simp [isNotGate, hgj']⟩
    · exact ⟨hj, by simp [isNotGate, hgj]⟩
  have h2 : ({j', j} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
  have hle := Finset.card_le_card hsub
  omega

private lemma bool_all_mono {α : Type*} (l : List α) (f g : α → Bool)
    (h : ∀ a ∈ l, f a = true → g a = true) :
    l.all f = true → l.all g = true := by
  simp only [List.all_eq_true]
  exact fun hf a ha => h a ha (hf a ha)

private lemma bool_any_mono {α : Type*} (l : List α) (f g : α → Bool)
    (h : ∀ a ∈ l, f a = true → g a = true) :
    l.any f = true → l.any g = true := by
  simp only [List.any_eq_true]
  rintro ⟨a, ha, hfa⟩
  exact ⟨a, ha, h a ha hfa⟩

private lemma wire_monotone_before_not {m : ℕ} (C : Circuit)
    (hfan : FanInTwo C) (hrb : ReadsBack (2 * m + 2) C) (hnot : notCount C ≤ 1)
    (j0 : ℕ) (hj0 : j0 < C.gates.length) (hgj0 : (gateAt C j0).op = GateOp.not)
    (x y x' y' : Fin m → Bool)
    (hxy : ∀ i : Fin m, (x i = true → x' i = true) ∧ (y i = true → y' i = true)) :
    ∀ w < 2 * m + 2 + j0,
      (C.wires (mkInp m x y)).getD w false = true →
      (C.wires (mkInp m x' y')).getD w false = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw htrue
    by_cases hinp : w < 2 * m + 2
    · rw [wires_getD_input _ _ w (by rw [mkInp_length]; exact hinp)] at htrue ⊢
      by_cases hx : w < m
      · have h1 := mkInp_getD_x x y ⟨w, hx⟩
        have h2 := mkInp_getD_x x' y' ⟨w, hx⟩
        rw [h1] at htrue; rw [h2]; exact (hxy ⟨w, hx⟩).1 htrue
      · by_cases hy : w < 2 * m
        · have hw' : m + (w - m) = w := by omega
          have h1 := mkInp_getD_y x y ⟨w - m, by omega⟩
          have h2 := mkInp_getD_y x' y' ⟨w - m, by omega⟩
          rw [hw'] at h1 h2
          rw [h1] at htrue; rw [h2]; exact (hxy ⟨w - m, by omega⟩).2 htrue
        · by_cases hf : w = 2 * m
          · subst hf; rw [mkInp_getD_false] at htrue; cases htrue
          · have ht : w = 2 * m + 1 := by omega
            subst ht; rw [mkInp_getD_true]
    · set j := w - (2 * m + 2)
      have hjeq : 2 * m + 2 + j = w := by omega
      have hjlt : j < j0 := by omega
      have hjlen : j < C.gates.length := by omega
      have hrb1 : ReadsBack (mkInp m x y).length C := by rw [mkInp_length]; exact hrb
      have hrb2 : ReadsBack (mkInp m x' y').length C := by rw [mkInp_length]; exact hrb
      rw [← hjeq] at htrue ⊢
      have h1 := wires_getD_gate C (mkInp m x y) hrb1 j hjlen
      have h2 := wires_getD_gate C (mkInp m x' y') hrb2 j hjlen
      rw [mkInp_length] at h1 h2
      rw [h1] at htrue; rw [h2]
      have hmem : gateAt C j ∈ C.gates := by
        unfold gateAt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlen]
        exact List.getElem_mem hjlen
      have hop := (hfan _ hmem).1
      have hnenot := notCount_lt_means_earlier_no_not C hnot j0 hj0 hgj0 j hjlt
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
      rcases hop with hand | hor | hnot'
      · rw [hand] at htrue ⊢
        simp only [GateOp.eval, List.all_map] at htrue ⊢
        refine bool_all_mono _ _ _ (fun u hu => ?_) htrue
        have hult : u < 2 * m + 2 + j := hrb j hjlen u hu
        exact ih u (by omega) (by omega)
      · rw [hor] at htrue ⊢
        simp only [GateOp.eval, List.any_map] at htrue ⊢
        refine bool_any_mono _ _ _ (fun u hu => ?_) htrue
        have hult : u < 2 * m + 2 + j := hrb j hjlen u hu
        exact ih u (by omega) (by omega)
      · exact absurd hnot' hnenot

private lemma not_wire_const_true_of_ones {m : ℕ} (C : Circuit)
    (hfan : FanInTwo C) (hrb : ReadsBack (2 * m + 2) C) (hnot : notCount C ≤ 1)
    (j0 : ℕ) (hj0 : j0 < C.gates.length) (hgj0 : (gateAt C j0).op = GateOp.not)
    (hones : (C.wires (mkInp m (fun _ => true) (fun _ => true))).getD (2 * m + 2 + j0) false = true) :
    ∀ x y : Fin m → Bool, (C.wires (mkInp m x y)).getD (2 * m + 2 + j0) false = true := by
  intro x y
  have hrb1 : ReadsBack (mkInp m (fun _ => true) (fun _ => true)).length C := by
    rw [mkInp_length]; exact hrb
  have hrb2 : ReadsBack (mkInp m x y).length C := by rw [mkInp_length]; exact hrb
  have h1 := wires_getD_gate C (mkInp m (fun _ => true) (fun _ => true)) hrb1 j0 hj0
  have h2 := wires_getD_gate C (mkInp m x y) hrb2 j0 hj0
  rw [mkInp_length] at h1 h2
  rw [h1, hgj0] at hones
  rw [h2, hgj0]
  cases hin : (gateAt C j0).inputs with
  | nil => simp [GateOp.eval]
  | cons u us =>
    simp only [hin, List.map_cons, GateOp.eval, List.headD_cons, Bool.not_eq_true'] at hones ⊢
    cases hu : (C.wires (mkInp m x y)).getD u false
    · rfl
    · exfalso
      have hult : u < 2 * m + 2 + j0 := hrb j0 hj0 u (by simp [hin])
      have hmono := wire_monotone_before_not C hfan hrb hnot j0 hj0 hgj0 x y
        (fun _ => true) (fun _ => true) (fun _ => ⟨fun _ => rfl, fun _ => rfl⟩) u hult hu
      rw [hmono] at hones
      cases hones

private lemma not_wire_const_false_of_zeros {m : ℕ} (C : Circuit)
    (hfan : FanInTwo C) (hrb : ReadsBack (2 * m + 2) C) (hnot : notCount C ≤ 1)
    (j0 : ℕ) (hj0 : j0 < C.gates.length) (hgj0 : (gateAt C j0).op = GateOp.not)
    (hzeros : (C.wires (mkInp m (fun _ => false) (fun _ => false))).getD (2 * m + 2 + j0) false = false) :
    ∀ x y : Fin m → Bool, (C.wires (mkInp m x y)).getD (2 * m + 2 + j0) false = false := by
  intro x y
  have hrb1 : ReadsBack (mkInp m (fun _ => false) (fun _ => false)).length C := by
    rw [mkInp_length]; exact hrb
  have hrb2 : ReadsBack (mkInp m x y).length C := by rw [mkInp_length]; exact hrb
  have h1 := wires_getD_gate C (mkInp m (fun _ => false) (fun _ => false)) hrb1 j0 hj0
  have h2 := wires_getD_gate C (mkInp m x y) hrb2 j0 hj0
  rw [mkInp_length] at h1 h2
  rw [h1, hgj0] at hzeros
  rw [h2, hgj0]
  cases hin : (gateAt C j0).inputs with
  | nil => simp [hin, GateOp.eval] at hzeros
  | cons u us =>
    simp only [hin, List.map_cons, GateOp.eval, List.headD_cons, Bool.not_eq_false'] at hzeros ⊢
    have hult : u < 2 * m + 2 + j0 := hrb j0 hj0 u (by simp [hin])
    exact wire_monotone_before_not C hfan hrb hnot j0 hj0 hgj0
      (fun _ => false) (fun _ => false) x y
      (fun _ => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩) u hult hzeros

private def stepReach (ch : ℕ → List ℕ) (T : Finset ℕ) : Finset ℕ :=
  T ∪ T.biUnion (fun w => (ch w).toFinset)

private lemma subset_stepReach (ch : ℕ → List ℕ) (T : Finset ℕ) :
    T ⊆ stepReach ch T :=
  Finset.subset_union_left

private lemma iterate_stepReach_mono (ch : ℕ → List ℕ) (T : Finset ℕ) :
    ∀ k, T ⊆ (stepReach ch)^[k] T
  | 0 => subset_refl _
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact (iterate_stepReach_mono ch T k).trans (subset_stepReach ch _)

private lemma iterate_stepReach_parent (ch : ℕ → List ℕ) (root : ℕ) :
    ∀ k, ∀ u ∈ (stepReach ch)^[k] {root},
      u = root ∨ ∃ w ∈ (stepReach ch)^[k] {root}, u ∈ ch w := by
  intro k
  induction k with
  | zero =>
    intro u hu
    simp only [Function.iterate_zero_apply, Finset.mem_singleton] at hu
    exact Or.inl hu
  | succ k ih =>
    intro u hu
    rw [Function.iterate_succ_apply'] at hu ⊢
    unfold stepReach at hu
    rw [Finset.mem_union] at hu
    rcases hu with huT | huB
    · rcases ih u huT with rfl | ⟨w, hw, hwu⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨w, subset_stepReach ch _ hw, hwu⟩
    · rw [Finset.mem_biUnion] at huB
      rcases huB with ⟨w, hw, hwu⟩
      rw [List.mem_toFinset] at hwu
      exact Or.inr ⟨w, subset_stepReach ch _ hw, hwu⟩

private lemma iterate_stepReach_bound (ch : ℕ → List ℕ) (root : ℕ)
    (hdec : ∀ w u, u ∈ ch w → u < w) :
    ∀ k, (stepReach ch)^[k] {root} ⊆ Finset.range (root + 1) := by
  intro k
  induction k with
  | zero =>
    intro u hu
    simp only [Function.iterate_zero_apply, Finset.mem_singleton] at hu
    subst hu; simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro u hu
    unfold stepReach at hu
    rw [Finset.mem_union] at hu
    rcases hu with huT | huB
    · exact ih huT
    · rw [Finset.mem_biUnion] at huB
      rcases huB with ⟨w, hw, hwu⟩
      rw [List.mem_toFinset] at hwu
      have hwb := Finset.mem_range.mp (ih hw)
      have hlt := hdec w u hwu
      exact Finset.mem_range.mpr (by omega)

private lemma iterate_stepReach_fix (ch : ℕ → List ℕ) (root : ℕ)
    (hdec : ∀ w u, u ∈ ch w → u < w) :
    stepReach ch ((stepReach ch)^[root + 1] {root}) = (stepReach ch)^[root + 1] {root} := by
  have hex : ∃ j ≤ root, stepReach ch ((stepReach ch)^[j] {root}) = (stepReach ch)^[j] {root} := by
    by_contra hall
    have hcard : ∀ k ≤ root + 1, k + 1 ≤ ((stepReach ch)^[k] {root}).card := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [Function.iterate_succ_apply']
        have hne : stepReach ch ((stepReach ch)^[k] {root}) ≠ (stepReach ch)^[k] {root} :=
          fun heq => hall ⟨k, by omega, heq⟩
        have hsub := subset_stepReach ch ((stepReach ch)^[k] {root})
        have hssub : (stepReach ch)^[k] {root} ⊂ stepReach ch ((stepReach ch)^[k] {root}) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne.symm⟩
        have hlt := Finset.card_lt_card hssub
        have hih := ih (by omega)
        omega
    have h1 := hcard (root + 1) (le_refl _)
    have h2 := Finset.card_le_card (iterate_stepReach_bound ch root hdec (root + 1))
    rw [Finset.card_range] at h2
    omega
  rcases hex with ⟨j, hj, hfix⟩
  have hconst : ∀ d, (stepReach ch)^[j + d] {root} = (stepReach ch)^[j] {root} := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show j + (d + 1) = (j + d) + 1 by omega, Function.iterate_succ_apply', ih, hfix]
  have heq : (stepReach ch)^[root + 1] {root} = (stepReach ch)^[j] {root} := by
    rw [show root + 1 = j + (root + 1 - j) by omega, hconst]
  rw [heq, hfix]

private lemma iterate_stepReach_inv (ch : ℕ → List ℕ) (root : ℕ) (P : ℕ → Prop)
    (hroot : P root) (hstep : ∀ w, P w → ∀ u ∈ ch w, P u) :
    ∀ k, ∀ w ∈ (stepReach ch)^[k] {root}, P w := by
  intro k
  induction k with
  | zero =>
    intro w hw
    simp only [Function.iterate_zero_apply, Finset.mem_singleton] at hw
    rwa [hw]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro w hw
    unfold stepReach at hw
    rw [Finset.mem_union] at hw
    rcases hw with hwT | hwB
    · exact ih w hwT
    · rw [Finset.mem_biUnion] at hwB
      rcases hwB with ⟨v, hv, hvw⟩
      rw [List.mem_toFinset] at hvw
      exact hstep v (ih v hv) w hvw

private lemma reach_branch_count (ch : ℕ → List ℕ) (root : ℕ)
    (hdeg : ∀ w, (ch w).length ≤ 2)
    (L B : Finset ℕ)
    (hLS : L ⊆ (stepReach ch)^[root + 1] {root})
    (hBS : B ⊆ (stepReach ch)^[root + 1] {root})
    (hdisj : Disjoint L B)
    (hL0 : ∀ w ∈ L, (ch w).length = 0)
    (hnotB : ∀ w ∈ (stepReach ch)^[root + 1] {root}, w ∉ B → (ch w).length ≤ 1) :
    L.card - 1 ≤ B.card := by
  set S := (stepReach ch)^[root + 1] {root}
  have hrootS : root ∈ S := iterate_stepReach_mono ch {root} (root + 1) (by simp)
  have herase_sub : S.erase root ⊆ S.biUnion (fun w => (ch w).toFinset) := by
    intro u hu
    rw [Finset.mem_erase] at hu
    rcases iterate_stepReach_parent ch root (root + 1) u hu.2 with rfl | ⟨w, hw, hwu⟩
    · exact absurd rfl hu.1
    · exact Finset.mem_biUnion.mpr ⟨w, hw, List.mem_toFinset.mpr hwu⟩
  have h1 : S.card - 1 ≤ ∑ w ∈ S, (ch w).length := by
    calc S.card - 1 = (S.erase root).card := (Finset.card_erase_of_mem hrootS).symm
      _ ≤ (S.biUnion (fun w => (ch w).toFinset)).card := Finset.card_le_card herase_sub
      _ ≤ ∑ w ∈ S, (ch w).toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ w ∈ S, (ch w).length :=
        Finset.sum_le_sum (fun w _ => List.toFinset_card_le (ch w))
  set R := S \ (L ∪ B)
  have hUnion : L ∪ B ∪ R = S := by
    ext w; simp only [R, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ((hw | hw) | ⟨hw, _⟩)
      · exact hLS hw
      · exact hBS hw
      · exact hw
    · intro hw
      by_cases hLB : w ∈ L ∪ B
      · rw [Finset.mem_union] at hLB; exact Or.inl hLB
      · exact Or.inr ⟨hw, Finset.mem_union.not.mp hLB⟩
  have hdisjLB_R : Disjoint (L ∪ B) R := Finset.disjoint_sdiff
  have hScard : S.card = L.card + B.card + R.card := by
    rw [← hUnion, Finset.card_union_of_disjoint hdisjLB_R, Finset.card_union_of_disjoint hdisj]
  have hsum : ∑ w ∈ S, (ch w).length ≤ 2 * B.card + R.card := by
    rw [← hUnion, Finset.sum_union hdisjLB_R, Finset.sum_union hdisj]
    have hsumL : ∑ w ∈ L, (ch w).length = 0 :=
      Finset.sum_eq_zero (fun w hw => hL0 w hw)
    have hsumB : ∑ w ∈ B, (ch w).length ≤ 2 * B.card := by
      calc ∑ w ∈ B, (ch w).length ≤ ∑ _w ∈ B, 2 := Finset.sum_le_sum (fun w _ => hdeg w)
        _ = B.card * 2 := by simp
        _ = 2 * B.card := by omega
    have hsumR : ∑ w ∈ R, (ch w).length ≤ R.card := by
      calc ∑ w ∈ R, (ch w).length ≤ ∑ _w ∈ R, 1 := by
            apply Finset.sum_le_sum
            intro w hw
            simp only [R, Finset.mem_sdiff, Finset.mem_union, not_or] at hw
            exact hnotB w hw.1 hw.2.2
        _ = R.card := by simp
    omega
  omega

private def ch1 (m : ℕ) (C : Circuit) (w : ℕ) : List ℕ :=
  if 2 * m + 2 ≤ w ∧ w - (2 * m + 2) < C.gates.length then
    match (gateAt C (w - (2 * m + 2))).op with
    | .and => (gateAt C (w - (2 * m + 2))).inputs
    | .or =>
      match (gateAt C (w - (2 * m + 2))).inputs.find?
          (fun u => (C.wires (mkInp m (fun _ => true) (fun _ => true))).getD u false) with
      | some u => [u]
      | none => []
    | _ => []
  else []

private lemma ch1_lt (m : ℕ) (C : Circuit) (hrb : ReadsBack (2 * m + 2) C) :
    ∀ w u, u ∈ ch1 m C w → u < w := by
  intro w u hu
  unfold ch1 at hu
  split_ifs at hu with h
  · rcases h with ⟨hN, hlt⟩
    generalize hg : gateAt C (w - (2 * m + 2)) = g at hu
    cases hop : g.op <;> simp only [hop] at hu
    · have hmem : u ∈ (gateAt C (w - (2 * m + 2))).inputs := by rw [hg]; exact hu
      have h1 := hrb (w - (2 * m + 2)) hlt u hmem
      omega
    · cases hfind : g.inputs.find?
        (fun v => (C.wires (mkInp m (fun _ => true) (fun _ => true))).getD v false) with
      | none => rw [hfind] at hu; simp at hu
      | some v =>
        rw [hfind] at hu
        simp only [List.mem_singleton] at hu
        subst hu
        have hmem : u ∈ (gateAt C (w - (2 * m + 2))).inputs := by
          rw [hg]; exact List.mem_of_find?_eq_some hfind
        have h1 := hrb (w - (2 * m + 2)) hlt u hmem
        omega
    · simp at hu
    · simp at hu
    · simp at hu
  · simp at hu

private lemma ch1_len_le_two (m : ℕ) (C : Circuit) (hfan : FanInTwo C) :
    ∀ w, (ch1 m C w).length ≤ 2 := by
  intro w
  unfold ch1
  split_ifs with h
  · rcases h with ⟨hN, hlt⟩
    have hmem : gateAt C (w - (2 * m + 2)) ∈ C.gates := by
      unfold gateAt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      exact List.getElem_mem hlt
    have hle := (hfan _ hmem).2
    generalize hg : gateAt C (w - (2 * m + 2)) = g at hle ⊢
    cases hop : g.op
    · exact hle
    · cases g.inputs.find?
        (fun v => (C.wires (mkInp m (fun _ => true) (fun _ => true))).getD v false) <;> simp
    · simp
    · simp
    · simp
  · simp

private lemma lower_bound_and (m : ℕ) (C : Circuit)
    (hfan : FanInTwo C) (hrb : ReadsBack (2 * m + 2) C) (hnot : notCount C ≤ 1)
    (p : Fin (2 * m + 2 + C.size))
    (hp : ∀ x y : Fin m → Bool,
      (C.wires (mkInp m x y)).getD p.val false = decide (∀ i, x i = true ∧ y i = true)) :
    2 * m - 1 ≤ (C.gates.filter isBinAnd).length := by
  let N := 2 * m + 2
  let ones : Fin m → Bool := fun _ => true
  let S := (stepReach (ch1 m C))^[p.val + 1] {p.val}
  have hdec := ch1_lt m C hrb
  have hfix := iterate_stepReach_fix (ch1 m C) p.val hdec
  have hS_closed : ∀ w ∈ S, ∀ u ∈ ch1 m C w, u ∈ S := by
    intro w hw u hu
    change u ∈ (stepReach (ch1 m C))^[p.val + 1] {p.val}
    rw [← hfix]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hw, List.mem_toFinset.mpr hu⟩)
  have hS_lt : ∀ w ∈ S, w < N + C.gates.length := by
    intro w hw
    have hle := Finset.mem_range.mp (iterate_stepReach_bound (ch1 m C) p.val hdec (p.val + 1) hw)
    have hp_lt : p.val < N + C.gates.length := p.isLt
    omega
  have hS_true : ∀ w ∈ S, (C.wires (mkInp m ones ones)).getD w false = true := by
    apply iterate_stepReach_inv (ch1 m C) p.val
      (fun w => (C.wires (mkInp m ones ones)).getD w false = true)
    · rw [hp]; simp [ones]
    · intro w hw u hu
      unfold ch1 at hu
      split_ifs at hu with h
      · rcases h with ⟨hN, hlt⟩
        have hrb1 : ReadsBack (mkInp m ones ones).length C := by rw [mkInp_length]; exact hrb
        have hwg := wires_getD_gate C (mkInp m ones ones) hrb1 (w - N) hlt
        rw [mkInp_length, show N + (w - N) = w by omega] at hwg
        rw [hwg] at hw
        generalize hg : gateAt C (w - N) = g at hw hu
        cases hop : g.op <;> simp only [hop] at hw hu
        · simp only [GateOp.eval, List.all_map, List.all_eq_true] at hw
          exact hw u hu
        · cases hfind : g.inputs.find? (fun v => (C.wires (mkInp m ones ones)).getD v false) with
          | none => rw [hfind] at hu; simp at hu
          | some v =>
            rw [hfind] at hu
            simp only [List.mem_singleton] at hu
            subst hu
            have hv := List.find?_some hfind
            exact hv
        · simp at hu
        · simp at hu
        · simp at hu
      · simp at hu
  have hsound : ∀ x y : Fin m → Bool,
      (∀ w ∈ S, w < 2 * m → (C.wires (mkInp m x y)).getD w false = true) →
      ∀ w ∈ S, (C.wires (mkInp m x y)).getD w false = true := by
    intro x y hraw w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro hwS
      by_cases hraw_w : w < 2 * m
      · exact hraw w hwS hraw_w
      · by_cases hinp : w < N
        · have hw1 := hS_true w hwS
          rw [wires_getD_input _ _ w (by rw [mkInp_length]; exact hinp)] at hw1 ⊢
          by_cases hf : w = 2 * m
          · subst hf; rw [mkInp_getD_false] at hw1; cases hw1
          · have ht : w = 2 * m + 1 := by omega
            subst ht; rw [mkInp_getD_true]
        · have hlt : w - N < C.gates.length := by have := hS_lt w hwS; omega
          have hrb1 : ReadsBack (mkInp m x y).length C := by rw [mkInp_length]; exact hrb
          have hwg := wires_getD_gate C (mkInp m x y) hrb1 (w - N) hlt
          rw [mkInp_length, show N + (w - N) = w by omega] at hwg
          have hmem : gateAt C (w - N) ∈ C.gates := by
            unfold gateAt
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
            exact List.getElem_mem hlt
          have hop := (hfan _ hmem).1
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
          rcases hop with hand | hor | hnotg
          · rw [hwg, hand]
            simp only [GateOp.eval, List.all_map, List.all_eq_true]
            intro u hu
            have hu_ch : u ∈ ch1 m C w := by
              unfold ch1
              rw [ite_eq_left_iff.mpr (fun hneg => absurd ⟨by omega, hlt⟩ hneg), hand]
              exact hu
            exact ih u (hdec w u hu_ch) (hS_closed w hwS u hu_ch)
          · rw [hwg, hor]
            simp only [GateOp.eval, List.any_map, List.any_eq_true]
            have hw1 := hS_true w hwS
            have hrb0 : ReadsBack (mkInp m ones ones).length C := by rw [mkInp_length]; exact hrb
            have hwg0 := wires_getD_gate C (mkInp m ones ones) hrb0 (w - N) hlt
            rw [mkInp_length, show N + (w - N) = w by omega] at hwg0
            rw [hwg0, hor] at hw1
            simp only [GateOp.eval, List.any_map, List.any_eq_true] at hw1
            have hne : (gateAt C (w - N)).inputs.find?
                (fun v => (C.wires (mkInp m ones ones)).getD v false) ≠ none := by
              intro hnone
              rw [List.find?_eq_none] at hnone
              rcases hw1 with ⟨v, hv, hvt⟩
              exact hnone v hv hvt
            cases hfind : (gateAt C (w - N)).inputs.find?
                (fun v => (C.wires (mkInp m ones ones)).getD v false) with
            | none => exact absurd hfind hne
            | some u =>
              have hu_in : u ∈ (gateAt C (w - N)).inputs := List.mem_of_find?_eq_some hfind
              have hu_ch : u ∈ ch1 m C w := by
                unfold ch1
                rw [ite_eq_left_iff.mpr (fun hneg => absurd ⟨by omega, hlt⟩ hneg), hor]
                change u ∈ match (gateAt C (w - N)).inputs.find?
                    (fun v => (C.wires (mkInp m ones ones)).getD v false) with
                  | some v => [v]
                  | none => []
                rw [hfind]; simp
              exact ⟨u, hu_in, ih u (hdec w u hu_ch) (hS_closed w hwS u hu_ch)⟩
          · have hw1 := hS_true w hwS
            rw [show w = N + (w - N) by omega] at hw1 ⊢
            exact not_wire_const_true_of_ones C hfan hrb hnot (w - N) hlt hnotg hw1 x y
  have hraw_sub : Finset.range (2 * m) ⊆ S := by
    intro k hk
    rw [Finset.mem_range] at hk
    by_contra hkS
    have hpS : p.val ∈ S := iterate_stepReach_mono _ {p.val} (p.val + 1) (by simp)
    by_cases hkx : k < m
    · let x : Fin m → Bool := fun i => decide (i.val ≠ k)
      have hbad := hsound x ones (fun w hwS hw2m => by
        have hne : w ≠ k := fun h => hkS (h ▸ hwS)
        rw [wires_getD_input _ _ w (by rw [mkInp_length]; omega)]
        by_cases hwx : w < m
        · rw [mkInp_getD_x x ones ⟨w, hwx⟩]; simp [x, hne]
        · have hw' : m + (w - m) = w := by omega
          have h := mkInp_getD_y x ones ⟨w - m, by omega⟩
          rw [hw'] at h; rw [h]) p.val hpS
      rw [hp] at hbad
      simp only [decide_eq_true_eq] at hbad
      have := (hbad ⟨k, hkx⟩).1
      simp [x] at this
    · let y : Fin m → Bool := fun i => decide (i.val ≠ k - m)
      have hbad := hsound ones y (fun w hwS hw2m => by
        have hne : w ≠ k := fun h => hkS (h ▸ hwS)
        rw [wires_getD_input _ _ w (by rw [mkInp_length]; omega)]
        by_cases hwx : w < m
        · rw [mkInp_getD_x ones y ⟨w, hwx⟩]
        · have hw' : m + (w - m) = w := by omega
          have h := mkInp_getD_y ones y ⟨w - m, by omega⟩
          rw [hw'] at h; rw [h]; simp [y]; omega) p.val hpS
      rw [hp] at hbad
      simp only [decide_eq_true_eq] at hbad
      have := (hbad ⟨k - m, by omega⟩).2
      simp [y] at this
  let L := Finset.range (2 * m)
  let B := S.filter (fun w => decide (N ≤ w ∧ w - N < C.gates.length ∧ isBinAnd (gateAt C (w - N)) = true))
  have hcount : L.card - 1 ≤ B.card := by
    apply reach_branch_count (ch1 m C) p.val (ch1_len_le_two m C hfan) L B hraw_sub
      (Finset.filter_subset _ _)
    · rw [Finset.disjoint_left]
      intro w hwL hwB
      rw [Finset.mem_range] at hwL
      simp only [B, Finset.mem_filter, decide_eq_true_eq] at hwB
      omega
    · intro w hwL
      rw [Finset.mem_range] at hwL
      unfold ch1
      rw [ite_eq_right_iff.mpr (fun h => by omega)]
      rfl
    · intro w hwS hwB
      simp only [B, Finset.mem_filter, decide_eq_true_eq, not_and] at hwB
      unfold ch1
      split_ifs with h
      · rcases h with ⟨hN, hlt⟩
        have hnotbin : isBinAnd (gateAt C (w - N)) ≠ true := fun hb => hwB hwS hN hlt hb
        have hmem : gateAt C (w - N) ∈ C.gates := by
          unfold gateAt
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
          exact List.getElem_mem hlt
        have hle := (hfan _ hmem).2
        generalize hg : gateAt C (w - N) = g at hle hnotbin ⊢
        cases hop : g.op
        · simp [isBinAnd, hop] at hnotbin
          dsimp only; omega
        · cases g.inputs.find? (fun v => (C.wires (mkInp m ones ones)).getD v false) <;> simp
        · simp
        · simp
        · simp
      · simp
  have hB_le : B.card ≤ (C.gates.filter isBinAnd).length := by
    rw [list_filter_length_eq_card C.gates isBinAnd ⟨GateOp.or, []⟩]
    have hinj : B.card = (B.image (fun w => w - N)).card := by
      symm
      apply Finset.card_image_of_injOn
      intro a ha b hb hab
      simp only [Finset.mem_coe, B, Finset.mem_filter, decide_eq_true_eq] at ha hb
      dsimp only at hab
      omega
    rw [hinj]
    apply Finset.card_le_card
    intro j hj
    rw [Finset.mem_image] at hj
    rcases hj with ⟨w, hwB, rfl⟩
    simp only [B, Finset.mem_filter, decide_eq_true_eq] at hwB
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨hwB.2.2.1, hwB.2.2.2⟩
  have hLcard : L.card = 2 * m := Finset.card_range (2 * m)
  omega

private def ch0 (m : ℕ) (C : Circuit) (w : ℕ) : List ℕ :=
  if 2 * m + 2 ≤ w ∧ w - (2 * m + 2) < C.gates.length then
    match (gateAt C (w - (2 * m + 2))).op with
    | .or => (gateAt C (w - (2 * m + 2))).inputs
    | .and =>
      match (gateAt C (w - (2 * m + 2))).inputs.find?
          (fun u => !((C.wires (mkInp m (fun _ => false) (fun _ => false))).getD u false)) with
      | some u => [u]
      | none => []
    | _ => []
  else []

private lemma ch0_lt (m : ℕ) (C : Circuit) (hrb : ReadsBack (2 * m + 2) C) :
    ∀ w u, u ∈ ch0 m C w → u < w := by
  intro w u hu
  unfold ch0 at hu
  split_ifs at hu with h
  · rcases h with ⟨hN, hlt⟩
    generalize hg : gateAt C (w - (2 * m + 2)) = g at hu
    cases hop : g.op <;> simp only [hop] at hu
    · cases hfind : g.inputs.find?
        (fun v => !((C.wires (mkInp m (fun _ => false) (fun _ => false))).getD v false)) with
      | none => rw [hfind] at hu; simp at hu
      | some v =>
        rw [hfind] at hu
        simp only [List.mem_singleton] at hu
        subst hu
        have hmem : u ∈ (gateAt C (w - (2 * m + 2))).inputs := by
          rw [hg]; exact List.mem_of_find?_eq_some hfind
        have h1 := hrb (w - (2 * m + 2)) hlt u hmem
        omega
    · have hmem : u ∈ (gateAt C (w - (2 * m + 2))).inputs := by rw [hg]; exact hu
      have h1 := hrb (w - (2 * m + 2)) hlt u hmem
      omega
    · simp at hu
    · simp at hu
    · simp at hu
  · simp at hu

private lemma ch0_len_le_two (m : ℕ) (C : Circuit) (hfan : FanInTwo C) :
    ∀ w, (ch0 m C w).length ≤ 2 := by
  intro w
  unfold ch0
  split_ifs with h
  · rcases h with ⟨hN, hlt⟩
    have hmem : gateAt C (w - (2 * m + 2)) ∈ C.gates := by
      unfold gateAt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      exact List.getElem_mem hlt
    have hle := (hfan _ hmem).2
    generalize hg : gateAt C (w - (2 * m + 2)) = g at hle ⊢
    cases hop : g.op
    · cases g.inputs.find?
        (fun v => !((C.wires (mkInp m (fun _ => false) (fun _ => false))).getD v false)) <;> simp
    · exact hle
    · simp
    · simp
    · simp
  · simp

private lemma lower_bound_or (m : ℕ) (C : Circuit)
    (hfan : FanInTwo C) (hrb : ReadsBack (2 * m + 2) C) (hnot : notCount C ≤ 1)
    (q : Fin (2 * m + 2 + C.size))
    (hq : ∀ x y : Fin m → Bool,
      (C.wires (mkInp m x y)).getD q.val false = decide (∃ i, x i = true ∧ y i = true)) :
    m - 1 ≤ (C.gates.filter isBinOr).length := by
  let N := 2 * m + 2
  let zeros : Fin m → Bool := fun _ => false
  let S := (stepReach (ch0 m C))^[q.val + 1] {q.val}
  have hdec := ch0_lt m C hrb
  have hfix := iterate_stepReach_fix (ch0 m C) q.val hdec
  have hS_closed : ∀ w ∈ S, ∀ u ∈ ch0 m C w, u ∈ S := by
    intro w hw u hu
    change u ∈ (stepReach (ch0 m C))^[q.val + 1] {q.val}
    rw [← hfix]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hw, List.mem_toFinset.mpr hu⟩)
  have hS_lt : ∀ w ∈ S, w < N + C.gates.length := by
    intro w hw
    have hle := Finset.mem_range.mp (iterate_stepReach_bound (ch0 m C) q.val hdec (q.val + 1) hw)
    have hq_lt : q.val < N + C.gates.length := q.isLt
    omega
  have hS_false : ∀ w ∈ S, (C.wires (mkInp m zeros zeros)).getD w false = false := by
    apply iterate_stepReach_inv (ch0 m C) q.val
      (fun w => (C.wires (mkInp m zeros zeros)).getD w false = false)
    · rw [hq]; simp [zeros]
    · intro w hw u hu
      unfold ch0 at hu
      split_ifs at hu with h
      · rcases h with ⟨hN, hlt⟩
        have hrb1 : ReadsBack (mkInp m zeros zeros).length C := by rw [mkInp_length]; exact hrb
        have hwg := wires_getD_gate C (mkInp m zeros zeros) hrb1 (w - N) hlt
        rw [mkInp_length, show N + (w - N) = w by omega] at hwg
        rw [hwg] at hw
        generalize hg : gateAt C (w - N) = g at hw hu
        cases hop : g.op <;> simp only [hop] at hw hu
        · cases hfind : g.inputs.find? (fun v => !((C.wires (mkInp m zeros zeros)).getD v false)) with
          | none => rw [hfind] at hu; simp at hu
          | some v =>
            rw [hfind] at hu
            simp only [List.mem_singleton] at hu
            subst hu
            have hv := List.find?_some hfind
            simpa using hv
        · simp only [GateOp.eval, List.any_map, List.any_eq_false] at hw
          have := hw u hu
          simpa using this
        · simp at hu
        · simp at hu
        · simp at hu
      · simp at hu
  have hsound : ∀ x y : Fin m → Bool,
      (∀ w ∈ S, w < 2 * m → (C.wires (mkInp m x y)).getD w false = false) →
      ∀ w ∈ S, (C.wires (mkInp m x y)).getD w false = false := by
    intro x y hraw w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro hwS
      by_cases hraw_w : w < 2 * m
      · exact hraw w hwS hraw_w
      · by_cases hinp : w < N
        · have hw0 := hS_false w hwS
          rw [wires_getD_input _ _ w (by rw [mkInp_length]; exact hinp)] at hw0 ⊢
          by_cases hf : w = 2 * m
          · subst hf; rw [mkInp_getD_false]
          · have ht : w = 2 * m + 1 := by omega
            subst ht; rw [mkInp_getD_true] at hw0; cases hw0
        · have hlt : w - N < C.gates.length := by have := hS_lt w hwS; omega
          have hrb1 : ReadsBack (mkInp m x y).length C := by rw [mkInp_length]; exact hrb
          have hwg := wires_getD_gate C (mkInp m x y) hrb1 (w - N) hlt
          rw [mkInp_length, show N + (w - N) = w by omega] at hwg
          have hmem : gateAt C (w - N) ∈ C.gates := by
            unfold gateAt
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
            exact List.getElem_mem hlt
          have hop := (hfan _ hmem).1
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
          rcases hop with hand | hor | hnotg
          · rw [hwg, hand]
            simp only [GateOp.eval, List.all_map, List.all_eq_false]
            have hw0 := hS_false w hwS
            have hrb0 : ReadsBack (mkInp m zeros zeros).length C := by rw [mkInp_length]; exact hrb
            have hwg0 := wires_getD_gate C (mkInp m zeros zeros) hrb0 (w - N) hlt
            rw [mkInp_length, show N + (w - N) = w by omega] at hwg0
            rw [hwg0, hand] at hw0
            simp only [GateOp.eval, List.all_map, List.all_eq_false] at hw0
            have hne : (gateAt C (w - N)).inputs.find?
                (fun v => !((C.wires (mkInp m zeros zeros)).getD v false)) ≠ none := by
              intro hnone
              rw [List.find?_eq_none] at hnone
              rcases hw0 with ⟨v, hv, hvf⟩
              simp only [Function.comp_apply, id_eq, Bool.not_eq_true] at hvf
              exact hnone v hv (by rw [hvf]; rfl)
            cases hfind : (gateAt C (w - N)).inputs.find?
                (fun v => !((C.wires (mkInp m zeros zeros)).getD v false)) with
            | none => exact absurd hfind hne
            | some u =>
              have hu_in : u ∈ (gateAt C (w - N)).inputs := List.mem_of_find?_eq_some hfind
              have hu_ch : u ∈ ch0 m C w := by
                unfold ch0
                rw [ite_eq_left_iff.mpr (fun hneg => absurd ⟨by omega, hlt⟩ hneg), hand]
                change u ∈ match (gateAt C (w - N)).inputs.find?
                    (fun v => !((C.wires (mkInp m zeros zeros)).getD v false)) with
                  | some v => [v]
                  | none => []
                rw [hfind]; simp
              have hiu := ih u (hdec w u hu_ch) (hS_closed w hwS u hu_ch)
              exact ⟨u, hu_in, by simp only [Function.comp_apply, id_eq, hiu]; decide⟩
          · rw [hwg, hor]
            simp only [GateOp.eval, List.any_map, List.any_eq_false]
            intro u hu
            have hu_ch : u ∈ ch0 m C w := by
              unfold ch0
              rw [ite_eq_left_iff.mpr (fun hneg => absurd ⟨by omega, hlt⟩ hneg), hor]
              exact hu
            have hiu := ih u (hdec w u hu_ch) (hS_closed w hwS u hu_ch)
            simp only [Function.comp_apply, id_eq, hiu]; decide
          · have hw0 := hS_false w hwS
            rw [show w = N + (w - N) by omega] at hw0 ⊢
            exact not_wire_const_false_of_zeros C hfan hrb hnot (w - N) hlt hnotg hw0 x y
  have hpair_hit : ∀ i : Fin m, i.val ∈ S ∨ m + i.val ∈ S := by
    intro i
    by_contra hneither
    have hi1 : i.val ∉ S := fun h => hneither (Or.inl h)
    have hi2 : m + i.val ∉ S := fun h => hneither (Or.inr h)
    have hqS : q.val ∈ S := iterate_stepReach_mono _ {q.val} (q.val + 1) (by simp)
    let xi : Fin m → Bool := fun j => decide (j = i)
    have hbad := hsound xi xi (fun w hwS hw2m => by
      rw [wires_getD_input _ _ w (by rw [mkInp_length]; omega)]
      by_cases hwx : w < m
      · rw [mkInp_getD_x xi xi ⟨w, hwx⟩]
        simp only [xi, decide_eq_false_iff_not]
        intro heq
        have hwi : w = i.val := congrArg Fin.val heq
        exact hi1 (hwi ▸ hwS)
      · have hw' : m + (w - m) = w := by omega
        have h := mkInp_getD_y xi xi ⟨w - m, by omega⟩
        rw [hw'] at h; rw [h]
        simp only [xi, decide_eq_false_iff_not]
        intro heq
        have hwi : w - m = i.val := congrArg Fin.val heq
        have hweq : m + i.val = w := by omega
        exact hi2 (hweq ▸ hwS)) q.val hqS
    rw [hq] at hbad
    simp only [decide_eq_false_iff_not, not_exists] at hbad
    have := hbad i
    simp [xi] at this
  let L := S.filter (fun w => w < 2 * m)
  have hL_card : m ≤ L.card := by
    let f : Fin m → ℕ := fun i => if i.val ∈ S then i.val else m + i.val
    have hsub : (Finset.univ : Finset (Fin m)).image f ⊆ L := by
      intro w hw
      rw [Finset.mem_image] at hw
      rcases hw with ⟨i, _, rfl⟩
      simp only [L, Finset.mem_filter, f]
      split_ifs with hi
      · exact ⟨hi, by omega⟩
      · exact ⟨(hpair_hit i).resolve_left hi, by omega⟩
    have hinj : Function.Injective f := by
      intro i j hij
      dsimp only [f] at hij
      split_ifs at hij <;> (ext; omega)
    have hcard_img : ((Finset.univ : Finset (Fin m)).image f).card = m := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hle := Finset.card_le_card hsub
    omega
  let B := S.filter (fun w => decide (N ≤ w ∧ w - N < C.gates.length ∧ isBinOr (gateAt C (w - N)) = true))
  have hcount : L.card - 1 ≤ B.card := by
    apply reach_branch_count (ch0 m C) q.val (ch0_len_le_two m C hfan) L B
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    · rw [Finset.disjoint_left]
      intro w hwL hwB
      simp only [L, B, Finset.mem_filter, decide_eq_true_eq] at hwL hwB
      omega
    · intro w hwL
      simp only [L, Finset.mem_filter] at hwL
      unfold ch0
      rw [ite_eq_right_iff.mpr (fun h => by omega)]
      rfl
    · intro w hwS hwB
      simp only [B, Finset.mem_filter, decide_eq_true_eq, not_and] at hwB
      unfold ch0
      split_ifs with h
      · rcases h with ⟨hN, hlt⟩
        have hnotbin : isBinOr (gateAt C (w - N)) ≠ true := fun hb => hwB hwS hN hlt hb
        have hmem : gateAt C (w - N) ∈ C.gates := by
          unfold gateAt
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
          exact List.getElem_mem hlt
        have hle := (hfan _ hmem).2
        generalize hg : gateAt C (w - N) = g at hle hnotbin ⊢
        cases hop : g.op
        · cases g.inputs.find? (fun v => !((C.wires (mkInp m zeros zeros)).getD v false)) <;> simp
        · simp [isBinOr, hop] at hnotbin
          dsimp only; omega
        · simp
        · simp
        · simp
      · simp
  have hB_le : B.card ≤ (C.gates.filter isBinOr).length := by
    rw [list_filter_length_eq_card C.gates isBinOr ⟨GateOp.or, []⟩]
    have hinj : B.card = (B.image (fun w => w - N)).card := by
      symm
      apply Finset.card_image_of_injOn
      intro a ha b hb hab
      simp only [Finset.mem_coe, B, Finset.mem_filter, decide_eq_true_eq] at ha hb
      dsimp only at hab
      omega
    rw [hinj]
    apply Finset.card_le_card
    intro j hj
    rw [Finset.mem_image] at hj
    rcases hj with ⟨w, hwB, rfl⟩
    simp only [B, Finset.mem_filter, decide_eq_true_eq] at hwB
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨hwB.2.2.1, hwB.2.2.2⟩
  omega

end PEqualNP.Outside.L_lib_1552

theorem PEqualNP.Outside.L_lib_1552 : (∀ m : Nat, 2 ≤ m →
  let realizes := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*m+2) C ∧
    ∃ p q : Fin (2*m+2+C.size), ∀ x y : Fin m → Bool,
      let z := C.wires (List.ofFn x ++ List.ofFn y ++ [false,true])
      z.getD p.val false = decide (∀ i, x i = true ∧ y i = true) ∧
      z.getD q.val false = decide (∃ i, x i = true ∧ y i = true)
  let nAnd := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    (C.gates.filter (fun g => match g.op with
      | .and => g.inputs.length == 2
      | _ => false)).length
  let nOr := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    (C.gates.filter (fun g => match g.op with
      | .or => g.inputs.length == 2
      | _ => false)).length
  (∃ C, realizes C ∧ PEqualNP.NotBracket.notCount C = 0 ∧ C.size = 3*m-2) ∧
  ∀ C, realizes C → PEqualNP.NotBracket.notCount C ≤ 1 →
    2*m-1 ≤ nAnd C ∧ m-1 ≤ nOr C ∧
    3*m-2 + PEqualNP.NotBracket.notCount C ≤ C.size) := by
  intro m hm
  dsimp only
  refine ⟨PEqualNP.Outside.L_lib_1552.upper_bound m hm, ?_⟩
  intro C ⟨hfan, hrb, p, q, hpq⟩ hnot
  have hand : 2 * m - 1 ≤ (C.gates.filter PEqualNP.Outside.L_lib_1552.isBinAnd).length :=
    PEqualNP.Outside.L_lib_1552.lower_bound_and m C hfan hrb hnot p (fun x y => (hpq x y).1)
  have hor : m - 1 ≤ (C.gates.filter PEqualNP.Outside.L_lib_1552.isBinOr).length :=
    PEqualNP.Outside.L_lib_1552.lower_bound_or m C hfan hrb hnot q (fun x y => (hpq x y).2)
  have hsum := PEqualNP.Outside.L_lib_1552.disjoint_gate_counts C
  exact ⟨hand, hor, by omega⟩
