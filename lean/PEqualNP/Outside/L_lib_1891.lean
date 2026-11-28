import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1891

open scoped Classical

abbrev Vec (n : ℕ) := Fin n → Bool

private def vzero {n : ℕ} : Vec n := fun _ => false

private def vadd {n : ℕ} (x y : Vec n) : Vec n := fun i => Bool.xor (x i) (y i)

private lemma vadd_comm {n : ℕ} (x y : Vec n) : vadd x y = vadd y x := by
  funext i; exact Bool.xor_comm (x i) (y i)

private lemma vadd_assoc {n : ℕ} (x y z : Vec n) : vadd (vadd x y) z = vadd x (vadd y z) := by
  funext i; exact Bool.xor_assoc (x i) (y i) (z i)

private lemma vadd_zero {n : ℕ} (x : Vec n) : vadd x vzero = x := by
  funext i; exact Bool.xor_false (x i)

private lemma zero_vadd {n : ℕ} (x : Vec n) : vadd vzero x = x := by
  funext i; exact Bool.false_xor (x i)

private lemma vadd_self {n : ℕ} (x : Vec n) : vadd x x = vzero := by
  funext i; exact Bool.xor_self (x i)

private lemma vadd_left_cancel {n : ℕ} {x y z : Vec n} (h : vadd x y = vadd x z) : y = z := by
  have h1 := congrArg (vadd x) h
  rw [← vadd_assoc, ← vadd_assoc, vadd_self, zero_vadd, zero_vadd] at h1
  exact h1

private def parity {n : ℕ} (S : Finset (Fin n)) (x : Vec n) : ℕ :=
  (S.filter (fun i => x i = true)).card % 2

private def parityBool {n : ℕ} (S : Finset (Fin n)) (x : Vec n) : Bool :=
  decide (parity S x = 1)

private lemma parity_lt_two {n : ℕ} (S : Finset (Fin n)) (x : Vec n) : parity S x < 2 :=
  Nat.mod_lt _ (by omega)

private lemma parityBool_eq_true_iff {n : ℕ} (S : Finset (Fin n)) (x : Vec n) :
    parityBool S x = true ↔ parity S x = 1 := by
  simp [parityBool]

private lemma parityBool_eq_false_iff {n : ℕ} (S : Finset (Fin n)) (x : Vec n) :
    parityBool S x = false ↔ parity S x = 0 := by
  have hlt := parity_lt_two S x
  simp only [parityBool, decide_eq_false_iff_not]
  omega

private lemma parity_empty {n : ℕ} (x : Vec n) : parity ∅ x = 0 := by
  simp [parity]

private lemma parityBool_empty {n : ℕ} (x : Vec n) : parityBool ∅ x = false := by
  rw [parityBool_eq_false_iff, parity_empty]

private lemma parity_singleton {n : ℕ} (i : Fin n) (x : Vec n) :
    parity {i} x = if x i = true then 1 else 0 := by
  unfold parity
  by_cases hx : x i = true <;> simp [Finset.filter_singleton, hx]

private lemma parityBool_singleton {n : ℕ} (i : Fin n) (x : Vec n) :
    parityBool {i} x = x i := by
  cases hx : x i
  · rw [parityBool_eq_false_iff, parity_singleton]; simp [hx]
  · rw [parityBool_eq_true_iff, parity_singleton]; simp [hx]

private lemma parity_insert {n : ℕ} {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) (x : Vec n) :
    parity (insert i S) x = (parity S x + if x i = true then 1 else 0) % 2 := by
  unfold parity
  rw [Finset.filter_insert]
  by_cases hx : x i = true
  · have hni : i ∉ S.filter (fun j => x j = true) := fun hm => hi (Finset.mem_filter.mp hm).1
    rw [if_pos hx, Finset.card_insert_of_notMem hni, if_pos hx]
    omega
  · rw [if_neg hx, if_neg hx]
    omega

private lemma parity_vadd {n : ℕ} (S : Finset (Fin n)) (x y : Vec n) :
    parity S (vadd x y) = (parity S x + parity S y) % 2 := by
  induction S using Finset.induction_on with
  | empty => simp [parity_empty]
  | @insert i S hi ih =>
    rw [parity_insert hi, parity_insert hi, parity_insert hi, ih]
    dsimp only [vadd]
    by_cases hx : x i = true <;> by_cases hy : y i = true <;> simp [hx, hy] <;> omega

private lemma parityBool_vadd {n : ℕ} (S : Finset (Fin n)) (x y : Vec n) :
    parityBool S (vadd x y) = Bool.xor (parityBool S x) (parityBool S y) := by
  have h := parity_vadd S x y
  have hx := parity_lt_two S x
  have hy := parity_lt_two S y
  cases hbx : parityBool S x <;> cases hby : parityBool S y <;>
    simp only [Bool.false_xor, Bool.true_xor, Bool.xor_false, Bool.xor_true, Bool.xor_self,
      Bool.not_false, Bool.not_true]
  · rw [parityBool_eq_false_iff] at hbx hby ⊢; omega
  · rw [parityBool_eq_false_iff] at hbx; rw [parityBool_eq_true_iff] at hby ⊢; omega
  · rw [parityBool_eq_true_iff] at hbx; rw [parityBool_eq_false_iff] at hby; rw [parityBool_eq_true_iff]; omega
  · rw [parityBool_eq_true_iff] at hbx hby; rw [parityBool_eq_false_iff]; omega

private lemma parity_symmDiff {n : ℕ} (S T : Finset (Fin n)) (x : Vec n) :
    parity (symmDiff S T) x = (parity S x + parity T x) % 2 := by
  unfold parity
  let P : Fin n → Prop := fun i => x i = true
  have h1 : (symmDiff S T).filter P = (S \ T).filter P ∪ (T \ S).filter P := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_symmDiff]
    tauto
  have hd1 : Disjoint ((S \ T).filter P) ((T \ S).filter P) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi1).1).2
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi2).1).1
  have hS : S.filter P = (S \ T).filter P ∪ (S ∩ T).filter P := by
    ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hdS : Disjoint ((S \ T).filter P) ((S ∩ T).filter P) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi1).1).2
      (Finset.mem_inter.mp (Finset.mem_filter.mp hi2).1).2
  have hT : T.filter P = (T \ S).filter P ∪ (S ∩ T).filter P := by
    ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hdT : Disjoint ((T \ S).filter P) ((S ∩ T).filter P) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi1).1).2
      (Finset.mem_inter.mp (Finset.mem_filter.mp hi2).1).1
  have hc1 : ((symmDiff S T).filter P).card = ((S \ T).filter P).card + ((T \ S).filter P).card := by
    rw [h1, Finset.card_union_of_disjoint hd1]
  have hcS : (S.filter P).card = ((S \ T).filter P).card + ((S ∩ T).filter P).card := by
    rw [hS, Finset.card_union_of_disjoint hdS]
  have hcT : (T.filter P).card = ((T \ S).filter P).card + ((S ∩ T).filter P).card := by
    rw [hT, Finset.card_union_of_disjoint hdT]
  change ((symmDiff S T).filter P).card % 2 = ((S.filter P).card % 2 + (T.filter P).card % 2) % 2
  omega

private lemma parityBool_symmDiff {n : ℕ} (S T : Finset (Fin n)) (x : Vec n) :
    parityBool (symmDiff S T) x = Bool.xor (parityBool S x) (parityBool T x) := by
  have h := parity_symmDiff S T x
  have hS := parity_lt_two S x
  have hT := parity_lt_two T x
  cases hbS : parityBool S x <;> cases hbT : parityBool T x <;>
    simp only [Bool.false_xor, Bool.true_xor, Bool.xor_false, Bool.xor_true, Bool.xor_self,
      Bool.not_false, Bool.not_true]
  · rw [parityBool_eq_false_iff] at hbS hbT ⊢; omega
  · rw [parityBool_eq_false_iff] at hbS; rw [parityBool_eq_true_iff] at hbT ⊢; omega
  · rw [parityBool_eq_true_iff] at hbS; rw [parityBool_eq_false_iff] at hbT; rw [parityBool_eq_true_iff]; omega
  · rw [parityBool_eq_true_iff] at hbS hbT; rw [parityBool_eq_false_iff]; omega

private def listParity {n : ℕ} (L : List (Fin n)) (x : Vec n) : Bool :=
  L.foldr (fun i acc => Bool.xor (x i) acc) false

private lemma listParity_append {n : ℕ} (L₁ L₂ : List (Fin n)) (x : Vec n) :
    listParity (L₁ ++ L₂) x = Bool.xor (listParity L₁ x) (listParity L₂ x) := by
  induction L₁ with
  | nil => simp [listParity]
  | cons i t ih =>
    simp only [List.cons_append, listParity, List.foldr_cons] at ih ⊢
    rw [ih, Bool.xor_assoc]

private lemma listParity_eq_parityBool {n : ℕ} (L : List (Fin n)) (hnd : L.Nodup) (x : Vec n) :
    listParity L x = parityBool L.toFinset x := by
  induction L with
  | nil =>
    simp [listParity, parityBool_empty]
  | cons i t ih =>
    rw [List.nodup_cons] at hnd
    have hi : i ∉ t.toFinset := by simpa using hnd.1
    rw [List.toFinset_cons]
    change Bool.xor (x i) (listParity t x) = parityBool (insert i t.toFinset) x
    rw [ih hnd.2]
    have hins := parity_insert hi x
    have hlt := parity_lt_two t.toFinset x
    cases hxi : x i <;> cases hpt : parityBool t.toFinset x <;>
      simp only [Bool.false_xor, Bool.true_xor, Bool.xor_false, Bool.xor_true, Bool.xor_self,
        Bool.not_false, Bool.not_true]
    · symm; rw [parityBool_eq_false_iff] at hpt ⊢; simp [hxi] at hins; omega
    · symm; rw [parityBool_eq_true_iff] at hpt ⊢; simp [hxi] at hins; omega
    · symm; rw [parityBool_eq_false_iff] at hpt; rw [parityBool_eq_true_iff]; simp [hxi] at hins; omega
    · symm; rw [parityBool_eq_true_iff] at hpt; rw [parityBool_eq_false_iff]; simp [hxi] at hins; omega

private lemma take_ne_nil_of_two_le {α : Type} {L : List α} (h : 2 ≤ L.length) :
    L.take (L.length / 2) ≠ [] := by
  intro heq
  have hl : (L.take (L.length / 2)).length = 0 := by rw [heq]; rfl
  rw [List.length_take] at hl
  omega

private lemma drop_ne_nil_of_two_le {α : Type} {L : List α} (h : 2 ≤ L.length) :
    L.drop (L.length / 2) ≠ [] := by
  intro heq
  have hl : (L.drop (L.length / 2)).length = 0 := by rw [heq]; rfl
  rw [List.length_drop] at hl
  omega

private lemma take_length_lt_of_two_le {α : Type} {L : List α} (h : 2 ≤ L.length) :
    (L.take (L.length / 2)).length < L.length := by
  rw [List.length_take]; omega

private lemma drop_length_lt_of_two_le {α : Type} {L : List α} (h : 2 ≤ L.length) :
    (L.drop (L.length / 2)).length < L.length := by
  rw [List.length_drop]; omega

private def parityTree {n : ℕ} (L : List (Fin n)) (target : Bool) (hne : L ≠ []) :
    PEqualNP.MetaComplexity.DMFormula n :=
  if h1 : L.length = 1 then
    PEqualNP.MetaComplexity.DMFormula.lit (L.head hne) target
  else
    have hlen : 2 ≤ L.length := by
      cases L with
      | nil => exact absurd rfl hne
      | cons _ t =>
        cases t with
        | nil => exact absurd rfl h1
        | cons _ _ => simp
    let L1 := L.take (L.length / 2)
    let L2 := L.drop (L.length / 2)
    have hL1_ne : L1 ≠ [] := take_ne_nil_of_two_le hlen
    have hL2_ne : L2 ≠ [] := drop_ne_nil_of_two_le hlen
    have _hL1_lt : L1.length < L.length := take_length_lt_of_two_le hlen
    have _hL2_lt : L2.length < L.length := drop_length_lt_of_two_le hlen
    let f1t := parityTree L1 true hL1_ne
    let f1f := parityTree L1 false hL1_ne
    let f2t := parityTree L2 true hL2_ne
    let f2f := parityTree L2 false hL2_ne
    if target then
      PEqualNP.MetaComplexity.DMFormula.or
        (PEqualNP.MetaComplexity.DMFormula.and f1t f2f)
        (PEqualNP.MetaComplexity.DMFormula.and f1f f2t)
    else
      PEqualNP.MetaComplexity.DMFormula.or
        (PEqualNP.MetaComplexity.DMFormula.and f1t f2t)
        (PEqualNP.MetaComplexity.DMFormula.and f1f f2f)
termination_by L.length

private lemma parityTree_eval {n : ℕ} (L : List (Fin n)) (target : Bool) (hne : L ≠ [])
    (x : Vec n) :
    (parityTree L target hne).eval x = (listParity L x == target) := by
  unfold parityTree
  by_cases h1 : L.length = 1
  · simp only [h1, ↓reduceDIte]
    cases L with
    | nil => exact absurd rfl hne
    | cons i t =>
      cases t with
      | nil =>
        cases target <;> cases hx : x i <;>
          simp [PEqualNP.MetaComplexity.DMFormula.eval, listParity, hx]
      | cons _ _ => simp at h1
  · simp only [h1, ↓reduceDIte]
    have hlen : 2 ≤ L.length := by
      cases L with
      | nil => exact absurd rfl hne
      | cons _ t =>
        cases t with
        | nil => exact absurd rfl h1
        | cons _ _ => simp
    have hL1_ne : L.take (L.length / 2) ≠ [] := take_ne_nil_of_two_le hlen
    have hL2_ne : L.drop (L.length / 2) ≠ [] := drop_ne_nil_of_two_le hlen
    have _hL1_lt : (L.take (L.length / 2)).length < L.length := take_length_lt_of_two_le hlen
    have _hL2_lt : (L.drop (L.length / 2)).length < L.length := drop_length_lt_of_two_le hlen
    have ih1t := parityTree_eval (L.take (L.length / 2)) true hL1_ne x
    have ih1f := parityTree_eval (L.take (L.length / 2)) false hL1_ne x
    have ih2t := parityTree_eval (L.drop (L.length / 2)) true hL2_ne x
    have ih2f := parityTree_eval (L.drop (L.length / 2)) false hL2_ne x
    have hsplit : listParity L x =
        Bool.xor (listParity (L.take (L.length / 2)) x) (listParity (L.drop (L.length / 2)) x) := by
      rw [← listParity_append, List.take_append_drop]
    cases target
    · simp only [Bool.false_eq_true, ↓reduceIte, PEqualNP.MetaComplexity.DMFormula.eval,
        ih1t, ih1f, ih2t, ih2f, hsplit]
      cases listParity (L.take (L.length / 2)) x <;> cases listParity (L.drop (L.length / 2)) x <;> rfl
    · simp only [↓reduceIte, PEqualNP.MetaComplexity.DMFormula.eval,
        ih1t, ih1f, ih2t, ih2f, hsplit]
      cases listParity (L.take (L.length / 2)) x <;> cases listParity (L.drop (L.length / 2)) x <;> rfl
termination_by L.length

private lemma split_leaves_arith {k a b : ℕ} (ha : 1 ≤ a) (hab : a + b = k)
    (hba : b = a ∨ b = a + 1) :
    2 * (3 * a ^ 2 - 1) + 2 * (3 * b ^ 2 - 1) ≤ 3 * k ^ 2 - 1 := by
  rcases hba with hEq | hEq
  · rw [hEq] at hab ⊢
    have h1 : 1 ≤ 3 * a ^ 2 := by nlinarith
    have h2 : k = 2 * a := by omega
    rw [h2]
    have h3 : 2 * (3 * a ^ 2 - 1) + 2 * (3 * a ^ 2 - 1) + 4 = 12 * a ^ 2 := by omega
    have h4 : 3 * (2 * a) ^ 2 = 12 * a ^ 2 := by ring
    omega
  · rw [hEq] at hab ⊢
    have h1 : 1 ≤ 3 * a ^ 2 := by nlinarith
    have h2 : 1 ≤ 3 * (a + 1) ^ 2 := by nlinarith
    have h4 : k = 2 * a + 1 := by omega
    rw [h4]
    have h5 : 2 * (3 * a ^ 2 - 1) + 2 * (3 * (a + 1) ^ 2 - 1) + 4 =
        6 * a ^ 2 + 6 * (a + 1) ^ 2 := by omega
    have h6 : 6 * a ^ 2 + 6 * (a + 1) ^ 2 = 3 * (2 * a + 1) ^ 2 + 3 := by ring
    omega

private lemma parityTree_leaves {n : ℕ} (L : List (Fin n)) (target : Bool) (hne : L ≠ []) :
    (parityTree L target hne).leaves ≤ 3 * L.length ^ 2 - 1 := by
  unfold parityTree
  by_cases h1 : L.length = 1
  · simp only [h1, ↓reduceDIte, PEqualNP.MetaComplexity.DMFormula.leaves]; omega
  · simp only [h1, ↓reduceDIte]
    have hlen : 2 ≤ L.length := by
      cases L with
      | nil => exact absurd rfl hne
      | cons _ t =>
        cases t with
        | nil => exact absurd rfl h1
        | cons _ _ => simp
    have hL1_ne : L.take (L.length / 2) ≠ [] := take_ne_nil_of_two_le hlen
    have hL2_ne : L.drop (L.length / 2) ≠ [] := drop_ne_nil_of_two_le hlen
    have hL1_len : (L.take (L.length / 2)).length = L.length / 2 := by
      rw [List.length_take]; omega
    have hL2_len : (L.drop (L.length / 2)).length = L.length - L.length / 2 := by
      rw [List.length_drop]
    have _hL1_lt : (L.take (L.length / 2)).length < L.length := take_length_lt_of_two_le hlen
    have _hL2_lt : (L.drop (L.length / 2)).length < L.length := drop_length_lt_of_two_le hlen
    have ih1t := parityTree_leaves (L.take (L.length / 2)) true hL1_ne
    have ih1f := parityTree_leaves (L.take (L.length / 2)) false hL1_ne
    have ih2t := parityTree_leaves (L.drop (L.length / 2)) true hL2_ne
    have ih2f := parityTree_leaves (L.drop (L.length / 2)) false hL2_ne
    rw [hL1_len] at ih1t ih1f
    rw [hL2_len] at ih2t ih2f
    have hstep := split_leaves_arith (k := L.length) (a := L.length / 2)
      (b := L.length - L.length / 2) (by omega) (by omega) (by omega)
    cases target
    · simp only [Bool.false_eq_true, ↓reduceIte, PEqualNP.MetaComplexity.DMFormula.leaves]
      omega
    · simp only [↓reduceIte, PEqualNP.MetaComplexity.DMFormula.leaves]
      omega
termination_by L.length

private lemma upper_bound_part {n : ℕ} (H : Finset (Vec n)) (c b : Vec n) (d : ℕ)
    (hS_ex : ∃ S : Finset (Fin n), ((∀ x ∈ H, parity S x = 0) ∧ parity S b = 1) ∧ S.card = d) :
    ∃ F : PEqualNP.MetaComplexity.DMFormula n, F.leaves < 4 * d ^ 2 ∧
      (H.filter (fun x => F.eval (vadd c x) = true)).card = H.card ∧
      (H.filter (fun x => F.eval (vadd (vadd c b) x) = true)).card = 0 := by
  rcases hS_ex with ⟨S, ⟨hSH, hSb⟩, hScard⟩
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hdeq : d = 0 := by omega
    rw [hdeq, Finset.card_eq_zero] at hScard
    rw [hScard, parity_empty] at hSb
    omega
  have hne : S.toList ≠ [] := by
    intro h
    have hc : S.toList.length = 0 := by simp [h]
    rw [Finset.length_toList, hScard] at hc
    omega
  let target := parityBool S c
  let F := parityTree S.toList target hne
  refine ⟨F, ?_, ?_, ?_⟩
  · have hlv : F.leaves ≤ 3 * d ^ 2 - 1 := by
      have h := parityTree_leaves S.toList target hne
      rwa [Finset.length_toList, hScard] at h
    have hd2 : 1 ≤ d ^ 2 := by nlinarith
    omega
  · have hfilt : H.filter (fun x => F.eval (vadd c x) = true) = H := by
      rw [Finset.filter_eq_self]
      intro x hx
      dsimp only [F]
      rw [parityTree_eval, listParity_eq_parityBool S.toList (Finset.nodup_toList S),
          Finset.toList_toFinset, parityBool_vadd]
      have hx0 : parityBool S x = false := (parityBool_eq_false_iff S x).mpr (hSH x hx)
      rw [hx0, Bool.xor_false]
      simp [target]
    rw [hfilt]
  · have hfilt : H.filter (fun x => F.eval (vadd (vadd c b) x) = true) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx
      dsimp only [F]
      rw [parityTree_eval, listParity_eq_parityBool S.toList (Finset.nodup_toList S),
          Finset.toList_toFinset, parityBool_vadd, parityBool_vadd]
      have hx0 : parityBool S x = false := (parityBool_eq_false_iff S x).mpr (hSH x hx)
      have hb1 : parityBool S b = true := (parityBool_eq_true_iff S b).mpr hSb
      rw [hx0, hb1, Bool.xor_false]
      cases htc : target <;> simp [target, htc]
    rw [hfilt, Finset.card_empty]

private def shiftFormula {n : ℕ} (c : Vec n) :
    PEqualNP.MetaComplexity.DMFormula n → PEqualNP.MetaComplexity.DMFormula n
  | .lit i s => .lit i (Bool.xor (c i) s)
  | .and φ ψ => .and (shiftFormula c φ) (shiftFormula c ψ)
  | .or φ ψ => .or (shiftFormula c φ) (shiftFormula c ψ)

private lemma shiftFormula_eval {n : ℕ} (c : Vec n) (F : PEqualNP.MetaComplexity.DMFormula n)
    (x : Vec n) :
    (shiftFormula c F).eval x = F.eval (vadd c x) := by
  induction F with
  | lit i s =>
    simp only [shiftFormula, PEqualNP.MetaComplexity.DMFormula.eval, vadd]
    cases c i <;> cases s <;> cases x i <;> rfl
  | and φ ψ ih1 ih2 =>
    simp only [shiftFormula, PEqualNP.MetaComplexity.DMFormula.eval, ih1, ih2]
  | or φ ψ ih1 ih2 =>
    simp only [shiftFormula, PEqualNP.MetaComplexity.DMFormula.eval, ih1, ih2]

private lemma shiftFormula_leaves {n : ℕ} (c : Vec n) (F : PEqualNP.MetaComplexity.DMFormula n) :
    (shiftFormula c F).leaves = F.leaves := by
  induction F with
  | lit _ _ => rfl
  | and _ _ ih1 ih2 => simp [shiftFormula, PEqualNP.MetaComplexity.DMFormula.leaves, ih1, ih2]
  | or _ _ ih1 ih2 => simp [shiftFormula, PEqualNP.MetaComplexity.DMFormula.leaves, ih1, ih2]

private lemma leaves_pos {n : ℕ} (F : PEqualNP.MetaComplexity.DMFormula n) : 0 < F.leaves := by
  induction F with
  | lit _ _ => simp [PEqualNP.MetaComplexity.DMFormula.leaves]
  | and _ _ ih1 ih2 => simp [PEqualNP.MetaComplexity.DMFormula.leaves]; omega
  | or _ _ ih1 ih2 => simp [PEqualNP.MetaComplexity.DMFormula.leaves]; omega

private lemma quad_split_bound {L1 L2 u1 u2 S1 S2 : ℤ}
    (hL1 : 0 < L1) (hL2 : 0 < L2)
    (h1 : S1 ^ 2 ≤ L1 * u1) (h2 : S2 ^ 2 ≤ L2 * u2) :
    (S1 + S2) ^ 2 ≤ (L1 + L2) * (u1 + u2) := by
  have hprod : 0 < L1 * L2 := mul_pos hL1 hL2
  have hkey : L1 * L2 * ((L1 + L2) * (u1 + u2) - (S1 + S2) ^ 2) =
      L2 * (L1 + L2) * (L1 * u1 - S1 ^ 2) +
      L1 * (L1 + L2) * (L2 * u2 - S2 ^ 2) +
      (L2 * S1 - L1 * S2) ^ 2 := by ring
  have hnn : 0 ≤ L1 * L2 * ((L1 + L2) * (u1 + u2) - (S1 + S2) ^ 2) := by
    rw [hkey]
    have t1 : 0 ≤ L2 * (L1 + L2) * (L1 * u1 - S1 ^ 2) :=
      mul_nonneg (mul_nonneg (le_of_lt hL2) (by linarith)) (by linarith)
    have t2 : 0 ≤ L1 * (L1 + L2) * (L2 * u2 - S2 ^ 2) :=
      mul_nonneg (mul_nonneg (le_of_lt hL1) (by linarith)) (by linarith)
    have t3 : 0 ≤ (L2 * S1 - L1 * S2) ^ 2 := sq_nonneg _
    linarith
  nlinarith

private lemma combine_two_orientations {C a1 a0 b1 b0 SA SB : ℤ}
    (hC : 0 ≤ C) (ha1 : 0 ≤ a1) (ha0 : 0 ≤ a0) (hb1 : 0 ≤ b1) (hb0 : 0 ≤ b0)
    (hSA : SA ^ 2 ≤ C * a1 * b0) (hSB : SB ^ 2 ≤ C * b1 * a0) :
    (SA - SB) ^ 2 ≤ C * (a1 + a0) * (b1 + b0) := by
  have h1 : (2 * |SA| * |SB|) ^ 2 = 4 * SA ^ 2 * SB ^ 2 := by
    have hA : |SA| ^ 2 = SA ^ 2 := sq_abs SA
    have hB : |SB| ^ 2 = SB ^ 2 := sq_abs SB
    calc (2 * |SA| * |SB|) ^ 2 = 4 * |SA| ^ 2 * |SB| ^ 2 := by ring
      _ = 4 * SA ^ 2 * SB ^ 2 := by rw [hA, hB]
  have h2 : 4 * SA ^ 2 * SB ^ 2 ≤ 4 * (C * a1 * b0) * (C * b1 * a0) := by
    have hnnA : 0 ≤ SA ^ 2 := sq_nonneg SA
    have hnnB : 0 ≤ SB ^ 2 := sq_nonneg SB
    have hnn1 : 0 ≤ C * a1 * b0 := by positivity
    nlinarith
  have h3 : 4 * (C * a1 * b0) * (C * b1 * a0) ≤ (C * a1 * b1 + C * a0 * b0) ^ 2 := by
    have hsq : 0 ≤ (C * a1 * b1 - C * a0 * b0) ^ 2 := sq_nonneg _
    linarith
  have hcross_sq : (2 * |SA| * |SB|) ^ 2 ≤ (C * a1 * b1 + C * a0 * b0) ^ 2 := by linarith
  have hnnL : 0 ≤ 2 * |SA| * |SB| := by positivity
  have hnnR : 0 ≤ C * a1 * b1 + C * a0 * b0 := by positivity
  have hcross : 2 * |SA| * |SB| ≤ C * a1 * b1 + C * a0 * b0 := by nlinarith
  have hneg2 : -(2 * SA * SB) ≤ 2 * |SA| * |SB| := by
    have hle : -(SA * SB) ≤ |SA * SB| := neg_le_abs _
    rw [abs_mul] at hle
    linarith
  nlinarith

section Spectral

variable {n : ℕ} (H : Finset (Vec n)) (b : Vec n)

private def H1Set : Finset (Vec n) := H.image (vadd b)

private def GSet : Finset (Vec n) := H ∪ H1Set H b

private abbrev GType := {x : Vec n // x ∈ GSet H b}

private def restrictChar (S : Finset (Fin n)) : GType H b → Bool :=
  fun x => parityBool S x.1

private def ΓSet : Finset (GType H b → Bool) :=
  Finset.univ.image (restrictChar H b)

private abbrev ΓType := {γ : GType H b → Bool // γ ∈ ΓSet H b}

private def χVal (γ : ΓType H b) (x : GType H b) : ℤ :=
  if γ.1 x then -1 else 1

private lemma GSet_closed (hH : ∀ x ∈ H, ∀ y ∈ H, vadd x y ∈ H)
    {x y : Vec n} (hx : x ∈ GSet H b) (hy : y ∈ GSet H b) :
    vadd x y ∈ GSet H b := by
  simp only [GSet, H1Set, Finset.mem_union, Finset.mem_image] at hx hy ⊢
  rcases hx with hxH | ⟨u, hu, rfl⟩
  · rcases hy with hyH | ⟨v, hv, rfl⟩
    · exact Or.inl (hH x hxH y hyH)
    · refine Or.inr ⟨vadd x v, hH x hxH v hv, ?_⟩
      funext i; dsimp only [vadd]; cases b i <;> cases x i <;> cases v i <;> rfl
  · rcases hy with hyH | ⟨v, hv, rfl⟩
    · refine Or.inr ⟨vadd u y, hH u hu y hyH, ?_⟩
      funext i; dsimp only [vadd]; cases b i <;> cases u i <;> cases y i <;> rfl
    · refine Or.inl ?_
      have heq : vadd (vadd b u) (vadd b v) = vadd u v := by
        funext i; dsimp only [vadd]; cases b i <;> cases u i <;> cases v i <;> rfl
      rw [heq]
      exact hH u hu v hv

private def gadd (hH : ∀ x ∈ H, ∀ y ∈ H, vadd x y ∈ H) (x y : GType H b) : GType H b :=
  ⟨vadd x.1 y.1, GSet_closed H b hH x.2 y.2⟩

private def gzero (h0 : vzero ∈ H) : GType H b :=
  ⟨vzero, Finset.mem_union_left _ h0⟩

private lemma γSet_closed {γ₁ γ₂ : GType H b → Bool}
    (h1 : γ₁ ∈ ΓSet H b) (h2 : γ₂ ∈ ΓSet H b) :
    (fun x => Bool.xor (γ₁ x) (γ₂ x)) ∈ ΓSet H b := by
  simp only [ΓSet, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2 ⊢
  rcases h1 with ⟨S₁, rfl⟩
  rcases h2 with ⟨S₂, rfl⟩
  refine ⟨symmDiff S₁ S₂, ?_⟩
  funext x
  exact parityBool_symmDiff S₁ S₂ x.1

private def γadd (γ₁ γ₂ : ΓType H b) : ΓType H b :=
  ⟨fun x => Bool.xor (γ₁.1 x) (γ₂.1 x), γSet_closed H b γ₁.2 γ₂.2⟩

private def γzero : ΓType H b :=
  ⟨fun _ => false, by
    simp only [ΓSet, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨∅, funext (fun x => parityBool_empty x.1)⟩⟩

private def γcoord (i : Fin n) : ΓType H b :=
  ⟨fun x => x.1 i, by
    simp only [ΓSet, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨{i}, funext (fun x => parityBool_singleton i x.1)⟩⟩

private lemma γ_hom (hH : ∀ x ∈ H, ∀ y ∈ H, vadd x y ∈ H) (γ : ΓType H b) (x y : GType H b) :
    γ.1 (gadd H b hH x y) = Bool.xor (γ.1 x) (γ.1 y) := by
  have hmem := γ.2
  simp only [ΓSet, Finset.mem_image, Finset.mem_univ, true_and] at hmem
  rcases hmem with ⟨S, hS⟩
  rw [← hS]
  exact parityBool_vadd S x.1 y.1

private lemma χVal_gadd (hH : ∀ x ∈ H, ∀ y ∈ H, vadd x y ∈ H)
    (γ : ΓType H b) (x y : GType H b) :
    χVal H b γ (gadd H b hH x y) = χVal H b γ x * χVal H b γ y := by
  simp only [χVal, γ_hom H b hH]
  by_cases h1 : γ.1 x = true <;> by_cases h2 : γ.1 y = true <;> simp [h1, h2]

private lemma χVal_γadd (γ₁ γ₂ : ΓType H b) (x : GType H b) :
    χVal H b (γadd H b γ₁ γ₂) x = χVal H b γ₁ x * χVal H b γ₂ x := by
  simp only [χVal, γadd]
  by_cases h1 : γ₁.1 x = true <;> by_cases h2 : γ₂.1 x = true <;> simp [h1, h2]

private lemma χVal_γzero (x : GType H b) : χVal H b (γzero H b) x = 1 := by
  simp [χVal, γzero]

private lemma χVal_gzero (h0 : vzero ∈ H) (γ : ΓType H b) :
    χVal H b γ (gzero H b h0) = 1 := by
  have hmem := γ.2
  simp only [ΓSet, Finset.mem_image, Finset.mem_univ, true_and] at hmem
  rcases hmem with ⟨S, hS⟩
  simp only [χVal, ← hS, restrictChar, gzero]
  have hp0 : parityBool S vzero = false := by
    rw [parityBool_eq_false_iff]
    simp [parity, vzero]
  rw [hp0]; rfl

private lemma gadd_self (hH : ∀ x ∈ H, ∀ y ∈ H, vadd x y ∈ H) (h0 : vzero ∈ H) (x : GType H b) :
    gadd H b hH x x = gzero H b h0 := Subtype.ext (vadd_self x.1)

private lemma gadd_assoc (hH : ∀ x ∈ H, ∀ y ∈ H, vadd x y ∈ H) (x y z : GType H b) :
    gadd H b hH (gadd H b hH x y) z = gadd H b hH x (gadd H b hH y z) :=
  Subtype.ext (vadd_assoc x.1 y.1 z.1)

private lemma gadd_comm (hH : ∀ x ∈ H, ∀ y ∈ H, vadd x y ∈ H) (x y : GType H b) :
    gadd H b hH x y = gadd H b hH y x :=
  Subtype.ext (vadd_comm x.1 y.1)

private lemma gadd_zero (hH : ∀ x ∈ H, ∀ y ∈ H, vadd x y ∈ H) (h0 : vzero ∈ H) (x : GType H b) :
    gadd H b hH x (gzero H b h0) = x := Subtype.ext (vadd_zero x.1)

private lemma γadd_self (γ : ΓType H b) : γadd H b γ γ = γzero H b := by
  apply Subtype.ext; funext x; exact Bool.xor_self (γ.1 x)

private lemma γadd_assoc (γ₁ γ₂ γ₃ : ΓType H b) :
    γadd H b (γadd H b γ₁ γ₂) γ₃ = γadd H b γ₁ (γadd H b γ₂ γ₃) := by
  apply Subtype.ext; funext x; exact Bool.xor_assoc (γ₁.1 x) (γ₂.1 x) (γ₃.1 x)

private lemma γadd_comm (γ₁ γ₂ : ΓType H b) :
    γadd H b γ₁ γ₂ = γadd H b γ₂ γ₁ := by
  apply Subtype.ext; funext x; exact Bool.xor_comm (γ₁.1 x) (γ₂.1 x)

private lemma γadd_zero (γ : ΓType H b) : γadd H b γ (γzero H b) = γ := by
  apply Subtype.ext; funext x; exact Bool.xor_false (γ.1 x)

private lemma sum_G_shift (h0 : vzero ∈ H) (hH : ∀ x ∈ H, ∀ y ∈ H, vadd x y ∈ H)
    (x0 : GType H b) (f : GType H b → ℤ) :
    ∑ x : GType H b, f (gadd H b hH x0 x) = ∑ x : GType H b, f x := by
  let e : GType H b ≃ GType H b :=
    { toFun := gadd H b hH x0
      invFun := gadd H b hH x0
      left_inv := fun x => by
        rw [← gadd_assoc H b hH, gadd_self H b hH h0, gadd_comm H b hH, gadd_zero H b hH h0]
      right_inv := fun x => by
        rw [← gadd_assoc H b hH, gadd_self H b hH h0, gadd_comm H b hH, gadd_zero H b hH h0] }
  exact Equiv.sum_comp e f

private lemma sum_γ_shift (γ0 : ΓType H b) (f : ΓType H b → ℤ) :
    ∑ γ : ΓType H b, f (γadd H b γ γ0) = ∑ γ : ΓType H b, f γ := by
  let e : ΓType H b ≃ ΓType H b :=
    { toFun := fun γ => γadd H b γ γ0
      invFun := fun γ => γadd H b γ γ0
      left_inv := fun γ => by dsimp only; rw [γadd_assoc, γadd_self, γadd_zero]
      right_inv := fun γ => by dsimp only; rw [γadd_assoc, γadd_self, γadd_zero] }
  exact Equiv.sum_comp e f

private lemma sum_G_χ (h0 : vzero ∈ H) (hH : ∀ x ∈ H, ∀ y ∈ H, vadd x y ∈ H) (γ : ΓType H b) :
    ∑ x : GType H b, χVal H b γ x = if γ = γzero H b then (Fintype.card (GType H b) : ℤ) else 0 := by
  by_cases hγ : γ = γzero H b
  · rw [if_pos hγ, hγ]
    have h1 : ∀ x : GType H b, χVal H b (γzero H b) x = 1 := χVal_γzero H b
    rw [Finset.sum_congr rfl (fun x _ => h1 x)]
    simp [Finset.sum_const, Finset.card_univ]
  · rw [if_neg hγ]
    have hex : ∃ x0 : GType H b, γ.1 x0 = true := by
      by_contra hall
      apply hγ
      apply Subtype.ext; funext x
      cases hgx : γ.1 x
      · rfl
      · exact False.elim (hall ⟨x, hgx⟩)
    rcases hex with ⟨x0, hx0⟩
    have hshift : ∑ x : GType H b, χVal H b γ (gadd H b hH x0 x) =
        ∑ x : GType H b, χVal H b γ x :=
      sum_G_shift H b h0 hH x0 (fun x => χVal H b γ x)
    have hneg : ∑ x : GType H b, χVal H b γ (gadd H b hH x0 x) =
        -(∑ x : GType H b, χVal H b γ x) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro x _
      rw [χVal_gadd H b hH]
      have hx0' : χVal H b γ x0 = -1 := by simp [χVal, hx0]
      rw [hx0']; ring
    linarith

private lemma sum_Γ_χ (h0 : vzero ∈ H) (x : GType H b) :
    ∑ γ : ΓType H b, χVal H b γ x = if x = gzero H b h0 then (Fintype.card (ΓType H b) : ℤ) else 0 := by
  by_cases hx : x = gzero H b h0
  · rw [if_pos hx, hx]
    have h1 : ∀ γ : ΓType H b, χVal H b γ (gzero H b h0) = 1 := χVal_gzero H b h0
    rw [Finset.sum_congr rfl (fun γ _ => h1 γ)]
    simp [Finset.sum_const, Finset.card_univ]
  · rw [if_neg hx]
    have hne : x.1 ≠ vzero := fun heq => hx (Subtype.ext heq)
    have hex : ∃ i : Fin n, x.1 i = true := by
      by_contra hall
      apply hne; funext i
      cases hxi : x.1 i
      · rfl
      · exact False.elim (hall ⟨i, hxi⟩)
    rcases hex with ⟨i, hi⟩
    let γ0 := γcoord H b i
    have hshift : ∑ γ : ΓType H b, χVal H b (γadd H b γ γ0) x =
        ∑ γ : ΓType H b, χVal H b γ x :=
      sum_γ_shift H b γ0 (fun γ => χVal H b γ x)
    have hneg : ∑ γ : ΓType H b, χVal H b (γadd H b γ γ0) x =
        -(∑ γ : ΓType H b, χVal H b γ x) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro γ _
      rw [χVal_γadd]
      have hγ0' : χVal H b γ0 x = -1 := by simp [χVal, γ0, γcoord, hi]
      rw [hγ0']; ring
    linarith

private lemma card_Γ_eq_card_G (h0 : vzero ∈ H) (hH : ∀ x ∈ H, ∀ y ∈ H, vadd x y ∈ H) :
    Fintype.card (ΓType H b) = Fintype.card (GType H b) := by
  have h1 : (∑ γ : ΓType H b, ∑ x : GType H b, χVal H b γ x) =
      (Fintype.card (GType H b) : ℤ) := by
    rw [Finset.sum_congr rfl (fun γ _ => sum_G_χ H b h0 hH γ)]
    rw [Finset.sum_ite_eq' Finset.univ (γzero H b)]
    rw [if_pos (Finset.mem_univ _)]
  have h2 : (∑ x : GType H b, ∑ γ : ΓType H b, χVal H b γ x) =
      (Fintype.card (ΓType H b) : ℤ) := by
    rw [Finset.sum_congr rfl (fun x _ => sum_Γ_χ H b h0 x)]
    rw [Finset.sum_ite_eq' Finset.univ (gzero H b h0)]
    rw [if_pos (Finset.mem_univ _)]
  rw [Finset.sum_comm] at h1
  have h3 : (Fintype.card (ΓType H b) : ℤ) = (Fintype.card (GType H b) : ℤ) := by linarith
  exact Int.ofNat.inj h3

private lemma wt_exists (γ : ΓType H b) :
    ∃ k : ℕ, ∃ S : Finset (Fin n), restrictChar H b S = γ.1 ∧ S.card = k := by
  have hmem := γ.2
  simp only [ΓSet, Finset.mem_image, Finset.mem_univ, true_and] at hmem
  rcases hmem with ⟨S, hS⟩
  exact ⟨S.card, S, hS, rfl⟩

private noncomputable def wt (γ : ΓType H b) : ℕ :=
  Nat.find (wt_exists H b γ)

private lemma wt_spec (γ : ΓType H b) :
    ∃ S : Finset (Fin n), restrictChar H b S = γ.1 ∧ S.card = wt H b γ :=
  Nat.find_spec (wt_exists H b γ)

private lemma wt_le {γ : ΓType H b} {S : Finset (Fin n)} (hS : restrictChar H b S = γ.1) :
    wt H b γ ≤ S.card :=
  Nat.find_min' (wt_exists H b γ) ⟨S, hS, rfl⟩

private lemma wt_γzero : wt H b (γzero H b) = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact wt_le H b (S := ∅) (funext (fun x => parityBool_empty x.1))

private lemma wt_coord_step (γ : ΓType H b) (i : Fin n) :
    wt H b (γadd H b γ (γcoord H b i)) ≤ wt H b γ + 1 := by
  rcases wt_spec H b γ with ⟨S, hS, hSc⟩
  have hreq : restrictChar H b (symmDiff S {i}) = (γadd H b γ (γcoord H b i)).1 := by
    funext x
    dsimp only [restrictChar, γadd, γcoord]
    rw [parityBool_symmDiff, ← congrFun hS x, parityBool_singleton]
    rfl
  have hcard : (symmDiff S {i}).card ≤ S.card + 1 := by
    calc (symmDiff S {i}).card ≤ (S ∪ {i}).card := Finset.card_le_card (by
          intro j hj
          simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_singleton] at hj ⊢
          tauto)
      _ ≤ S.card + ({i} : Finset (Fin n)).card := Finset.card_union_le S {i}
      _ = S.card + 1 := by simp
  calc wt H b (γadd H b γ (γcoord H b i)) ≤ (symmDiff S {i}).card := wt_le H b hreq
    _ ≤ S.card + 1 := hcard
    _ = wt H b γ + 1 := by rw [hSc]

private noncomputable def lam (γe : ΓType H b) (γ : ΓType H b) : ℤ :=
  (wt H b (γadd H b γ γe) : ℤ) - (wt H b γ : ℤ)

private lemma lam_γadd_e (γe γ : ΓType H b) :
    lam H b γe (γadd H b γ γe) = - lam H b γe γ := by
  dsimp only [lam]
  rw [γadd_assoc, γadd_self, γadd_zero]
  ring

private lemma lam_coord_diff (γe γ : ΓType H b) (i : Fin n) :
    |lam H b γe γ - lam H b γe (γadd H b γ (γcoord H b i))| ≤ 2 := by
  have h1 := wt_coord_step H b γ i
  have h2 : wt H b γ ≤ wt H b (γadd H b γ (γcoord H b i)) + 1 := by
    have := wt_coord_step H b (γadd H b γ (γcoord H b i)) i
    rwa [γadd_assoc, γadd_self, γadd_zero] at this
  have h3 : wt H b (γadd H b (γadd H b γ (γcoord H b i)) γe) ≤ wt H b (γadd H b γ γe) + 1 := by
    have heq : γadd H b (γadd H b γ (γcoord H b i)) γe =
        γadd H b (γadd H b γ γe) (γcoord H b i) := by
      rw [γadd_assoc H b, γadd_comm H b (γcoord H b i) γe, ← γadd_assoc H b]
    rw [heq]
    exact wt_coord_step H b (γadd H b γ γe) i
  have h4 : wt H b (γadd H b γ γe) ≤ wt H b (γadd H b (γadd H b γ (γcoord H b i)) γe) + 1 := by
    have heq : γadd H b γ γe =
        γadd H b (γadd H b (γadd H b γ (γcoord H b i)) γe) (γcoord H b i) := by
      rw [γadd_assoc H b, γadd_comm H b γe (γcoord H b i), ← γadd_assoc H b,
          γadd_assoc H b γ, γadd_self H b, γadd_zero H b]
    rw [heq]
    exact wt_coord_step H b (γadd H b (γadd H b γ (γcoord H b i)) γe) i
  dsimp only [lam]
  rw [abs_le]
  omega

private noncomputable def NMat (hH : ∀ x ∈ H, ∀ y ∈ H, vadd x y ∈ H) (γe : ΓType H b)
    (x y : GType H b) : ℤ :=
  ∑ γ : ΓType H b, lam H b γe γ * χVal H b γ (gadd H b hH x y)

private lemma NMat_symm (hH : ∀ x ∈ H, ∀ y ∈ H, vadd x y ∈ H) (γe : ΓType H b)
    (x y : GType H b) :
    NMat H b hH γe x y = NMat H b hH γe y x := by
  simp only [NMat, gadd_comm H b hH x y]

private lemma NMat_eq_zero_same_coset (hH : ∀ x ∈ H, ∀ y ∈ H, vadd x y ∈ H) (γe : ΓType H b)
    {x y : GType H b} (hsame : γe.1 x = γe.1 y) :
    NMat H b hH γe x y = 0 := by
  have hshift : ∑ γ : ΓType H b,
      lam H b γe (γadd H b γ γe) * χVal H b (γadd H b γ γe) (gadd H b hH x y) =
      NMat H b hH γe x y :=
    sum_γ_shift H b γe (fun γ => lam H b γe γ * χVal H b γ (gadd H b hH x y))
  have hχe : χVal H b γe (gadd H b hH x y) = 1 := by
    rw [χVal_gadd H b hH, χVal, χVal, hsame]
    by_cases h : γe.1 y = true <;> simp [h]
  have hneg : ∑ γ : ΓType H b,
      lam H b γe (γadd H b γ γe) * χVal H b (γadd H b γ γe) (gadd H b hH x y) =
      - NMat H b hH γe x y := by
    unfold NMat
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro γ _
    rw [lam_γadd_e, χVal_γadd, hχe]
    ring
  linarith

private lemma sum_G_NMat (h0 : vzero ∈ H) (hH : ∀ x ∈ H, ∀ y ∈ H, vadd x y ∈ H) (γe : ΓType H b)
    (y : GType H b) :
    ∑ x : GType H b, NMat H b hH γe x y = (Fintype.card (GType H b) : ℤ) * lam H b γe (γzero H b) := by
  unfold NMat
  rw [Finset.sum_comm]
  have hinner : ∀ γ : ΓType H b,
      ∑ x : GType H b, lam H b γe γ * χVal H b γ (gadd H b hH x y) =
      if γ = γzero H b then (Fintype.card (GType H b) : ℤ) * lam H b γe (γzero H b) else 0 := by
    intro γ
    have hmul : ∑ x : GType H b, lam H b γe γ * χVal H b γ (gadd H b hH x y) =
        lam H b γe γ * χVal H b γ y * ∑ x : GType H b, χVal H b γ x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [χVal_gadd H b hH]
      ring
    rw [hmul, sum_G_χ H b h0 hH]
    by_cases hγ : γ = γzero H b
    · rw [if_pos hγ, if_pos hγ, hγ, χVal_γzero]; ring
    · rw [if_neg hγ, if_neg hγ]; ring
  rw [Finset.sum_congr rfl (fun γ _ => hinner γ)]
  rw [Finset.sum_ite_eq' Finset.univ (γzero H b)]
  rw [if_pos (Finset.mem_univ _)]

private lemma parseval_ind (h0 : vzero ∈ H) (hH : ∀ x ∈ H, ∀ y ∈ H, vadd x y ∈ H)
    (X : Finset (GType H b)) :
    ∑ γ : ΓType H b, (∑ x ∈ X, χVal H b γ x) ^ 2 =
      (Fintype.card (GType H b) : ℤ) * (X.card : ℤ) := by
  have hexp : ∑ γ : ΓType H b, (∑ x ∈ X, χVal H b γ x) ^ 2 =
      ∑ x ∈ X, ∑ y ∈ X, ∑ γ : ΓType H b, χVal H b γ (gadd H b hH x y) := by
    calc ∑ γ : ΓType H b, (∑ x ∈ X, χVal H b γ x) ^ 2
        = ∑ γ : ΓType H b, (∑ x ∈ X, χVal H b γ x) * (∑ y ∈ X, χVal H b γ y) := by
          apply Finset.sum_congr rfl; intro γ _; ring
      _ = ∑ γ : ΓType H b, ∑ x ∈ X, ∑ y ∈ X, χVal H b γ (gadd H b hH x y) := by
          apply Finset.sum_congr rfl; intro γ _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro x _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro y _
          rw [χVal_gadd H b hH]
      _ = ∑ x ∈ X, ∑ γ : ΓType H b, ∑ y ∈ X, χVal H b γ (gadd H b hH x y) := Finset.sum_comm
      _ = ∑ x ∈ X, ∑ y ∈ X, ∑ γ : ΓType H b, χVal H b γ (gadd H b hH x y) := by
          apply Finset.sum_congr rfl; intro x _; exact Finset.sum_comm
  rw [hexp]
  have hinner : ∀ x ∈ X, ∑ y ∈ X, ∑ γ : ΓType H b, χVal H b γ (gadd H b hH x y) =
      (Fintype.card (GType H b) : ℤ) := by
    intro x hx
    have hpt : ∀ y ∈ X, ∑ γ : ΓType H b, χVal H b γ (gadd H b hH x y) =
        if y = x then (Fintype.card (GType H b) : ℤ) else 0 := by
      intro y _
      rw [sum_Γ_χ H b h0, card_Γ_eq_card_G H b h0 hH]
      have hiff : gadd H b hH x y = gzero H b h0 ↔ y = x := by
        constructor
        · intro heq
          have hv : vadd x.1 y.1 = vzero := congrArg Subtype.val heq
          have hv' : vadd x.1 y.1 = vadd x.1 x.1 := by rw [hv, vadd_self]
          exact Subtype.ext (vadd_left_cancel hv')
        · intro hyx; rw [hyx]; exact gadd_self H b hH h0 x
      by_cases hyx : y = x
      · rw [if_pos (hiff.mpr hyx), if_pos hyx]
      · rw [if_neg (mt hiff.mp hyx), if_neg hyx]
    rw [Finset.sum_congr rfl hpt]
    rw [Finset.sum_ite_eq' X x, if_pos hx]
  rw [Finset.sum_congr rfl hinner]
  simp [Finset.sum_const, mul_comm]

private lemma disagreement_NMat_bound (h0 : vzero ∈ H) (hH : ∀ x ∈ H, ∀ y ∈ H, vadd x y ∈ H)
    (γe : ΓType H b) (i : Fin n) (X Y : Finset (GType H b))
    (hdis : ∀ x ∈ X, ∀ y ∈ Y, x.1 i ≠ y.1 i) :
    (∑ x ∈ X, ∑ y ∈ Y, NMat H b hH γe x y) ^ 2 ≤
      (Fintype.card (GType H b) : ℤ) ^ 2 * (X.card : ℤ) * (Y.card : ℤ) := by
  let δ := γcoord H b i
  have h2eq : 2 * (∑ x ∈ X, ∑ y ∈ Y, NMat H b hH γe x y) =
      ∑ γ : ΓType H b, (lam H b γe γ - lam H b γe (γadd H b γ δ)) *
        (∑ x ∈ X, χVal H b γ x) * (∑ y ∈ Y, χVal H b γ y) := by
    have hpt : ∀ x ∈ X, ∀ y ∈ Y,
        2 * NMat H b hH γe x y =
        ∑ γ : ΓType H b, (lam H b γe γ - lam H b γe (γadd H b γ δ)) *
          χVal H b γ (gadd H b hH x y) := by
      intro x hx y hy
      have hδ : χVal H b δ (gadd H b hH x y) = -1 := by
        dsimp only [χVal, δ, γcoord, gadd, vadd]
        have hne := hdis x hx y hy
        by_cases hx' : x.1 i = true <;> by_cases hy' : y.1 i = true <;> simp_all
      have h1 : NMat H b hH γe x y =
          ∑ γ : ΓType H b, lam H b γe γ * χVal H b γ (gadd H b hH x y) := rfl
      have h2 : - NMat H b hH γe x y =
          ∑ γ : ΓType H b, lam H b γe (γadd H b γ δ) * χVal H b γ (gadd H b hH x y) := by
        have hsh : ∑ γ : ΓType H b, lam H b γe (γadd H b γ δ) *
              χVal H b (γadd H b γ δ) (gadd H b hH x y) = NMat H b hH γe x y :=
          sum_γ_shift H b δ (fun γ => lam H b γe γ * χVal H b γ (gadd H b hH x y))
        rw [← hsh, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro γ _
        rw [χVal_γadd, hδ]; ring
      have hsub : 2 * NMat H b hH γe x y = NMat H b hH γe x y - (- NMat H b hH γe x y) := by ring
      rw [hsub, h2, h1, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro γ _; ring
    calc 2 * (∑ x ∈ X, ∑ y ∈ Y, NMat H b hH γe x y)
        = ∑ x ∈ X, ∑ y ∈ Y, 2 * NMat H b hH γe x y := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; rw [Finset.mul_sum]
      _ = ∑ x ∈ X, ∑ y ∈ Y, ∑ γ : ΓType H b,
            (lam H b γe γ - lam H b γe (γadd H b γ δ)) * χVal H b γ (gadd H b hH x y) := by
          apply Finset.sum_congr rfl; intro x hx
          apply Finset.sum_congr rfl; intro y hy
          exact hpt x hx y hy
      _ = ∑ x ∈ X, ∑ γ : ΓType H b, ∑ y ∈ Y,
            (lam H b γe γ - lam H b γe (γadd H b γ δ)) * χVal H b γ (gadd H b hH x y) := by
          apply Finset.sum_congr rfl; intro x _; exact Finset.sum_comm
      _ = ∑ γ : ΓType H b, ∑ x ∈ X, ∑ y ∈ Y,
            (lam H b γe γ - lam H b γe (γadd H b γ δ)) * χVal H b γ (gadd H b hH x y) :=
          Finset.sum_comm
      _ = ∑ γ : ΓType H b, (lam H b γe γ - lam H b γe (γadd H b γ δ)) *
            (∑ x ∈ X, χVal H b γ x) * (∑ y ∈ Y, χVal H b γ y) := by
          apply Finset.sum_congr rfl; intro γ _
          calc ∑ x ∈ X, ∑ y ∈ Y,
                  (lam H b γe γ - lam H b γe (γadd H b γ δ)) * χVal H b γ (gadd H b hH x y)
              = ∑ x ∈ X, (lam H b γe γ - lam H b γe (γadd H b γ δ)) *
                  χVal H b γ x * (∑ y ∈ Y, χVal H b γ y) := by
                apply Finset.sum_congr rfl; intro x _
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _
                rw [χVal_gadd H b hH]; ring
            _ = (lam H b γe γ - lam H b γe (γadd H b γ δ)) *
                  (∑ x ∈ X, χVal H b γ x) * (∑ y ∈ Y, χVal H b γ y) := by
                rw [← Finset.sum_mul, ← Finset.mul_sum]
  have habs : |∑ x ∈ X, ∑ y ∈ Y, NMat H b hH γe x y| ≤
      ∑ γ : ΓType H b, |∑ x ∈ X, χVal H b γ x| * |∑ y ∈ Y, χVal H b γ y| := by
    have hle2 : 2 * |∑ x ∈ X, ∑ y ∈ Y, NMat H b hH γe x y| ≤
        2 * ∑ γ : ΓType H b, |∑ x ∈ X, χVal H b γ x| * |∑ y ∈ Y, χVal H b γ y| := by
      calc 2 * |∑ x ∈ X, ∑ y ∈ Y, NMat H b hH γe x y|
          = |2 * (∑ x ∈ X, ∑ y ∈ Y, NMat H b hH γe x y)| := by
            rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < 2)]
        _ = |∑ γ : ΓType H b, (lam H b γe γ - lam H b γe (γadd H b γ δ)) *
              (∑ x ∈ X, χVal H b γ x) * (∑ y ∈ Y, χVal H b γ y)| := by rw [h2eq]
        _ ≤ ∑ γ : ΓType H b, |(lam H b γe γ - lam H b γe (γadd H b γ δ)) *
              (∑ x ∈ X, χVal H b γ x) * (∑ y ∈ Y, χVal H b γ y)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ γ : ΓType H b, 2 * (|∑ x ∈ X, χVal H b γ x| * |∑ y ∈ Y, χVal H b γ y|) := by
            apply Finset.sum_le_sum; intro γ _
            rw [abs_mul, abs_mul, mul_assoc]
            exact mul_le_mul_of_nonneg_right (lam_coord_diff H b γe γ i) (by positivity)
        _ = 2 * ∑ γ : ΓType H b, |∑ x ∈ X, χVal H b γ x| * |∑ y ∈ Y, χVal H b γ y| := by
            rw [← Finset.mul_sum]
    linarith
  have hsq1 : (∑ x ∈ X, ∑ y ∈ Y, NMat H b hH γe x y) ^ 2 ≤
      (∑ γ : ΓType H b, |∑ x ∈ X, χVal H b γ x| * |∑ y ∈ Y, χVal H b γ y|) ^ 2 := by
    have hnn : 0 ≤ |∑ x ∈ X, ∑ y ∈ Y, NMat H b hH γe x y| := abs_nonneg _
    rw [← sq_abs (∑ x ∈ X, ∑ y ∈ Y, NMat H b hH γe x y)]
    nlinarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun γ : ΓType H b => |∑ x ∈ X, χVal H b γ x|)
    (fun γ : ΓType H b => |∑ y ∈ Y, χVal H b γ y|)
  have hpX : ∑ γ : ΓType H b, |∑ x ∈ X, χVal H b γ x| ^ 2 =
      (Fintype.card (GType H b) : ℤ) * (X.card : ℤ) := by
    simp_rw [sq_abs]
    exact parseval_ind H b h0 hH X
  have hpY : ∑ γ : ΓType H b, |∑ y ∈ Y, χVal H b γ y| ^ 2 =
      (Fintype.card (GType H b) : ℤ) * (Y.card : ℤ) := by
    simp_rw [sq_abs]
    exact parseval_ind H b h0 hH Y
  rw [hpX, hpY] at hcs
  have hfinal : (∑ x ∈ X, ∑ y ∈ Y, NMat H b hH γe x y) ^ 2 ≤
      ((Fintype.card (GType H b) : ℤ) * (X.card : ℤ)) *
      ((Fintype.card (GType H b) : ℤ) * (Y.card : ℤ)) := le_trans hsq1 hcs
  linarith

private lemma formula_NMat_bound (h0 : vzero ∈ H) (hH : ∀ x ∈ H, ∀ y ∈ H, vadd x y ∈ H)
    (γe : ΓType H b) (F : PEqualNP.MetaComplexity.DMFormula n)
    (X Y : Finset (GType H b))
    (hX : ∀ x ∈ X, F.eval x.1 = true) (hY : ∀ y ∈ Y, F.eval y.1 = false) :
    (∑ x ∈ X, ∑ y ∈ Y, NMat H b hH γe x y) ^ 2 ≤
      (Fintype.card (GType H b) : ℤ) ^ 2 * (F.leaves : ℤ) * (X.card : ℤ) * (Y.card : ℤ) := by
  induction F generalizing X Y with
  | lit i s =>
    have hdis : ∀ x ∈ X, ∀ y ∈ Y, x.1 i ≠ y.1 i := by
      intro x hx y hy heq
      have h1 := hX x hx
      have h2 := hY y hy
      simp only [PEqualNP.MetaComplexity.DMFormula.eval] at h1 h2
      rw [heq] at h1
      rw [h1] at h2
      exact Bool.noConfusion h2
    have hbd := disagreement_NMat_bound H b h0 hH γe i X Y hdis
    simp only [PEqualNP.MetaComplexity.DMFormula.leaves, Nat.cast_one, mul_one]
    exact hbd
  | and φ ψ ihφ ihψ =>
    let Y1 := Y.filter (fun y => φ.eval y.1 = false)
    let Y2 := Y.filter (fun y => φ.eval y.1 = true)
    have hXφ : ∀ x ∈ X, φ.eval x.1 = true := by
      intro x hx; have := hX x hx
      simp [PEqualNP.MetaComplexity.DMFormula.eval] at this; exact this.1
    have hXψ : ∀ x ∈ X, ψ.eval x.1 = true := by
      intro x hx; have := hX x hx
      simp [PEqualNP.MetaComplexity.DMFormula.eval] at this; exact this.2
    have hY1 : ∀ y ∈ Y1, φ.eval y.1 = false := fun y hy => (Finset.mem_filter.mp hy).2
    have hY2 : ∀ y ∈ Y2, ψ.eval y.1 = false := by
      intro y hy
      have hyY := (Finset.mem_filter.mp hy).1
      have hyφ := (Finset.mem_filter.mp hy).2
      have hF := hY y hyY
      simp only [PEqualNP.MetaComplexity.DMFormula.eval, hyφ, Bool.true_and] at hF
      exact hF
    have hdisj : Disjoint Y1 Y2 := by
      rw [Finset.disjoint_left]
      intro y h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      rw [e1] at e2; exact Bool.noConfusion e2
    have hunion : Y = Y1 ∪ Y2 := by
      ext y; simp only [Y1, Y2, Finset.mem_union, Finset.mem_filter]
      cases φ.eval y.1 <;> simp
    have hcard : (Y.card : ℤ) = (Y1.card : ℤ) + (Y2.card : ℤ) := by
      rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
    have hsum : ∑ x ∈ X, ∑ y ∈ Y, NMat H b hH γe x y =
        (∑ x ∈ X, ∑ y ∈ Y1, NMat H b hH γe x y) +
        (∑ x ∈ X, ∑ y ∈ Y2, NMat H b hH γe x y) := by
      rw [hunion, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro x _
      exact Finset.sum_union hdisj
    have hb1 := ihφ X Y1 hXφ hY1
    have hb2 := ihψ X Y2 hXψ hY2
    have hL1 : (0 : ℤ) < (φ.leaves : ℤ) := Nat.cast_pos.mpr (leaves_pos φ)
    have hL2 : (0 : ℤ) < (ψ.leaves : ℤ) := Nat.cast_pos.mpr (leaves_pos ψ)
    have hb1' : (∑ x ∈ X, ∑ y ∈ Y1, NMat H b hH γe x y) ^ 2 ≤
        (φ.leaves : ℤ) * ((Fintype.card (GType H b) : ℤ) ^ 2 * (X.card : ℤ) * (Y1.card : ℤ)) := by
      linarith
    have hb2' : (∑ x ∈ X, ∑ y ∈ Y2, NMat H b hH γe x y) ^ 2 ≤
        (ψ.leaves : ℤ) * ((Fintype.card (GType H b) : ℤ) ^ 2 * (X.card : ℤ) * (Y2.card : ℤ)) := by
      linarith
    have hq := quad_split_bound hL1 hL2 hb1' hb2'
    rw [hsum]
    simp only [PEqualNP.MetaComplexity.DMFormula.leaves, Nat.cast_add]
    rw [hcard]
    linarith
  | or φ ψ ihφ ihψ =>
    let X1 := X.filter (fun x => φ.eval x.1 = true)
    let X2 := X.filter (fun x => φ.eval x.1 = false)
    have hYφ : ∀ y ∈ Y, φ.eval y.1 = false := by
      intro y hy; have := hY y hy
      simp [PEqualNP.MetaComplexity.DMFormula.eval] at this; exact this.1
    have hYψ : ∀ y ∈ Y, ψ.eval y.1 = false := by
      intro y hy; have := hY y hy
      simp [PEqualNP.MetaComplexity.DMFormula.eval] at this; exact this.2
    have hX1 : ∀ x ∈ X1, φ.eval x.1 = true := fun x hx => (Finset.mem_filter.mp hx).2
    have hX2 : ∀ x ∈ X2, ψ.eval x.1 = true := by
      intro x hx
      have hxX := (Finset.mem_filter.mp hx).1
      have hxφ := (Finset.mem_filter.mp hx).2
      have hF := hX x hxX
      simp only [PEqualNP.MetaComplexity.DMFormula.eval, hxφ, Bool.false_or] at hF
      exact hF
    have hdisj : Disjoint X1 X2 := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      rw [e1] at e2; exact Bool.noConfusion e2
    have hunion : X = X1 ∪ X2 := by
      ext x; simp only [X1, X2, Finset.mem_union, Finset.mem_filter]
      cases φ.eval x.1 <;> simp
    have hcard : (X.card : ℤ) = (X1.card : ℤ) + (X2.card : ℤ) := by
      rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
    have hsum : ∑ x ∈ X, ∑ y ∈ Y, NMat H b hH γe x y =
        (∑ x ∈ X1, ∑ y ∈ Y, NMat H b hH γe x y) +
        (∑ x ∈ X2, ∑ y ∈ Y, NMat H b hH γe x y) := by
      rw [hunion, Finset.sum_union hdisj]
    have hb1 := ihφ X1 Y hX1 hYφ
    have hb2 := ihψ X2 Y hX2 hYψ
    have hL1 : (0 : ℤ) < (φ.leaves : ℤ) := Nat.cast_pos.mpr (leaves_pos φ)
    have hL2 : (0 : ℤ) < (ψ.leaves : ℤ) := Nat.cast_pos.mpr (leaves_pos ψ)
    have hb1' : (∑ x ∈ X1, ∑ y ∈ Y, NMat H b hH γe x y) ^ 2 ≤
        (φ.leaves : ℤ) * ((Fintype.card (GType H b) : ℤ) ^ 2 * (X1.card : ℤ) * (Y.card : ℤ)) := by
      linarith
    have hb2' : (∑ x ∈ X2, ∑ y ∈ Y, NMat H b hH γe x y) ^ 2 ≤
        (ψ.leaves : ℤ) * ((Fintype.card (GType H b) : ℤ) ^ 2 * (X2.card : ℤ) * (Y.card : ℤ)) := by
      linarith
    have hq := quad_split_bound hL1 hL2 hb1' hb2'
    rw [hsum]
    simp only [PEqualNP.MetaComplexity.DMFormula.leaves, Nat.cast_add]
    rw [hcard]
    linarith

private lemma lower_bound_zero (h0 : vzero ∈ H) (hH : ∀ x ∈ H, ∀ y ∈ H, vadd x y ∈ H)
    (d : ℕ)
    (hS_ex : ∃ S : Finset (Fin n), ((∀ x ∈ H, parity S x = 0) ∧ parity S b = 1) ∧ S.card = d)
    (hS_min : ∀ S : Finset (Fin n), ((∀ x ∈ H, parity S x = 0) ∧ parity S b = 1) → d ≤ S.card)
    (F : PEqualNP.MetaComplexity.DMFormula n) :
    (d * Nat.dist (H.filter (fun x => F.eval x = true)).card
                  (H.filter (fun x => F.eval (vadd b x) = true)).card) ^ 2 ≤
      F.leaves * H.card ^ 2 := by
  rcases hS_ex with ⟨S0, ⟨hS0H, hS0b⟩, hS0card⟩
  have hb_not : b ∉ H := fun hbH => by
    have := hS0H b hbH; omega
  have hdisjH : Disjoint H (H1Set H b) := by
    rw [Finset.disjoint_left]
    intro x hxH hx1
    simp only [H1Set, Finset.mem_image] at hx1
    rcases hx1 with ⟨y, hyH, rfl⟩
    have hbH : b ∈ H := by
      have heq : vadd (vadd b y) y = b := by rw [vadd_assoc, vadd_self, vadd_zero]
      rw [← heq]
      exact hH (vadd b y) hxH y hyH
    exact hb_not hbH
  have hcardG_pos : 0 < Fintype.card (GType H b) := by
    rw [Fintype.card_pos_iff]
    exact ⟨gzero H b h0⟩
  let γe : ΓType H b := ⟨restrictChar H b S0, by
    simp only [ΓSet, Finset.mem_image, Finset.mem_univ, true_and]; exact ⟨S0, rfl⟩⟩
  have hγe_H : ∀ x : GType H b, x.1 ∈ H → γe.1 x = false := by
    intro x hx
    dsimp only [γe, restrictChar]
    exact (parityBool_eq_false_iff S0 x.1).mpr (hS0H x.1 hx)
  have hγe_H1 : ∀ x : GType H b, x.1 ∈ H1Set H b → γe.1 x = true := by
    intro x hx
    simp only [H1Set, Finset.mem_image] at hx
    rcases hx with ⟨y, hyH, hyx⟩
    dsimp only [γe, restrictChar]
    rw [← hyx, parityBool_vadd]
    have h1 : parityBool S0 b = true := (parityBool_eq_true_iff S0 b).mpr hS0b
    have h2 : parityBool S0 y = false := (parityBool_eq_false_iff S0 y).mpr (hS0H y hyH)
    rw [h1, h2]; rfl
  have hwt_e : wt H b γe = d := by
    apply le_antisymm
    · rw [← hS0card]; exact wt_le H b (S := S0) rfl
    · rcases wt_spec H b γe with ⟨S, hS, hSc⟩
      rw [← hSc]
      apply hS_min S
      constructor
      · intro x hx
        have hmem : x ∈ GSet H b := Finset.mem_union_left _ hx
        have h1 := congrFun hS ⟨x, hmem⟩
        rw [hγe_H ⟨x, hmem⟩ hx] at h1
        exact (parityBool_eq_false_iff S x).mp h1
      · have hb1 : b ∈ H1Set H b := by
          simp only [H1Set, Finset.mem_image]
          exact ⟨vzero, h0, vadd_zero b⟩
        have hmem : b ∈ GSet H b := Finset.mem_union_right _ hb1
        have h1 := congrFun hS ⟨b, hmem⟩
        rw [hγe_H1 ⟨b, hmem⟩ hb1] at h1
        exact (parityBool_eq_true_iff S b).mp h1
  have hlam0 : lam H b γe (γzero H b) = (d : ℤ) := by
    dsimp only [lam]
    rw [γadd_comm H b, γadd_zero H b, hwt_e, wt_γzero]; omega
  let H0G : Finset (GType H b) := Finset.univ.filter (fun x => x.1 ∈ H)
  let H1G : Finset (GType H b) := Finset.univ.filter (fun x => x.1 ∈ H1Set H b)
  have hH0G_card : H0G.card = H.card := by
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro x _ y _ hxy; exact Subtype.ext hxy
    · intro x hx
      refine ⟨⟨x, Finset.mem_union_left _ hx⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  have hH1G_card : H1G.card = H.card := by
    have hH1_card : (H1Set H b).card = H.card := by
      unfold H1Set
      rw [Finset.card_image_of_injective H (fun _ _ h => vadd_left_cancel h)]
    rw [← hH1_card]
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro x _ y _ hxy; exact Subtype.ext hxy
    · intro x hx
      refine ⟨⟨x, Finset.mem_union_right _ hx⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  have hH_disj_G : Disjoint H0G H1G := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact Finset.disjoint_left.mp hdisjH (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hH_univ_G : H0G ∪ H1G = Finset.univ := by
    ext x
    simp only [H0G, H1G, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Finset.mem_union.mp x.2
  let A1 : Finset (GType H b) := H0G.filter (fun x => F.eval x.1 = true)
  let A0 : Finset (GType H b) := H0G.filter (fun x => F.eval x.1 = false)
  let B1 : Finset (GType H b) := H1G.filter (fun x => F.eval x.1 = true)
  let B0 : Finset (GType H b) := H1G.filter (fun x => F.eval x.1 = false)
  have hA_disj : Disjoint A1 A0 := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
    rw [e1] at e2; exact Bool.noConfusion e2
  have hA_union : A1 ∪ A0 = H0G := by
    ext x; simp only [A1, A0, Finset.mem_union, Finset.mem_filter]
    cases F.eval x.1 <;> simp
  have hB_disj : Disjoint B1 B0 := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
    rw [e1] at e2; exact Bool.noConfusion e2
  have hB_union : B1 ∪ B0 = H1G := by
    ext x; simp only [B1, B0, Finset.mem_union, Finset.mem_filter]
    cases F.eval x.1 <;> simp
  have hA_sum_card : A1.card + A0.card = H.card := by
    rw [← Finset.card_union_of_disjoint hA_disj, hA_union, hH0G_card]
  have hB_sum_card : B1.card + B0.card = H.card := by
    rw [← Finset.card_union_of_disjoint hB_disj, hB_union, hH1G_card]
  have hA1_card : A1.card = (H.filter (fun x => F.eval x = true)).card := by
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx
      have h1 := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1.1).2, h1.2⟩
    · intro x _ y _ hxy; exact Subtype.ext hxy
    · intro x hx
      have h1 := Finset.mem_filter.mp hx
      refine ⟨⟨x, Finset.mem_union_left _ h1.1⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1⟩, h1.2⟩
  have hB1_card : B1.card = (H.filter (fun x => F.eval (vadd b x) = true)).card := by
    refine Finset.card_bij (fun x _ => vadd b x.1) ?_ ?_ ?_
    · intro x hx
      have h1 := Finset.mem_filter.mp hx
      have hx1 := (Finset.mem_filter.mp h1.1).2
      simp only [H1Set, Finset.mem_image] at hx1
      rcases hx1 with ⟨y, hyH, hyx⟩
      have hvy : vadd b x.1 = y := by rw [← hyx, ← vadd_assoc, vadd_self, zero_vadd]
      have hbx : vadd b (vadd b x.1) = x.1 := by rw [← vadd_assoc, vadd_self, zero_vadd]
      exact Finset.mem_filter.mpr ⟨hvy ▸ hyH, hbx.symm ▸ h1.2⟩
    · intro x _ y _ hxy
      exact Subtype.ext (vadd_left_cancel hxy)
    · intro y hy
      have h1 := Finset.mem_filter.mp hy
      have hmem1 : vadd b y ∈ H1Set H b := Finset.mem_image.mpr ⟨y, h1.1, rfl⟩
      refine ⟨⟨vadd b y, Finset.mem_union_right _ hmem1⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem1⟩, h1.2⟩
      · rw [← vadd_assoc, vadd_self, zero_vadd]
  have hrow_H0 : ∀ x ∈ H0G, ∑ y ∈ H1G, NMat H b hH γe x y = (Fintype.card (GType H b) : ℤ) * (d : ℤ) := by
    intro x hx
    have hfull := sum_G_NMat H b h0 hH γe x
    rw [hlam0] at hfull
    have hsplit : ∑ y : GType H b, NMat H b hH γe x y =
        (∑ y ∈ H0G, NMat H b hH γe x y) + (∑ y ∈ H1G, NMat H b hH γe x y) := by
      rw [← Finset.sum_union hH_disj_G, hH_univ_G]
    have hzero0 : ∑ y ∈ H0G, NMat H b hH γe x y = 0 := by
      apply Finset.sum_eq_zero; intro y hy
      exact NMat_eq_zero_same_coset H b hH γe
        (by rw [hγe_H x (Finset.mem_filter.mp hx).2, hγe_H y (Finset.mem_filter.mp hy).2])
    have hcomm : ∑ y : GType H b, NMat H b hH γe x y = ∑ y : GType H b, NMat H b hH γe y x := by
      apply Finset.sum_congr rfl; intro y _; exact NMat_symm H b hH γe x y
    linarith
  have hrow_H1 : ∀ y ∈ H1G, ∑ x ∈ H0G, NMat H b hH γe x y = (Fintype.card (GType H b) : ℤ) * (d : ℤ) := by
    intro y hy
    have hfull := sum_G_NMat H b h0 hH γe y
    rw [hlam0] at hfull
    have hsplit : ∑ x : GType H b, NMat H b hH γe x y =
        (∑ x ∈ H0G, NMat H b hH γe x y) + (∑ x ∈ H1G, NMat H b hH γe x y) := by
      rw [← Finset.sum_union hH_disj_G, hH_univ_G]
    have hzero1 : ∑ x ∈ H1G, NMat H b hH γe x y = 0 := by
      apply Finset.sum_eq_zero; intro x hx
      exact NMat_eq_zero_same_coset H b hH γe
        (by rw [hγe_H1 x (Finset.mem_filter.mp hx).2, hγe_H1 y (Finset.mem_filter.mp hy).2])
    linarith
  let SA : ℤ := ∑ x ∈ A1, ∑ y ∈ B0, NMat H b hH γe x y
  let SB : ℤ := ∑ y ∈ B1, ∑ x ∈ A0, NMat H b hH γe y x
  let S11 : ℤ := ∑ x ∈ A1, ∑ y ∈ B1, NMat H b hH γe x y
  have hSA_eq : SA + S11 = (Fintype.card (GType H b) : ℤ) * (d : ℤ) * (A1.card : ℤ) := by
    dsimp only [SA, S11]
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ x ∈ A1,
        (∑ y ∈ B0, NMat H b hH γe x y) + (∑ y ∈ B1, NMat H b hH γe x y) =
        (Fintype.card (GType H b) : ℤ) * (d : ℤ) := by
      intro x hx
      rw [add_comm, ← Finset.sum_union hB_disj, hB_union]
      exact hrow_H0 x (Finset.mem_filter.mp hx).1
    rw [Finset.sum_congr rfl h1]
    simp [Finset.sum_const, mul_comm]
  have hSB_eq : SB + S11 = (Fintype.card (GType H b) : ℤ) * (d : ℤ) * (B1.card : ℤ) := by
    dsimp only [SB, S11]
    have hS11' : ∑ x ∈ A1, ∑ y ∈ B1, NMat H b hH γe x y =
        ∑ y ∈ B1, ∑ x ∈ A1, NMat H b hH γe y x := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y _
      apply Finset.sum_congr rfl; intro x _
      exact NMat_symm H b hH γe x y
    rw [hS11', ← Finset.sum_add_distrib]
    have h1 : ∀ y ∈ B1,
        (∑ x ∈ A0, NMat H b hH γe y x) + (∑ x ∈ A1, NMat H b hH γe y x) =
        (Fintype.card (GType H b) : ℤ) * (d : ℤ) := by
      intro y hy
      rw [add_comm, ← Finset.sum_union hA_disj, hA_union]
      have hsym : ∑ x ∈ H0G, NMat H b hH γe y x = ∑ x ∈ H0G, NMat H b hH γe x y := by
        apply Finset.sum_congr rfl; intro x _; exact NMat_symm H b hH γe y x
      rw [hsym]
      exact hrow_H1 y (Finset.mem_filter.mp hy).1
    rw [Finset.sum_congr rfl h1]
    simp [Finset.sum_const, mul_comm]
  have hdiff : SA - SB = (Fintype.card (GType H b) : ℤ) * (d : ℤ) * ((A1.card : ℤ) - (B1.card : ℤ)) := by
    linarith
  have hSA_bd : SA ^ 2 ≤
      ((Fintype.card (GType H b) : ℤ) ^ 2 * (F.leaves : ℤ)) * (A1.card : ℤ) * (B0.card : ℤ) :=
    formula_NMat_bound H b h0 hH γe F A1 B0
      (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun y hy => (Finset.mem_filter.mp hy).2)
  have hSB_bd : SB ^ 2 ≤
      ((Fintype.card (GType H b) : ℤ) ^ 2 * (F.leaves : ℤ)) * (B1.card : ℤ) * (A0.card : ℤ) :=
    formula_NMat_bound H b h0 hH γe F B1 A0
      (fun y hy => (Finset.mem_filter.mp hy).2)
      (fun x hx => (Finset.mem_filter.mp hx).2)
  have hmain_int : (SA - SB) ^ 2 ≤
      ((Fintype.card (GType H b) : ℤ) ^ 2 * (F.leaves : ℤ)) *
        ((A1.card : ℤ) + (A0.card : ℤ)) * ((B1.card : ℤ) + (B0.card : ℤ)) :=
    combine_two_orientations (by positivity) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) hSA_bd hSB_bd
  have hAsumZ : (A1.card : ℤ) + (A0.card : ℤ) = (H.card : ℤ) := by exact_mod_cast hA_sum_card
  have hBsumZ : (B1.card : ℤ) + (B0.card : ℤ) = (H.card : ℤ) := by exact_mod_cast hB_sum_card
  rw [hAsumZ, hBsumZ, hdiff] at hmain_int
  have hGsq_pos : (0 : ℤ) < (Fintype.card (GType H b) : ℤ) ^ 2 := by positivity
  have hcancel : ((d : ℤ) * ((A1.card : ℤ) - (B1.card : ℤ))) ^ 2 ≤
      (F.leaves : ℤ) * (H.card : ℤ) ^ 2 := by
    have h1 : (Fintype.card (GType H b) : ℤ) ^ 2 * ((d : ℤ) * ((A1.card : ℤ) - (B1.card : ℤ))) ^ 2 ≤
        (Fintype.card (GType H b) : ℤ) ^ 2 * ((F.leaves : ℤ) * (H.card : ℤ) ^ 2) := by
      linarith
    exact le_of_mul_le_mul_left h1 hGsq_pos
  have hdist_sq : ((Nat.dist A1.card B1.card : ℤ)) ^ 2 = ((A1.card : ℤ) - (B1.card : ℤ)) ^ 2 := by
    unfold Nat.dist
    by_cases hle : A1.card ≤ B1.card
    · have hsub1 : A1.card - B1.card = 0 := Nat.sub_eq_zero_of_le hle
      rw [hsub1, zero_add]
      have hcast : ((B1.card - A1.card : ℕ) : ℤ) = (B1.card : ℤ) - (A1.card : ℤ) :=
        Int.ofNat_sub hle
      rw [hcast]; ring
    · have hle' : B1.card ≤ A1.card := by omega
      have hsub2 : B1.card - A1.card = 0 := Nat.sub_eq_zero_of_le hle'
      rw [hsub2, add_zero]
      have hcast : ((A1.card - B1.card : ℕ) : ℤ) = (A1.card : ℤ) - (B1.card : ℤ) :=
        Int.ofNat_sub hle'
      rw [hcast]
  have hfinal_int : (((d * Nat.dist A1.card B1.card) ^ 2 : ℕ) : ℤ) ≤
      (((F.leaves * H.card ^ 2 : ℕ) : ℤ)) := by
    push_cast
    have : ((d : ℤ) * (Nat.dist A1.card B1.card : ℤ)) ^ 2 =
        ((d : ℤ) * ((A1.card : ℤ) - (B1.card : ℤ))) ^ 2 := by
      rw [mul_pow, mul_pow, hdist_sq]
    rw [this]
    exact hcancel
  have hfinal_nat : (d * Nat.dist A1.card B1.card) ^ 2 ≤ F.leaves * H.card ^ 2 := by
    exact_mod_cast hfinal_int
  rw [hA1_card, hB1_card] at hfinal_nat
  exact hfinal_nat

end Spectral

private lemma main_result {n : ℕ} (H : Finset (Vec n)) (c b : Vec n) (d : ℕ)
    (h0 : vzero ∈ H) (hH : ∀ x ∈ H, ∀ y ∈ H, vadd x y ∈ H)
    (hS_ex : ∃ S : Finset (Fin n), ((∀ x ∈ H, parity S x = 0) ∧ parity S b = 1) ∧ S.card = d)
    (hS_min : ∀ S : Finset (Fin n), ((∀ x ∈ H, parity S x = 0) ∧ parity S b = 1) → d ≤ S.card) :
    (∀ F : PEqualNP.MetaComplexity.DMFormula n,
      (d * Nat.dist (H.filter (fun x => F.eval (vadd c x) = true)).card
                    (H.filter (fun x => F.eval (vadd (vadd c b) x) = true)).card) ^ 2 ≤
        F.leaves * H.card ^ 2) ∧
    ∃ F : PEqualNP.MetaComplexity.DMFormula n, F.leaves < 4 * d ^ 2 ∧
      (H.filter (fun x => F.eval (vadd c x) = true)).card = H.card ∧
      (H.filter (fun x => F.eval (vadd (vadd c b) x) = true)).card = 0 := by
  constructor
  · intro F
    let F' := shiftFormula c F
    have h1 : H.filter (fun x => F.eval (vadd c x) = true) =
        H.filter (fun x => F'.eval x = true) := by
      ext x; simp [F', shiftFormula_eval]
    have h2 : H.filter (fun x => F.eval (vadd (vadd c b) x) = true) =
        H.filter (fun x => F'.eval (vadd b x) = true) := by
      ext x; simp [F', shiftFormula_eval, vadd_assoc]
    rw [h1, h2, ← shiftFormula_leaves c F]
    exact lower_bound_zero H b h0 hH d hS_ex hS_min F'
  · exact upper_bound_part H c b d hS_ex

private lemma filter_card_congr_dec {α : Type} (s : Finset α) (p : α → Prop)
    (d1 d2 : DecidablePred p) :
    (@Finset.filter α p d1 s).card = (@Finset.filter α p d2 s).card := by
  congr 1; ext a; simp

end PEqualNP.Outside.L_lib_1891

theorem PEqualNP.Outside.L_lib_1891 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ n : Nat,
  let V := Fin n → Bool
  let add := fun (x y : V) (i : Fin n) => Bool.xor (x i) (y i)
  let parity := fun (S : Finset (Fin n)) (x : V) => (S.filter (fun i => x i = true)).card % 2
  ∀ (H : Finset V) (c b : V) (d : Nat), (fun _ => false) ∈ H →
    (∀ x ∈ H, ∀ y ∈ H, add x y ∈ H) →
    let sep := fun S => (∀ x ∈ H, parity S x = 0) ∧ parity S b = 1
    (∃ S, sep S ∧ S.card = d) → (∀ S, sep S → d ≤ S.card) →
    let count := fun (F : PEqualNP.MetaComplexity.DMFormula n) (v : V) =>
      (H.filter (fun x => F.eval (add v x) = true)).card
    (∀ F : PEqualNP.MetaComplexity.DMFormula n,
      (d * Nat.dist (count F c) (count F (add c b)))^2 ≤ F.leaves * H.card^2) ∧
    ∃ F : PEqualNP.MetaComplexity.DMFormula n, F.leaves < 4*d^2 ∧
      count F c = H.card ∧ count F (add c b) = 0) := by
  dsimp only
  intro n H c b d h0 hH hS_ex hS_min
  have hpar_eq : ∀ (S : Finset (Fin n)) (x : Fin n → Bool),
      (@Finset.filter (Fin n) (fun i => x i = true) (fun i => Classical.propDecidable _) S).card % 2 =
      PEqualNP.Outside.L_lib_1891.parity S x := fun S x => by
    unfold PEqualNP.Outside.L_lib_1891.parity
    rw [PEqualNP.Outside.L_lib_1891.filter_card_congr_dec]
  have hcnt_eq : ∀ (F : PEqualNP.MetaComplexity.DMFormula n) (v : Fin n → Bool),
      (@Finset.filter (Fin n → Bool) (fun x => F.eval (fun i => Bool.xor (v i) (x i)) = true)
        (fun x => Classical.propDecidable _) H).card =
      (H.filter (fun x => F.eval (PEqualNP.Outside.L_lib_1891.vadd v x) = true)).card := fun F v => by
    exact PEqualNP.Outside.L_lib_1891.filter_card_congr_dec H _ _ _
  have hS_ex' : ∃ S : Finset (Fin n),
      ((∀ x ∈ H, PEqualNP.Outside.L_lib_1891.parity S x = 0) ∧
        PEqualNP.Outside.L_lib_1891.parity S b = 1) ∧ S.card = d := by
    rcases hS_ex with ⟨S, ⟨h1, h2⟩, h3⟩
    refine ⟨S, ⟨fun x hx => ?_, ?_⟩, h3⟩
    · rw [← hpar_eq]; exact h1 x hx
    · rw [← hpar_eq]; exact h2
  have hS_min' : ∀ S : Finset (Fin n),
      ((∀ x ∈ H, PEqualNP.Outside.L_lib_1891.parity S x = 0) ∧
        PEqualNP.Outside.L_lib_1891.parity S b = 1) → d ≤ S.card := by
    intro S ⟨h1, h2⟩
    apply hS_min S
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [hpar_eq]; exact h1 x hx
    · rw [hpar_eq]; exact h2
  have hmain := PEqualNP.Outside.L_lib_1891.main_result H c b d h0 hH hS_ex' hS_min'
  rcases hmain with ⟨hlb, ⟨F, hFlv, hFc, hFcb⟩⟩
  refine ⟨fun F' => ?_, F, hFlv, ?_, ?_⟩
  · rw [hcnt_eq F' c, hcnt_eq F' (fun i => Bool.xor (c i) (b i))]
    exact hlb F'
  · rw [hcnt_eq F c]; exact hFc
  · rw [hcnt_eq F (fun i => Bool.xor (c i) (b i))]; exact hFcb
