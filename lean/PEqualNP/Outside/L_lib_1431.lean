import PEqualNP.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Push

namespace PEqualNP.Outside.L_lib_1431_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.NotBracket

local instance : DecidableEq GateOp := lineDegreeGateOpDecEq

def bitsOf (r : Nat) (Y : Finset Nat) : List Bool :=
  List.ofFn (fun j : Fin r => decide (j.val ∈ Y))

def validC (n : Nat) (D : Circuit) : Prop :=
  FanInTwo D ∧ ReadsBack (n + 2) D ∧ D.output < n + 2 + D.size

def packF (P : Finset Nat → Option Bool) (X : Finset Nat) (d : Nat) : Prop :=
  ∃ U V : Fin d → Finset Nat,
    (∀ i, U i ⊆ V i ∧ V i ⊆ X ∧ P (U i) = some true ∧ P (V i) = some false) ∧
    ∀ i j, i.val + 1 = j.val → V i ⊆ U j

def admitsF (n r b : Nat) (P : Finset Nat → Option Bool) (h : Finset Nat → Nat) : Prop :=
  ∃ (D : Circuit) (o : Fin (r + 1) → Nat), validC (n + r) D ∧
    notCount D ≤ b ∧ (∀ j, o j < n + r + 2 + D.size) ∧
    ∀ X ⊆ Finset.range n,
      (∀ v, P X = some v → D.eval (bitsOf n X ++ bitsOf r ∅ ++ [false, true]) = v) ∧
      (P X = some false → ∀ j : Fin (r + 1), j.val ≤ h X →
        ∀ i, (D.wires (bitsOf n X ++ bitsOf r (Finset.range j.val) ++ [false, true])).getD (o i) false = decide (i = j))

lemma bitsOf_length (r : Nat) (Y : Finset Nat) : (bitsOf r Y).length = r := by
  simp [bitsOf]

lemma bitsOf_getD_lt (r : Nat) (Y : Finset Nat) {j : Nat} (hj : j < r) :
    (bitsOf r Y).getD j false = decide (j ∈ Y) := by
  unfold bitsOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hj])]
  simp

def inpVec (n r : Nat) (X Y : Finset Nat) : List Bool :=
  bitsOf n X ++ bitsOf r Y ++ [false, true]

lemma inpVec_length (n r : Nat) (X Y : Finset Nat) : (inpVec n r X Y).length = n + r + 2 := by
  simp [inpVec, bitsOf]; omega

lemma inpVec_getD_left (n r : Nat) (X Y : Finset Nat) {k : Nat} (hk : k < n) :
    (inpVec n r X Y).getD k false = decide (k ∈ X) := by
  unfold inpVec
  have h1 : k < (bitsOf n X ++ bitsOf r Y).length := by simp [bitsOf]; omega
  have h2 : k < (bitsOf n X).length := by simp [bitsOf]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h1, List.getElem?_append_left h2,
      ← List.getD_eq_getElem?_getD, bitsOf_getD_lt n X hk]

lemma inpVec_getD_mid (n r : Nat) (X Y : Finset Nat) {k : Nat} (hlo : n ≤ k) (hhi : k < n + r) :
    (inpVec n r X Y).getD k false = decide (k - n ∈ Y) := by
  unfold inpVec
  have h1 : k < (bitsOf n X ++ bitsOf r Y).length := by simp [bitsOf]; omega
  have h2 : (bitsOf n X).length ≤ k := by simp [bitsOf]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h1, List.getElem?_append_right h2,
      bitsOf_length, ← List.getD_eq_getElem?_getD, bitsOf_getD_lt r Y (by omega)]

lemma inpVec_getD_c0 (n r : Nat) (X Y : Finset Nat) :
    (inpVec n r X Y).getD (n + r) false = false := by
  unfold inpVec
  have hlen : (bitsOf n X ++ bitsOf r Y).length = n + r := by simp [bitsOf]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen]
  simp

lemma inpVec_getD_c1 (n r : Nat) (X Y : Finset Nat) :
    (inpVec n r X Y).getD (n + r + 1) false = true := by
  unfold inpVec
  have hlen : (bitsOf n X ++ bitsOf r Y).length = n + r := by simp [bitsOf]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen]
  simp

lemma inpVec_mono {n r : Nat} {X1 X2 Y1 Y2 : Finset Nat} (hX : X1 ⊆ X2) (hY : Y1 ⊆ Y2) :
    ∀ k < n + r + 2, (inpVec n r X1 Y1).getD k false ≤ (inpVec n r X2 Y2).getD k false := by
  intro k hk
  by_cases h1 : k < n
  · rw [inpVec_getD_left n r X1 Y1 h1, inpVec_getD_left n r X2 Y2 h1]
    simp only [Bool.le_iff_imp, decide_eq_true_eq]
    exact fun h => hX h
  · by_cases h2 : k < n + r
    · rw [inpVec_getD_mid n r X1 Y1 (by omega) h2, inpVec_getD_mid n r X2 Y2 (by omega) h2]
      simp only [Bool.le_iff_imp, decide_eq_true_eq]
      exact fun h => hY h
    · by_cases h3 : k = n + r
      · subst h3; rw [inpVec_getD_c0, inpVec_getD_c0]
      · have h4 : k = n + r + 1 := by omega
        subst h4; rw [inpVec_getD_c1, inpVec_getD_c1]

def runGates (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

lemma runGates_eq_wires (D : Circuit) (x : List Bool) : runGates D.gates x = D.wires x := rfl

lemma runGates_length (gs : List Gate) (x : List Bool) :
    (runGates gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [runGates]
  | cons g gs ih =>
    simp only [runGates, List.foldl_cons, List.length_cons] at ih ⊢
    rw [ih, List.length_append, List.length_singleton]
    omega

lemma runGates_append (gs1 gs2 : List Gate) (x : List Bool) :
    runGates (gs1 ++ gs2) x = runGates gs2 (runGates gs1 x) := by
  simp [runGates, List.foldl_append]

lemma runGates_getD_head (gs1 gs2 : List Gate) (x : List Bool) {k : Nat}
    (hk : k < x.length + gs1.length) :
    (runGates (gs1 ++ gs2) x).getD k false = (runGates gs1 x).getD k false := by
  rw [runGates_append]
  have hlen : k < (runGates gs1 x).length := by rw [runGates_length]; exact hk
  generalize runGates gs1 x = y at hlen ⊢
  induction gs2 generalizing y with
  | nil => rfl
  | cons g gs ih =>
    have hstep : runGates (g :: gs) y =
        runGates gs (y ++ [g.op.eval (g.inputs.map fun i => y.getD i false)]) := rfl
    rw [hstep]
    have hlen' : k < (y ++ [g.op.eval (g.inputs.map fun i => y.getD i false)]).length := by
      rw [List.length_append]; omega
    rw [ih _ hlen']
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hlen]

lemma runGates_snoc_last (gs : List Gate) (g : Gate) (x : List Bool) :
    (runGates (gs ++ [g]) x).getD (x.length + gs.length) false =
      g.op.eval (g.inputs.map fun i => (runGates gs x).getD i false) := by
  rw [runGates_append]
  have hstep : runGates [g] (runGates gs x) =
      runGates gs x ++ [g.op.eval (g.inputs.map fun i => (runGates gs x).getD i false)] := rfl
  rw [hstep]
  have hlen : (runGates gs x).length = x.length + gs.length := runGates_length gs x
  rw [← hlen, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl]
  simp

lemma runGates_snoc_lt (gs : List Gate) (g : Gate) (x : List Bool) {k : Nat}
    (hk : k < x.length + gs.length) :
    (runGates (gs ++ [g]) x).getD k false = (runGates gs x).getD k false :=
  runGates_getD_head gs [g] x hk

def gateNotCount (gs : List Gate) : Nat :=
  (gs.filter fun g => decide (g.op = GateOp.not)).length

lemma gateNotCount_eq (D : Circuit) : gateNotCount D.gates = notCount D := rfl

lemma gateNotCount_append (gs1 gs2 : List Gate) :
    gateNotCount (gs1 ++ gs2) = gateNotCount gs1 + gateNotCount gs2 := by
  simp [gateNotCount, List.filter_append, List.length_append]

def runState (gs : List Gate) (x : List Bool) : List Bool × Nat :=
  gs.foldl (fun st g =>
    let v := g.op.eval (g.inputs.map fun i => st.1.getD i false)
    let acc := if g.op = GateOp.not then 2 * st.2 + (!v).toNat else st.2
    (st.1 ++ [v], acc)) (x, 0)

lemma runState_fst (gs : List Gate) (x : List Bool) :
    (runState gs x).1 = runGates gs x := by
  suffices ∀ (st : List Bool × Nat),
      (gs.foldl (fun st g =>
        let v := g.op.eval (g.inputs.map fun i => st.1.getD i false)
        let acc := if g.op = GateOp.not then 2 * st.2 + (!v).toNat else st.2
        (st.1 ++ [v], acc)) st).1 = runGates gs st.1 from this (x, 0)
  induction gs with
  | nil => intro st; rfl
  | cons g gs ih =>
    intro st
    simp only [List.foldl_cons, runGates]
    exact ih _

lemma runState_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    let st := runState gs x
    let v := g.op.eval (g.inputs.map fun i => st.1.getD i false)
    runState (gs ++ [g]) x =
      (st.1 ++ [v], if g.op = GateOp.not then 2 * st.2 + (!v).toNat else st.2) := by
  simp [runState, List.foldl_append]

lemma runState_snd_lt (gs : List Gate) (x : List Bool) :
    (runState gs x).2 < 2 ^ gateNotCount gs := by
  induction gs using List.reverseRecOn with
  | nil => simp [runState, gateNotCount]
  | append_singleton gs g ih =>
    rw [runState_snoc, gateNotCount_append]
    dsimp only
    by_cases hnot : g.op = GateOp.not
    · have h1 : gateNotCount [g] = 1 := by simp [gateNotCount, hnot]
      rw [if_pos hnot, h1, Nat.pow_succ]
      have hbit : (!(g.op.eval (g.inputs.map fun i => (runState gs x).1.getD i false))).toNat ≤ 1 := by
        cases g.op.eval (g.inputs.map fun i => (runState gs x).1.getD i false) <;> decide
      omega
    · have h0 : gateNotCount [g] = 0 := by simp [gateNotCount, hnot]
      rw [if_neg hnot, h0, add_zero]
      exact ih

lemma gateOp_eval_mono {op : GateOp} (hmon : op = GateOp.and ∨ op = GateOp.or)
    {l1 l2 : List Bool} (hlen : l1.length = l2.length)
    (hle : ∀ k (hk : k < l1.length), l1[k] ≤ l2[k]'(hlen ▸ hk)) :
    op.eval l1 ≤ op.eval l2 := by
  rcases hmon with rfl | rfl
  · simp only [GateOp.eval, Bool.le_iff_imp, List.all_eq_true, id_eq]
    intro hall x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    have hk1 : k < l1.length := hlen ▸ hk
    have h1 : l1[k] = true := hall l1[k] (List.getElem_mem hk1)
    have hle_k := hle k hk1
    rw [h1] at hle_k
    exact Bool.eq_true_of_true_le hle_k
  · simp only [GateOp.eval, Bool.le_iff_imp, List.any_eq_true, id_eq]
    rintro ⟨x, hx, rfl⟩
    obtain ⟨k, hk, hxk⟩ := List.mem_iff_getElem.mp hx
    have hk2 : k < l2.length := hlen ▸ hk
    have hle_k := hle k hk
    rw [hxk] at hle_k
    exact ⟨l2[k], List.getElem_mem hk2, Bool.eq_true_of_true_le hle_k⟩

lemma markov_rank_mono {m : Nat} (gs : List Gate)
    (hfit : FanInTwo ⟨gs, 0⟩) (hrb : ReadsBack m ⟨gs, 0⟩)
    {x1 x2 : List Bool} (hx1 : x1.length = m) (hx2 : x2.length = m)
    (hxin : ∀ k < m, x1.getD k false ≤ x2.getD k false) :
    (runState gs x1).2 ≤ (runState gs x2).2 ∧
    ((runState gs x1).2 = (runState gs x2).2 →
      ∀ k < m + gs.length, (runGates gs x1).getD k false ≤ (runGates gs x2).getD k false) := by
  induction gs using List.reverseRecOn with
  | nil =>
    refine ⟨le_rfl, fun _ k hk => ?_⟩
    simp only [runGates, List.foldl_nil]
    exact hxin k (by simpa using hk)
  | append_singleton gs g ih =>
    have hfit_pre : FanInTwo ⟨gs, 0⟩ := fun g' hg' => hfit g' (List.mem_append_left _ hg')
    have hrb_pre : ReadsBack m ⟨gs, 0⟩ := by
      intro j hj i hi
      change j < gs.length at hj
      have hj' : j < (gs ++ [g]).length := by simp; omega
      have heq : gateAt ⟨gs ++ [g], 0⟩ j = gateAt ⟨gs, 0⟩ j := by
        unfold gateAt
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
      exact hrb j hj' i (by rw [heq]; exact hi)
    have hrb_g : ∀ i ∈ g.inputs, i < m + gs.length := by
      intro i hi
      have hj : gs.length < (gs ++ [g]).length := by simp
      have heq : gateAt ⟨gs ++ [g], 0⟩ gs.length = g := by
        unfold gateAt
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl]
        simp
      exact hrb gs.length hj i (by rw [heq]; exact hi)
    have hhop := (hfit g (List.mem_append_right _ (List.mem_singleton_self g))).1
    change g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not at hhop
    obtain ⟨hle_pre, hwire_pre⟩ := ih hfit_pre hrb_pre
    rw [runState_snoc, runState_snoc]
    dsimp only
    rcases lt_or_eq_of_le hle_pre with hlt_pre | heq_pre
    · by_cases hnot : g.op = GateOp.not
      · rw [if_pos hnot, if_pos hnot]
        have hb1 : (!(g.op.eval (g.inputs.map fun i => (runState gs x1).1.getD i false))).toNat ≤ 1 := by
          cases g.op.eval (g.inputs.map fun i => (runState gs x1).1.getD i false) <;> decide
        exact ⟨by omega, fun heq => by omega⟩
      · rw [if_neg hnot, if_neg hnot]
        exact ⟨le_of_lt hlt_pre, fun heq => by omega⟩
    · have hw := hwire_pre heq_pre
      have hw_st : ∀ k < m + gs.length, (runState gs x1).1.getD k false ≤ (runState gs x2).1.getD k false := by
        intro k hk; rw [runState_fst, runState_fst]; exact hw k hk
      rcases hhop with hand | hor | hnot
      · have hne_not : g.op ≠ GateOp.not := by rw [hand]; decide
        rw [if_neg hne_not, if_neg hne_not]
        refine ⟨le_of_eq heq_pre, fun _ k hk => ?_⟩
        simp only [List.length_append, List.length_singleton] at hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · rw [runGates_snoc_lt gs g x1 (by rw [hx1]; exact hlt),
              runGates_snoc_lt gs g x2 (by rw [hx2]; exact hlt)]
          exact hw k hlt
        · change (runGates (gs ++ [g]) x1).getD (m + gs.length) false ≤ (runGates (gs ++ [g]) x2).getD (m + gs.length) false
          have h1 := runGates_snoc_last gs g x1
          have h2 := runGates_snoc_last gs g x2
          rw [hx1] at h1; rw [hx2] at h2
          rw [h1, h2]
          refine gateOp_eval_mono (Or.inl hand) (by simp) (fun idx hidx => ?_)
          simp only [List.length_map] at hidx
          simp only [List.getElem_map]
          exact hw _ (hrb_g _ (List.getElem_mem hidx))
      · have hne_not : g.op ≠ GateOp.not := by rw [hor]; decide
        rw [if_neg hne_not, if_neg hne_not]
        refine ⟨le_of_eq heq_pre, fun _ k hk => ?_⟩
        simp only [List.length_append, List.length_singleton] at hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · rw [runGates_snoc_lt gs g x1 (by rw [hx1]; exact hlt),
              runGates_snoc_lt gs g x2 (by rw [hx2]; exact hlt)]
          exact hw k hlt
        · change (runGates (gs ++ [g]) x1).getD (m + gs.length) false ≤ (runGates (gs ++ [g]) x2).getD (m + gs.length) false
          have h1 := runGates_snoc_last gs g x1
          have h2 := runGates_snoc_last gs g x2
          rw [hx1] at h1; rw [hx2] at h2
          rw [h1, h2]
          refine gateOp_eval_mono (Or.inr hor) (by simp) (fun idx hidx => ?_)
          simp only [List.length_map] at hidx
          simp only [List.getElem_map]
          exact hw _ (hrb_g _ (List.getElem_mem hidx))
      · rw [if_pos hnot, if_pos hnot]
        have hv_eq : ∀ x, (!(g.op.eval (g.inputs.map fun i => (runState gs x).1.getD i false))) =
            (g.inputs.map fun i => (runState gs x).1.getD i false).headD false := by
          intro x; rw [hnot]; simp [GateOp.eval]
        have hnv_le : (!(g.op.eval (g.inputs.map fun i => (runState gs x1).1.getD i false))) ≤
            (!(g.op.eval (g.inputs.map fun i => (runState gs x2).1.getD i false))) := by
          rw [hv_eq x1, hv_eq x2]
          cases hg_in : g.inputs with
          | nil => simp
          | cons u us =>
            simp only [List.map_cons, List.headD_cons]
            exact hw_st u (hrb_g u (by rw [hg_in]; exact List.mem_cons_self))
        have htonat_le : (!(g.op.eval (g.inputs.map fun i => (runState gs x1).1.getD i false))).toNat ≤
            (!(g.op.eval (g.inputs.map fun i => (runState gs x2).1.getD i false))).toNat := by
          cases h1 : !(g.op.eval (g.inputs.map fun i => (runState gs x1).1.getD i false)) <;>
          cases h2 : !(g.op.eval (g.inputs.map fun i => (runState gs x2).1.getD i false)) <;>
          simp_all
          exact absurd hnv_le (by decide)
        refine ⟨by omega, fun heq' k hk => ?_⟩
        simp only [List.length_append, List.length_singleton] at hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · rw [runGates_snoc_lt gs g x1 (by rw [hx1]; exact hlt),
              runGates_snoc_lt gs g x2 (by rw [hx2]; exact hlt)]
          exact hw k hlt
        · change (runGates (gs ++ [g]) x1).getD (m + gs.length) false ≤ (runGates (gs ++ [g]) x2).getD (m + gs.length) false
          have h1 := runGates_snoc_last gs g x1
          have h2 := runGates_snoc_last gs g x2
          rw [hx1] at h1; rw [hx2] at h2
          rw [h1, h2, ← runState_fst, ← runState_fst]
          have hbit_eq : (!(g.op.eval (g.inputs.map fun i => (runState gs x1).1.getD i false))).toNat =
              (!(g.op.eval (g.inputs.map fun i => (runState gs x2).1.getD i false))).toNat := by omega
          cases hb1 : g.op.eval (g.inputs.map fun i => (runState gs x1).1.getD i false) <;>
          cases hb2 : g.op.eval (g.inputs.map fun i => (runState gs x2).1.getD i false) <;>
          simp_all

lemma markov_strict_drop {m : Nat} {D : Circuit}
    (hfit : FanInTwo D) (hrb : ReadsBack m D)
    {x1 x2 : List Bool} (hx1 : x1.length = m) (hx2 : x2.length = m)
    (hxin : ∀ k < m, x1.getD k false ≤ x2.getD k false)
    {w : Nat} (hw : w < m + D.size)
    (ht1 : (D.wires x1).getD w false = true) (ht2 : (D.wires x2).getD w false = false) :
    (runState D.gates x1).2 < (runState D.gates x2).2 := by
  have h := markov_rank_mono D.gates hfit hrb hx1 hx2 hxin
  rcases lt_or_eq_of_le h.1 with hlt | heq
  · exact hlt
  · have hle := h.2 heq w hw
    rw [runGates_eq_wires, runGates_eq_wires, ht1, ht2] at hle
    exact absurd hle (by decide)

lemma forward_bound {n r b : Nat} {P : Finset Nat → Option Bool} {h : Finset Nat → Nat}
    (hr : ∀ X ⊆ Finset.range n, P X = some false → h X ≤ r)
    (hadm : admitsF n r b P h) :
    ∀ X ⊆ Finset.range n, P X = some false → ∀ d, packF P X d → d + h X < 2 ^ b := by
  obtain ⟨D, o, ⟨hfit, hrb, hout⟩, hnb, ho, hspec⟩ := hadm
  intro X hXn hPX d ⟨U, V, hUV, hchain⟩
  let val (Z Y : Finset Nat) : Nat := (runState D.gates (inpVec n r Z Y)).2
  have hval_mono : ∀ Z1 Z2 Y1 Y2, Z1 ⊆ Z2 → Y1 ⊆ Y2 → val Z1 Y1 ≤ val Z2 Y2 := fun Z1 Z2 Y1 Y2 hZ hY =>
    (markov_rank_mono D.gates hfit hrb (inpVec_length n r Z1 Y1) (inpVec_length n r Z2 Y2) (inpVec_mono hZ hY)).1
  have hdec_step : ∀ i : Fin d, i.val + 1 ≤ val (V i) ∅ := by
    intro ⟨k, hk⟩
    induction k with
    | zero =>
      have hU0 : U ⟨0, hk⟩ ⊆ Finset.range n := Finset.Subset.trans (Finset.Subset.trans (hUV _).1 (hUV _).2.1) hXn
      have hV0 : V ⟨0, hk⟩ ⊆ Finset.range n := Finset.Subset.trans (hUV _).2.1 hXn
      have ht1 : (D.wires (inpVec n r (U ⟨0, hk⟩) ∅)).getD D.output false = true :=
        (hspec _ hU0).1 true (hUV _).2.2.1
      have ht2 : (D.wires (inpVec n r (V ⟨0, hk⟩) ∅)).getD D.output false = false :=
        (hspec _ hV0).1 false (hUV _).2.2.2
      have hlt := markov_strict_drop hfit hrb (inpVec_length n r _ _) (inpVec_length n r _ _)
        (inpVec_mono (hUV _).1 (Finset.Subset.refl ∅)) hout ht1 ht2
      dsimp only [val] at *; omega
    | succ k ih =>
      have hk' : k < d := by omega
      have hprev := ih hk'
      have hVU : V ⟨k, hk'⟩ ⊆ U ⟨k + 1, hk⟩ := hchain ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl
      have hle1 : val (V ⟨k, hk'⟩) ∅ ≤ val (U ⟨k + 1, hk⟩) ∅ := hval_mono _ _ _ _ hVU (Finset.Subset.refl ∅)
      have hUk : U ⟨k + 1, hk⟩ ⊆ Finset.range n := Finset.Subset.trans (Finset.Subset.trans (hUV _).1 (hUV _).2.1) hXn
      have hVk : V ⟨k + 1, hk⟩ ⊆ Finset.range n := Finset.Subset.trans (hUV _).2.1 hXn
      have ht1 : (D.wires (inpVec n r (U ⟨k + 1, hk⟩) ∅)).getD D.output false = true :=
        (hspec _ hUk).1 true (hUV _).2.2.1
      have ht2 : (D.wires (inpVec n r (V ⟨k + 1, hk⟩) ∅)).getD D.output false = false :=
        (hspec _ hVk).1 false (hUV _).2.2.2
      have hlt := markov_strict_drop hfit hrb (inpVec_length n r _ _) (inpVec_length n r _ _)
        (inpVec_mono (hUV _).1 (Finset.Subset.refl ∅)) hout ht1 ht2
      dsimp only [val] at *; omega
  have hd_le_X0 : d ≤ val X ∅ := by
    cases d with
    | zero => exact Nat.zero_le _
    | succ d' =>
      have h1 := hdec_step ⟨d', Nat.lt_succ_self d'⟩
      have h2 := hval_mono (V ⟨d', Nat.lt_succ_self d'⟩) X ∅ ∅ (hUV _).2.1 (Finset.Subset.refl ∅)
      dsimp only [val] at *; omega
  have hhXr : h X ≤ r := hr X hXn hPX
  have hpref_step : ∀ t, t ≤ h X → d + t ≤ val X (Finset.range t) := by
    intro t
    induction t with
    | zero => intro _; simpa using hd_le_X0
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      have ht_fin : t < r + 1 := by omega
      have ht1_fin : t + 1 < r + 1 := by omega
      have hsub : Finset.range t ⊆ Finset.range (t + 1) := Finset.range_mono (Nat.le_succ t)
      have hw1 : (D.wires (inpVec n r X (Finset.range t))).getD (o ⟨t, ht_fin⟩) false = true := by
        simpa [inpVec] using (hspec X hXn).2 hPX ⟨t, ht_fin⟩ (by dsimp only; omega) ⟨t, ht_fin⟩
      have hw2 : (D.wires (inpVec n r X (Finset.range (t + 1)))).getD (o ⟨t, ht_fin⟩) false = false := by
        have hne : (⟨t, ht_fin⟩ : Fin (r + 1)) ≠ ⟨t + 1, ht1_fin⟩ := by intro h; simp at h
        have h0 := (hspec X hXn).2 hPX ⟨t + 1, ht1_fin⟩ ht ⟨t, ht_fin⟩
        rw [decide_eq_false hne] at h0
        exact h0
      have hlt := markov_strict_drop hfit hrb (inpVec_length n r _ _) (inpVec_length n r _ _)
        (inpVec_mono (Finset.Subset.refl X) hsub) (ho ⟨t, ht_fin⟩) hw1 hw2
      dsimp only [val] at *; omega
  have h1 := hpref_step (h X) le_rfl
  have h2 : val X (Finset.range (h X)) < 2 ^ gateNotCount D.gates := runState_snd_lt D.gates _
  have h3 : 2 ^ gateNotCount D.gates ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hnb
  omega

def GoodGates (m : Nat) (gs : List Gate) : Prop :=
  FanInTwo ⟨gs, 0⟩ ∧ ReadsBack (m + 2) ⟨gs, 0⟩

def GoodWire (m : Nat) (gs : List Gate) (w : Nat) : Prop :=
  w < m + 2 + gs.length

lemma goodWire_mono {m : Nat} {gs1 gs2 : List Gate} {w : Nat}
    (hw : GoodWire m gs1 w) : GoodWire m (gs1 ++ gs2) w := by
  unfold GoodWire at hw ⊢; rw [List.length_append]; omega

lemma goodGates_nil (m : Nat) : GoodGates m [] :=
  ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩

lemma goodGates_snoc {m : Nat} {gs : List Gate} (hgs : GoodGates m gs)
    {g : Gate} (hop : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not)
    (hlen : g.inputs.length ≤ 2) (hinp : ∀ i ∈ g.inputs, GoodWire m gs i) :
    GoodGates m (gs ++ [g]) := by
  refine ⟨?_, ?_⟩
  · intro g' hg'
    rcases List.mem_append.mp hg' with h1 | h2
    · exact hgs.1 g' h1
    · simp only [List.mem_singleton] at h2; subst h2
      exact ⟨by rcases hop with h | h | h <;> simp [h], hlen⟩
  · intro j hj i hi
    simp only [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · have heq : gateAt ⟨gs ++ [g], 0⟩ j = gateAt ⟨gs, 0⟩ j := by
        unfold gateAt
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      rw [heq] at hi
      exact hgs.2 j hlt i hi
    · have heq : gateAt ⟨gs ++ [g], 0⟩ gs.length = g := by
        unfold gateAt
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl]
        simp
      rw [heq] at hi
      exact hinp i hi

lemma push_and_spec {m : Nat} {gs : List Gate} (hgs : GoodGates m gs)
    {u v : Nat} (hu : GoodWire m gs u) (hv : GoodWire m gs v) :
    let g := Gate.mk GateOp.and [u, v]
    let gs' := gs ++ [g]
    let w := m + 2 + gs.length
    GoodGates m gs' ∧ GoodWire m gs' w ∧
    gateNotCount gs' = gateNotCount gs ∧
    ∀ x : List Bool, x.length = m + 2 →
      (runGates gs' x).getD w false = ((runGates gs x).getD u false && (runGates gs x).getD v false) := by
  refine ⟨goodGates_snoc hgs (Or.inl rfl) (by simp) (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> assumption),
          by unfold GoodWire; simp,
          by rw [gateNotCount_append]; simp [gateNotCount], ?_⟩
  intro x hx
  have h := runGates_snoc_last gs ⟨GateOp.and, [u, v]⟩ x
  rw [hx] at h; rw [h]; simp [GateOp.eval]

lemma push_or_spec {m : Nat} {gs : List Gate} (hgs : GoodGates m gs)
    {u v : Nat} (hu : GoodWire m gs u) (hv : GoodWire m gs v) :
    let g := Gate.mk GateOp.or [u, v]
    let gs' := gs ++ [g]
    let w := m + 2 + gs.length
    GoodGates m gs' ∧ GoodWire m gs' w ∧
    gateNotCount gs' = gateNotCount gs ∧
    ∀ x : List Bool, x.length = m + 2 →
      (runGates gs' x).getD w false = ((runGates gs x).getD u false || (runGates gs x).getD v false) := by
  refine ⟨goodGates_snoc hgs (Or.inr (Or.inl rfl)) (by simp) (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> assumption),
          by unfold GoodWire; simp,
          by rw [gateNotCount_append]; simp [gateNotCount], ?_⟩
  intro x hx
  have h := runGates_snoc_last gs ⟨GateOp.or, [u, v]⟩ x
  rw [hx] at h; rw [h]; simp [GateOp.eval]

lemma push_not_spec {m : Nat} {gs : List Gate} (hgs : GoodGates m gs)
    {u : Nat} (hu : GoodWire m gs u) :
    let g := Gate.mk GateOp.not [u]
    let gs' := gs ++ [g]
    let w := m + 2 + gs.length
    GoodGates m gs' ∧ GoodWire m gs' w ∧
    gateNotCount gs' = gateNotCount gs + 1 ∧
    ∀ x : List Bool, x.length = m + 2 →
      (runGates gs' x).getD w false = !((runGates gs x).getD u false) := by
  refine ⟨goodGates_snoc hgs (Or.inr (Or.inr rfl)) (by simp) (by intro i hi; simp at hi; subst hi; exact hu),
          by unfold GoodWire; simp,
          by rw [gateNotCount_append]; simp [gateNotCount], ?_⟩
  intro x hx
  have h := runGates_snoc_last gs ⟨GateOp.not, [u]⟩ x
  rw [hx] at h; rw [h]; simp [GateOp.eval]

lemma build_and_list {m : Nat} (ws : List Nat) (gs0 : List Gate) (hgs0 : GoodGates m gs0)
    (hws : ∀ w ∈ ws, GoodWire m gs0 w) :
    ∃ (delta : List Gate) (w_out : Nat),
      let gs' := gs0 ++ delta
      GoodGates m gs' ∧ gateNotCount delta = 0 ∧ GoodWire m gs' w_out ∧
      ∀ x : List Bool, x.length = m + 2 → x.getD (m + 1) false = true →
        (runGates gs' x).getD w_out false = ws.all (fun w => (runGates gs0 x).getD w false) := by
  induction ws with
  | nil =>
    refine ⟨[], m + 1, by simpa using hgs0, rfl, by unfold GoodWire; omega, ?_⟩
    intro x hx h1
    simpa [runGates] using (runGates_getD_head [] gs0 x (by simp [hx])).trans h1
  | cons u us ih =>
    obtain ⟨d1, w1, hgs1, hnc1, hw1, heval1⟩ := ih (fun w hw => hws w (List.mem_cons_of_mem u hw))
    set gs1 := gs0 ++ d1
    have hu1 : GoodWire m gs1 u := goodWire_mono (hws u List.mem_cons_self)
    obtain ⟨hgs2, w2_gw, hnc2, heval2⟩ := push_and_spec hgs1 hu1 hw1
    refine ⟨d1 ++ [⟨GateOp.and, [u, w1]⟩], m + 2 + gs1.length, ?_, ?_, ?_, ?_⟩
    · rw [← List.append_assoc]; exact hgs2
    · rw [gateNotCount_append, hnc1]; simp [gateNotCount]
    · rw [← List.append_assoc]; exact w2_gw
    · intro x hx h1
      rw [← List.append_assoc, heval2 x hx, heval1 x hx h1,
          runGates_getD_head gs0 d1 x (by rw [hx]; exact hws u List.mem_cons_self)]
      simp

lemma build_or_list {m : Nat} (ws : List Nat) (gs0 : List Gate) (hgs0 : GoodGates m gs0)
    (hws : ∀ w ∈ ws, GoodWire m gs0 w) :
    ∃ (delta : List Gate) (w_out : Nat),
      let gs' := gs0 ++ delta
      GoodGates m gs' ∧ gateNotCount delta = 0 ∧ GoodWire m gs' w_out ∧
      ∀ x : List Bool, x.length = m + 2 → x.getD m false = false →
        (runGates gs' x).getD w_out false = ws.any (fun w => (runGates gs0 x).getD w false) := by
  induction ws with
  | nil =>
    refine ⟨[], m, by simpa using hgs0, rfl, by unfold GoodWire; omega, ?_⟩
    intro x hx h0
    simpa [runGates] using (runGates_getD_head [] gs0 x (by simp [hx])).trans h0
  | cons u us ih =>
    obtain ⟨d1, w1, hgs1, hnc1, hw1, heval1⟩ := ih (fun w hw => hws w (List.mem_cons_of_mem u hw))
    set gs1 := gs0 ++ d1
    have hu1 : GoodWire m gs1 u := goodWire_mono (hws u List.mem_cons_self)
    obtain ⟨hgs2, w2_gw, hnc2, heval2⟩ := push_or_spec hgs1 hu1 hw1
    refine ⟨d1 ++ [⟨GateOp.or, [u, w1]⟩], m + 2 + gs1.length, ?_, ?_, ?_, ?_⟩
    · rw [← List.append_assoc]; exact hgs2
    · rw [gateNotCount_append, hnc1]; simp [gateNotCount]
    · rw [← List.append_assoc]; exact w2_gw
    · intro x hx h0
      rw [← List.append_assoc, heval2 x hx, heval1 x hx h0,
          runGates_getD_head gs0 d1 x (by rw [hx]; exact hws u List.mem_cons_self)]
      simp

lemma build_monotone_fn {m : Nat} (F : (Fin m → Bool) → Bool)
    (hF : ∀ y1 y2 : Fin m → Bool, (∀ j, y1 j ≤ y2 j) → F y1 ≤ F y2)
    (gs0 : List Gate) (hgs0 : GoodGates m gs0) :
    ∃ (delta : List Gate) (w_out : Nat),
      let gs' := gs0 ++ delta
      GoodGates m gs' ∧ gateNotCount delta = 0 ∧ GoodWire m gs' w_out ∧
      ∀ x : List Bool, x.length = m + 2 → x.getD m false = false → x.getD (m + 1) false = true →
        (runGates gs' x).getD w_out false = F (fun j => x.getD j.val false) := by
  let trues : List (Fin m → Bool) := ((Finset.univ : Finset (Fin m → Bool)).filter (fun y => F y = true)).toList
  have hterms : ∀ (L : List (Fin m → Bool)) (gs : List Gate), GoodGates m gs →
      ∃ (d : List Gate) (ws : List Nat),
        GoodGates m (gs ++ d) ∧ gateNotCount d = 0 ∧ (∀ w ∈ ws, GoodWire m (gs ++ d) w) ∧
        ∀ x : List Bool, x.length = m + 2 → x.getD (m + 1) false = true →
          ws.any (fun w => (runGates (gs ++ d) x).getD w false) =
            L.any (fun y => (List.finRange m).all (fun j => !(y j) || x.getD j.val false)) := by
    intro L
    induction L with
    | nil =>
      intro gs hgs
      exact ⟨[], [], by simpa using hgs, rfl, fun _ h => by simp at h, fun _ _ _ => rfl⟩
    | cons y ys ih =>
      intro gs hgs
      let supp : List Nat := ((List.finRange m).filter (fun j => y j)).map Fin.val
      have hsupp_gw : ∀ w ∈ supp, GoodWire m gs w := by
        intro w hw
        simp only [supp, List.mem_map, List.mem_filter] at hw
        obtain ⟨j, _, rfl⟩ := hw
        unfold GoodWire; omega
      obtain ⟨d1, w1, hgs1, hnc1, hw1, heval1⟩ := build_and_list supp gs hgs hsupp_gw
      obtain ⟨d2, ws2, hgs2, hnc2, hws2, heval2⟩ := ih (gs ++ d1) hgs1
      refine ⟨d1 ++ d2, w1 :: ws2, ?_, ?_, ?_, ?_⟩
      · rw [← List.append_assoc]; exact hgs2
      · rw [gateNotCount_append, hnc1, hnc2]
      · intro w hw
        rw [← List.append_assoc]
        rcases List.mem_cons.mp hw with rfl | hw2
        · exact goodWire_mono hw1
        · exact hws2 w hw2
      · intro x hx h1
        rw [← List.append_assoc]
        simp only [List.any_cons]
        rw [heval2 x hx h1, runGates_getD_head (gs ++ d1) d2 x (by rw [hx]; exact hw1), heval1 x hx h1]
        congr 1
        have hsupp_eq : supp.all (fun w => (runGates gs x).getD w false) =
            (List.finRange m).all (fun j => !(y j) || x.getD j.val false) := by
          apply Bool.eq_iff_iff.mpr
          simp only [List.all_eq_true, supp, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
          constructor
          · intro hall j
            cases hyj : y j
            · simp
            · simp only [Bool.not_true, Bool.false_or]
              have hrun := hall j.val ⟨j, hyj, rfl⟩
              have hpre : (runGates gs x).getD j.val false = x.getD j.val false := by
                simpa [runGates] using runGates_getD_head [] gs x (by simp [hx]; omega)
              rw [hpre] at hrun
              simpa using hrun
          · rintro hall w ⟨j, hyj, rfl⟩
            have hpre : (runGates gs x).getD j.val false = x.getD j.val false := by
              simpa [runGates] using runGates_getD_head [] gs x (by simp [hx]; omega)
            rw [hpre]
            have := hall j
            rw [hyj] at this
            simpa using this
        exact hsupp_eq
  obtain ⟨d1, ws, hgs1, hnc1, hws1, heval1⟩ := hterms trues gs0 hgs0
  obtain ⟨d2, w_out, hgs2, hnc2, hw_out, heval2⟩ := build_or_list ws (gs0 ++ d1) hgs1 hws1
  refine ⟨d1 ++ d2, w_out, ?_, ?_, ?_, ?_⟩
  · rw [← List.append_assoc]; exact hgs2
  · rw [gateNotCount_append, hnc1, hnc2]
  · rw [← List.append_assoc]; exact hw_out
  · intro x hx h0 h1
    rw [← List.append_assoc, heval2 x hx h0, heval1 x hx h1]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.all_eq_true, List.mem_finRange, true_implies]
    constructor
    · rintro ⟨y, hy_mem, hle⟩
      have hFy : F y = true := (Finset.mem_filter.mp (Finset.mem_toList.mp hy_mem)).2
      have hmono_y : ∀ j : Fin m, y j ≤ x.getD j.val false := by
        intro j
        have := hle j
        cases hyj : y j <;> simp_all
      have hF_le := hF y (fun j => x.getD j.val false) hmono_y
      rw [hFy] at hF_le
      exact Bool.eq_true_of_true_le hF_le
    · intro hFx
      refine ⟨fun j => x.getD j.val false, ?_, fun j => by dsimp only; generalize x.getD j.val false = b; cases b <;> rfl⟩
      exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFx⟩)

lemma build_folded_thresholds {m : Nat}
    (m1 m2 : Nat) (hm1 : 1 ≤ m1) (hm12 : m1 ≤ m2)
    (gs0 : List Gate) (hgs0 : GoodGates m gs0)
    (theta : Fin (m1 + m2 - 1) → Nat) (htheta : ∀ j, GoodWire m gs0 (theta j))
    (nM : Nat) (hnM : GoodWire m gs0 nM) :
    ∀ k (hk : k ≤ m2 - 1),
      ∃ (delta : List Gate) (phi : Fin k → Nat),
        let gs' := gs0 ++ delta
        GoodGates m gs' ∧ gateNotCount delta = 0 ∧ (∀ j, GoodWire m gs' (phi j)) ∧
        ∀ x : List Bool, x.length = m + 2 → x.getD m false = false →
          ∀ j : Fin k,
            (runGates gs' x).getD (phi j) false =
              (((if hj : j.val < m1 - 1 then (runGates gs0 x).getD (theta ⟨j.val, by omega⟩) false else false) &&
                (runGates gs0 x).getD nM false) ||
               (runGates gs0 x).getD (theta ⟨m1 + j.val, by omega⟩) false) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨[], fun j => Fin.elim0 j, by simpa using hgs0, rfl, fun j => Fin.elim0 j, fun _ _ _ j => Fin.elim0 j⟩
  | succ k ih =>
    intro hk
    obtain ⟨d1, phi1, hgs1, hnc1, hphi1, heval1⟩ := ih (Nat.le_of_succ_le hk)
    set gs1 := gs0 ++ d1
    set low_w : Nat := if hkm : k < m1 - 1 then theta ⟨k, by omega⟩ else m
    have hlow_gw : GoodWire m gs1 low_w := by
      dsimp only [low_w]
      split_ifs with hkm
      · exact goodWire_mono (htheta _)
      · unfold GoodWire; omega
    have hnM1 : GoodWire m gs1 nM := goodWire_mono hnM
    obtain ⟨hgs2, hw_and, hnc2, heval_and⟩ := push_and_spec hgs1 hlow_gw hnM1
    set g_and := Gate.mk GateOp.and [low_w, nM]
    set w_and := m + 2 + gs1.length
    have hhi_gw : GoodWire m (gs1 ++ [g_and]) (theta ⟨m1 + k, by omega⟩) :=
      goodWire_mono (goodWire_mono (htheta _))
    obtain ⟨hgs3, hw_or, hnc3, heval_or⟩ := push_or_spec hgs2 hw_and hhi_gw
    set g_or := Gate.mk GateOp.or [w_and, theta ⟨m1 + k, by omega⟩]
    set w_or := m + 2 + (gs1 ++ [g_and]).length
    set d2 := d1 ++ [g_and, g_or]
    have hgs3_eq : gs0 ++ d2 = (gs1 ++ [g_and]) ++ [g_or] := by simp [d2, gs1, List.append_assoc]
    let phi2 : Fin (k + 1) → Nat := fun j =>
      if hj : j.val < k then phi1 ⟨j.val, hj⟩ else w_or
    refine ⟨d2, phi2, ?_, ?_, ?_, ?_⟩
    · rw [hgs3_eq]; exact hgs3
    · rw [show d2 = d1 ++ [g_and, g_or] from rfl, gateNotCount_append, hnc1]; simp [gateNotCount, g_and, g_or]
    · intro j; rw [hgs3_eq]; dsimp only [phi2]
      split_ifs with hj
      · exact goodWire_mono (goodWire_mono (hphi1 ⟨j.val, hj⟩))
      · exact hw_or
    · intro x hx h0 j
      rw [hgs3_eq]; dsimp only [phi2]
      rcases Nat.lt_succ_iff_lt_or_eq.mp j.isLt with hlt | heq
      · rw [dif_pos hlt,
            runGates_snoc_lt _ _ _ (by rw [hx]; exact goodWire_mono (hphi1 _)),
            runGates_snoc_lt _ _ _ (by rw [hx]; exact hphi1 _)]
        exact heval1 x hx h0 ⟨j.val, hlt⟩
      · have hnot : ¬ (j.val < k) := by omega
        rw [dif_neg hnot, heval_or x hx, heval_and x hx]
        have hlow_ev : (runGates gs1 x).getD low_w false =
            if hkm : k < m1 - 1 then (runGates gs0 x).getD (theta ⟨k, by omega⟩) false else false := by
          dsimp only [low_w]
          split_ifs with hkm
          · exact runGates_getD_head gs0 d1 x (by rw [hx]; exact htheta _)
          · simpa [runGates] using (runGates_getD_head [] gs1 x (by simp [hx])).trans h0
        rw [runGates_snoc_lt _ _ _ (by rw [hx]; exact goodWire_mono (htheta _)),
            hlow_ev,
            runGates_getD_head gs0 d1 x (by rw [hx]; exact hnM),
            runGates_getD_head gs0 d1 x (by rw [hx]; exact htheta _)]
        simp only [heq]

lemma build_pair_ands {m : Nat} (sz : Nat)
    (gs0 : List Gate) (hgs0 : GoodGates m gs0)
    (u v : Fin sz → Nat) (hu : ∀ j, GoodWire m gs0 (u j)) (hv : ∀ j, GoodWire m gs0 (v j)) :
    ∀ k (hk : k ≤ sz),
      ∃ (delta : List Gate) (out : Fin k → Nat),
        let gs' := gs0 ++ delta
        GoodGates m gs' ∧ gateNotCount delta = 0 ∧ (∀ j, GoodWire m gs' (out j)) ∧
        ∀ x : List Bool, x.length = m + 2 →
          ∀ j : Fin k,
            (runGates gs' x).getD (out j) false =
              ((runGates gs0 x).getD (u ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) false &&
               (runGates gs0 x).getD (v ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) false) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨[], fun j => Fin.elim0 j, by simpa using hgs0, rfl, fun j => Fin.elim0 j, fun _ _ j => Fin.elim0 j⟩
  | succ k ih =>
    intro hk
    obtain ⟨d1, out1, hgs1, hnc1, hout1, heval1⟩ := ih (Nat.le_of_succ_le hk)
    set gs1 := gs0 ++ d1
    obtain ⟨hgs2, hw_and, hnc2, heval_and⟩ := push_and_spec hgs1 (goodWire_mono (hu ⟨k, hk⟩)) (goodWire_mono (hv ⟨k, hk⟩))
    set g_and := Gate.mk GateOp.and [u ⟨k, hk⟩, v ⟨k, hk⟩]
    set w_and := m + 2 + gs1.length
    set d2 := d1 ++ [g_and]
    have hgs2_eq : gs0 ++ d2 = gs1 ++ [g_and] := by simp [d2, gs1, List.append_assoc]
    let out2 : Fin (k + 1) → Nat := fun j => if hj : j.val < k then out1 ⟨j.val, hj⟩ else w_and
    refine ⟨d2, out2, ?_, ?_, ?_, ?_⟩
    · rw [hgs2_eq]; exact hgs2
    · rw [show d2 = d1 ++ [g_and] from rfl, gateNotCount_append, hnc1]; simp [gateNotCount, g_and]
    · intro j; rw [hgs2_eq]; dsimp only [out2]
      split_ifs with hj
      · exact goodWire_mono (hout1 ⟨j.val, hj⟩)
      · exact hw_and
    · intro x hx j
      rw [hgs2_eq]; dsimp only [out2]
      rcases Nat.lt_succ_iff_lt_or_eq.mp j.isLt with hlt | heq
      · rw [dif_pos hlt, runGates_snoc_lt _ _ _ (by rw [hx]; exact hout1 _)]
        exact heval1 x hx ⟨j.val, hlt⟩
      · have hnot : ¬ (j.val < k) := by omega
        rw [dif_neg hnot, heval_and x hx,
            runGates_getD_head gs0 d1 x (by rw [hx]; exact hu _),
            runGates_getD_head gs0 d1 x (by rw [hx]; exact hv _)]
        simp only [heq]

lemma fold_decode {m : Nat} :
    ∀ (d sz : Nat) (_hsz1 : 1 ≤ sz) (_hszd : sz ≤ 2 ^ d)
      (gs0 : List Gate) (_hgs0 : GoodGates m gs0)
      (theta : Fin (sz - 1) → Nat) (_htheta : ∀ j, GoodWire m gs0 (theta j)),
      ∃ (delta : List Gate) (out : Fin sz → Nat),
        let gs' := gs0 ++ delta
        GoodGates m gs' ∧ gateNotCount delta ≤ d ∧ (∀ k, GoodWire m gs' (out k)) ∧
        ∀ x : List Bool, x.length = m + 2 → x.getD m false = false → x.getD (m + 1) false = true →
          ∀ t : Fin sz,
            (∀ j : Fin (sz - 1), (runGates gs0 x).getD (theta j) false = decide (j.val < t.val)) →
            ∀ k : Fin sz, (runGates gs' x).getD (out k) false = decide (t = k) := by
  intro d
  induction d with
  | zero =>
    intro sz hsz1 hszd gs0 hgs0 theta _
    have hsz_eq : sz = 1 := by simp at hszd; omega
    subst hsz_eq
    refine ⟨[], fun _ => m + 1, by simpa using hgs0, by simp [gateNotCount], fun _ => by dsimp only; unfold GoodWire; omega, ?_⟩
    intro x hx _ h1 t _ k
    have htk : t = k := Subsingleton.elim t k
    subst htk
    simpa [runGates] using (runGates_getD_head [] gs0 x (by simp [hx])).trans h1
  | succ d ih =>
    intro sz hsz1 hszd gs0 hgs0 theta htheta
    by_cases hsz_eq : sz = 1
    · subst hsz_eq
      refine ⟨[], fun _ => m + 1, by simpa using hgs0, by simp [gateNotCount], fun _ => by dsimp only; unfold GoodWire; omega, ?_⟩
      intro x hx _ h1 t _ k
      have htk : t = k := Subsingleton.elim t k
      subst htk
      simpa [runGates] using (runGates_getD_head [] gs0 x (by simp [hx])).trans h1
    · have hsz2 : 2 ≤ sz := by omega
      set m1 := sz / 2
      set m2 := sz - m1
      have hm1_ge : 1 ≤ m1 := by omega
      have hm12 : m1 ≤ m2 := by omega
      have hm2_ge : 1 ≤ m2 := by omega
      have hm2_le : m2 ≤ 2 ^ d := by
        have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
        omega
      set M := theta ⟨m1 - 1, by omega⟩
      obtain ⟨hgs1, hnM_gw, hnc1, heval_nM⟩ := push_not_spec hgs0 (htheta ⟨m1 - 1, by omega⟩)
      set g_not := Gate.mk GateOp.not [M]
      set nM := m + 2 + gs0.length
      set gs1 := gs0 ++ [g_not]
      let theta' : Fin (m1 + m2 - 1) → Nat := fun j => theta ⟨j.val, by omega⟩
      have htheta1 : ∀ j, GoodWire m gs1 (theta' j) := fun j => goodWire_mono (htheta _)
      obtain ⟨d_fold, phi, hgs2, hnc_fold, hphi_gw, heval_fold⟩ :=
        build_folded_thresholds m1 m2 hm1_ge hm12 gs1 hgs1 theta' htheta1 nM hnM_gw (m2 - 1) le_rfl
      set gs2 := gs1 ++ d_fold
      obtain ⟨d_sub, sub, hgs3, hnc_sub, hsub_gw, heval_sub⟩ :=
        ih m2 hm2_ge hm2_le gs2 hgs2 phi hphi_gw
      set gs3 := gs2 ++ d_sub
      let u_arr : Fin sz → Nat := fun k =>
        if hk : k.val < m1 then sub ⟨k.val, by omega⟩ else sub ⟨k.val - m1, by omega⟩
      let v_arr : Fin sz → Nat := fun k =>
        if k.val < m1 then nM else M
      have hu_gw : ∀ k, GoodWire m gs3 (u_arr k) := by
        intro k; dsimp only [u_arr]; split_ifs <;> exact hsub_gw _
      have hv_gw : ∀ k, GoodWire m gs3 (v_arr k) := by
        intro k; dsimp only [v_arr]; split_ifs
        · exact goodWire_mono (goodWire_mono hnM_gw)
        · exact goodWire_mono (goodWire_mono (goodWire_mono (htheta _)))
      obtain ⟨d_out, out, hgs4, hnc_out, hout_gw, heval_out⟩ :=
        build_pair_ands sz gs3 hgs3 u_arr v_arr hu_gw hv_gw sz le_rfl
      set delta := [g_not] ++ d_fold ++ d_sub ++ d_out
      have hgs4_eq : gs0 ++ delta = gs3 ++ d_out := by simp [delta, gs3, gs2, gs1, List.append_assoc]
      have hnc_delta : gateNotCount delta = 1 + gateNotCount d_sub := by
        simp only [delta, gateNotCount_append, hnc_fold, hnc_out]
        have : gateNotCount [g_not] = 1 := by simp [gateNotCount, g_not]
        omega
      refine ⟨delta, out, ?_, ?_, ?_, ?_⟩
      · rw [hgs4_eq]; exact hgs4
      · omega
      · intro k; rw [hgs4_eq]; exact hout_gw k
      · intro x hx h0 h1 t hth k
        rw [hgs4_eq]
        have hM_ev : (runGates gs0 x).getD M false = decide (m1 ≤ t.val) := by
          have := hth ⟨m1 - 1, by omega⟩
          change (runGates gs0 x).getD M false = decide (m1 - 1 < t.val) at this
          rw [this]
          by_cases h : m1 ≤ t.val <;> simp [h] <;> omega
        have hnM_ev : (runGates gs1 x).getD nM false = decide (t.val < m1) := by
          rw [heval_nM x hx, hM_ev]
          by_cases h : m1 ≤ t.val
          · simp [h, show ¬ (t.val < m1) by omega]
          · simp [h, show t.val < m1 by omega]
        let t' : Fin m2 := if ht : t.val < m1 then ⟨t.val, by omega⟩ else ⟨t.val - m1, by omega⟩
        have hphi_ev : ∀ j : Fin (m2 - 1), (runGates gs2 x).getD (phi j) false = decide (j.val < t'.val) := by
          intro j
          rw [heval_fold x hx h0 j, hnM_ev]
          have hth_hi : (runGates gs1 x).getD (theta' ⟨m1 + j.val, by omega⟩) false = decide (m1 + j.val < t.val) := by
            rw [runGates_snoc_lt _ _ _ (by rw [hx]; exact htheta _)]
            exact hth ⟨m1 + j.val, by omega⟩
          rw [hth_hi]
          by_cases ht : t.val < m1
          · have ht'_val : t'.val = t.val := by simp [t', ht]
            rw [ht'_val]
            have hhi_f : decide (m1 + j.val < t.val) = false := by simp; omega
            rw [hhi_f, Bool.or_false]
            simp only [ht, decide_true, Bool.and_true]
            split_ifs with hjm
            · rw [runGates_snoc_lt _ _ _ (by rw [hx]; exact htheta _)]
              exact hth ⟨j.val, by omega⟩
            · have : ¬ (j.val < t.val) := by omega
              simp [this]
          · have ht'_val : t'.val = t.val - m1 := by simp [t', ht]
            rw [ht'_val]
            simp only [ht, decide_false, Bool.and_false, Bool.false_or]
            by_cases h : m1 + j.val < t.val
            · simp [h, show j.val < t.val - m1 by omega]
            · simp [h, show ¬ (j.val < t.val - m1) by omega]
        have hsub_ev := heval_sub x hx h0 h1 t' hphi_ev
        rw [heval_out x hx k]
        dsimp only [u_arr, v_arr]
        by_cases hk : k.val < m1
        · simp only [hk, dite_true, ite_true]
          rw [hsub_ev ⟨k.val, by omega⟩]
          have hnM3 : (runGates gs3 x).getD nM false = decide (t.val < m1) := by
            rw [runGates_getD_head gs2 d_sub x (by rw [hx]; exact goodWire_mono hnM_gw),
                runGates_getD_head gs1 d_fold x (by rw [hx]; exact hnM_gw), hnM_ev]
          rw [hnM3]
          by_cases ht : t.val < m1
          · have ht'_val : t'.val = t.val := by simp [t', ht]
            simp only [ht, decide_true, Bool.and_true]
            by_cases htk : t = k
            · subst htk; simp [Fin.ext_iff, ht'_val]
            · have hne : t' ≠ ⟨k.val, by omega⟩ := fun h => htk (Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega))
              simp [htk, hne]
          · have htk : t ≠ k := fun h => ht (by rw [h]; exact hk)
            simp [ht, htk]
        · simp only [hk, dite_false, ite_false]
          rw [hsub_ev ⟨k.val - m1, by omega⟩]
          have hM3 : (runGates gs3 x).getD M false = decide (m1 ≤ t.val) := by
            rw [runGates_getD_head gs2 d_sub x (by rw [hx]; exact goodWire_mono (goodWire_mono (htheta _))),
                runGates_getD_head gs1 d_fold x (by rw [hx]; exact goodWire_mono (htheta _)),
                runGates_snoc_lt _ _ _ (by rw [hx]; exact htheta _), hM_ev]
          rw [hM3]
          by_cases ht : m1 ≤ t.val
          · have hnt : ¬ (t.val < m1) := by omega
            have ht'_val : t'.val = t.val - m1 := by simp [t', hnt]
            simp only [ht, decide_true, Bool.and_true]
            by_cases htk : t = k
            · subst htk; simp [Fin.ext_iff, ht'_val]
            · have hne : t' ≠ ⟨k.val - m1, by omega⟩ := fun h => htk (Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega))
              simp [htk, hne]
          · have htk : t ≠ k := fun h => ht (by rw [h]; omega)
            simp [ht, htk]

lemma build_monotone_family {m : Nat} (k : Nat) (F : Fin k → (Fin m → Bool) → Bool)
    (hF : ∀ i, ∀ y1 y2 : Fin m → Bool, (∀ j, y1 j ≤ y2 j) → F i y1 ≤ F i y2)
    (gs0 : List Gate) (hgs0 : GoodGates m gs0) :
    ∃ (delta : List Gate) (ws : Fin k → Nat),
      let gs' := gs0 ++ delta
      GoodGates m gs' ∧ gateNotCount delta = 0 ∧ (∀ i, GoodWire m gs' (ws i)) ∧
      ∀ x : List Bool, x.length = m + 2 → x.getD m false = false → x.getD (m + 1) false = true →
        ∀ i : Fin k, (runGates gs' x).getD (ws i) false = F i (fun j => x.getD j.val false) := by
  induction k with
  | zero =>
    exact ⟨[], fun i => Fin.elim0 i, by simpa using hgs0, rfl, fun i => Fin.elim0 i, fun _ _ _ _ i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨d1, ws1, hgs1, hnc1, hws1, heval1⟩ := ih (fun i => F i.castSucc) (fun i => hF i.castSucc)
    obtain ⟨d2, w_last, hgs2, hnc2, hw_last, heval2⟩ :=
      build_monotone_fn (F (Fin.last k)) (hF (Fin.last k)) (gs0 ++ d1) hgs1
    let ws2 : Fin (k + 1) → Nat := fun i => if hi : i.val < k then ws1 ⟨i.val, hi⟩ else w_last
    refine ⟨d1 ++ d2, ws2, ?_, ?_, ?_, ?_⟩
    · rw [← List.append_assoc]; exact hgs2
    · rw [gateNotCount_append, hnc1, hnc2]
    · intro i; rw [← List.append_assoc]; dsimp only [ws2]
      split_ifs with hi
      · exact goodWire_mono (hws1 ⟨i.val, hi⟩)
      · exact hw_last
    · intro x hx h0 h1 i
      rw [← List.append_assoc]; dsimp only [ws2]
      rcases Nat.lt_succ_iff_lt_or_eq.mp i.isLt with hlt | heq
      · rw [dif_pos hlt, runGates_getD_head (gs0 ++ d1) d2 x (by rw [hx]; exact hws1 _),
            heval1 x hx h0 h1 ⟨i.val, hlt⟩]
        exact congrArg (fun idx => F idx (fun j => x.getD j.val false)) (Fin.ext rfl)
      · have hnot : ¬ (i.val < k) := by omega
        rw [dif_neg hnot, heval2 x hx h0 h1]
        have hi_eq : Fin.last k = i := Fin.ext heq.symm
        rw [hi_eq]

lemma build_mux_output {m sz : Nat}
    (gs0 : List Gate) (hgs0 : GoodGates m gs0)
    (eqR : Fin sz → Nat) (heqR : ∀ s, GoodWire m gs0 (eqR s))
    (G : Fin sz → (Fin m → Bool) → Bool)
    (hG : ∀ s, ∀ y1 y2 : Fin m → Bool, (∀ j, y1 j ≤ y2 j) → G s y1 ≤ G s y2) :
    ∃ (delta : List Gate) (w_out : Nat),
      let gs' := gs0 ++ delta
      GoodGates m gs' ∧ gateNotCount delta = 0 ∧ GoodWire m gs' w_out ∧
      ∀ x : List Bool, x.length = m + 2 → x.getD m false = false → x.getD (m + 1) false = true →
        ∀ t : Fin sz,
          (∀ s : Fin sz, (runGates gs0 x).getD (eqR s) false = decide (t = s)) →
          (runGates gs' x).getD w_out false = G t (fun j => x.getD j.val false) := by
  obtain ⟨d1, wG, hgs1, hnc1, hwG, hevalG⟩ := build_monotone_family sz G hG gs0 hgs0
  obtain ⟨d2, wA, hgs2, hnc2, hwA, hevalA⟩ :=
    build_pair_ands sz (gs0 ++ d1) hgs1 (fun s => eqR s) wG (fun s => goodWire_mono (heqR s)) hwG sz le_rfl
  let ws_list : List Nat := (List.finRange sz).map wA
  have hws_list : ∀ w ∈ ws_list, GoodWire m (gs0 ++ d1 ++ d2) w := by
    intro w hw; simp only [ws_list, List.mem_map] at hw; obtain ⟨s, _, rfl⟩ := hw; exact hwA s
  obtain ⟨d3, w_out, hgs3, hnc3, hw_out, heval3⟩ := build_or_list ws_list (gs0 ++ d1 ++ d2) hgs2 hws_list
  refine ⟨d1 ++ d2 ++ d3, w_out, ?_, ?_, ?_, ?_⟩
  · rw [← List.append_assoc, ← List.append_assoc]; exact hgs3
  · rw [gateNotCount_append, gateNotCount_append, hnc1, hnc2, hnc3]
  · rw [← List.append_assoc, ← List.append_assoc]; exact hw_out
  · intro x hx h0 h1 t hEq
    rw [← List.append_assoc, ← List.append_assoc, heval3 x hx h0]
    apply Bool.eq_iff_iff.mpr
    simp only [ws_list, List.any_map, List.any_eq_true, List.mem_finRange, true_and, Function.comp_apply]
    constructor
    · rintro ⟨s, hs⟩
      rw [hevalA x hx s, runGates_getD_head gs0 d1 x (by rw [hx]; exact heqR s), hEq s, hevalG x hx h0 h1 s] at hs
      by_cases hts : t = s
      · subst hts; simpa using hs
      · rw [decide_eq_false hts] at hs; simp at hs
    · intro hGt
      refine ⟨t, ?_⟩
      rw [hevalA x hx t, runGates_getD_head gs0 d1 x (by rw [hx]; exact heqR t), hEq t, hevalG x hx h0 h1 t]
      simp only [decide_true, Bool.true_and, hGt]

lemma build_mux_family {m sz k : Nat}
    (gs0 : List Gate) (hgs0 : GoodGates m gs0)
    (eqR : Fin sz → Nat) (heqR : ∀ s, GoodWire m gs0 (eqR s))
    (G : Fin k → Fin sz → (Fin m → Bool) → Bool)
    (hG : ∀ i s, ∀ y1 y2 : Fin m → Bool, (∀ j, y1 j ≤ y2 j) → G i s y1 ≤ G i s y2) :
    ∃ (delta : List Gate) (outs : Fin k → Nat),
      let gs' := gs0 ++ delta
      GoodGates m gs' ∧ gateNotCount delta = 0 ∧ (∀ i, GoodWire m gs' (outs i)) ∧
      ∀ x : List Bool, x.length = m + 2 → x.getD m false = false → x.getD (m + 1) false = true →
        ∀ t : Fin sz,
          (∀ s : Fin sz, (runGates gs0 x).getD (eqR s) false = decide (t = s)) →
          ∀ i : Fin k, (runGates gs' x).getD (outs i) false = G i t (fun j => x.getD j.val false) := by
  induction k with
  | zero =>
    exact ⟨[], fun i => Fin.elim0 i, by simpa using hgs0, rfl, fun i => Fin.elim0 i, fun _ _ _ _ _ _ i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨d1, outs1, hgs1, hnc1, houts1, heval1⟩ := ih (fun i => G i.castSucc) (fun i => hG i.castSucc)
    obtain ⟨d2, w_last, hgs2, hnc2, hw_last, heval2⟩ :=
      build_mux_output (gs0 ++ d1) hgs1 eqR (fun s => goodWire_mono (heqR s)) (G (Fin.last k)) (hG (Fin.last k))
    let outs2 : Fin (k + 1) → Nat := fun i => if hi : i.val < k then outs1 ⟨i.val, hi⟩ else w_last
    refine ⟨d1 ++ d2, outs2, ?_, ?_, ?_, ?_⟩
    · rw [← List.append_assoc]; exact hgs2
    · rw [gateNotCount_append, hnc1, hnc2]
    · intro i; rw [← List.append_assoc]; dsimp only [outs2]
      split_ifs with hi
      · exact goodWire_mono (houts1 ⟨i.val, hi⟩)
      · exact hw_last
    · intro x hx h0 h1 t hEq i
      rw [← List.append_assoc]; dsimp only [outs2]
      rcases Nat.lt_succ_iff_lt_or_eq.mp i.isLt with hlt | heq
      · rw [dif_pos hlt, runGates_getD_head (gs0 ++ d1) d2 x (by rw [hx]; exact houts1 _),
            heval1 x hx h0 h1 t hEq ⟨i.val, hlt⟩]
        exact congrArg (fun idx => G idx t (fun j => x.getD j.val false)) (Fin.ext rfl)
      · have hnot : ¬ (i.val < k) := by omega
        rw [dif_neg hnot]
        have hEq1 : ∀ s : Fin sz, (runGates (gs0 ++ d1) x).getD (eqR s) false = decide (t = s) := by
          intro s
          rw [runGates_getD_head gs0 d1 x (by rw [hx]; exact heqR s)]
          exact hEq s
        rw [heval2 x hx h0 h1 t hEq1]
        have hi_eq : Fin.last k = i := Fin.ext heq.symm
        rw [hi_eq]

lemma packF_zero (P : Finset Nat → Option Bool) (X : Finset Nat) : packF P X 0 :=
  ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

lemma packF_mono {P : Finset Nat → Option Bool} {X1 X2 : Finset Nat} {d : Nat}
    (hX : X1 ⊆ X2) (hp : packF P X1 d) : packF P X2 d := by
  obtain ⟨U, V, hUV, hch⟩ := hp
  exact ⟨U, V, fun i => ⟨(hUV i).1, Finset.Subset.trans (hUV i).2.1 hX, (hUV i).2.2⟩, hch⟩

lemma packF_snoc {P : Finset Nat → Option Bool} {X1 X2 : Finset Nat} {d : Nat}
    (hX : X1 ⊆ X2) (h1 : P X1 = some true) (h2 : P X2 = some false) (hp : packF P X1 d) :
    packF P X2 (d + 1) := by
  obtain ⟨U, V, hUV, hch⟩ := hp
  let U' : Fin (d + 1) → Finset Nat := fun i => if hi : i.val < d then U ⟨i.val, hi⟩ else X1
  let V' : Fin (d + 1) → Finset Nat := fun i => if hi : i.val < d then V ⟨i.val, hi⟩ else X2
  refine ⟨U', V', ?_, ?_⟩
  · intro i
    dsimp only [U', V']
    split_ifs with hi
    · exact ⟨(hUV _).1, Finset.Subset.trans (hUV _).2.1 hX, (hUV _).2.2⟩
    · exact ⟨hX, Finset.Subset.refl X2, h1, h2⟩
  · intro i j hij
    dsimp only [U', V']
    have hi : i.val < d := by omega
    rw [dif_pos hi]
    by_cases hj : j.val < d
    · rw [dif_pos hj]
      exact hch ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
    · rw [dif_neg hj]
      exact (hUV ⟨i.val, hi⟩).2.1

lemma packF_lt_pow {n b : Nat} {P : Finset Nat → Option Bool} {h : Finset Nat → Nat}
    (hbnd : ∀ X ⊆ Finset.range n, P X = some false → ∀ d, packF P X d → d + h X < 2 ^ b)
    {X : Finset Nat} (hXn : X ⊆ Finset.range n) {d : Nat} (hp : packF P X d) :
    d < 2 ^ b := by
  cases d with
  | zero => exact Nat.two_pow_pos b
  | succ d' =>
    obtain ⟨U, V, hUV, hch⟩ := hp
    have hVlast_sub : V ⟨d', Nat.lt_succ_self d'⟩ ⊆ Finset.range n := Finset.Subset.trans (hUV _).2.1 hXn
    have hVlast_P : P (V ⟨d', Nat.lt_succ_self d'⟩) = some false := (hUV _).2.2.2
    have hmono_V : ∀ i : Fin (d' + 1), V i ⊆ V ⟨d', Nat.lt_succ_self d'⟩ := by
      intro ⟨k, hk⟩
      have hdesc : ∀ m (hm : m ≤ d'), V ⟨d' - m, by omega⟩ ⊆ V ⟨d', Nat.lt_succ_self d'⟩ := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          have h1 : V ⟨d' - (m + 1), by omega⟩ ⊆ U ⟨d' - m, by omega⟩ := hch _ _ (by dsimp only; omega)
          have h2 : U ⟨d' - m, by omega⟩ ⊆ V ⟨d' - m, by omega⟩ := (hUV _).1
          exact Finset.Subset.trans (Finset.Subset.trans h1 h2) (ih (by omega))
      have hk_eq : (⟨k, hk⟩ : Fin (d' + 1)) = ⟨d' - (d' - k), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hk_eq]
      exact hdesc (d' - k) (by omega)
    have hp_Vlast : packF P (V ⟨d', Nat.lt_succ_self d'⟩) (d' + 1) :=
      ⟨U, V, fun i => ⟨(hUV i).1, hmono_V i, (hUV i).2.2⟩, hch⟩
    have hlt := hbnd _ hVlast_sub hVlast_P (d' + 1) hp_Vlast
    omega

noncomputable def decRank (P : Finset Nat → Option Bool) (b : Nat) (X : Finset Nat) : Nat :=
  let S := (Finset.range (2 ^ b)).filter (fun d => @decide (packF P X d) (Classical.propDecidable _) = true)
  if hne : S.Nonempty then S.max' hne else 0

lemma decRank_spec {n b : Nat} {P : Finset Nat → Option Bool} {h : Finset Nat → Nat}
    (hbnd : ∀ X ⊆ Finset.range n, P X = some false → ∀ d, packF P X d → d + h X < 2 ^ b)
    {X : Finset Nat} (hXn : X ⊆ Finset.range n) :
    decRank P b X < 2 ^ b ∧ packF P X (decRank P b X) ∧
    ∀ d, packF P X d → d ≤ decRank P b X := by
  let S := (Finset.range (2 ^ b)).filter (fun d => @decide (packF P X d) (Classical.propDecidable _) = true)
  have h0 : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
    exact ⟨Nat.two_pow_pos b, packF_zero P X⟩
  have hne : S.Nonempty := ⟨0, h0⟩
  have heq : decRank P b X = S.max' hne := dif_pos hne
  have hmem := Finset.max'_mem S hne
  simp only [S, Finset.mem_filter, Finset.mem_range, decide_eq_true_eq] at hmem
  refine ⟨by rw [heq]; exact hmem.1, by rw [heq]; exact hmem.2, fun d hd => ?_⟩
  rw [heq]
  have hd_lt : d < 2 ^ b := packF_lt_pow hbnd hXn hd
  exact Finset.le_max' S d (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd_lt, by simp [hd]⟩)

lemma decRank_mono {n b : Nat} {P : Finset Nat → Option Bool} {h : Finset Nat → Nat}
    (hbnd : ∀ X ⊆ Finset.range n, P X = some false → ∀ d, packF P X d → d + h X < 2 ^ b)
    {X1 X2 : Finset Nat} (hX1 : X1 ⊆ Finset.range n) (hX2 : X2 ⊆ Finset.range n) (hsub : X1 ⊆ X2) :
    decRank P b X1 ≤ decRank P b X2 :=
  (decRank_spec hbnd hX2).2.2 _ (packF_mono hsub (decRank_spec hbnd hX1).2.1)

lemma decRank_strict {n b : Nat} {P : Finset Nat → Option Bool} {h : Finset Nat → Nat}
    (hbnd : ∀ X ⊆ Finset.range n, P X = some false → ∀ d, packF P X d → d + h X < 2 ^ b)
    {X1 X2 : Finset Nat} (hX1 : X1 ⊆ Finset.range n) (hX2 : X2 ⊆ Finset.range n)
    (hsub : X1 ⊆ X2) (h1 : P X1 = some true) (h2 : P X2 = some false) :
    decRank P b X1 + 1 ≤ decRank P b X2 :=
  (decRank_spec hbnd hX2).2.2 _ (packF_snoc hsub h1 h2 (decRank_spec hbnd hX1).2.1)

def prefLen (r : Nat) (Y : Finset Nat) : Nat :=
  let S := (Finset.range (r + 1)).filter (fun j => Finset.range j ⊆ Y)
  if hne : S.Nonempty then S.max' hne else 0

lemma prefLen_spec (r : Nat) (Y : Finset Nat) :
    prefLen r Y ≤ r ∧ Finset.range (prefLen r Y) ⊆ Y ∧
    ∀ j ≤ r, Finset.range j ⊆ Y → j ≤ prefLen r Y := by
  let S := (Finset.range (r + 1)).filter (fun j => Finset.range j ⊆ Y)
  have h0 : 0 ∈ S := by simp [S]
  have hne : S.Nonempty := ⟨0, h0⟩
  have heq : prefLen r Y = S.max' hne := dif_pos hne
  have hmem := Finset.max'_mem S hne
  simp only [S, Finset.mem_filter, Finset.mem_range] at hmem
  have hle_r : S.max' hne < r + 1 := hmem.1
  refine ⟨by rw [heq]; omega, by rw [heq]; exact hmem.2, fun j hj hsub => ?_⟩
  rw [heq]
  exact Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsub⟩)

lemma prefLen_mono {r : Nat} {Y1 Y2 : Finset Nat} (hsub : Y1 ⊆ Y2) :
    prefLen r Y1 ≤ prefLen r Y2 :=
  (prefLen_spec r Y2).2.2 _ (prefLen_spec r Y1).1 (Finset.Subset.trans (prefLen_spec r Y1).2.1 hsub)

lemma prefLen_range {r j : Nat} (hj : j ≤ r) : prefLen r (Finset.range j) = j := by
  have hspec := prefLen_spec r (Finset.range j)
  have hge : j ≤ prefLen r (Finset.range j) := hspec.2.2 j hj (Finset.Subset.refl _)
  have hle : prefLen r (Finset.range j) ≤ j := by
    by_contra hgt
    push Not at hgt
    have hmem : j ∈ Finset.range (prefLen r (Finset.range j)) := Finset.mem_range.mpr hgt
    have := Finset.mem_range.mp (hspec.2.1 hmem)
    omega
  omega

def leftSet (n r : Nat) (y : Fin (n + r) → Bool) : Finset Nat :=
  (Finset.range n).filter (fun k => if hk : k < n then y ⟨k, by omega⟩ = true else false)

def rightSet (n r : Nat) (y : Fin (n + r) → Bool) : Finset Nat :=
  (Finset.range r).filter (fun k => if hk : k < r then y ⟨n + k, by omega⟩ = true else false)

lemma leftSet_sub (n r : Nat) (y : Fin (n + r) → Bool) : leftSet n r y ⊆ Finset.range n :=
  Finset.filter_subset _ _

lemma leftSet_mono {n r : Nat} {y1 y2 : Fin (n + r) → Bool} (hle : ∀ j, y1 j ≤ y2 j) :
    leftSet n r y1 ⊆ leftSet n r y2 := by
  intro k hk
  simp only [leftSet, Finset.mem_filter, Finset.mem_range] at hk ⊢
  refine ⟨hk.1, ?_⟩
  rw [dif_pos hk.1] at hk ⊢
  have hle_k := hle ⟨k, by omega⟩; rw [hk.2] at hle_k; exact Bool.eq_true_of_true_le hle_k

lemma rightSet_mono {n r : Nat} {y1 y2 : Fin (n + r) → Bool} (hle : ∀ j, y1 j ≤ y2 j) :
    rightSet n r y1 ⊆ rightSet n r y2 := by
  intro k hk
  simp only [rightSet, Finset.mem_filter, Finset.mem_range] at hk ⊢
  refine ⟨hk.1, ?_⟩
  rw [dif_pos hk.1] at hk ⊢
  have hle_k := hle ⟨n + k, by omega⟩; rw [hk.2] at hle_k; exact Bool.eq_true_of_true_le hle_k

lemma leftSet_inpVec {n r : Nat} {X Y : Finset Nat} (hX : X ⊆ Finset.range n) :
    leftSet n r (fun j => (inpVec n r X Y).getD j.val false) = X := by
  ext k
  simp only [leftSet, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hk, hval⟩
    rw [dif_pos hk, inpVec_getD_left n r X Y hk] at hval
    simpa using hval
  · intro hkX
    have hk : k < n := Finset.mem_range.mp (hX hkX)
    refine ⟨hk, ?_⟩
    rw [dif_pos hk, inpVec_getD_left n r X Y hk]
    simp [hkX]

lemma rightSet_inpVec {n r : Nat} {X Y : Finset Nat} (hY : Y ⊆ Finset.range r) :
    rightSet n r (fun j => (inpVec n r X Y).getD j.val false) = Y := by
  ext k
  simp only [rightSet, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hk, hval⟩
    rw [dif_pos hk, inpVec_getD_mid n r X Y (by omega) (by omega)] at hval
    have : n + k - n = k := by omega
    rw [this] at hval
    simpa using hval
  · intro hkY
    have hk : k < r := Finset.mem_range.mp (hY hkY)
    refine ⟨hk, ?_⟩
    rw [dif_pos hk, inpVec_getD_mid n r X Y (by omega) (by omega)]
    have : n + k - n = k := by omega
    rw [this]
    simp [hkY]

lemma backward_construct {n r b : Nat} {P : Finset Nat → Option Bool} {h : Finset Nat → Nat}
    (hr : ∀ X ⊆ Finset.range n, P X = some false → h X ≤ r)
    (hbnd : ∀ X ⊆ Finset.range n, P X = some false → ∀ d, packF P X d → d + h X < 2 ^ b) :
    admitsF n r b P h := by
  let m := n + r
  let sz := 2 ^ b
  have hsz1 : 1 ≤ sz := Nat.two_pow_pos b
  let R (X Y : Finset Nat) : Nat := min (sz - 1) (decRank P b X + prefLen r Y)
  have hR_lt : ∀ X Y, R X Y < sz := fun X Y => by dsimp only [R]; omega
  have hR_mono : ∀ X1 X2 Y1 Y2, X1 ⊆ Finset.range n → X2 ⊆ Finset.range n → X1 ⊆ X2 → Y1 ⊆ Y2 →
      R X1 Y1 ≤ R X2 Y2 := by
    intro X1 X2 Y1 Y2 hX1 hX2 hX hY
    have h1 := decRank_mono hbnd hX1 hX2 hX
    have h2 := prefLen_mono (r := r) hY
    dsimp only [R]; omega
  have hR_zero : ∀ X, X ⊆ Finset.range n → R X ∅ = decRank P b X := by
    intro X hXn
    have h1 : decRank P b X < sz := (decRank_spec hbnd hXn).1
    have h2 : prefLen r ∅ = 0 := by simpa using prefLen_range (r := r) (j := 0) (Nat.zero_le r)
    dsimp only [R]; rw [h2]; omega
  have hR_false : ∀ X, X ⊆ Finset.range n → P X = some false → ∀ j ≤ h X,
      R X (Finset.range j) = decRank P b X + j := by
    intro X hXn hPX j hj
    have hjr : j ≤ r := le_trans hj (hr X hXn hPX)
    have h1 : decRank P b X + h X < sz := hbnd X hXn hPX _ (decRank_spec hbnd hXn).2.1
    have h2 : prefLen r (Finset.range j) = j := prefLen_range hjr
    dsimp only [R]; rw [h2]; omega

  let thF : Fin (sz - 1) → (Fin m → Bool) → Bool := fun j y =>
    decide (j.val < R (leftSet n r y) (rightSet n r y))
  have hthF_mono : ∀ j, ∀ y1 y2 : Fin m → Bool, (∀ k, y1 k ≤ y2 k) → thF j y1 ≤ thF j y2 := by
    intro j y1 y2 hle
    simp only [thF, Bool.le_iff_imp, decide_eq_true_eq]
    intro hlt
    exact lt_of_lt_of_le hlt (hR_mono _ _ _ _ (leftSet_sub n r y1) (leftSet_sub n r y2)
      (leftSet_mono hle) (rightSet_mono hle))
  obtain ⟨gs1, theta, hgs1, hnc1, hth1, heval1⟩ :=
    build_monotone_family (sz - 1) thF hthF_mono [] (goodGates_nil m)

  obtain ⟨d_dec, eqR, hgs2, hnc_dec, heqR_gw, heval_dec⟩ :=
    fold_decode b sz hsz1 le_rfl gs1 hgs1 theta hth1

  let GP : Fin sz → (Fin m → Bool) → Bool := fun s y =>
    @decide (∃ X0 ⊆ leftSet n r y, P X0 = some true ∧ R X0 ∅ = s.val) (Classical.propDecidable _)
  have hGP_mono : ∀ s, ∀ y1 y2 : Fin m → Bool, (∀ k, y1 k ≤ y2 k) → GP s y1 ≤ GP s y2 := by
    intro s y1 y2 hle
    simp only [GP, Bool.le_iff_imp, decide_eq_true_eq]
    rintro ⟨X0, hX0, hP0, hR0⟩
    exact ⟨X0, Finset.Subset.trans hX0 (leftSet_mono hle), hP0, hR0⟩
  obtain ⟨d_P, w_P, hgs3, hnc_P, hw_P, heval_P⟩ :=
    build_mux_output (gs1 ++ d_dec) hgs2 eqR heqR_gw GP hGP_mono

  let Go : Fin (r + 1) → Fin sz → (Fin m → Bool) → Bool := fun i s y =>
    @decide (∃ X0 ⊆ leftSet n r y, P X0 = some false ∧ i.val ≤ h X0 ∧
      Finset.range i.val ⊆ rightSet n r y ∧ R X0 (Finset.range i.val) = s.val) (Classical.propDecidable _)
  have hGo_mono : ∀ i s, ∀ y1 y2 : Fin m → Bool, (∀ k, y1 k ≤ y2 k) → Go i s y1 ≤ Go i s y2 := by
    intro i s y1 y2 hle
    simp only [Go, Bool.le_iff_imp, decide_eq_true_eq]
    rintro ⟨X0, hX0, hP0, hi0, hY0, hR0⟩
    exact ⟨X0, Finset.Subset.trans hX0 (leftSet_mono hle), hP0, hi0,
           Finset.Subset.trans hY0 (rightSet_mono hle), hR0⟩
  obtain ⟨d_o, o, hgs4, hnc_o, ho_gw, heval_o⟩ :=
    build_mux_family (gs1 ++ d_dec ++ d_P) hgs3 eqR (fun s => goodWire_mono (heqR_gw s)) Go hGo_mono
  set gs_all := gs1 ++ d_dec ++ d_P ++ d_o
  let D : Circuit := ⟨gs_all, w_P⟩
  have hnc_all : notCount D ≤ b := by
    rw [← gateNotCount_eq]
    change gateNotCount gs_all ≤ b
    simp only [gs_all, gateNotCount_append, hnc1, hnc_P, hnc_o]
    omega
  have hvalid : validC (n + r) D :=
    ⟨hgs4.1, hgs4.2, by change GoodWire m gs_all w_P; exact goodWire_mono hw_P⟩
  refine ⟨D, o, hvalid, hnc_all, fun i => ho_gw i, ?_⟩
  intro X hXn
  have heqR_eval : ∀ Y, Y ⊆ Finset.range r →
      ∀ s : Fin sz, (runGates (gs1 ++ d_dec) (inpVec n r X Y)).getD (eqR s) false =
        decide ((⟨R X Y, hR_lt X Y⟩ : Fin sz) = s) := by
    intro Y hYr s
    have hxlen := inpVec_length n r X Y
    have hx0 := inpVec_getD_c0 n r X Y
    have hx1 := inpVec_getD_c1 n r X Y
    refine heval_dec (inpVec n r X Y) hxlen hx0 hx1 ⟨R X Y, hR_lt X Y⟩ ?_ s
    intro j
    have h1 := heval1 (inpVec n r X Y) hxlen hx0 hx1 j
    simp only [List.nil_append] at h1
    rw [h1]
    dsimp only [thF]
    rw [leftSet_inpVec hXn, rightSet_inpVec hYr]
  constructor
  · intro v hPX
    change (runGates gs_all (inpVec n r X ∅)).getD w_P false = v
    rw [runGates_getD_head (gs1 ++ d_dec ++ d_P) d_o _ (by rw [inpVec_length]; exact hw_P)]
    rw [heval_P (inpVec n r X ∅) (inpVec_length n r X ∅) (inpVec_getD_c0 n r X ∅) (inpVec_getD_c1 n r X ∅)
        ⟨R X ∅, hR_lt X ∅⟩ (heqR_eval ∅ (Finset.empty_subset _))]
    dsimp only [GP]
    rw [leftSet_inpVec hXn]
    cases v
    · simp only [decide_eq_false_iff_not, not_exists]
      rintro X0 ⟨hX0X, hPX0, hRX0⟩
      have hX0n : X0 ⊆ Finset.range n := Finset.Subset.trans hX0X hXn
      rw [hR_zero X0 hX0n, hR_zero X hXn] at hRX0
      have hstr := decRank_strict hbnd hX0n hXn hX0X hPX0 hPX
      omega
    · simp only [decide_eq_true_eq]
      exact ⟨X, Finset.Subset.refl X, hPX, rfl⟩
  · intro hPX j hj i
    change (runGates gs_all (inpVec n r X (Finset.range j.val))).getD (o i) false = decide (i = j)
    have hYr : Finset.range j.val ⊆ Finset.range r := Finset.range_mono (le_trans hj (hr X hXn hPX))
    have hEq2 : ∀ s : Fin sz, (runGates (gs1 ++ d_dec ++ d_P) (inpVec n r X (Finset.range j.val))).getD (eqR s) false =
        decide ((⟨R X (Finset.range j.val), hR_lt X (Finset.range j.val)⟩ : Fin sz) = s) := by
      intro s
      rw [runGates_getD_head (gs1 ++ d_dec) d_P _ (by rw [inpVec_length]; exact heqR_gw s)]
      exact heqR_eval (Finset.range j.val) hYr s
    rw [heval_o (inpVec n r X (Finset.range j.val)) (inpVec_length n r _ _) (inpVec_getD_c0 n r _ _) (inpVec_getD_c1 n r _ _)
        ⟨R X (Finset.range j.val), hR_lt X (Finset.range j.val)⟩ hEq2 i]
    dsimp only [Go]
    rw [leftSet_inpVec hXn, rightSet_inpVec hYr]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨X0, hX0X, hPX0, hi0, hsub_ij, hRX0⟩
      have hX0n : X0 ⊆ Finset.range n := Finset.Subset.trans hX0X hXn
      have hij : i.val ≤ j.val := by
        by_contra hgt
        push Not at hgt
        have hmem : j.val ∈ Finset.range i.val := Finset.mem_range.mpr (by omega)
        have := Finset.mem_range.mp (hsub_ij hmem)
        omega
      rw [hR_false X0 hX0n hPX0 i.val hi0, hR_false X hXn hPX j.val hj] at hRX0
      have hle_dr := decRank_mono hbnd hX0n hXn hX0X
      exact Fin.ext (by omega)
    · rintro rfl
      exact ⟨X, Finset.Subset.refl X, hPX, hj, Finset.Subset.refl _, rfl⟩

lemma parity_pack_bound {a : Nat} {X : Finset Nat}
    (hXn : X ⊆ Finset.range (2 * 2 ^ a - 1)) {d : Nat}
    (hp : packF (fun Z => some (decide (Z.card % 2 = 0))) X d) :
    d ≤ 2 ^ a := by
  obtain ⟨U, V, hUV, hch⟩ := hp
  have hstep : ∀ i : Fin d, 2 * i.val + 1 ≤ (V i).card := by
    intro ⟨k, hk⟩
    induction k with
    | zero =>
      have hsub := (hUV ⟨0, hk⟩).1
      have hUe : (U ⟨0, hk⟩).card % 2 = 0 := by simpa using (hUV ⟨0, hk⟩).2.2.1
      have hVo : (V ⟨0, hk⟩).card % 2 ≠ 0 := by simpa using (hUV ⟨0, hk⟩).2.2.2
      have hle := Finset.card_le_card hsub
      dsimp only; omega
    | succ k ih =>
      have hk' : k < d := by omega
      have hprev := ih hk'
      have hVU := Finset.card_le_card (hch ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl)
      have hUV' := Finset.card_le_card (hUV ⟨k + 1, hk⟩).1
      have hVk_o : (V ⟨k, hk'⟩).card % 2 ≠ 0 := by simpa using (hUV ⟨k, hk'⟩).2.2.2
      have hU_e : (U ⟨k + 1, hk⟩).card % 2 = 0 := by simpa using (hUV ⟨k + 1, hk⟩).2.2.1
      have hV_o : (V ⟨k + 1, hk⟩).card % 2 ≠ 0 := by simpa using (hUV ⟨k + 1, hk⟩).2.2.2
      dsimp only at hprev ⊢; omega
  cases d with
  | zero => exact Nat.zero_le _
  | succ d' =>
    have h1 := hstep ⟨d', Nat.lt_succ_self d'⟩
    have h2 : (V ⟨d', Nat.lt_succ_self d'⟩).card ≤ X.card := Finset.card_le_card (hUV _).2.1
    have h3 : X.card ≤ 2 * 2 ^ a - 1 := by
      simpa [Finset.card_range] using Finset.card_le_card hXn
    have hpos : 1 ≤ 2 ^ a := Nat.two_pow_pos a
    dsimp only at h1; omega

lemma parity_lower_bound {a : Nat} :
    let q := 2 ^ a
    let n := 2 * q - 1
    let f := fun X : Finset Nat => decide (X.card % 2 = 0)
    ¬ ∃ S : Circuit, validC n S ∧ notCount S ≤ a ∧
      ∀ X ⊆ Finset.range n, S.eval (bitsOf n X ++ [false, true]) = f X := by
  dsimp only
  rintro ⟨S, ⟨hfit, hrb, hout⟩, hna, heval⟩
  set q := 2 ^ a
  set n := 2 * q - 1
  have hq1 : 1 ≤ q := Nat.two_pow_pos a
  let vec (k : Nat) : List Bool := bitsOf n (Finset.range k) ++ [false, true]
  have hvec_len : ∀ k, (vec k).length = n + 2 := fun k => by simp [vec, bitsOf]
  have hvec_mono : ∀ k1 k2, k1 ≤ k2 → ∀ j < n + 2, (vec k1).getD j false ≤ (vec k2).getD j false := by
    intro k1 k2 h12 j hj
    have h1 : vec k1 = inpVec n 0 (Finset.range k1) ∅ := by simp [vec, inpVec, bitsOf]
    have h2 : vec k2 = inpVec n 0 (Finset.range k2) ∅ := by simp [vec, inpVec, bitsOf]
    rw [h1, h2]
    exact inpVec_mono (Finset.range_mono h12) (Finset.Subset.refl ∅) j (by omega)
  have hval_step : ∀ i < q, i + 1 ≤ (runState S.gates (vec (2 * i + 1))).2 := by
    intro i
    induction i with
    | zero =>
      intro hi
      have h0 : (S.wires (vec 0)).getD S.output false = true := by
        simpa [vec, Circuit.eval] using heval (Finset.range 0) (Finset.range_mono (by omega))
      have h1 : (S.wires (vec 1)).getD S.output false = false := by
        simpa [vec, Circuit.eval] using heval (Finset.range 1) (Finset.range_mono (by omega))
      have hlt := markov_strict_drop hfit hrb (hvec_len 0) (hvec_len 1) (hvec_mono 0 1 (by omega)) hout h0 h1
      change 1 ≤ (runState S.gates (vec 1)).2
      omega
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hle := (markov_rank_mono S.gates hfit hrb (hvec_len (2 * i + 1)) (hvec_len (2 * (i + 1)))
        (hvec_mono (2 * i + 1) (2 * (i + 1)) (by omega))).1
      have heven : (S.wires (vec (2 * (i + 1)))).getD S.output false = true := by
        have h := heval (Finset.range (2 * (i + 1))) (Finset.range_mono (by omega))
        simp only [Finset.card_range] at h
        have hmod : 2 * (i + 1) % 2 = 0 := by omega
        simpa [vec, Circuit.eval, hmod] using h
      have hodd : (S.wires (vec (2 * (i + 1) + 1))).getD S.output false = false := by
        have h := heval (Finset.range (2 * (i + 1) + 1)) (Finset.range_mono (by omega))
        simp only [Finset.card_range] at h
        have hmod : ¬ ((2 * (i + 1) + 1) % 2 = 0) := by omega
        simpa [vec, Circuit.eval, hmod] using h
      have hlt := markov_strict_drop hfit hrb (hvec_len (2 * (i + 1))) (hvec_len (2 * (i + 1) + 1))
        (hvec_mono (2 * (i + 1)) (2 * (i + 1) + 1) (by omega)) hout heven hodd
      omega
  have h1 := hval_step (q - 1) (by omega)
  have h2 : (runState S.gates (vec (2 * (q - 1) + 1))).2 < 2 ^ gateNotCount S.gates :=
    runState_snd_lt S.gates _
  have h3 : 2 ^ gateNotCount S.gates ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) hna
  omega

end PEqualNP.Outside.L_lib_1431_aux

open PEqualNP.Outside.L_lib_1431_aux in
theorem PEqualNP.Outside.L_lib_1431 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let valid := fun (n : Nat) (D : PEqualNP.CircuitLowerBounds.Circuit) =>
  PEqualNP.MetaComplexity.FanInTwo D ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+2) D ∧ D.output < n+2+D.size
let bits := fun (r : Nat) (Y : Finset Nat) => List.ofFn (fun j : Fin r => decide (j.val ∈ Y))
let admits := fun (n r b : Nat) (P : Finset Nat → Option Bool) (h : Finset Nat → Nat) =>
  ∃ (D : PEqualNP.CircuitLowerBounds.Circuit) (o : Fin (r+1) → Nat), valid (n+r) D ∧
    PEqualNP.NotBracket.notCount D ≤ b ∧ (∀ j, o j < n+r+2+D.size) ∧
    ∀ X ⊆ Finset.range n,
      (∀ v, P X=some v → D.eval (bits n X ++ bits r ∅ ++ [false,true])=v) ∧
      (P X=some false → ∀ j : Fin (r+1), j.val ≤ h X →
        ∀ i, (D.wires (bits n X ++ bits r (Finset.range j.val) ++ [false,true])).getD (o i) false = decide (i=j))
let pack := fun (P : Finset Nat → Option Bool) (X : Finset Nat) (d : Nat) =>
  ∃ U V : Fin d → Finset Nat, (∀ i, U i ⊆ V i ∧ V i ⊆ X ∧ P (U i)=some true ∧ P (V i)=some false) ∧
    ∀ i j, i.val+1=j.val → V i ⊆ U j
(∀ (n r b : Nat) (P : Finset Nat → Option Bool) (h : Finset Nat → Nat),
  (∀ X ⊆ Finset.range n, P X=some false → h X ≤ r) →
  (admits n r b P h ↔ ∀ X ⊆ Finset.range n, P X=some false →
    ∀ d, pack P X d → d+h X < 2^b)) ∧
∀ (b a : Nat), a<b →
  let q := 2^a
  let n := 2*q-1
  let r := 2^b-q-1
  let f := fun X : Finset Nat => decide (X.card % 2 = 0)
  admits n r b (fun X => some (f X)) (fun _ => r) ∧
    ¬∃ S : PEqualNP.CircuitLowerBounds.Circuit, valid n S ∧ PEqualNP.NotBracket.notCount S ≤ a ∧
      ∀ X ⊆ Finset.range n, S.eval (bits n X ++ [false,true])=f X) := by
  dsimp only
  have hbits_eq : ∀ (r : Nat) (Y : Finset Nat),
      List.ofFn (fun j : Fin r => @decide (j.val ∈ Y) (Classical.propDecidable _)) = bitsOf r Y := by
    intro r Y; unfold bitsOf; exact congrArg List.ofFn (funext fun j => by congr 1)
  have hdec_fin : ∀ {r : Nat} (i j : Fin (r + 1)),
      @decide (i = j) (Classical.propDecidable _) = @decide (i = j) inferInstance := by
    intro r i j; congr 1
  have hdec_mod : ∀ (k : Nat),
      @decide (k % 2 = 0) (Classical.propDecidable _) = @decide (k % 2 = 0) inferInstance := by
    intro k; congr 1
  have hadm_iff : ∀ (n r b : Nat) (P : Finset Nat → Option Bool) (h : Finset Nat → Nat),
      (∃ (D : PEqualNP.CircuitLowerBounds.Circuit) (o : Fin (r + 1) → Nat),
        (PEqualNP.MetaComplexity.FanInTwo D ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (n + r + 2) D ∧ D.output < n + r + 2 + D.size) ∧
        PEqualNP.NotBracket.notCount D ≤ b ∧ (∀ j, o j < n + r + 2 + D.size) ∧
        ∀ X ⊆ Finset.range n,
          (∀ v, P X = some v → D.eval (List.ofFn (fun j : Fin n => @decide (j.val ∈ X) (Classical.propDecidable _)) ++
            List.ofFn (fun j : Fin r => @decide (j.val ∈ (∅ : Finset Nat)) (Classical.propDecidable _)) ++ [false, true]) = v) ∧
          (P X = some false → ∀ j : Fin (r + 1), j.val ≤ h X →
            ∀ i, (D.wires (List.ofFn (fun j : Fin n => @decide (j.val ∈ X) (Classical.propDecidable _)) ++
              List.ofFn (fun j_1 : Fin r => @decide (j_1.val ∈ Finset.range j.val) (Classical.propDecidable _)) ++ [false, true])).getD (o i) false =
                @decide (i = j) (Classical.propDecidable _))) ↔
      admitsF n r b P h := by
    intro n r b P h
    simp only [admitsF, validC, hbits_eq, hdec_fin]
  constructor
  · intro n r b P h hr
    rw [hadm_iff]
    exact ⟨forward_bound hr, backward_construct hr⟩
  · intro b a hab
    simp only [hdec_mod]
    constructor
    · rw [hadm_iff]
      apply backward_construct (fun _ _ _ => le_rfl)
      intro X hXn _ d hp
      have hd_le := parity_pack_bound hXn hp
      have hpow : 2 * 2 ^ a ≤ 2 ^ b := by
        calc 2 * 2 ^ a = 2 ^ (a + 1) := by rw [Nat.pow_succ]; omega
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hab
      have hq1 : 1 ≤ 2 ^ a := Nat.two_pow_pos a
      omega
    · simp only [hbits_eq]
      exact parity_lower_bound
