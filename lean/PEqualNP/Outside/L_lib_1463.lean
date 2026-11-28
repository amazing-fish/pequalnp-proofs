import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1463

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

noncomputable section Core
open Classical

private def validC (k : Nat) (D : Circuit) : Prop :=
  FanInTwo D ∧ NestedCover.ReadsBack (k + 2) D ∧ D.output < k + 2 + D.size

private def runC {k : Nat} (D : Circuit) (Y : Finset (Fin k)) : Bool :=
  (D.wires (List.ofFn (fun j : Fin k => decide (j ∈ Y)) ++ [false, true])).getD D.output false

private def delayC (k c e : Nat) (D : Circuit) : Nat :=
  let times := D.gates.foldl (fun (ts : List Nat) g =>
    let mx := g.inputs.foldl (fun v j => max v (ts.getD j 0)) 0
    ts ++ [if g.op = GateOp.not then ((g.inputs.head?.map (fun j => ts.getD j 0)).getD 0)
      else mx + (if g.op = GateOp.and then c else e)]) (List.replicate (k + 2) 0)
  times.getD D.output 0

private def occC {k : Nat} (J : Finset (Fin k)) (D : Circuit) : Nat × Nat :=
  let xs := List.ofFn (fun j : Fin k => ((if j ∈ J then 1 else 0, 0) : Nat × Nat)) ++ [(0, 0), (0, 0)]
  let ws := D.gates.foldl (fun (zs : List (Nat × Nat)) g =>
    let ab := g.inputs.foldl (fun (acc : Nat × Nat) j =>
      let z := zs.getD j (0, 0)
      (acc.1 + z.1, acc.2 + z.2)) (0, 0)
    let h := (g.inputs.head?.map (fun j => zs.getD j (0, 0))).getD (0, 0)
    zs ++ [if g.op = GateOp.not then (h.2, h.1) else ab]) xs
  ws.getD D.output (0, 0)

private inductive Form (k : Nat) where
  | const (b : Bool)
  | lit (j : Fin k) (pol : Bool)
  | and (a b : Form k)
  | or (a b : Form k)

private def Form.neg {k : Nat} : Form k → Form k
  | .const b => .const (!b)
  | .lit j pol => .lit j (!pol)
  | .and a b => .or a.neg b.neg
  | .or a b => .and a.neg b.neg

private def Form.dual {k : Nat} : Form k → Form k
  | .const b => .const (!b)
  | .lit j pol => .lit j pol
  | .and a b => .or a.dual b.dual
  | .or a b => .and a.dual b.dual

private def Form.eval {k : Nat} (F : Form k) (Y : Finset (Fin k)) : Bool :=
  match F with
  | .const b => b
  | .lit j pol => if pol then decide (j ∈ Y) else !decide (j ∈ Y)
  | .and a b => a.eval Y && b.eval Y
  | .or a b => a.eval Y || b.eval Y

private def Form.depth {k : Nat} : Form k → Nat
  | .const _ => 0
  | .lit _ _ => 0
  | .and a b => max a.depth b.depth + 1
  | .or a b => max a.depth b.depth + 1

private def Form.occ {k : Nat} : Form k → Nat × Nat
  | .const _ => (0, 0)
  | .lit _ pol => if pol then (1, 0) else (0, 1)
  | .and a b => (a.occ.1 + b.occ.1, a.occ.2 + b.occ.2)
  | .or a b => (a.occ.1 + b.occ.1, a.occ.2 + b.occ.2)

private def Form.vp {k : Nat} (Δ : Finset (Fin k)) : Form k → Nat
  | .const _ => 0
  | .lit j pol => if pol ∧ j ∈ Δ then 1 else 0
  | .and a b => a.vp Δ + b.vp Δ
  | .or a b => a.vp Δ + b.vp Δ

private def Form.posVars {k : Nat} : Form k → Finset (Fin k)
  | .const _ => ∅
  | .lit j pol => if pol then {j} else ∅
  | .and a b => a.posVars ∪ b.posVars
  | .or a b => a.posVars ∪ b.posVars

private def Form.PureMono {k : Nat} (Δ : Finset (Fin k)) : Form k → Prop
  | .const _ => True
  | .lit j pol => pol = true ∧ j ∈ Δ
  | .and a b => a.PureMono Δ ∧ b.PureMono Δ
  | .or a b => a.PureMono Δ ∧ b.PureMono Δ

private def Form.NoConst {k : Nat} : Form k → Prop
  | .const _ => False
  | .lit _ _ => True
  | .and a b => a.NoConst ∧ b.NoConst
  | .or a b => a.NoConst ∧ b.NoConst

private lemma Form.eval_neg {k : Nat} (F : Form k) (Y : Finset (Fin k)) :
    F.neg.eval Y = !(F.eval Y) := by
  induction F with
  | const b => rfl
  | lit j pol => cases pol <;> simp [Form.neg, Form.eval]
  | and a b iha ihb => simp [Form.neg, Form.eval, iha, ihb, Bool.not_and]
  | or a b iha ihb => simp [Form.neg, Form.eval, iha, ihb, Bool.not_or]

private lemma Form.depth_neg {k : Nat} (F : Form k) : F.neg.depth = F.depth := by
  induction F with
  | const _ => rfl
  | lit _ _ => rfl
  | and a b iha ihb => simp [Form.neg, Form.depth, iha, ihb]
  | or a b iha ihb => simp [Form.neg, Form.depth, iha, ihb]

private lemma Form.occ_neg {k : Nat} (F : Form k) : F.neg.occ = (F.occ.2, F.occ.1) := by
  induction F with
  | const _ => rfl
  | lit j pol => cases pol <;> rfl
  | and a b iha ihb => simp [Form.neg, Form.occ, iha, ihb]
  | or a b iha ihb => simp [Form.neg, Form.occ, iha, ihb]

private lemma Form.eval_dual {k : Nat} (F : Form k) (Y : Finset (Fin k)) :
    F.dual.eval Y = !(F.eval (Finset.univ \ Y)) := by
  induction F with
  | const b => rfl
  | lit j pol =>
    cases pol <;> simp only [Form.dual, Form.eval, ↓reduceIte, Bool.false_eq_true,
      Finset.mem_sdiff, Finset.mem_univ, true_and]
    · by_cases h : j ∈ Y <;> simp [h]
    · by_cases h : j ∈ Y <;> simp [h]
  | and a b iha ihb => simp [Form.dual, Form.eval, iha, ihb, Bool.not_and]
  | or a b iha ihb => simp [Form.dual, Form.eval, iha, ihb, Bool.not_or]

private lemma Form.occ_dual {k : Nat} (F : Form k) : F.dual.occ = F.occ := by
  induction F with
  | const _ => rfl
  | lit j pol => rfl
  | and a b iha ihb => simp [Form.dual, Form.occ, iha, ihb]
  | or a b iha ihb => simp [Form.dual, Form.occ, iha, ihb]

private lemma Form.posVars_dual {k : Nat} (F : Form k) : F.dual.posVars = F.posVars := by
  induction F with
  | const _ => rfl
  | lit j pol => rfl
  | and a b iha ihb => simp [Form.dual, Form.posVars, iha, ihb]
  | or a b iha ihb => simp [Form.dual, Form.posVars, iha, ihb]

private lemma Form.vp_dual {k : Nat} (Δ : Finset (Fin k)) (F : Form k) :
    F.dual.vp Δ = F.vp Δ := by
  induction F with
  | const _ => rfl
  | lit j pol => rfl
  | and a b iha ihb => simp [Form.dual, Form.vp, iha, ihb]
  | or a b iha ihb => simp [Form.dual, Form.vp, iha, ihb]

private lemma Form.occ_le_pow_depth {k : Nat} (F : Form k) :
    F.occ.1 + F.occ.2 ≤ 2 ^ F.depth := by
  induction F with
  | const _ => simp [Form.occ, Form.depth]
  | lit j pol => cases pol <;> simp [Form.occ, Form.depth]
  | and a b iha ihb =>
    simp only [Form.occ, Form.depth, Nat.pow_succ, Nat.mul_two]
    have h1 : 2 ^ a.depth ≤ 2 ^ max a.depth b.depth := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have h2 : 2 ^ b.depth ≤ 2 ^ max a.depth b.depth := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    omega
  | or a b iha ihb =>
    simp only [Form.occ, Form.depth, Nat.pow_succ, Nat.mul_two]
    have h1 : 2 ^ a.depth ≤ 2 ^ max a.depth b.depth := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have h2 : 2 ^ b.depth ≤ 2 ^ max a.depth b.depth := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    omega

private lemma Form.vp_le_occ1 {k : Nat} (Δ : Finset (Fin k)) (F : Form k) :
    F.vp Δ ≤ F.occ.1 := by
  induction F with
  | const _ => simp [Form.vp, Form.occ]
  | lit j pol =>
    cases pol <;> simp [Form.vp, Form.occ]
    split_ifs <;> omega
  | and a b iha ihb => simp [Form.vp, Form.occ]; omega
  | or a b iha ihb => simp [Form.vp, Form.occ]; omega

private lemma Form.posVars_card_le_occ1 {k : Nat} (F : Form k) :
    F.posVars.card ≤ F.occ.1 := by
  induction F with
  | const _ => simp [Form.posVars, Form.occ]
  | lit j pol => cases pol <;> simp [Form.posVars, Form.occ]
  | and a b iha ihb =>
    simp only [Form.posVars, Form.occ]
    exact (Finset.card_union_le _ _).trans (by omega)
  | or a b iha ihb =>
    simp only [Form.posVars, Form.occ]
    exact (Finset.card_union_le _ _).trans (by omega)

private lemma Form.pureMono_of_vp_eq {k : Nat} {Δ : Finset (Fin k)} {F : Form k}
    (h : F.vp Δ = F.occ.1 + F.occ.2) : F.PureMono Δ := by
  induction F with
  | const _ => trivial
  | lit j pol =>
    cases pol
    · simp [Form.vp, Form.occ] at h
    · simp only [Form.vp, Form.occ, true_and, ↓reduceIte, Nat.add_zero] at h
      by_cases hj : j ∈ Δ
      · exact ⟨rfl, hj⟩
      · simp [hj] at h
  | and a b iha ihb =>
    simp only [Form.vp, Form.occ] at h
    have ha := a.vp_le_occ1 Δ
    have hb := b.vp_le_occ1 Δ
    exact ⟨iha (by omega), ihb (by omega)⟩
  | or a b iha ihb =>
    simp only [Form.vp, Form.occ] at h
    have ha := a.vp_le_occ1 Δ
    have hb := b.vp_le_occ1 Δ
    exact ⟨iha (by omega), ihb (by omega)⟩

private lemma Form.posVars_subset_of_pureMono {k : Nat} {Δ : Finset (Fin k)} {F : Form k}
    (h : F.PureMono Δ) : F.posVars ⊆ Δ := by
  induction F with
  | const _ => exact Finset.empty_subset _
  | lit j pol =>
    obtain ⟨rfl, hj⟩ := h
    simpa [Form.posVars] using hj
  | and a b iha ihb => exact Finset.union_subset (iha h.1) (ihb h.2)
  | or a b iha ihb => exact Finset.union_subset (iha h.1) (ihb h.2)

private def unfoldGate {k : Nat} (fs : List (Form k)) (g : Gate) : Form k :=
  match g.op with
  | .not =>
    match g.inputs with
    | [] => .const true
    | i :: _ => (fs.getD i (.const false)).neg
  | .and =>
    match g.inputs with
    | [] => .const true
    | [i] => fs.getD i (.const false)
    | i :: j :: _ => .and (fs.getD i (.const false)) (fs.getD j (.const false))
  | .or =>
    match g.inputs with
    | [] => .const false
    | [i] => fs.getD i (.const false)
    | i :: j :: _ => .or (fs.getD i (.const false)) (fs.getD j (.const false))
  | _ => .const false

private lemma getD_append_eq {α : Type*} (xs : List α) (x d : α) (w : Nat) :
    (xs ++ [x]).getD w d = if w < xs.length then xs.getD w d else if w = xs.length then x else d := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases h1 : w < xs.length
  · rw [if_pos h1, List.getElem?_append_left h1]
  · rw [if_neg h1]
    by_cases h2 : w = xs.length
    · subst h2; simp
    · rw [if_neg h2, List.getElem?_append_right (by omega)]
      have : w - xs.length ≥ 1 := by omega
      cases hsub : w - xs.length with
      | zero => omega
      | succ m => simp

private lemma unfold_circuit {k : Nat} (D : Circuit) (hF : FanInTwo D) :
    ∃ F : Form k,
      (∀ Y : Finset (Fin k), F.eval Y = runC D Y) ∧
      F.depth ≤ delayC k 1 1 D ∧
      F.occ = occC (Finset.univ : Finset (Fin k)) D := by
  let fs0 : List (Form k) := List.ofFn (fun j : Fin k => Form.lit j true) ++ [.const false, .const true]
  let ts0 : List Nat := List.replicate (k + 2) 0
  let zs0 : List (Nat × Nat) :=
    List.ofFn (fun j : Fin k => ((if j ∈ (Finset.univ : Finset (Fin k)) then 1 else 0, 0) : Nat × Nat)) ++
      [(0, 0), (0, 0)]
  let bs0 (Y : Finset (Fin k)) : List Bool :=
    List.ofFn (fun j : Fin k => decide (j ∈ Y)) ++ [false, true]
  let stepF := fun (fs : List (Form k)) (g : Gate) => fs ++ [unfoldGate fs g]
  let stepT := fun (ts : List Nat) (g : Gate) =>
    let mx := g.inputs.foldl (fun v j => max v (ts.getD j 0)) 0
    ts ++ [if g.op = GateOp.not then ((g.inputs.head?.map (fun j => ts.getD j 0)).getD 0)
      else mx + (if g.op = GateOp.and then 1 else 1)]
  let stepZ := fun (zs : List (Nat × Nat)) (g : Gate) =>
    let ab := g.inputs.foldl (fun (acc : Nat × Nat) j =>
      let z := zs.getD j (0, 0)
      (acc.1 + z.1, acc.2 + z.2)) (0, 0)
    let h := (g.inputs.head?.map (fun j => zs.getD j (0, 0))).getD (0, 0)
    zs ++ [if g.op = GateOp.not then (h.2, h.1) else ab]
  let stepB := fun (w : List Bool) (g : Gate) =>
    w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
  have hinv : ∀ (gs : List Gate)
      (fs : List (Form k)) (ts : List Nat) (zs : List (Nat × Nat))
      (bs : Finset (Fin k) → List Bool),
      (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
      fs.length = ts.length → fs.length = zs.length → (∀ Y, fs.length = (bs Y).length) →
      (∀ Y w, (fs.getD w (.const false)).eval Y = (bs Y).getD w false) →
      (∀ w, (fs.getD w (.const false)).depth ≤ ts.getD w 0) →
      (∀ w, (fs.getD w (.const false)).occ = zs.getD w (0, 0)) →
      let fs' := gs.foldl stepF fs
      let ts' := gs.foldl stepT ts
      let zs' := gs.foldl stepZ zs
      (∀ Y w, (fs'.getD w (.const false)).eval Y = ((gs.foldl stepB (bs Y)).getD w false)) ∧
      (∀ w, (fs'.getD w (.const false)).depth ≤ ts'.getD w 0) ∧
      (∀ w, (fs'.getD w (.const false)).occ = zs'.getD w (0, 0)) := by
    intro gs
    induction gs with
    | nil =>
      intro fs ts zs bs _ _ _ _ hev hdp hoc
      exact ⟨hev, hdp, hoc⟩
    | cons g gs ih =>
      intro fs ts zs bs hgs hlt hlz hlb hev hdp hoc
      have hg := hgs g List.mem_cons_self
      have hgs' : ∀ g' ∈ gs, g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2 :=
        fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
      have hlen_t : (stepF fs g).length = (stepT ts g).length := by simp [stepF, stepT, hlt]
      have hlen_z : (stepF fs g).length = (stepZ zs g).length := by simp [stepF, stepZ, hlz]
      have hlen_b : ∀ Y, (stepF fs g).length = (stepB (bs Y) g).length := fun Y => by simp [stepF, stepB, hlb Y]
      have hev_g : ∀ Y, (unfoldGate fs g).eval Y = g.op.eval (g.inputs.map fun i => (bs Y).getD i false) := by
        intro Y
        obtain ⟨hop, hlen⟩ := hg
        rcases g with ⟨op, ins⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
        rcases hop with rfl | rfl | rfl
        · match ins with
          | [] => rfl
          | [i] =>
            simp only [unfoldGate, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true]
            exact hev Y i
          | [i, j] =>
            simp only [unfoldGate, GateOp.eval, Form.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true]
            rw [hev Y i, hev Y j]
          | _ :: _ :: _ :: _ => simp at hlen
        · match ins with
          | [] => rfl
          | [i] =>
            simp only [unfoldGate, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false]
            exact hev Y i
          | [i, j] =>
            simp only [unfoldGate, GateOp.eval, Form.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false]
            rw [hev Y i, hev Y j]
          | _ :: _ :: _ :: _ => simp at hlen
        · match ins with
          | [] => rfl
          | i :: _ =>
            simp only [unfoldGate, GateOp.eval, Form.eval_neg, List.map_cons, List.headD_cons]
            rw [hev Y i]
      have hdp_g : (unfoldGate fs g).depth ≤
          (if g.op = GateOp.not then ((g.inputs.head?.map (fun j => ts.getD j 0)).getD 0)
            else g.inputs.foldl (fun v j => max v (ts.getD j 0)) 0 + (if g.op = GateOp.and then 1 else 1)) := by
        obtain ⟨hop, hlen⟩ := hg
        rcases g with ⟨op, ins⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
        rcases hop with rfl | rfl | rfl
        · match ins with
          | [] => simp [unfoldGate, Form.depth]
          | [i] =>
            simp only [unfoldGate, reduceCtorEq, ↓reduceIte, List.foldl_cons, List.foldl_nil]
            have := hdp i; omega
          | [i, j] =>
            simp only [unfoldGate, Form.depth, reduceCtorEq, ↓reduceIte, List.foldl_cons, List.foldl_nil]
            have hi := hdp i; have hj := hdp j; omega
          | _ :: _ :: _ :: _ => simp at hlen
        · match ins with
          | [] => simp [unfoldGate, Form.depth]
          | [i] =>
            simp only [unfoldGate, reduceCtorEq, ↓reduceIte, List.foldl_cons, List.foldl_nil]
            have := hdp i; omega
          | [i, j] =>
            simp only [unfoldGate, Form.depth, reduceCtorEq, ↓reduceIte, List.foldl_cons, List.foldl_nil]
            have hi := hdp i; have hj := hdp j; omega
          | _ :: _ :: _ :: _ => simp at hlen
        · match ins with
          | [] => simp [unfoldGate, Form.depth]
          | i :: _ =>
            simp only [unfoldGate, Form.depth_neg, ↓reduceIte, List.head?_cons, Option.map_some, Option.getD_some]
            exact hdp i
      have hoc_g : (unfoldGate fs g).occ =
          (if g.op = GateOp.not then
            let h := (g.inputs.head?.map (fun j => zs.getD j (0, 0))).getD (0, 0)
            (h.2, h.1)
          else g.inputs.foldl (fun (acc : Nat × Nat) j =>
            let z := zs.getD j (0, 0); (acc.1 + z.1, acc.2 + z.2)) (0, 0)) := by
        obtain ⟨hop, hlen⟩ := hg
        rcases g with ⟨op, ins⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
        rcases hop with rfl | rfl | rfl
        · match ins with
          | [] => simp [unfoldGate, Form.occ]
          | [i] =>
            simp only [unfoldGate, reduceCtorEq, ↓reduceIte, List.foldl_cons, List.foldl_nil, Nat.zero_add]
            rw [hoc i]
          | [i, j] =>
            simp only [unfoldGate, Form.occ, reduceCtorEq, ↓reduceIte, List.foldl_cons, List.foldl_nil, Nat.zero_add]
            rw [hoc i, hoc j]
          | _ :: _ :: _ :: _ => simp at hlen
        · match ins with
          | [] => simp [unfoldGate, Form.occ]
          | [i] =>
            simp only [unfoldGate, reduceCtorEq, ↓reduceIte, List.foldl_cons, List.foldl_nil, Nat.zero_add]
            rw [hoc i]
          | [i, j] =>
            simp only [unfoldGate, Form.occ, reduceCtorEq, ↓reduceIte, List.foldl_cons, List.foldl_nil, Nat.zero_add]
            rw [hoc i, hoc j]
          | _ :: _ :: _ :: _ => simp at hlen
        · match ins with
          | [] => simp [unfoldGate, Form.occ]
          | i :: _ =>
            simp only [unfoldGate, Form.occ_neg, ↓reduceIte, List.head?_cons, Option.map_some, Option.getD_some]
            rw [hoc i]
      apply ih (stepF fs g) (stepT ts g) (stepZ zs g) (fun Y => stepB (bs Y) g) hgs' hlen_t hlen_z hlen_b
      · intro Y w
        simp only [stepF, stepB, getD_append_eq, ← hlb Y]
        by_cases h1 : w < fs.length
        · rw [if_pos h1, if_pos h1]; exact hev Y w
        · rw [if_neg h1, if_neg h1]
          by_cases h2 : w = fs.length
          · rw [if_pos h2, if_pos h2]; exact hev_g Y
          · rw [if_neg h2, if_neg h2]; rfl
      · intro w
        simp only [stepF, stepT, getD_append_eq, ← hlt]
        by_cases h1 : w < fs.length
        · rw [if_pos h1, if_pos h1]; exact hdp w
        · rw [if_neg h1, if_neg h1]
          by_cases h2 : w = fs.length
          · rw [if_pos h2, if_pos h2]; exact hdp_g
          · rw [if_neg h2, if_neg h2]; simp [Form.depth]
      · intro w
        simp only [stepF, stepZ, getD_append_eq, ← hlz]
        by_cases h1 : w < fs.length
        · rw [if_pos h1, if_pos h1]; exact hoc w
        · rw [if_neg h1, if_neg h1]
          by_cases h2 : w = fs.length
          · rw [if_pos h2, if_pos h2]; exact hoc_g
          · rw [if_neg h2, if_neg h2]; rfl
  have hlen0_t : fs0.length = ts0.length := by simp [fs0, ts0]
  have hlen0_z : fs0.length = zs0.length := by simp [fs0, zs0]
  have hlen0_b : ∀ Y, fs0.length = (bs0 Y).length := fun Y => by simp [fs0, bs0]
  have hev0 : ∀ Y w, (fs0.getD w (.const false)).eval Y = (bs0 Y).getD w false := by
    intro Y w
    simp only [fs0, bs0, List.getD_eq_getElem?_getD]
    by_cases hw : w < k
    · rw [List.getElem?_append_left (by simp [hw]), List.getElem?_append_left (by simp [hw])]
      simp [hw, Form.eval]
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega)]
      simp only [List.length_ofFn]
      match w - k with
      | 0 => simp [Form.eval]
      | 1 => simp [Form.eval]
      | m + 2 => simp [Form.eval]
  have hdp0 : ∀ w, (fs0.getD w (.const false)).depth ≤ ts0.getD w 0 := by
    intro w
    simp only [fs0, ts0, List.getD_eq_getElem?_getD]
    by_cases hw : w < k
    · rw [List.getElem?_append_left (by simp [hw])]
      simp [hw, Form.depth]
    · rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_ofFn]
      match w - k with
      | 0 => simp [Form.depth]
      | 1 => simp [Form.depth]
      | m + 2 => simp [Form.depth]
  have hoc0 : ∀ w, (fs0.getD w (.const false)).occ = zs0.getD w (0, 0) := by
    intro w
    simp only [fs0, zs0, List.getD_eq_getElem?_getD]
    by_cases hw : w < k
    · rw [List.getElem?_append_left (by simp [hw]), List.getElem?_append_left (by simp [hw])]
      simp [hw, Form.occ]
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega)]
      simp only [List.length_ofFn]
      match w - k with
      | 0 => simp [Form.occ]
      | 1 => simp [Form.occ]
      | m + 2 => simp [Form.occ]
  obtain ⟨hev, hdp, hoc⟩ := hinv D.gates fs0 ts0 zs0 bs0 hF hlen0_t hlen0_z hlen0_b hev0 hdp0 hoc0
  refine ⟨(D.gates.foldl stepF fs0).getD D.output (.const false), ?_, ?_, ?_⟩
  · intro Y; exact hev Y D.output
  · exact hdp D.output
  · exact hoc D.output

private def Sep {k : Nat} (A₀ : Finset (Fin k)) (F : Form k)
    (U V : Set (Finset (Fin k))) : Prop :=
  (∀ x ∈ U, F.eval (A₀ ∪ x) = false) ∧ (∀ y ∈ V, F.eval (A₀ ∪ y) = true)

private def SingSet {k : Nat} (Δ : Finset (Fin k)) (U : Set (Finset (Fin k))) : Finset (Fin k) :=
  Δ.filter (fun j => ({j} : Finset (Fin k)) ∈ U)

private def OnlySing {k : Nat} (Δ : Finset (Fin k)) (U : Set (Finset (Fin k))) : Prop :=
  ∀ x ∈ U, ∃ j ∈ Δ, x = {j}

private def ZeroOrSing {k : Nat} (Δ : Finset (Fin k)) (U : Set (Finset (Fin k))) : Prop :=
  ∀ x ∈ U, x = ∅ ∨ ∃ j ∈ Δ, x = {j}

private lemma mem_singSet {k : Nat} {Δ : Finset (Fin k)} {U : Set (Finset (Fin k))} {j : Fin k} :
    j ∈ SingSet Δ U ↔ j ∈ Δ ∧ ({j} : Finset (Fin k)) ∈ U := by
  simp [SingSet]

private lemma eval_lit_shift {k : Nat} {A₀ Δ : Finset (Fin k)} (hdis : Disjoint A₀ Δ)
    {j : Fin k} (hj : j ∈ Δ) {X : Finset (Fin k)} (hX : X ⊆ Δ) :
    (j ∈ A₀ ∪ X) ↔ (j ∈ X) := by
  simp only [Finset.mem_union, or_iff_right_iff_imp]
  intro hA
  exact (Finset.disjoint_left.mp hdis hA hj).elim

private lemma eval_lit_outside {k : Nat} {A₀ Δ : Finset (Fin k)}
    {j : Fin k} (hj : j ∉ Δ) {X : Finset (Fin k)} (hX : X ⊆ Δ) :
    (j ∈ A₀ ∪ X) ↔ (j ∈ A₀) := by
  simp only [Finset.mem_union, or_iff_left_iff_imp]
  intro h
  exact (hj (hX h)).elim

private lemma scalar_no0 {k : Nat} {A₀ Δ : Finset (Fin k)} (hdis : Disjoint A₀ Δ)
    (F : Form k) :
    ∀ (U V : Set (Finset (Fin k))),
      OnlySing Δ U → (∀ y ∈ V, y ⊆ Δ) → Sep A₀ F U V →
      ∃ K : Finset (Fin k), K ⊆ F.posVars ∩ Δ ∧ K.card ≤ F.vp Δ ∧
        ∀ y ∈ V, (y ∩ K).Nonempty ∨ Disjoint y (SingSet Δ U) := by
  induction F with
  | const b =>
    intro U V _ _ ⟨hU, hV⟩
    refine ⟨∅, Finset.empty_subset _, Nat.zero_le _, ?_⟩
    cases b
    · intro y hy; have := hV y hy; simp [Form.eval] at this
    · intro y _
      right
      rw [Finset.disjoint_right]
      intro j hj
      have hjU := (mem_singSet.mp hj).2
      have := hU {j} hjU
      simp [Form.eval] at this
  | lit j pol =>
    intro U V hUonly hVsub ⟨hU, hV⟩
    by_cases hjΔ : j ∈ Δ
    · cases pol
      ·
        refine ⟨∅, Finset.empty_subset _, Nat.zero_le _, ?_⟩
        intro y hy
        right
        rw [Finset.disjoint_right]
        intro i hi
        obtain ⟨hiΔ, hiU⟩ := mem_singSet.mp hi
        have h1 := hU {i} hiU
        simp only [Form.eval, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_false',
          decide_eq_true_eq, eval_lit_shift hdis hjΔ (Finset.singleton_subset_iff.mpr hiΔ),
          Finset.mem_singleton] at h1
        subst h1
        have h2 := hV y hy
        simp only [Form.eval, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true',
          decide_eq_false_iff_not, eval_lit_shift hdis hjΔ (hVsub y hy)] at h2
        exact h2
      ·
        refine ⟨{j}, ?_, ?_, ?_⟩
        · intro x hx; simp only [Finset.mem_singleton] at hx; subst hx
          simp [Form.posVars, hjΔ]
        · simp [Form.vp, hjΔ]
        · intro y hy
          left
          refine ⟨j, Finset.mem_inter.mpr ⟨?_, Finset.mem_singleton_self j⟩⟩
          have h2 := hV y hy
          simp only [Form.eval, ↓reduceIte, decide_eq_true_eq,
            eval_lit_shift hdis hjΔ (hVsub y hy)] at h2
          exact h2
    ·
      refine ⟨∅, Finset.empty_subset _, Nat.zero_le _, ?_⟩
      intro y hy
      right
      rw [Finset.disjoint_right]
      intro i hi
      obtain ⟨hiΔ, hiU⟩ := mem_singSet.mp hi
      have h1 := hU {i} hiU
      have h2 := hV y hy
      cases pol
      · simp only [Form.eval, Bool.false_eq_true, ↓reduceIte,
          eval_lit_outside hjΔ (Finset.singleton_subset_iff.mpr hiΔ)] at h1
        simp only [Form.eval, Bool.false_eq_true, ↓reduceIte,
          eval_lit_outside hjΔ (hVsub y hy)] at h2
        rw [h1] at h2; cases h2
      · simp only [Form.eval, ↓reduceIte,
          eval_lit_outside hjΔ (Finset.singleton_subset_iff.mpr hiΔ)] at h1
        simp only [Form.eval, ↓reduceIte,
          eval_lit_outside hjΔ (hVsub y hy)] at h2
        rw [h1] at h2; cases h2
  | or a b iha ihb =>
    intro U V hUonly hVsub ⟨hU, hV⟩
    have hUa : ∀ x ∈ U, a.eval (A₀ ∪ x) = false := fun x hx => by
      have := hU x hx; simp [Form.eval] at this; exact this.1
    have hUb : ∀ x ∈ U, b.eval (A₀ ∪ x) = false := fun x hx => by
      have := hU x hx; simp [Form.eval] at this; exact this.2
    let Va : Set (Finset (Fin k)) := {y | y ∈ V ∧ a.eval (A₀ ∪ y) = true}
    let Vb : Set (Finset (Fin k)) := {y | y ∈ V ∧ b.eval (A₀ ∪ y) = true}
    obtain ⟨Ka, hKasub, hKacard, hKacov⟩ := iha U Va hUonly (fun y hy => hVsub y hy.1) ⟨hUa, fun y hy => hy.2⟩
    obtain ⟨Kb, hKbsub, hKbcard, hKbcov⟩ := ihb U Vb hUonly (fun y hy => hVsub y hy.1) ⟨hUb, fun y hy => hy.2⟩
    refine ⟨Ka ∪ Kb, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · have := hKasub h; simp [Form.posVars] at this ⊢; exact ⟨Or.inl this.1, this.2⟩
      · have := hKbsub h; simp [Form.posVars] at this ⊢; exact ⟨Or.inr this.1, this.2⟩
    · simp only [Form.vp]; exact (Finset.card_union_le _ _).trans (by omega)
    · intro y hy
      have hyab := hV y hy
      simp only [Form.eval, Bool.or_eq_true] at hyab
      rcases hyab with ha | hb
      · rcases hKacov y ⟨hy, ha⟩ with ⟨w, hw⟩ | hd
        · left; refine ⟨w, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,
            Finset.mem_union_left _ (Finset.mem_inter.mp hw).2⟩⟩
        · exact Or.inr hd
      · rcases hKbcov y ⟨hy, hb⟩ with ⟨w, hw⟩ | hd
        · left; refine ⟨w, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,
            Finset.mem_union_right _ (Finset.mem_inter.mp hw).2⟩⟩
        · exact Or.inr hd
  | and a b iha ihb =>
    intro U V hUonly hVsub ⟨hU, hV⟩
    have hVa : ∀ y ∈ V, a.eval (A₀ ∪ y) = true := fun y hy => by
      have := hV y hy; simp [Form.eval] at this; exact this.1
    have hVb : ∀ y ∈ V, b.eval (A₀ ∪ y) = true := fun y hy => by
      have := hV y hy; simp [Form.eval] at this; exact this.2
    let Ua : Set (Finset (Fin k)) := {x | x ∈ U ∧ a.eval (A₀ ∪ x) = false}
    let Ub : Set (Finset (Fin k)) := {x | x ∈ U ∧ b.eval (A₀ ∪ x) = false}
    obtain ⟨Ka, hKasub, hKacard, hKacov⟩ := iha Ua V (fun x hx => hUonly x hx.1) hVsub ⟨fun x hx => hx.2, hVa⟩
    obtain ⟨Kb, hKbsub, hKbcard, hKbcov⟩ := ihb Ub V (fun x hx => hUonly x hx.1) hVsub ⟨fun x hx => hx.2, hVb⟩
    refine ⟨Ka ∪ Kb, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · have := hKasub h; simp [Form.posVars] at this ⊢; exact ⟨Or.inl this.1, this.2⟩
      · have := hKbsub h; simp [Form.posVars] at this ⊢; exact ⟨Or.inr this.1, this.2⟩
    · simp only [Form.vp]; exact (Finset.card_union_le _ _).trans (by omega)
    · intro y hy
      rcases hKacov y hy with ⟨w, hw⟩ | hda
      · left; refine ⟨w, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,
          Finset.mem_union_left _ (Finset.mem_inter.mp hw).2⟩⟩
      · rcases hKbcov y hy with ⟨w, hw⟩ | hdb
        · left; refine ⟨w, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,
            Finset.mem_union_right _ (Finset.mem_inter.mp hw).2⟩⟩
        · right
          rw [Finset.disjoint_right]
          intro j hj
          obtain ⟨hjΔ, hjU⟩ := mem_singSet.mp hj
          have hjab := hU {j} hjU
          simp only [Form.eval, Bool.and_eq_false_iff] at hjab
          rcases hjab with hja | hjb
          · exact Finset.disjoint_right.mp hda (mem_singSet.mpr ⟨hjΔ, hjU, hja⟩)
          · exact Finset.disjoint_right.mp hdb (mem_singSet.mpr ⟨hjΔ, hjU, hjb⟩)

private lemma scalar_p2 {k : Nat} {A₀ Δ : Finset (Fin k)} (hdis : Disjoint A₀ Δ)
    (F : Form k) :
    ∀ (U V : Set (Finset (Fin k))),
      ZeroOrSing Δ U → (∅ : Finset (Fin k)) ∈ U → (∀ y ∈ V, y ⊆ Δ) → Sep A₀ F U V →
      ∃ K : Finset (Fin k), K ⊆ F.posVars ∩ Δ ∧
        (∀ y ∈ V, (y ∩ K).Nonempty) ∧
        K.card + (K ∩ SingSet Δ U).card ≤ F.vp Δ := by
  induction F with
  | const b =>
    intro U V _ h0 _ ⟨hU, hV⟩
    refine ⟨∅, Finset.empty_subset _, ?_, Nat.zero_le _⟩
    cases b
    · intro y hy; have := hV y hy; simp [Form.eval] at this
    · have := hU ∅ h0; simp [Form.eval] at this
  | lit j pol =>
    intro U V _ h0 hVsub ⟨hU, hV⟩
    by_cases hjΔ : j ∈ Δ
    · cases pol
      ·
        have h1 := hU ∅ h0
        simp only [Form.eval, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_false',
          decide_eq_true_eq, eval_lit_shift hdis hjΔ (Finset.empty_subset _),
          Finset.notMem_empty] at h1
      ·
        have hjnot : j ∉ SingSet Δ U := by
          intro hjS
          have h1 := hU {j} (mem_singSet.mp hjS).2
          simp only [Form.eval, ↓reduceIte, decide_eq_false_iff_not,
            eval_lit_shift hdis hjΔ (Finset.singleton_subset_iff.mpr hjΔ),
            Finset.mem_singleton, not_true_eq_false] at h1
        refine ⟨{j}, ?_, ?_, ?_⟩
        · intro x hx; simp only [Finset.mem_singleton] at hx; subst hx
          simp [Form.posVars, hjΔ]
        · intro y hy
          refine ⟨j, Finset.mem_inter.mpr ⟨?_, Finset.mem_singleton_self j⟩⟩
          have h2 := hV y hy
          simp only [Form.eval, ↓reduceIte, decide_eq_true_eq,
            eval_lit_shift hdis hjΔ (hVsub y hy)] at h2
          exact h2
        · have hinter : ({j} : Finset (Fin k)) ∩ SingSet Δ U = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro x hx
            rw [Finset.mem_inter, Finset.mem_singleton] at hx
            exact hjnot (hx.1 ▸ hx.2)
          rw [hinter]; simp [Form.vp, hjΔ]
    ·
      refine ⟨∅, Finset.empty_subset _, ?_, Nat.zero_le _⟩
      intro y hy
      have h1 := hU ∅ h0
      have h2 := hV y hy
      cases pol
      · simp only [Form.eval, Bool.false_eq_true, ↓reduceIte,
          eval_lit_outside hjΔ (Finset.empty_subset _)] at h1
        simp only [Form.eval, Bool.false_eq_true, ↓reduceIte,
          eval_lit_outside hjΔ (hVsub y hy)] at h2
        rw [h1] at h2; cases h2
      · simp only [Form.eval, ↓reduceIte,
          eval_lit_outside hjΔ (Finset.empty_subset _)] at h1
        simp only [Form.eval, ↓reduceIte,
          eval_lit_outside hjΔ (hVsub y hy)] at h2
        rw [h1] at h2; cases h2
  | or a b iha ihb =>
    intro U V hUzs h0 hVsub ⟨hU, hV⟩
    have hUa : ∀ x ∈ U, a.eval (A₀ ∪ x) = false := fun x hx => by
      have := hU x hx; simp [Form.eval] at this; exact this.1
    have hUb : ∀ x ∈ U, b.eval (A₀ ∪ x) = false := fun x hx => by
      have := hU x hx; simp [Form.eval] at this; exact this.2
    let Va : Set (Finset (Fin k)) := {y | y ∈ V ∧ a.eval (A₀ ∪ y) = true}
    let Vb : Set (Finset (Fin k)) := {y | y ∈ V ∧ b.eval (A₀ ∪ y) = true}
    obtain ⟨Ka, hKasub, hKacov, hKacard⟩ := iha U Va hUzs h0 (fun y hy => hVsub y hy.1) ⟨hUa, fun y hy => hy.2⟩
    obtain ⟨Kb, hKbsub, hKbcov, hKbcard⟩ := ihb U Vb hUzs h0 (fun y hy => hVsub y hy.1) ⟨hUb, fun y hy => hy.2⟩
    refine ⟨Ka ∪ Kb, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · have := hKasub h; simp [Form.posVars] at this ⊢; exact ⟨Or.inl this.1, this.2⟩
      · have := hKbsub h; simp [Form.posVars] at this ⊢; exact ⟨Or.inr this.1, this.2⟩
    · intro y hy
      have hyab := hV y hy
      simp only [Form.eval, Bool.or_eq_true] at hyab
      rcases hyab with ha | hb
      · obtain ⟨w, hw⟩ := hKacov y ⟨hy, ha⟩
        exact ⟨w, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,
          Finset.mem_union_left _ (Finset.mem_inter.mp hw).2⟩⟩
      · obtain ⟨w, hw⟩ := hKbcov y ⟨hy, hb⟩
        exact ⟨w, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,
          Finset.mem_union_right _ (Finset.mem_inter.mp hw).2⟩⟩
    · have h1 : (Ka ∪ Kb).card ≤ Ka.card + Kb.card := Finset.card_union_le _ _
      have h2 : ((Ka ∪ Kb) ∩ SingSet Δ U).card ≤ (Ka ∩ SingSet Δ U).card + (Kb ∩ SingSet Δ U).card := by
        rw [Finset.union_inter_distrib_right]; exact Finset.card_union_le _ _
      simp only [Form.vp]; omega
  | and a b iha ihb =>
    intro U V hUzs h0 hVsub ⟨hU, hV⟩
    have hVa : ∀ y ∈ V, a.eval (A₀ ∪ y) = true := fun y hy => by
      have := hV y hy; simp [Form.eval] at this; exact this.1
    have hVb : ∀ y ∈ V, b.eval (A₀ ∪ y) = true := fun y hy => by
      have := hV y hy; simp [Form.eval] at this; exact this.2
    let Ua : Set (Finset (Fin k)) := {x | x ∈ U ∧ a.eval (A₀ ∪ x) = false}
    let Ub : Set (Finset (Fin k)) := {x | x ∈ U ∧ b.eval (A₀ ∪ x) = false}
    have hSub : SingSet Δ U ⊆ SingSet Δ Ua ∪ SingSet Δ Ub := by
      intro j hj
      obtain ⟨hjΔ, hjU⟩ := mem_singSet.mp hj
      have hjab := hU {j} hjU
      simp only [Form.eval, Bool.and_eq_false_iff] at hjab
      rcases hjab with hja | hjb
      · exact Finset.mem_union_left _ (mem_singSet.mpr ⟨hjΔ, hjU, hja⟩)
      · exact Finset.mem_union_right _ (mem_singSet.mpr ⟨hjΔ, hjU, hjb⟩)

    have hmix : ∀ {f1 f2 : Form k} {U1 U2 : Set (Finset (Fin k))},
        (∃ K1 : Finset (Fin k), K1 ⊆ f1.posVars ∩ Δ ∧
          (∀ y ∈ V, (y ∩ K1).Nonempty) ∧
          K1.card + (K1 ∩ SingSet Δ U1).card ≤ f1.vp Δ) →
        (∃ K2 : Finset (Fin k), K2 ⊆ f2.posVars ∩ Δ ∧ K2.card ≤ f2.vp Δ ∧
          ∀ y ∈ V, (y ∩ K2).Nonempty ∨ Disjoint y (SingSet Δ U2)) →
        SingSet Δ U ⊆ SingSet Δ U1 ∪ SingSet Δ U2 →
        ∃ K : Finset (Fin k), K ⊆ (f1.posVars ∪ f2.posVars) ∩ Δ ∧
          (∀ y ∈ V, (y ∩ K).Nonempty) ∧
          K.card + (K ∩ SingSet Δ U).card ≤ f1.vp Δ + f2.vp Δ := by
      intro f1 f2 U1 U2 ⟨K1, hK1sub, hK1cov, hK1card⟩ ⟨K2, hK2sub, hK2card, hK2cov⟩ hTUsub
      let KA : Finset (Fin k) := K1
      let KB : Finset (Fin k) := (K1 \ SingSet Δ U2) ∪ K2
      have hKAsub : KA ⊆ (f1.posVars ∪ f2.posVars) ∩ Δ := fun x hx => by
        have := hK1sub hx; exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp this).1, (Finset.mem_inter.mp this).2⟩
      have hKBsub : KB ⊆ (f1.posVars ∪ f2.posVars) ∩ Δ := fun x hx => by
        rcases Finset.mem_union.mp hx with h | h
        · have := hK1sub (Finset.mem_sdiff.mp h).1
          exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp this).1, (Finset.mem_inter.mp this).2⟩
        · have := hK2sub h
          exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp this).1, (Finset.mem_inter.mp this).2⟩
      have hKBcov : ∀ y ∈ V, (y ∩ KB).Nonempty := by
        intro y hy
        rcases hK2cov y hy with ⟨w, hw⟩ | hd
        · exact ⟨w, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,
            Finset.mem_union_right _ (Finset.mem_inter.mp hw).2⟩⟩
        · obtain ⟨w, hw⟩ := hK1cov y hy
          obtain ⟨hwy, hwK1⟩ := Finset.mem_inter.mp hw
          have hwNot : w ∉ SingSet Δ U2 := Finset.disjoint_left.mp hd hwy
          exact ⟨w, Finset.mem_inter.mpr ⟨hwy,
            Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hwK1, hwNot⟩)⟩⟩
      let S1 := SingSet Δ U1
      let S2 := SingSet Δ U2

      have hA1 : (KA ∩ SingSet Δ U).card ≤ (K1 ∩ S1).card + (K1 ∩ (S2 \ S1)).card := by
        have hss : KA ∩ SingSet Δ U ⊆ (K1 ∩ S1) ∪ (K1 ∩ (S2 \ S1)) := by
          intro x hx
          obtain ⟨hxK, hxU⟩ := Finset.mem_inter.mp hx
          rcases Finset.mem_union.mp (hTUsub hxU) with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxK, h1⟩)
          · by_cases h1 : x ∈ S1
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxK, h1⟩)
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxK, Finset.mem_sdiff.mpr ⟨h2, h1⟩⟩)
        exact (Finset.card_le_card hss).trans (Finset.card_union_le _ _)

      have hB1 : KB.card + (K1 ∩ (S2 \ S1)).card ≤ K1.card + K2.card := by
        have hdisB : Disjoint (K1 \ S2) (K1 ∩ (S2 \ S1)) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).2).1
        have hsubK1 : (K1 \ S2) ∪ (K1 ∩ (S2 \ S1)) ⊆ K1 :=
          Finset.union_subset Finset.sdiff_subset Finset.inter_subset_left
        have hle1 : (K1 \ S2).card + (K1 ∩ (S2 \ S1)).card ≤ K1.card := by
          rw [← Finset.card_union_of_disjoint hdisB]
          exact Finset.card_le_card hsubK1
        have hle2 : KB.card ≤ (K1 \ S2).card + K2.card := Finset.card_union_le _ _
        omega

      have hB2 : (KB ∩ SingSet Δ U).card ≤ (K1 ∩ S1).card + K2.card := by
        have hss : KB ∩ SingSet Δ U ⊆ (K1 ∩ S1) ∪ K2 := by
          intro x hx
          obtain ⟨hxB, hxU⟩ := Finset.mem_inter.mp hx
          rcases Finset.mem_union.mp hxB with h1 | h2
          · obtain ⟨hxK1, hxNot2⟩ := Finset.mem_sdiff.mp h1
            rcases Finset.mem_union.mp (hTUsub hxU) with hs1 | hs2
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxK1, hs1⟩)
            · exact (hxNot2 hs2).elim
          · exact Finset.mem_union_right _ h2
        exact (Finset.card_le_card hss).trans (Finset.card_union_le _ _)
      by_cases hchoose : KA.card + (KA ∩ SingSet Δ U).card ≤ f1.vp Δ + f2.vp Δ
      · exact ⟨KA, hKAsub, hK1cov, hchoose⟩
      · refine ⟨KB, hKBsub, hKBcov, ?_⟩
        dsimp only [KA, S1, S2] at hchoose hA1 hB1 hB2
        omega

    have h0ab := hU ∅ h0
    simp only [Form.eval, Bool.and_eq_false_iff] at h0ab
    by_cases h0a : a.eval (A₀ ∪ ∅) = false
    · by_cases h0b : b.eval (A₀ ∪ ∅) = false
      ·
        obtain ⟨Ka, hKasub, hKacov, hKacard⟩ := iha Ua V (fun x hx => hUzs x hx.1) ⟨h0, h0a⟩ hVsub ⟨fun x hx => hx.2, hVa⟩
        obtain ⟨Kb, hKbsub, hKbcov, hKbcard⟩ := ihb Ub V (fun x hx => hUzs x hx.1) ⟨h0, h0b⟩ hVsub ⟨fun x hx => hx.2, hVb⟩
        by_cases hle : Ka.card ≤ Kb.card
        · refine ⟨Ka, fun x hx => ?_, hKacov, ?_⟩
          · have := hKasub hx; simp [Form.posVars] at this ⊢; exact ⟨Or.inl this.1, this.2⟩
          · have h1 : (Ka ∩ SingSet Δ U).card ≤ Ka.card := Finset.card_le_card Finset.inter_subset_left
            simp only [Form.vp]; omega
        · refine ⟨Kb, fun x hx => ?_, hKbcov, ?_⟩
          · have := hKbsub hx; simp [Form.posVars] at this ⊢; exact ⟨Or.inr this.1, this.2⟩
          · have h1 : (Kb ∩ SingSet Δ U).card ≤ Kb.card := Finset.card_le_card Finset.inter_subset_left
            simp only [Form.vp]; omega
      ·
        have hUbOnly : OnlySing Δ Ub := by
          intro x hx
          rcases hUzs x hx.1 with rfl | h
          · exact (h0b hx.2).elim
          · exact h
        have h1 := iha Ua V (fun x hx => hUzs x hx.1) ⟨h0, h0a⟩ hVsub ⟨fun x hx => hx.2, hVa⟩
        have h2 := scalar_no0 hdis b Ub V hUbOnly hVsub ⟨fun x hx => hx.2, hVb⟩
        simpa [Form.posVars, Form.vp] using hmix h1 h2 hSub
    · have h0b : b.eval (A₀ ∪ ∅) = false := h0ab.resolve_left h0a
      have hUaOnly : OnlySing Δ Ua := by
        intro x hx
        rcases hUzs x hx.1 with rfl | h
        · exact (h0a hx.2).elim
        · exact h
      have h1 := ihb Ub V (fun x hx => hUzs x hx.1) ⟨h0, h0b⟩ hVsub ⟨fun x hx => hx.2, hVb⟩
      have h2 := scalar_no0 hdis a Ua V hUaOnly hVsub ⟨fun x hx => hx.2, hVa⟩
      have hSub' : SingSet Δ U ⊆ SingSet Δ Ub ∪ SingSet Δ Ua := by
        rw [Finset.union_comm]; exact hSub
      obtain ⟨K, hKsub, hKcov, hKcard⟩ := hmix h1 h2 hSub'
      refine ⟨K, ?_, hKcov, ?_⟩
      · intro x hx; have := hKsub hx; simp [Form.posVars] at this ⊢; exact ⟨this.1.symm, this.2⟩
      · simp only [Form.vp]; omega

private def Form.mkAnd {k : Nat} : Form k → Form k → Form k
  | .const false, _ => .const false
  | _, .const false => .const false
  | .const true, b => b
  | a, .const true => a
  | a, b => .and a b

private def Form.mkOr {k : Nat} : Form k → Form k → Form k
  | .const true, _ => .const true
  | _, .const true => .const true
  | .const false, b => b
  | a, .const false => a
  | a, b => .or a b

private def Form.simpConst {k : Nat} : Form k → Form k
  | .const b => .const b
  | .lit j p => .lit j p
  | .and a b => Form.mkAnd a.simpConst b.simpConst
  | .or a b => Form.mkOr a.simpConst b.simpConst

private lemma Form.eval_mkAnd {k : Nat} (a b : Form k) (Y : Finset (Fin k)) :
    (Form.mkAnd a b).eval Y = (a.eval Y && b.eval Y) := by
  cases a with
  | const x => cases x <;> cases b with
    | const y => cases y <;> rfl
    | lit _ _ => simp [Form.mkAnd, Form.eval]
    | and _ _ => simp [Form.mkAnd, Form.eval]
    | or _ _ => simp [Form.mkAnd, Form.eval]
  | lit _ _ => cases b with
    | const y => cases y <;> simp [Form.mkAnd, Form.eval]
    | lit _ _ => rfl
    | and _ _ => rfl
    | or _ _ => rfl
  | and _ _ => cases b with
    | const y => cases y <;> simp [Form.mkAnd, Form.eval]
    | lit _ _ => rfl
    | and _ _ => rfl
    | or _ _ => rfl
  | or _ _ => cases b with
    | const y => cases y <;> simp [Form.mkAnd, Form.eval]
    | lit _ _ => rfl
    | and _ _ => rfl
    | or _ _ => rfl

private lemma Form.eval_mkOr {k : Nat} (a b : Form k) (Y : Finset (Fin k)) :
    (Form.mkOr a b).eval Y = (a.eval Y || b.eval Y) := by
  cases a with
  | const x => cases x <;> cases b with
    | const y => cases y <;> rfl
    | lit _ _ => simp [Form.mkOr, Form.eval]
    | and _ _ => simp [Form.mkOr, Form.eval]
    | or _ _ => simp [Form.mkOr, Form.eval]
  | lit _ _ => cases b with
    | const y => cases y <;> simp [Form.mkOr, Form.eval]
    | lit _ _ => rfl
    | and _ _ => rfl
    | or _ _ => rfl
  | and _ _ => cases b with
    | const y => cases y <;> simp [Form.mkOr, Form.eval]
    | lit _ _ => rfl
    | and _ _ => rfl
    | or _ _ => rfl
  | or _ _ => cases b with
    | const y => cases y <;> simp [Form.mkOr, Form.eval]
    | lit _ _ => rfl
    | and _ _ => rfl
    | or _ _ => rfl

private lemma Form.eval_simpConst {k : Nat} (F : Form k) (Y : Finset (Fin k)) :
    F.simpConst.eval Y = F.eval Y := by
  induction F with
  | const _ => rfl
  | lit _ _ => rfl
  | and a b iha ihb => simp [Form.simpConst, Form.eval_mkAnd, Form.eval, iha, ihb]
  | or a b iha ihb => simp [Form.simpConst, Form.eval_mkOr, Form.eval, iha, ihb]

private lemma Form.vp_mkAnd_le {k : Nat} (Δ : Finset (Fin k)) (a b : Form k) :
    (Form.mkAnd a b).vp Δ ≤ a.vp Δ + b.vp Δ := by
  cases a with
  | const x => cases x <;> cases b with
    | const y => cases y <;> simp [Form.mkAnd, Form.vp]
    | lit _ _ => simp [Form.mkAnd, Form.vp]
    | and _ _ => simp [Form.mkAnd, Form.vp]
    | or _ _ => simp [Form.mkAnd, Form.vp]
  | lit _ _ => cases b with
    | const y => cases y <;> simp [Form.mkAnd, Form.vp]
    | lit _ _ => simp [Form.mkAnd, Form.vp]
    | and _ _ => simp [Form.mkAnd, Form.vp]
    | or _ _ => simp [Form.mkAnd, Form.vp]
  | and _ _ => cases b with
    | const y => cases y <;> simp [Form.mkAnd, Form.vp]
    | lit _ _ => simp [Form.mkAnd, Form.vp]
    | and _ _ => simp [Form.mkAnd, Form.vp]
    | or _ _ => simp [Form.mkAnd, Form.vp]
  | or _ _ => cases b with
    | const y => cases y <;> simp [Form.mkAnd, Form.vp]
    | lit _ _ => simp [Form.mkAnd, Form.vp]
    | and _ _ => simp [Form.mkAnd, Form.vp]
    | or _ _ => simp [Form.mkAnd, Form.vp]

private lemma Form.vp_mkOr_le {k : Nat} (Δ : Finset (Fin k)) (a b : Form k) :
    (Form.mkOr a b).vp Δ ≤ a.vp Δ + b.vp Δ := by
  cases a with
  | const x => cases x <;> cases b with
    | const y => cases y <;> simp [Form.mkOr, Form.vp]
    | lit _ _ => simp [Form.mkOr, Form.vp]
    | and _ _ => simp [Form.mkOr, Form.vp]
    | or _ _ => simp [Form.mkOr, Form.vp]
  | lit _ _ => cases b with
    | const y => cases y <;> simp [Form.mkOr, Form.vp]
    | lit _ _ => simp [Form.mkOr, Form.vp]
    | and _ _ => simp [Form.mkOr, Form.vp]
    | or _ _ => simp [Form.mkOr, Form.vp]
  | and _ _ => cases b with
    | const y => cases y <;> simp [Form.mkOr, Form.vp]
    | lit _ _ => simp [Form.mkOr, Form.vp]
    | and _ _ => simp [Form.mkOr, Form.vp]
    | or _ _ => simp [Form.mkOr, Form.vp]
  | or _ _ => cases b with
    | const y => cases y <;> simp [Form.mkOr, Form.vp]
    | lit _ _ => simp [Form.mkOr, Form.vp]
    | and _ _ => simp [Form.mkOr, Form.vp]
    | or _ _ => simp [Form.mkOr, Form.vp]

private lemma Form.vp_simpConst_le {k : Nat} (Δ : Finset (Fin k)) (F : Form k) :
    F.simpConst.vp Δ ≤ F.vp Δ := by
  induction F with
  | const _ => simp [Form.simpConst]
  | lit _ _ => simp [Form.simpConst]
  | and a b iha ihb => exact (Form.vp_mkAnd_le Δ _ _).trans (by simp [Form.vp]; omega)
  | or a b iha ihb => exact (Form.vp_mkOr_le Δ _ _).trans (by simp [Form.vp]; omega)

private lemma Form.posVars_mkAnd_subset {k : Nat} (a b : Form k) :
    (Form.mkAnd a b).posVars ⊆ a.posVars ∪ b.posVars := by
  cases a with
  | const x => cases x <;> cases b with
    | const y => cases y <;> simp [Form.mkAnd, Form.posVars]
    | lit _ _ => simp [Form.mkAnd, Form.posVars]
    | and _ _ => simp [Form.mkAnd, Form.posVars]
    | or _ _ => simp [Form.mkAnd, Form.posVars]
  | lit _ _ => cases b with
    | const y => cases y <;> simp [Form.mkAnd, Form.posVars]
    | lit _ _ => simp [Form.mkAnd, Form.posVars]
    | and _ _ => simp [Form.mkAnd, Form.posVars]
    | or _ _ => simp [Form.mkAnd, Form.posVars]
  | and _ _ => cases b with
    | const y => cases y <;> simp [Form.mkAnd, Form.posVars]
    | lit _ _ => simp [Form.mkAnd, Form.posVars]
    | and _ _ => simp [Form.mkAnd, Form.posVars]
    | or _ _ => simp [Form.mkAnd, Form.posVars]
  | or _ _ => cases b with
    | const y => cases y <;> simp [Form.mkAnd, Form.posVars]
    | lit _ _ => simp [Form.mkAnd, Form.posVars]
    | and _ _ => simp [Form.mkAnd, Form.posVars]
    | or _ _ => simp [Form.mkAnd, Form.posVars]

private lemma Form.posVars_mkOr_subset {k : Nat} (a b : Form k) :
    (Form.mkOr a b).posVars ⊆ a.posVars ∪ b.posVars := by
  cases a with
  | const x => cases x <;> cases b with
    | const y => cases y <;> simp [Form.mkOr, Form.posVars]
    | lit _ _ => simp [Form.mkOr, Form.posVars]
    | and _ _ => simp [Form.mkOr, Form.posVars]
    | or _ _ => simp [Form.mkOr, Form.posVars]
  | lit _ _ => cases b with
    | const y => cases y <;> simp [Form.mkOr, Form.posVars]
    | lit _ _ => simp [Form.mkOr, Form.posVars]
    | and _ _ => simp [Form.mkOr, Form.posVars]
    | or _ _ => simp [Form.mkOr, Form.posVars]
  | and _ _ => cases b with
    | const y => cases y <;> simp [Form.mkOr, Form.posVars]
    | lit _ _ => simp [Form.mkOr, Form.posVars]
    | and _ _ => simp [Form.mkOr, Form.posVars]
    | or _ _ => simp [Form.mkOr, Form.posVars]
  | or _ _ => cases b with
    | const y => cases y <;> simp [Form.mkOr, Form.posVars]
    | lit _ _ => simp [Form.mkOr, Form.posVars]
    | and _ _ => simp [Form.mkOr, Form.posVars]
    | or _ _ => simp [Form.mkOr, Form.posVars]

private lemma Form.posVars_simpConst_subset {k : Nat} (F : Form k) :
    F.simpConst.posVars ⊆ F.posVars := by
  induction F with
  | const _ => exact Finset.Subset.refl _
  | lit _ _ => exact Finset.Subset.refl _
  | and a b iha ihb =>
    exact (Form.posVars_mkAnd_subset _ _).trans
      (Finset.union_subset (iha.trans Finset.subset_union_left) (ihb.trans Finset.subset_union_right))
  | or a b iha ihb =>
    exact (Form.posVars_mkOr_subset _ _).trans
      (Finset.union_subset (iha.trans Finset.subset_union_left) (ihb.trans Finset.subset_union_right))

private lemma Form.pureMono_mkAnd {k : Nat} {Δ : Finset (Fin k)} {a b : Form k}
    (ha : a.PureMono Δ) (hb : b.PureMono Δ) : (Form.mkAnd a b).PureMono Δ := by
  cases a with
  | const x => cases x <;> cases b with
    | const y => cases y <;> trivial
    | lit _ _ => simpa [Form.mkAnd, Form.PureMono] using hb
    | and _ _ => simpa [Form.mkAnd, Form.PureMono] using hb
    | or _ _ => simpa [Form.mkAnd, Form.PureMono] using hb
  | lit _ _ => cases b with
    | const y => cases y <;> simpa [Form.mkAnd, Form.PureMono] using ha
    | lit _ _ => exact ⟨ha, hb⟩
    | and _ _ => exact ⟨ha, hb⟩
    | or _ _ => exact ⟨ha, hb⟩
  | and _ _ => cases b with
    | const y => cases y <;> simpa [Form.mkAnd, Form.PureMono] using ha
    | lit _ _ => exact ⟨ha, hb⟩
    | and _ _ => exact ⟨ha, hb⟩
    | or _ _ => exact ⟨ha, hb⟩
  | or _ _ => cases b with
    | const y => cases y <;> simpa [Form.mkAnd, Form.PureMono] using ha
    | lit _ _ => exact ⟨ha, hb⟩
    | and _ _ => exact ⟨ha, hb⟩
    | or _ _ => exact ⟨ha, hb⟩

private lemma Form.pureMono_mkOr {k : Nat} {Δ : Finset (Fin k)} {a b : Form k}
    (ha : a.PureMono Δ) (hb : b.PureMono Δ) : (Form.mkOr a b).PureMono Δ := by
  cases a with
  | const x => cases x <;> cases b with
    | const y => cases y <;> trivial
    | lit _ _ => simpa [Form.mkOr, Form.PureMono] using hb
    | and _ _ => simpa [Form.mkOr, Form.PureMono] using hb
    | or _ _ => simpa [Form.mkOr, Form.PureMono] using hb
  | lit _ _ => cases b with
    | const y => cases y <;> simpa [Form.mkOr, Form.PureMono] using ha
    | lit _ _ => exact ⟨ha, hb⟩
    | and _ _ => exact ⟨ha, hb⟩
    | or _ _ => exact ⟨ha, hb⟩
  | and _ _ => cases b with
    | const y => cases y <;> simpa [Form.mkOr, Form.PureMono] using ha
    | lit _ _ => exact ⟨ha, hb⟩
    | and _ _ => exact ⟨ha, hb⟩
    | or _ _ => exact ⟨ha, hb⟩
  | or _ _ => cases b with
    | const y => cases y <;> simpa [Form.mkOr, Form.PureMono] using ha
    | lit _ _ => exact ⟨ha, hb⟩
    | and _ _ => exact ⟨ha, hb⟩
    | or _ _ => exact ⟨ha, hb⟩

private lemma Form.pureMono_simpConst {k : Nat} {Δ : Finset (Fin k)} {F : Form k}
    (h : F.PureMono Δ) : F.simpConst.PureMono Δ := by
  induction F with
  | const _ => trivial
  | lit _ _ => exact h
  | and a b iha ihb => exact Form.pureMono_mkAnd (iha h.1) (ihb h.2)
  | or a b iha ihb => exact Form.pureMono_mkOr (iha h.1) (ihb h.2)

private lemma Form.mkAnd_noConst_or_const {k : Nat} {a b : Form k}
    (ha : (∃ x, a = .const x) ∨ a.NoConst) (hb : (∃ y, b = .const y) ∨ b.NoConst) :
    (∃ z, Form.mkAnd a b = .const z) ∨ (Form.mkAnd a b).NoConst := by
  cases a with
  | const x => cases x <;> cases b with
    | const y => cases y <;> exact Or.inl ⟨_, rfl⟩
    | lit _ _ => first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr (hb.resolve_left (by rintro ⟨_, h⟩; cases h))
    | and _ _ => first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr (hb.resolve_left (by rintro ⟨_, h⟩; cases h))
    | or _ _ => first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr (hb.resolve_left (by rintro ⟨_, h⟩; cases h))
  | lit _ _ => cases b with
    | const y => cases y <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr (ha.resolve_left (by rintro ⟨_, h⟩; cases h))
    | lit _ _ => exact Or.inr ⟨ha.resolve_left (by rintro ⟨_, h⟩; cases h), hb.resolve_left (by rintro ⟨_, h⟩; cases h)⟩
    | and _ _ => exact Or.inr ⟨ha.resolve_left (by rintro ⟨_, h⟩; cases h), hb.resolve_left (by rintro ⟨_, h⟩; cases h)⟩
    | or _ _ => exact Or.inr ⟨ha.resolve_left (by rintro ⟨_, h⟩; cases h), hb.resolve_left (by rintro ⟨_, h⟩; cases h)⟩
  | and _ _ => cases b with
    | const y => cases y <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr (ha.resolve_left (by rintro ⟨_, h⟩; cases h))
    | lit _ _ => exact Or.inr ⟨ha.resolve_left (by rintro ⟨_, h⟩; cases h), hb.resolve_left (by rintro ⟨_, h⟩; cases h)⟩
    | and _ _ => exact Or.inr ⟨ha.resolve_left (by rintro ⟨_, h⟩; cases h), hb.resolve_left (by rintro ⟨_, h⟩; cases h)⟩
    | or _ _ => exact Or.inr ⟨ha.resolve_left (by rintro ⟨_, h⟩; cases h), hb.resolve_left (by rintro ⟨_, h⟩; cases h)⟩
  | or _ _ => cases b with
    | const y => cases y <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr (ha.resolve_left (by rintro ⟨_, h⟩; cases h))
    | lit _ _ => exact Or.inr ⟨ha.resolve_left (by rintro ⟨_, h⟩; cases h), hb.resolve_left (by rintro ⟨_, h⟩; cases h)⟩
    | and _ _ => exact Or.inr ⟨ha.resolve_left (by rintro ⟨_, h⟩; cases h), hb.resolve_left (by rintro ⟨_, h⟩; cases h)⟩
    | or _ _ => exact Or.inr ⟨ha.resolve_left (by rintro ⟨_, h⟩; cases h), hb.resolve_left (by rintro ⟨_, h⟩; cases h)⟩

private lemma Form.mkOr_noConst_or_const {k : Nat} {a b : Form k}
    (ha : (∃ x, a = .const x) ∨ a.NoConst) (hb : (∃ y, b = .const y) ∨ b.NoConst) :
    (∃ z, Form.mkOr a b = .const z) ∨ (Form.mkOr a b).NoConst := by
  cases a with
  | const x => cases x <;> cases b with
    | const y => cases y <;> exact Or.inl ⟨_, rfl⟩
    | lit _ _ => first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr (hb.resolve_left (by rintro ⟨_, h⟩; cases h))
    | and _ _ => first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr (hb.resolve_left (by rintro ⟨_, h⟩; cases h))
    | or _ _ => first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr (hb.resolve_left (by rintro ⟨_, h⟩; cases h))
  | lit _ _ => cases b with
    | const y => cases y <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr (ha.resolve_left (by rintro ⟨_, h⟩; cases h))
    | lit _ _ => exact Or.inr ⟨ha.resolve_left (by rintro ⟨_, h⟩; cases h), hb.resolve_left (by rintro ⟨_, h⟩; cases h)⟩
    | and _ _ => exact Or.inr ⟨ha.resolve_left (by rintro ⟨_, h⟩; cases h), hb.resolve_left (by rintro ⟨_, h⟩; cases h)⟩
    | or _ _ => exact Or.inr ⟨ha.resolve_left (by rintro ⟨_, h⟩; cases h), hb.resolve_left (by rintro ⟨_, h⟩; cases h)⟩
  | and _ _ => cases b with
    | const y => cases y <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr (ha.resolve_left (by rintro ⟨_, h⟩; cases h))
    | lit _ _ => exact Or.inr ⟨ha.resolve_left (by rintro ⟨_, h⟩; cases h), hb.resolve_left (by rintro ⟨_, h⟩; cases h)⟩
    | and _ _ => exact Or.inr ⟨ha.resolve_left (by rintro ⟨_, h⟩; cases h), hb.resolve_left (by rintro ⟨_, h⟩; cases h)⟩
    | or _ _ => exact Or.inr ⟨ha.resolve_left (by rintro ⟨_, h⟩; cases h), hb.resolve_left (by rintro ⟨_, h⟩; cases h)⟩
  | or _ _ => cases b with
    | const y => cases y <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr (ha.resolve_left (by rintro ⟨_, h⟩; cases h))
    | lit _ _ => exact Or.inr ⟨ha.resolve_left (by rintro ⟨_, h⟩; cases h), hb.resolve_left (by rintro ⟨_, h⟩; cases h)⟩
    | and _ _ => exact Or.inr ⟨ha.resolve_left (by rintro ⟨_, h⟩; cases h), hb.resolve_left (by rintro ⟨_, h⟩; cases h)⟩
    | or _ _ => exact Or.inr ⟨ha.resolve_left (by rintro ⟨_, h⟩; cases h), hb.resolve_left (by rintro ⟨_, h⟩; cases h)⟩

private lemma Form.simpConst_noConst_or_const {k : Nat} (F : Form k) :
    (∃ b, F.simpConst = .const b) ∨ F.simpConst.NoConst := by
  induction F with
  | const b => exact Or.inl ⟨b, rfl⟩
  | lit _ _ => exact Or.inr trivial
  | and a b iha ihb => exact Form.mkAnd_noConst_or_const iha ihb
  | or a b iha ihb => exact Form.mkOr_noConst_or_const iha ihb

private lemma Form.eval_empty_of_pureMono_noConst {k : Nat} {A₀ Δ : Finset (Fin k)} (hdis : Disjoint A₀ Δ)
    {F : Form k} (hp : F.PureMono Δ) (hn : F.NoConst) :
    F.eval A₀ = false := by
  induction F with
  | const _ => cases hn
  | lit j pol =>
    obtain ⟨rfl, hjΔ⟩ := hp
    simp only [Form.eval, ↓reduceIte, decide_eq_false_iff_not]
    exact Finset.disjoint_right.mp hdis hjΔ
  | and a b iha ihb => simp [Form.eval, iha hp.1 hn.1]
  | or a b iha ihb => simp [Form.eval, iha hp.1 hn.1, ihb hp.2 hn.2]

private lemma Form.eval_full_of_pureMono_noConst {k : Nat} {A₀ Δ : Finset (Fin k)}
    {F : Form k} (hp : F.PureMono Δ) (hn : F.NoConst) :
    F.eval (A₀ ∪ Δ) = true := by
  induction F with
  | const _ => cases hn
  | lit j pol =>
    obtain ⟨rfl, hjΔ⟩ := hp
    simp [Form.eval, hjΔ]
  | and a b iha ihb => simp [Form.eval, iha hp.1 hn.1, ihb hp.2 hn.2]
  | or a b iha ihb => simp [Form.eval, iha hp.1 hn.1]

private lemma Form.eval_mono_of_pureMono {k : Nat} {Δ : Finset (Fin k)}
    {F : Form k} (hp : F.PureMono Δ) {Y₁ Y₂ : Finset (Fin k)} (hsub : Y₁ ⊆ Y₂)
    (he : F.eval Y₁ = true) : F.eval Y₂ = true := by
  induction F with
  | const b => exact he
  | lit j pol =>
    obtain ⟨rfl, _⟩ := hp
    simp only [Form.eval, ↓reduceIte, decide_eq_true_eq] at he ⊢
    exact hsub he
  | and a b iha ihb =>
    simp only [Form.eval, Bool.and_eq_true] at he ⊢
    exact ⟨iha hp.1 he.1, ihb hp.2 he.2⟩
  | or a b iha ihb =>
    simp only [Form.eval, Bool.or_eq_true] at he ⊢
    exact he.elim (fun h => Or.inl (iha hp.1 h)) (fun h => Or.inr (ihb hp.2 h))

private lemma Form.vp_eq_occ1_of_pureMono {k : Nat} {Δ : Finset (Fin k)} {F : Form k}
    (hp : F.PureMono Δ) : F.vp Δ = F.occ.1 := by
  induction F with
  | const _ => rfl
  | lit j pol => obtain ⟨rfl, hjΔ⟩ := hp; simp [Form.vp, Form.occ, hjΔ]
  | and a b iha ihb => simp [Form.vp, Form.occ, iha hp.1, ihb hp.2]
  | or a b iha ihb => simp [Form.vp, Form.occ, iha hp.1, ihb hp.2]

private lemma Form.eval_eq_inter_posVars {k : Nat} {A₀ Δ : Finset (Fin k)} (hdis : Disjoint A₀ Δ)
    {F : Form k} (hp : F.PureMono Δ) {X : Finset (Fin k)} (hX : X ⊆ Δ) :
    F.eval (A₀ ∪ X) = F.eval (A₀ ∪ (X ∩ F.posVars)) := by
  induction F generalizing X with
  | const _ => rfl
  | lit j pol =>
    obtain ⟨rfl, hjΔ⟩ := hp
    have hX' : X ∩ ({j} : Finset (Fin k)) ⊆ Δ := Finset.inter_subset_left.trans hX
    simp only [Form.eval, Form.posVars, ↓reduceIte,
      eval_lit_shift hdis hjΔ hX, eval_lit_shift hdis hjΔ hX',
      Finset.mem_inter, Finset.mem_singleton, and_true]
  | and a b iha ihb =>
    have ha : a.eval (A₀ ∪ (X ∩ (a.posVars ∪ b.posVars))) = a.eval (A₀ ∪ (X ∩ a.posVars)) := by
      have h1 := iha hp.1 (X := X ∩ (a.posVars ∪ b.posVars)) (Finset.inter_subset_left.trans hX)
      rw [h1]
      congr 2; ext x; simp only [Finset.mem_inter, Finset.mem_union]; tauto
    have hb : b.eval (A₀ ∪ (X ∩ (a.posVars ∪ b.posVars))) = b.eval (A₀ ∪ (X ∩ b.posVars)) := by
      have h1 := ihb hp.2 (X := X ∩ (a.posVars ∪ b.posVars)) (Finset.inter_subset_left.trans hX)
      rw [h1]
      congr 2; ext x; simp only [Finset.mem_inter, Finset.mem_union]; tauto
    simp only [Form.eval, Form.posVars, ha, hb, iha hp.1 hX, ihb hp.2 hX]
  | or a b iha ihb =>
    have ha : a.eval (A₀ ∪ (X ∩ (a.posVars ∪ b.posVars))) = a.eval (A₀ ∪ (X ∩ a.posVars)) := by
      have h1 := iha hp.1 (X := X ∩ (a.posVars ∪ b.posVars)) (Finset.inter_subset_left.trans hX)
      rw [h1]
      congr 2; ext x; simp only [Finset.mem_inter, Finset.mem_union]; tauto
    have hb : b.eval (A₀ ∪ (X ∩ (a.posVars ∪ b.posVars))) = b.eval (A₀ ∪ (X ∩ b.posVars)) := by
      have h1 := ihb hp.2 (X := X ∩ (a.posVars ∪ b.posVars)) (Finset.inter_subset_left.trans hX)
      rw [h1]
      congr 2; ext x; simp only [Finset.mem_inter, Finset.mem_union]; tauto
    simp only [Form.eval, Form.posVars, ha, hb, iha hp.1 hX, ihb hp.2 hX]

private def Form.substFalse {k : Nat} (x : Fin k) : Form k → Form k
  | .const b => .const b
  | .lit j pol => if j = x then .const (!pol) else .lit j pol
  | .and a b => .and (a.substFalse x) (b.substFalse x)
  | .or a b => .or (a.substFalse x) (b.substFalse x)

private lemma Form.eval_substFalse {k : Nat} (x : Fin k) (F : Form k) {Y : Finset (Fin k)} (hx : x ∉ Y) :
    (F.substFalse x).eval Y = F.eval Y := by
  induction F with
  | const _ => rfl
  | lit j pol =>
    simp only [Form.substFalse]
    by_cases h : j = x
    · subst h; cases pol <;> simp [Form.eval, hx]
    · simp [h, Form.eval]
  | and a b iha ihb => simp [Form.substFalse, Form.eval, iha, ihb]
  | or a b iha ihb => simp [Form.substFalse, Form.eval, iha, ihb]

private lemma Form.eval_substFalse_le {k : Nat} {Δ : Finset (Fin k)} (x : Fin k) {F : Form k}
    (hp : F.PureMono Δ) (Y : Finset (Fin k)) :
    (F.substFalse x).eval Y = true → F.eval Y = true := by
  induction F with
  | const b => intro h; exact h
  | lit j pol =>
    obtain ⟨rfl, _⟩ := hp
    simp only [Form.substFalse]
    by_cases h : j = x
    · subst h; simp [Form.eval]
    · simp [h, Form.eval]
  | and a b iha ihb =>
    simp only [Form.substFalse, Form.eval, Bool.and_eq_true]
    exact fun ⟨h1, h2⟩ => ⟨iha hp.1 h1, ihb hp.2 h2⟩
  | or a b iha ihb =>
    simp only [Form.substFalse, Form.eval, Bool.or_eq_true]
    exact fun h => h.elim (fun h1 => Or.inl (iha hp.1 h1)) (fun h2 => Or.inr (ihb hp.2 h2))

private lemma Form.vp_substFalse_lt {k : Nat} {Δ : Finset (Fin k)} {x : Fin k}
    {F : Form k} (hp : F.PureMono Δ) (hx : x ∈ F.posVars) :
    (F.substFalse x).vp Δ + 1 ≤ F.vp Δ := by
  induction F with
  | const _ => simp [Form.posVars] at hx
  | lit j pol =>
    obtain ⟨rfl, hjΔ⟩ := hp
    simp only [Form.posVars, ↓reduceIte, Finset.mem_singleton] at hx
    subst hx
    simp [Form.substFalse, Form.vp, hjΔ]
  | and a b iha ihb =>
    have hle : ∀ G : Form k, (G.substFalse x).vp Δ ≤ G.vp Δ := by
      intro G; induction G with
      | const _ => simp [Form.substFalse]
      | lit j pol =>
        simp only [Form.substFalse]
        split_ifs <;> simp [Form.vp]
      | and u v ihu ihv => simp [Form.substFalse, Form.vp]; omega
      | or u v ihu ihv => simp [Form.substFalse, Form.vp]; omega
    simp only [Form.posVars, Finset.mem_union] at hx
    simp only [Form.substFalse, Form.vp]
    rcases hx with ha | hb
    · have := iha hp.1 ha; have := hle b; omega
    · have := ihb hp.2 hb; have := hle a; omega
  | or a b iha ihb =>
    have hle : ∀ G : Form k, (G.substFalse x).vp Δ ≤ G.vp Δ := by
      intro G; induction G with
      | const _ => simp [Form.substFalse]
      | lit j pol =>
        simp only [Form.substFalse]
        split_ifs <;> simp [Form.vp]
      | and u v ihu ihv => simp [Form.substFalse, Form.vp]; omega
      | or u v ihu ihv => simp [Form.substFalse, Form.vp]; omega
    simp only [Form.posVars, Finset.mem_union] at hx
    simp only [Form.substFalse, Form.vp]
    rcases hx with ha | hb
    · have := iha hp.1 ha; have := hle b; omega
    · have := ihb hp.2 hb; have := hle a; omega

private lemma distinct_pure_mono {k : Nat} {A₀ Δ : Finset (Fin k)} (hdis : Disjoint A₀ Δ)
    (F : Form k) :
    ∀ {q : Nat}, 0 < q → F.PureMono Δ → F.NoConst →
      (∀ j ∈ Δ, F.eval (A₀ ∪ {j}) = false) →
      (∀ S : Finset (Fin k), S ⊆ Δ → S.card < q → F.eval (A₀ ∪ (Δ \ S)) = true) →
      F.vp Δ ≤ 2 * q →
      F.posVars.card = 2 * q := by
  induction F with
  | const _ => intro _ _ _ hn; cases hn
  | lit j pol =>
    intro q _ hp _ h1 _ _
    obtain ⟨rfl, hjΔ⟩ := hp
    have := h1 j hjΔ
    simp [Form.eval] at this
  | or a b iha ihb =>
    intro q hq hp hn h1 hV hvp
    have h1a : ∀ j ∈ Δ, a.eval (A₀ ∪ {j}) = false := fun j hj => by
      have := h1 j hj; simp only [Form.eval, Bool.or_eq_false_iff] at this; exact this.1
    have h1b : ∀ j ∈ Δ, b.eval (A₀ ∪ {j}) = false := fun j hj => by
      have := h1 j hj; simp only [Form.eval, Bool.or_eq_false_iff] at this; exact this.2
    have h0a : a.eval (A₀ ∪ ∅) = false := by
      rw [Finset.union_empty]; exact Form.eval_empty_of_pureMono_noConst hdis hp.1 hn.1
    have h0b : b.eval (A₀ ∪ ∅) = false := by
      rw [Finset.union_empty]; exact Form.eval_empty_of_pureMono_noConst hdis hp.2 hn.2
    let Uall : Set (Finset (Fin k)) := {x | x = ∅ ∨ ∃ j ∈ Δ, x = {j}}
    have hUzs : ZeroOrSing Δ Uall := fun x hx => hx
    have h0U : (∅ : Finset (Fin k)) ∈ Uall := Or.inl rfl
    have hSing : SingSet Δ Uall = Δ := by
      ext j; rw [mem_singSet]; exact ⟨fun h => h.1, fun h => ⟨h, Or.inr ⟨j, h, rfl⟩⟩⟩
    let Va : Set (Finset (Fin k)) := {y | y ⊆ Δ ∧ a.eval (A₀ ∪ y) = true}
    let Vb : Set (Finset (Fin k)) := {y | y ⊆ Δ ∧ b.eval (A₀ ∪ y) = true}
    have hSepA : Sep A₀ a Uall Va := by
      refine ⟨?_, fun y hy => hy.2⟩
      rintro x (rfl | ⟨j, hj, rfl⟩)
      · exact h0a
      · exact h1a j hj
    have hSepB : Sep A₀ b Uall Vb := by
      refine ⟨?_, fun y hy => hy.2⟩
      rintro x (rfl | ⟨j, hj, rfl⟩)
      · exact h0b
      · exact h1b j hj
    obtain ⟨Ka, hKasub, hKacov, hKacard⟩ := scalar_p2 hdis a Uall Va hUzs h0U (fun y hy => hy.1) hSepA
    obtain ⟨Kb, hKbsub, hKbcov, hKbcard⟩ := scalar_p2 hdis b Uall Vb hUzs h0U (fun y hy => hy.1) hSepB
    have hKaΔ : Ka ⊆ Δ := hKasub.trans Finset.inter_subset_right
    have hKbΔ : Kb ⊆ Δ := hKbsub.trans Finset.inter_subset_right
    rw [hSing, Finset.inter_eq_left.mpr hKaΔ] at hKacard
    rw [hSing, Finset.inter_eq_left.mpr hKbΔ] at hKbcard

    have hKq : q ≤ (Ka ∪ Kb).card := by
      by_contra hlt
      push_neg at hlt
      have hsub : Ka ∪ Kb ⊆ Δ := Finset.union_subset hKaΔ hKbΔ
      have hv := hV (Ka ∪ Kb) hsub hlt
      simp only [Form.eval, Bool.or_eq_true] at hv
      rcases hv with ha | hb
      · obtain ⟨w, hw⟩ := hKacov (Δ \ (Ka ∪ Kb)) ⟨Finset.sdiff_subset, ha⟩
        obtain ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
        exact (Finset.mem_sdiff.mp hw1).2 (Finset.mem_union_left _ hw2)
      · obtain ⟨w, hw⟩ := hKbcov (Δ \ (Ka ∪ Kb)) ⟨Finset.sdiff_subset, hb⟩
        obtain ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
        exact (Finset.mem_sdiff.mp hw1).2 (Finset.mem_union_right _ hw2)
    have hUle : (Ka ∪ Kb).card ≤ Ka.card + Kb.card := Finset.card_union_le _ _
    simp only [Form.vp] at hvp
    have hqa_pos : 0 < Ka.card := by
      have hfull := Form.eval_full_of_pureMono_noConst (A₀ := A₀) hp.1 hn.1
      obtain ⟨w, hw⟩ := hKacov Δ ⟨Finset.Subset.refl _, hfull⟩
      exact Finset.card_pos.mpr ⟨w, (Finset.mem_inter.mp hw).2⟩
    have hqb_pos : 0 < Kb.card := by
      have hfull := Form.eval_full_of_pureMono_noConst (A₀ := A₀) hp.2 hn.2
      obtain ⟨w, hw⟩ := hKbcov Δ ⟨Finset.Subset.refl _, hfull⟩
      exact Finset.card_pos.mpr ⟨w, (Finset.mem_inter.mp hw).2⟩
    have hsumq : Ka.card + Kb.card = q := by omega
    have hvpa : a.vp Δ = 2 * Ka.card := by omega
    have hvpb : b.vp Δ = 2 * Kb.card := by omega

    have hVa_ok : ∀ S : Finset (Fin k), S ⊆ Δ → S.card < Ka.card → a.eval (A₀ ∪ (Δ \ S)) = true := by
      intro S hSsub hScard
      have hS'sub : S ∪ Kb ⊆ Δ := Finset.union_subset hSsub hKbΔ
      have hS'card : (S ∪ Kb).card < q := (Finset.card_union_le _ _).trans_lt (by omega)
      have hv := hV (S ∪ Kb) hS'sub hS'card
      simp only [Form.eval, Bool.or_eq_true] at hv
      have hbf : b.eval (A₀ ∪ (Δ \ (S ∪ Kb))) = false := by
        by_contra hbt
        have hbt' : b.eval (A₀ ∪ (Δ \ (S ∪ Kb))) = true := by cases hb : b.eval (A₀ ∪ (Δ \ (S ∪ Kb))) <;> simp_all
        obtain ⟨w, hw⟩ := hKbcov (Δ \ (S ∪ Kb)) ⟨Finset.sdiff_subset, hbt'⟩
        obtain ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
        exact (Finset.mem_sdiff.mp hw1).2 (Finset.mem_union_right _ hw2)
      have hat : a.eval (A₀ ∪ (Δ \ (S ∪ Kb))) = true := hv.resolve_right (by simp [hbf])
      exact Form.eval_mono_of_pureMono hp.1
        (Finset.union_subset_union_right (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.subset_union_left)) hat
    have hVb_ok : ∀ S : Finset (Fin k), S ⊆ Δ → S.card < Kb.card → b.eval (A₀ ∪ (Δ \ S)) = true := by
      intro S hSsub hScard
      have hS'sub : S ∪ Ka ⊆ Δ := Finset.union_subset hSsub hKaΔ
      have hS'card : (S ∪ Ka).card < q := (Finset.card_union_le _ _).trans_lt (by omega)
      have hv := hV (S ∪ Ka) hS'sub hS'card
      simp only [Form.eval, Bool.or_eq_true] at hv
      have haf : a.eval (A₀ ∪ (Δ \ (S ∪ Ka))) = false := by
        by_contra hat
        have hat' : a.eval (A₀ ∪ (Δ \ (S ∪ Ka))) = true := by cases ha : a.eval (A₀ ∪ (Δ \ (S ∪ Ka))) <;> simp_all
        obtain ⟨w, hw⟩ := hKacov (Δ \ (S ∪ Ka)) ⟨Finset.sdiff_subset, hat'⟩
        obtain ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
        exact (Finset.mem_sdiff.mp hw1).2 (Finset.mem_union_right _ hw2)
      have hbt : b.eval (A₀ ∪ (Δ \ (S ∪ Ka))) = true := hv.resolve_left (by simp [haf])
      exact Form.eval_mono_of_pureMono hp.2
        (Finset.union_subset_union_right (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.subset_union_left)) hbt
    have hcarda := iha hqa_pos hp.1 hn.1 h1a hVa_ok (by omega)
    have hcardb := ihb hqb_pos hp.2 hn.2 h1b hVb_ok (by omega)

    have hdisAB : Disjoint a.posVars b.posVars := by
      rw [Finset.disjoint_left]
      intro x hxa hxb
      have hxΔ : x ∈ Δ := Form.posVars_subset_of_pureMono hp.1 hxa
      have hmk : ∀ (G : Form k) (qG : Nat), G.PureMono Δ → G.NoConst →
          (∀ j ∈ Δ, G.eval (A₀ ∪ {j}) = false) → G.vp Δ = 2 * qG → x ∈ G.posVars →
          ∃ K : Finset (Fin k), K ⊆ Δ ∧ x ∈ K ∧ K.card ≤ qG ∧
            ∀ y, y ⊆ Δ → G.eval (A₀ ∪ y) = true → (y ∩ K).Nonempty := by
        intro G qG hpG hnG h1G hvpG hxG
        let G0 := G.substFalse x
        let VG0 : Set (Finset (Fin k)) := {y | y ⊆ Δ ∧ G0.eval (A₀ ∪ y) = true}
        have hSepG0 : Sep A₀ G0 Uall VG0 := by
          refine ⟨?_, fun y hy => hy.2⟩
          rintro u (rfl | ⟨j, hj, rfl⟩)
          · by_contra ht
            have ht' : G0.eval (A₀ ∪ ∅) = true := by cases hg : G0.eval (A₀ ∪ ∅) <;> simp_all
            have := Form.eval_substFalse_le x hpG (A₀ ∪ ∅) ht'
            rw [Finset.union_empty, Form.eval_empty_of_pureMono_noConst hdis hpG hnG] at this
            cases this
          · by_contra ht
            have ht' : G0.eval (A₀ ∪ {j}) = true := by cases hg : G0.eval (A₀ ∪ {j}) <;> simp_all
            have := Form.eval_substFalse_le x hpG (A₀ ∪ {j}) ht'
            rw [h1G j hj] at this; cases this
        obtain ⟨K0, hK0sub, hK0cov, hK0card⟩ := scalar_p2 hdis G0 Uall VG0 hUzs h0U (fun y hy => hy.1) hSepG0
        have hK0Δ : K0 ⊆ Δ := hK0sub.trans Finset.inter_subset_right
        rw [hSing, Finset.inter_eq_left.mpr hK0Δ] at hK0card
        have hvplt : G0.vp Δ + 1 ≤ 2 * qG := by
          have := Form.vp_substFalse_lt hpG hxG; dsimp only [G0]; omega
        have hK0le : K0.card + 1 ≤ qG := by omega
        refine ⟨insert x K0, Finset.insert_subset_iff.mpr ⟨hxΔ, hK0Δ⟩,
          Finset.mem_insert_self x K0, (Finset.card_insert_le _ _).trans hK0le, ?_⟩
        intro y hyΔ hyG
        by_cases hxy : x ∈ y
        · exact ⟨x, Finset.mem_inter.mpr ⟨hxy, Finset.mem_insert_self x K0⟩⟩
        · have hxAY : x ∉ A₀ ∪ y := by
            simp only [Finset.mem_union, not_or]
            exact ⟨Finset.disjoint_right.mp hdis hxΔ, hxy⟩
          have hyG0 : G0.eval (A₀ ∪ y) = true := by
            rw [Form.eval_substFalse x G hxAY]; exact hyG
          obtain ⟨w, hw⟩ := hK0cov y ⟨hyΔ, hyG0⟩
          exact ⟨w, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,
            Finset.mem_insert_of_mem (Finset.mem_inter.mp hw).2⟩⟩
      obtain ⟨K1, hK1Δ, hxK1, hK1le, hK1cov⟩ := hmk a Ka.card hp.1 hn.1 h1a hvpa hxa
      obtain ⟨K2, hK2Δ, hxK2, hK2le, hK2cov⟩ := hmk b Kb.card hp.2 hn.2 h1b hvpb hxb
      have hKcard : (K1 ∪ K2).card < q := by
        have h1 : (K1 ∪ K2).card + (K1 ∩ K2).card = K1.card + K2.card := Finset.card_union_add_card_inter K1 K2
        have h2 : 1 ≤ (K1 ∩ K2).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxK1, hxK2⟩⟩
        omega
      have hv := hV (K1 ∪ K2) (Finset.union_subset hK1Δ hK2Δ) hKcard
      simp only [Form.eval, Bool.or_eq_true] at hv
      rcases hv with ha | hb
      · obtain ⟨w, hw⟩ := hK1cov (Δ \ (K1 ∪ K2)) Finset.sdiff_subset ha
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw).1).2
          (Finset.mem_union_left _ (Finset.mem_inter.mp hw).2)
      · obtain ⟨w, hw⟩ := hK2cov (Δ \ (K1 ∪ K2)) Finset.sdiff_subset hb
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw).1).2
          (Finset.mem_union_right _ (Finset.mem_inter.mp hw).2)
    simp only [Form.posVars]
    rw [Finset.card_union_of_disjoint hdisAB, hcarda, hcardb]
    omega
  | and a b _ _ =>
    intro q hq hp hn h1 hV hvp
    have hVa : ∀ S : Finset (Fin k), S ⊆ Δ → S.card < q → a.eval (A₀ ∪ (Δ \ S)) = true := fun S hS hSc => by
      have := hV S hS hSc; simp [Form.eval] at this; exact this.1
    have hVb : ∀ S : Finset (Fin k), S ⊆ Δ → S.card < q → b.eval (A₀ ∪ (Δ \ S)) = true := fun S hS hSc => by
      have := hV S hS hSc; simp [Form.eval] at this; exact this.2
    have hPaSub : a.posVars ⊆ Δ := Form.posVars_subset_of_pureMono hp.1
    have hPbSub : b.posVars ⊆ Δ := Form.posVars_subset_of_pureMono hp.2
    have hPaGe : q ≤ a.posVars.card := by
      by_contra hlt; push_neg at hlt
      have ht := hVa a.posVars hPaSub hlt
      rw [Form.eval_eq_inter_posVars hdis hp.1 Finset.sdiff_subset] at ht
      have hemp : (Δ \ a.posVars) ∩ a.posVars = ∅ := Finset.disjoint_iff_inter_eq_empty.mp Finset.sdiff_disjoint
      rw [hemp, Finset.union_empty, Form.eval_empty_of_pureMono_noConst hdis hp.1 hn.1] at ht
      cases ht
    have hPbGe : q ≤ b.posVars.card := by
      by_contra hlt; push_neg at hlt
      have ht := hVb b.posVars hPbSub hlt
      rw [Form.eval_eq_inter_posVars hdis hp.2 Finset.sdiff_subset] at ht
      have hemp : (Δ \ b.posVars) ∩ b.posVars = ∅ := Finset.disjoint_iff_inter_eq_empty.mp Finset.sdiff_disjoint
      rw [hemp, Finset.union_empty, Form.eval_empty_of_pureMono_noConst hdis hp.2 hn.2] at ht
      cases ht
    have hPaLe : a.posVars.card ≤ a.vp Δ := by
      rw [Form.vp_eq_occ1_of_pureMono hp.1]; exact a.posVars_card_le_occ1
    have hPbLe : b.posVars.card ≤ b.vp Δ := by
      rw [Form.vp_eq_occ1_of_pureMono hp.2]; exact b.posVars_card_le_occ1
    simp only [Form.vp] at hvp
    have hPaEq : a.posVars.card = q := by omega
    have hPbEq : b.posVars.card = q := by omega
    have hdisAB : Disjoint a.posVars b.posVars := by
      rw [Finset.disjoint_left]
      intro x hxa hxb
      have hxΔ : x ∈ Δ := hPaSub hxa
      have ha_x : a.eval (A₀ ∪ {x}) = true := by
        have hlt : (a.posVars.erase x).card < q := by rw [Finset.card_erase_of_mem hxa]; omega
        have ht := hVa (a.posVars.erase x) (Finset.erase_subset _ _ |>.trans hPaSub) hlt
        rw [Form.eval_eq_inter_posVars hdis hp.1 Finset.sdiff_subset] at ht
        have heq : (Δ \ a.posVars.erase x) ∩ a.posVars = {x} := by
          ext y
          simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨_, hne⟩, hya⟩
            by_contra hne'
            exact hne ⟨hne', hya⟩
          · rintro rfl
            exact ⟨⟨hxΔ, fun h => h.1 rfl⟩, hxa⟩
        rw [heq] at ht
        exact ht
      have hb_x : b.eval (A₀ ∪ {x}) = true := by
        have hlt : (b.posVars.erase x).card < q := by rw [Finset.card_erase_of_mem hxb]; omega
        have ht := hVb (b.posVars.erase x) (Finset.erase_subset _ _ |>.trans hPbSub) hlt
        rw [Form.eval_eq_inter_posVars hdis hp.2 Finset.sdiff_subset] at ht
        have heq : (Δ \ b.posVars.erase x) ∩ b.posVars = {x} := by
          ext y
          simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨_, hne⟩, hyb⟩
            by_contra hne'
            exact hne ⟨hne', hyb⟩
          · rintro rfl
            exact ⟨⟨hxΔ, fun h => h.1 rfl⟩, hxb⟩
        rw [heq] at ht
        exact ht
      have hf := h1 x hxΔ
      rw [Form.eval, ha_x, hb_x] at hf
      cases hf
    simp only [Form.posVars]
    rw [Finset.card_union_of_disjoint hdisAB, hPaEq, hPbEq]
    omega

private lemma exact_margin_two {k : Nat} {A₀ B₀ : Finset (Fin k)} (hsub : A₀ ⊆ B₀)
    {p q : Nat} (hp0 : 0 < p) (hq0 : 0 < q) (hpq2 : p = 2 ∨ q = 2)
    {F : Form k}
    (hlow : ∀ Y : Finset (Fin k), (Y \ A₀).card < p → (A₀ \ Y).card < q → F.eval Y = false)
    (hhigh : ∀ Y : Finset (Fin k), (Y \ B₀).card < p → (B₀ \ Y).card < q → F.eval Y = true)
    (hocc : F.occ.1 + F.occ.2 ≤ p * q) :
    F.posVars.card = p * q ∧ F.posVars ⊆ B₀ \ A₀ := by

  have hp2_case : ∀ {A₁ B₁ : Finset (Fin k)} (hsub1 : A₁ ⊆ B₁)
      {q1 : Nat} (hq1 : 0 < q1) {G : Form k},
      (∀ Y : Finset (Fin k), (Y \ A₁).card < 2 → (A₁ \ Y).card < q1 → G.eval Y = false) →
      (∀ Y : Finset (Fin k), (Y \ B₁).card < 2 → (B₁ \ Y).card < q1 → G.eval Y = true) →
      G.occ.1 + G.occ.2 ≤ 2 * q1 →
      G.posVars.card = 2 * q1 ∧ G.posVars ⊆ B₁ \ A₁ := by
    intro A₁ B₁ hsub1 q1 hq1 G hlo hhi hoc
    let Δ := B₁ \ A₁
    have hdis : Disjoint A₁ Δ := Finset.disjoint_sdiff
    have hAΔ : A₁ ∪ Δ = B₁ := Finset.union_sdiff_of_subset hsub1
    have h0 : G.eval (A₁ ∪ ∅) = false := by
      apply hlo (A₁ ∪ ∅)
      · simp
      · simp [hq1]
    have h1 : ∀ j ∈ Δ, G.eval (A₁ ∪ {j}) = false := by
      intro j hj
      apply hlo (A₁ ∪ {j})
      · have hss : (A₁ ∪ {j}) \ A₁ ⊆ {j} := by
          intro x hx; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton] at hx ⊢
          exact hx.1.resolve_left hx.2
        exact (Finset.card_le_card hss).trans_lt (by simp)
      · have hemp : A₁ \ (A₁ ∪ {j}) = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr Finset.subset_union_left
        rw [hemp]; simp [hq1]
    have hV : ∀ S : Finset (Fin k), S ⊆ Δ → S.card < q1 → G.eval (A₁ ∪ (Δ \ S)) = true := by
      intro S hSsub hScard
      apply hhi (A₁ ∪ (Δ \ S))
      · have hemp : (A₁ ∪ (Δ \ S)) \ B₁ = ∅ := by
          rw [Finset.sdiff_eq_empty_iff_subset, ← hAΔ]
          exact Finset.union_subset_union_right Finset.sdiff_subset
        rw [hemp]; simp
      · have hss : B₁ \ (A₁ ∪ (Δ \ S)) ⊆ S := by
          intro x hx
          rw [← hAΔ, Finset.mem_sdiff, Finset.mem_union, Finset.mem_union, not_or] at hx
          rcases hx.1 with hA | hΔ
          · exact (hx.2.1 hA).elim
          · by_contra hxS
            exact hx.2.2 (Finset.mem_sdiff.mpr ⟨hΔ, hxS⟩)
        exact (Finset.card_le_card hss).trans_lt hScard
    let Uall : Set (Finset (Fin k)) := {x | x = ∅ ∨ ∃ j ∈ Δ, x = {j}}
    let Vall : Set (Finset (Fin k)) := {y | y ⊆ Δ ∧ (Δ \ y).card < q1}
    have hSing : SingSet Δ Uall = Δ := by
      ext j; rw [mem_singSet]; exact ⟨fun h => h.1, fun h => ⟨h, Or.inr ⟨j, h, rfl⟩⟩⟩
    have hSep : Sep A₁ G Uall Vall := by
      refine ⟨?_, ?_⟩
      · rintro x (rfl | ⟨j, hj, rfl⟩)
        · exact h0
        · exact h1 j hj
      · intro y ⟨hyΔ, hyc⟩
        have heq : Δ \ (Δ \ y) = y := Finset.sdiff_sdiff_eq_self hyΔ
        have := hV (Δ \ y) Finset.sdiff_subset hyc
        rwa [heq] at this
    obtain ⟨K, hKsub, hKcov, hKcard⟩ := scalar_p2 hdis G Uall Vall (fun x hx => hx) (Or.inl rfl) (fun y hy => hy.1) hSep
    have hKΔ : K ⊆ Δ := hKsub.trans Finset.inter_subset_right
    rw [hSing, Finset.inter_eq_left.mpr hKΔ] at hKcard
    have hKq : q1 ≤ K.card := by
      by_contra hlt; push_neg at hlt
      have hmem : Δ \ K ∈ Vall := by
        refine ⟨Finset.sdiff_subset, ?_⟩
        rw [Finset.sdiff_sdiff_eq_self hKΔ]; exact hlt
      obtain ⟨w, hw⟩ := hKcov (Δ \ K) hmem
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw).1).2 (Finset.mem_inter.mp hw).2
    have hvp_le : G.vp Δ ≤ G.occ.1 := G.vp_le_occ1 Δ
    have hvp_eq : G.vp Δ = G.occ.1 + G.occ.2 := by omega
    have hpm : G.PureMono Δ := Form.pureMono_of_vp_eq hvp_eq

    let G' := G.simpConst
    have hpm' : G'.PureMono Δ := Form.pureMono_simpConst hpm
    have hnc' : G'.NoConst := by
      rcases G.simpConst_noConst_or_const with ⟨b, hb⟩ | hnc
      · cases b
        · have ht := hV ∅ (Finset.empty_subset _) hq1
          rw [← G.eval_simpConst, hb] at ht; simp [Form.eval] at ht
        · have hf := h0
          rw [← G.eval_simpConst, hb] at hf; simp [Form.eval] at hf
      · exact hnc
    have hcard' : G'.posVars.card = 2 * q1 := by
      apply distinct_pure_mono hdis G' hq1 hpm' hnc'
      · intro j hj; rw [G.eval_simpConst]; exact h1 j hj
      · intro S hS hSc; rw [G.eval_simpConst]; exact hV S hS hSc
      · exact (G.vp_simpConst_le Δ).trans (by omega)
    have hsub_pv : G'.posVars ⊆ G.posVars := G.posVars_simpConst_subset
    have hcard_le : G.posVars.card ≤ 2 * q1 := G.posVars_card_le_occ1.trans (by omega)
    have hcard_ge : 2 * q1 ≤ G.posVars.card := hcard' ▸ Finset.card_le_card hsub_pv
    exact ⟨by omega, Form.posVars_subset_of_pureMono hpm⟩
  rcases hpq2 with rfl | rfl
  · exact hp2_case hsub hq0 hlow hhigh hocc
  ·
    let A₁ := Finset.univ \ B₀
    let B₁ := Finset.univ \ A₀
    have hsub1 : A₁ ⊆ B₁ := Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hsub
    have hdiff : B₁ \ A₁ = B₀ \ A₀ := by
      ext x; simp only [A₁, B₁, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]; tauto
    have hlo1 : ∀ Y : Finset (Fin k), (Y \ A₁).card < 2 → (A₁ \ Y).card < p → F.dual.eval Y = false := by
      intro Y h1 h2
      rw [Form.eval_dual]
      have hY1 : (Finset.univ \ Y) \ B₀ = A₁ \ Y := by
        ext x; simp only [A₁, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
      have hY2 : B₀ \ (Finset.univ \ Y) = Y \ A₁ := by
        ext x; simp only [A₁, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]; tauto
      have := hhigh (Finset.univ \ Y) (by rwa [hY1]) (by rwa [hY2])
      rw [this]; rfl
    have hhi1 : ∀ Y : Finset (Fin k), (Y \ B₁).card < 2 → (B₁ \ Y).card < p → F.dual.eval Y = true := by
      intro Y h1 h2
      rw [Form.eval_dual]
      have hY1 : (Finset.univ \ Y) \ A₀ = B₁ \ Y := by
        ext x; simp only [B₁, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
      have hY2 : A₀ \ (Finset.univ \ Y) = Y \ B₁ := by
        ext x; simp only [B₁, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]; tauto
      have := hlow (Finset.univ \ Y) (by rwa [hY1]) (by rwa [hY2])
      rw [this]; rfl
    have hoc1 : F.dual.occ.1 + F.dual.occ.2 ≤ 2 * p := by
      rw [Form.occ_dual]; omega
    obtain ⟨hc, hs⟩ := hp2_case hsub1 hp0 hlo1 hhi1 hoc1
    rw [Form.posVars_dual] at hc hs
    rw [hdiff] at hs
    exact ⟨by omega, hs⟩

private def compileAux {k : Nat} : Form k → List Gate → List Gate × Nat
  | .const false, gs => (gs, k)
  | .const true, gs => (gs, k + 1)
  | .lit j true, gs => (gs, j.val)
  | .lit j false, gs => (gs ++ [⟨.not, [j.val]⟩], k + 2 + gs.length)
  | .and a b, gs =>
    let (gs1, wa) := compileAux a gs
    let (gs2, wb) := compileAux b gs1
    (gs2 ++ [⟨.and, [wa, wb]⟩], k + 2 + gs2.length)
  | .or a b, gs =>
    let (gs1, wa) := compileAux a gs
    let (gs2, wb) := compileAux b gs1
    (gs2 ++ [⟨.or, [wa, wb]⟩], k + 2 + gs2.length)

private def compile {k : Nat} (F : Form k) : Circuit :=
  let (gs, out) := compileAux F []
  ⟨gs, out⟩

private lemma foldl_append_prefix {α β : Type*} (f : List α → β → List α)
    (hstep : ∀ xs b, ∃ y, f xs b = xs ++ [y])
    (gs : List β) (xs : List α) :
    xs.length ≤ (gs.foldl f xs).length ∧
    ∀ w < xs.length, (gs.foldl f xs).getD w = xs.getD w := by
  induction gs generalizing xs with
  | nil => exact ⟨le_rfl, fun _ _ => rfl⟩
  | cons g gs ih =>
    obtain ⟨y, hy⟩ := hstep xs g
    have hlen : (f xs g).length = xs.length + 1 := by rw [hy, List.length_append, List.length_singleton]
    obtain ⟨h1, h2⟩ := ih (f xs g)
    refine ⟨by rw [List.foldl_cons]; omega, fun w hw => ?_⟩
    rw [List.foldl_cons, h2 w (by omega), hy]
    funext d
    rw [getD_append_eq, if_pos hw]

private lemma foldl_length_add {α : Type*} (f : List α → Gate → List α)
    (hf : ∀ xs g, ∃ y, f xs g = xs ++ [y]) (gs : List Gate) (xs : List α) :
    (gs.foldl f xs).length = xs.length + gs.length := by
  induction gs generalizing xs with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨y, hy⟩ := hf xs g
    rw [List.foldl_cons, ih, hy, List.length_append, List.length_singleton, List.length_cons]
    omega

private lemma compileAux_spec {k : Nat} (F : Form k) :
    ∀ (gs : List Gate),
      (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
      (∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨.and, []⟩).inputs, i < k + 2 + j) →
      let (gs', w) := compileAux F gs
      (∃ ext, gs' = gs ++ ext) ∧
      w < k + 2 + gs'.length ∧
      (∀ g ∈ gs', g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) ∧
      (∀ j < gs'.length, ∀ i ∈ (gs'.getD j ⟨.and, []⟩).inputs, i < k + 2 + j) ∧
      (∀ Y : Finset (Fin k),
        ((⟨gs', w⟩ : Circuit).wires (List.ofFn (fun j : Fin k => decide (j ∈ Y)) ++ [false, true])).getD w false =
          F.eval Y) ∧
      delayC k 1 1 ⟨gs', w⟩ = F.depth ∧
      occC (Finset.univ : Finset (Fin k)) ⟨gs', w⟩ = F.occ := by
  let stepB := fun (ws : List Bool) (g : Gate) => ws ++ [g.op.eval (g.inputs.map fun i => ws.getD i false)]
  let stepT := fun (ts : List Nat) (g : Gate) =>
    let mx := g.inputs.foldl (fun v j => max v (ts.getD j 0)) 0
    ts ++ [if g.op = GateOp.not then ((g.inputs.head?.map (fun j => ts.getD j 0)).getD 0)
      else mx + (if g.op = GateOp.and then 1 else 1)]
  let stepZ := fun (zs : List (Nat × Nat)) (g : Gate) =>
    let ab := g.inputs.foldl (fun (acc : Nat × Nat) j =>
      let z := zs.getD j (0, 0)
      (acc.1 + z.1, acc.2 + z.2)) (0, 0)
    let h := (g.inputs.head?.map (fun j => zs.getD j (0, 0))).getD (0, 0)
    zs ++ [if g.op = GateOp.not then (h.2, h.1) else ab]
  have hprefB : ∀ (gs ext : List Gate) (xs : List Bool) (w : Nat),
      w < xs.length + gs.length →
      ((gs ++ ext).foldl stepB xs).getD w false = (gs.foldl stepB xs).getD w false := by
    intro gs ext xs w hw
    rw [List.foldl_append]
    have h1 := foldl_append_prefix stepB (fun s g => ⟨_, rfl⟩) ext (gs.foldl stepB xs)
    have hlen : (gs.foldl stepB xs).length = xs.length + gs.length := foldl_length_add stepB (fun s g => ⟨_, rfl⟩) gs xs
    exact congrFun (h1.2 w (by omega)) false
  have hprefT : ∀ (gs ext : List Gate) (xs : List Nat) (w : Nat),
      w < xs.length + gs.length →
      ((gs ++ ext).foldl stepT xs).getD w 0 = (gs.foldl stepT xs).getD w 0 := by
    intro gs ext xs w hw
    rw [List.foldl_append]
    have h1 := foldl_append_prefix stepT (fun s g => ⟨_, rfl⟩) ext (gs.foldl stepT xs)
    have hlen : (gs.foldl stepT xs).length = xs.length + gs.length := foldl_length_add stepT (fun s g => ⟨_, rfl⟩) gs xs
    exact congrFun (h1.2 w (by omega)) 0
  have hprefZ : ∀ (gs ext : List Gate) (xs : List (Nat × Nat)) (w : Nat),
      w < xs.length + gs.length →
      ((gs ++ ext).foldl stepZ xs).getD w (0, 0) = (gs.foldl stepZ xs).getD w (0, 0) := by
    intro gs ext xs w hw
    rw [List.foldl_append]
    have h1 := foldl_append_prefix stepZ (fun s g => ⟨_, rfl⟩) ext (gs.foldl stepZ xs)
    have hlen : (gs.foldl stepZ xs).length = xs.length + gs.length := foldl_length_add stepZ (fun s g => ⟨_, rfl⟩) gs xs
    exact congrFun (h1.2 w (by omega)) (0, 0)
  have hbase_B : ∀ (gs : List Gate) (Y : Finset (Fin k)) (w : Nat), w < k + 2 →
      (gs.foldl stepB (List.ofFn (fun j : Fin k => decide (j ∈ Y)) ++ [false, true])).getD w false =
        (List.ofFn (fun j : Fin k => decide (j ∈ Y)) ++ [false, true]).getD w false := by
    intro gs Y w hw
    have h1 := hprefB [] gs (List.ofFn (fun j : Fin k => decide (j ∈ Y)) ++ [false, true]) w (by simp; omega)
    simpa using h1
  have hbase_T : ∀ (gs : List Gate) (w : Nat), w < k + 2 →
      (gs.foldl stepT (List.replicate (k + 2) 0)).getD w 0 = 0 := by
    intro gs w hw
    have h1 := hprefT [] gs (List.replicate (k + 2) 0) w (by simp; omega)
    simp only [List.nil_append, List.foldl_nil] at h1
    rw [h1, List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hw]; rfl
  have hbase_Z : ∀ (gs : List Gate) (w : Nat), w < k + 2 →
      (gs.foldl stepZ (List.ofFn (fun j : Fin k => ((if j ∈ (Finset.univ : Finset (Fin k)) then 1 else 0, 0) : Nat × Nat)) ++ [(0, 0), (0, 0)])).getD w (0, 0) =
        (if w < k then (1, 0) else (0, 0)) := by
    intro gs w hw
    let xs := List.ofFn (fun j : Fin k => ((if j ∈ (Finset.univ : Finset (Fin k)) then 1 else 0, 0) : Nat × Nat)) ++ [(0, 0), (0, 0)]
    have h1 := hprefZ [] gs xs w (by simp [xs]; omega)
    simp only [List.nil_append, List.foldl_nil] at h1
    rw [h1]
    simp only [xs, List.getD_eq_getElem?_getD]
    by_cases hwk : w < k
    · rw [if_pos hwk, List.getElem?_append_left (by simp [hwk])]; simp [hwk]
    · rw [if_neg hwk, List.getElem?_append_right (by simp; omega)]
      simp only [List.length_ofFn]
      have : w - k = 0 ∨ w - k = 1 := by omega
      rcases this with h | h <;> simp [h]
  induction F with
  | const b =>
    intro gs hF hRB
    cases b
    · refine ⟨⟨[], (List.append_nil gs).symm⟩, by omega, hF, hRB, ?_, ?_, ?_⟩
      · intro Y
        simp only [compileAux, Circuit.wires]
        rw [hbase_B gs Y k (by omega)]
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, Form.eval]
      · simp only [compileAux, delayC, Form.depth]; exact hbase_T gs k (by omega)
      · simp only [compileAux, occC, Form.occ]; rw [hbase_Z gs k (by omega)]; simp
    · refine ⟨⟨[], (List.append_nil gs).symm⟩, by omega, hF, hRB, ?_, ?_, ?_⟩
      · intro Y
        simp only [compileAux, Circuit.wires]
        rw [hbase_B gs Y (k + 1) (by omega)]
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, Form.eval]
      · simp only [compileAux, delayC, Form.depth]; exact hbase_T gs (k + 1) (by omega)
      · simp only [compileAux, occC, Form.occ]; rw [hbase_Z gs (k + 1) (by omega)]; simp
  | lit j pol =>
    intro gs hF hRB
    cases pol
    ·
      simp only [compileAux]
      refine ⟨⟨[⟨.not, [j.val]⟩], rfl⟩, by simp, ?_, ?_, ?_, ?_, ?_⟩
      · intro g hg
        simp only [List.mem_append, List.mem_singleton] at hg
        rcases hg with h | rfl
        · exact hF g h
        · exact ⟨Or.inr (Or.inr rfl), by simp⟩
      · intro idx hidx i hi
        rw [getD_append_eq] at hi
        by_cases h1 : idx < gs.length
        · rw [if_pos h1] at hi; exact hRB idx h1 i hi
        · have heq : idx = gs.length := by simp at hidx; omega
          rw [if_neg h1, if_pos heq] at hi
          simp only [List.mem_singleton] at hi; subst hi; omega
      · intro Y
        let xs := List.ofFn (fun j : Fin k => decide (j ∈ Y)) ++ [false, true]
        set ws := gs.foldl stepB xs with hws
        have hlen : ws.length = k + 2 + gs.length := by
          have := foldl_length_add stepB (fun s g => ⟨_, rfl⟩) gs xs
          simpa [ws, xs] using this
        change ((gs ++ [Gate.mk .not [j.val]]).foldl stepB xs).getD (k + 2 + gs.length) false = _
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← hws]
        dsimp only [stepB]
        rw [getD_append_eq, hlen, if_neg (Nat.lt_irrefl _), if_pos rfl]
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.headD_cons, Form.eval, Bool.false_eq_true, ↓reduceIte]
        rw [hws, hbase_B gs Y j.val (by omega)]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [j.isLt])]
        simp [j.isLt]
      · let xs := List.replicate (k + 2) 0
        set ws := gs.foldl stepT xs with hws
        have hlen : ws.length = k + 2 + gs.length := by
          have := foldl_length_add stepT (fun s g => ⟨_, rfl⟩) gs xs
          simpa [ws, xs] using this
        change ((gs ++ [Gate.mk .not [j.val]]).foldl stepT xs).getD (k + 2 + gs.length) 0 = 0
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← hws]
        dsimp only [stepT]
        rw [getD_append_eq, hlen, if_neg (Nat.lt_irrefl _), if_pos rfl]
        simp only [↓reduceIte, List.head?_cons, Option.map_some, Option.getD_some]
        rw [hws]; exact hbase_T gs j.val (by omega)
      · let xs := List.ofFn (fun j : Fin k => ((if j ∈ (Finset.univ : Finset (Fin k)) then 1 else 0, 0) : Nat × Nat)) ++ [(0, 0), (0, 0)]
        set ws := gs.foldl stepZ xs with hws
        have hlen : ws.length = k + 2 + gs.length := by
          have := foldl_length_add stepZ (fun s g => ⟨_, rfl⟩) gs xs
          simpa [ws, xs] using this
        change ((gs ++ [Gate.mk .not [j.val]]).foldl stepZ xs).getD (k + 2 + gs.length) (0, 0) = (0, 1)
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← hws]
        dsimp only [stepZ]
        rw [getD_append_eq, hlen, if_neg (Nat.lt_irrefl _), if_pos rfl]
        simp only [↓reduceIte, List.head?_cons, Option.map_some, Option.getD_some]
        rw [hws, hbase_Z gs j.val (by omega), if_pos j.isLt]
    ·
      simp only [compileAux]
      refine ⟨⟨[], by simp⟩, by omega, hF, hRB, ?_, ?_, ?_⟩
      · intro Y
        simp only [Circuit.wires]
        rw [hbase_B gs Y j.val (by omega)]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [j.isLt])]
        simp [j.isLt, Form.eval]
      · simp only [delayC, Form.depth]; exact hbase_T gs j.val (by omega)
      · simp only [occC, Form.occ, ↓reduceIte]; rw [hbase_Z gs j.val (by omega), if_pos j.isLt]
  | and a b iha ihb =>
    intro gs hF hRB
    simp only [compileAux]
    obtain ⟨⟨ext1, hext1⟩, hwa, hFa, hRBa, heva, hdpa, hoca⟩ := iha gs hF hRB
    set p1 := compileAux a gs with hp1
    obtain ⟨⟨ext2, hext2⟩, hwb, hFb, hRBb, hevb, hdpb, hocb⟩ := ihb p1.1 hFa hRBa
    set p2 := compileAux b p1.1 with hp2
    have hwa2 : p1.2 < k + 2 + p2.1.length := by rw [hext2, List.length_append]; omega
    refine ⟨⟨ext1 ++ ext2 ++ [⟨.and, [p1.2, p2.2]⟩], by rw [hext2, hext1]; simp [List.append_assoc]⟩,
      by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_append, List.mem_singleton] at hg
      rcases hg with h | rfl
      · exact hFb g h
      · exact ⟨Or.inl rfl, by simp⟩
    · intro idx hidx i hi
      rw [getD_append_eq] at hi
      by_cases h1 : idx < p2.1.length
      · rw [if_pos h1] at hi; exact hRBb idx h1 i hi
      · have heq : idx = p2.1.length := by simp at hidx; omega
        rw [if_neg h1, if_pos heq] at hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> omega
    · intro Y
      let xs := List.ofFn (fun j : Fin k => decide (j ∈ Y)) ++ [false, true]
      set ws := p2.1.foldl stepB xs with hws
      have hlen2 : ws.length = k + 2 + p2.1.length := by
        have := foldl_length_add stepB (fun s g => ⟨_, rfl⟩) p2.1 xs; simpa [ws, xs] using this
      change ((p2.1 ++ [Gate.mk .and [p1.2, p2.2]]).foldl stepB xs).getD (k + 2 + p2.1.length) false = _
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← hws]
      dsimp only [stepB]
      rw [getD_append_eq, hlen2, if_neg (Nat.lt_irrefl _), if_pos rfl]
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true, Form.eval]
      have ha' : ws.getD p1.2 false = a.eval Y := by
        rw [hws, hext2, hprefB p1.1 ext2 xs p1.2 (by simp [xs]; omega)]; exact heva Y
      have hb' : ws.getD p2.2 false = b.eval Y := by rw [hws]; exact hevb Y
      rw [ha', hb']
    · let xs := List.replicate (k + 2) 0
      set ws := p2.1.foldl stepT xs with hws
      have hlen2 : ws.length = k + 2 + p2.1.length := by
        have := foldl_length_add stepT (fun s g => ⟨_, rfl⟩) p2.1 xs; simpa [ws, xs] using this
      change ((p2.1 ++ [Gate.mk .and [p1.2, p2.2]]).foldl stepT xs).getD (k + 2 + p2.1.length) 0 = max a.depth b.depth + 1
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← hws]
      dsimp only [stepT]
      rw [getD_append_eq, hlen2, if_neg (Nat.lt_irrefl _), if_pos rfl]
      simp only [reduceCtorEq, ↓reduceIte, List.foldl_cons, List.foldl_nil, Nat.zero_max]
      have ha' : ws.getD p1.2 0 = a.depth := by
        rw [hws, hext2, hprefT p1.1 ext2 xs p1.2 (by simp [xs]; omega)]; exact hdpa
      have hb' : ws.getD p2.2 0 = b.depth := by rw [hws]; exact hdpb
      rw [ha', hb']
    · let xs := List.ofFn (fun j : Fin k => ((if j ∈ (Finset.univ : Finset (Fin k)) then 1 else 0, 0) : Nat × Nat)) ++ [(0, 0), (0, 0)]
      set ws := p2.1.foldl stepZ xs with hws
      have hlen2 : ws.length = k + 2 + p2.1.length := by
        have := foldl_length_add stepZ (fun s g => ⟨_, rfl⟩) p2.1 xs; simpa [ws, xs] using this
      change ((p2.1 ++ [Gate.mk .and [p1.2, p2.2]]).foldl stepZ xs).getD (k + 2 + p2.1.length) (0, 0) = (a.occ.1 + b.occ.1, a.occ.2 + b.occ.2)
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← hws]
      dsimp only [stepZ]
      rw [getD_append_eq, hlen2, if_neg (Nat.lt_irrefl _), if_pos rfl]
      simp only [reduceCtorEq, ↓reduceIte, List.foldl_cons, List.foldl_nil, Nat.zero_add]
      have ha' : ws.getD p1.2 (0, 0) = a.occ := by
        rw [hws, hext2, hprefZ p1.1 ext2 xs p1.2 (by simp [xs]; omega)]; exact hoca
      have hb' : ws.getD p2.2 (0, 0) = b.occ := by rw [hws]; exact hocb
      rw [ha', hb']
  | or a b iha ihb =>
    intro gs hF hRB
    simp only [compileAux]
    obtain ⟨⟨ext1, hext1⟩, hwa, hFa, hRBa, heva, hdpa, hoca⟩ := iha gs hF hRB
    set p1 := compileAux a gs with hp1
    obtain ⟨⟨ext2, hext2⟩, hwb, hFb, hRBb, hevb, hdpb, hocb⟩ := ihb p1.1 hFa hRBa
    set p2 := compileAux b p1.1 with hp2
    have hwa2 : p1.2 < k + 2 + p2.1.length := by rw [hext2, List.length_append]; omega
    refine ⟨⟨ext1 ++ ext2 ++ [⟨.or, [p1.2, p2.2]⟩], by rw [hext2, hext1]; simp [List.append_assoc]⟩,
      by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_append, List.mem_singleton] at hg
      rcases hg with h | rfl
      · exact hFb g h
      · exact ⟨Or.inr (Or.inl rfl), by simp⟩
    · intro idx hidx i hi
      rw [getD_append_eq] at hi
      by_cases h1 : idx < p2.1.length
      · rw [if_pos h1] at hi; exact hRBb idx h1 i hi
      · have heq : idx = p2.1.length := by simp at hidx; omega
        rw [if_neg h1, if_pos heq] at hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> omega
    · intro Y
      let xs := List.ofFn (fun j : Fin k => decide (j ∈ Y)) ++ [false, true]
      set ws := p2.1.foldl stepB xs with hws
      have hlen2 : ws.length = k + 2 + p2.1.length := by
        have := foldl_length_add stepB (fun s g => ⟨_, rfl⟩) p2.1 xs; simpa [ws, xs] using this
      change ((p2.1 ++ [Gate.mk .or [p1.2, p2.2]]).foldl stepB xs).getD (k + 2 + p2.1.length) false = _
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← hws]
      dsimp only [stepB]
      rw [getD_append_eq, hlen2, if_neg (Nat.lt_irrefl _), if_pos rfl]
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false, Form.eval]
      have ha' : ws.getD p1.2 false = a.eval Y := by
        rw [hws, hext2, hprefB p1.1 ext2 xs p1.2 (by simp [xs]; omega)]; exact heva Y
      have hb' : ws.getD p2.2 false = b.eval Y := by rw [hws]; exact hevb Y
      rw [ha', hb']
    · let xs := List.replicate (k + 2) 0
      set ws := p2.1.foldl stepT xs with hws
      have hlen2 : ws.length = k + 2 + p2.1.length := by
        have := foldl_length_add stepT (fun s g => ⟨_, rfl⟩) p2.1 xs; simpa [ws, xs] using this
      change ((p2.1 ++ [Gate.mk .or [p1.2, p2.2]]).foldl stepT xs).getD (k + 2 + p2.1.length) 0 = max a.depth b.depth + 1
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← hws]
      dsimp only [stepT]
      rw [getD_append_eq, hlen2, if_neg (Nat.lt_irrefl _), if_pos rfl]
      simp only [reduceCtorEq, ↓reduceIte, List.foldl_cons, List.foldl_nil, Nat.zero_max]
      have ha' : ws.getD p1.2 0 = a.depth := by
        rw [hws, hext2, hprefT p1.1 ext2 xs p1.2 (by simp [xs]; omega)]; exact hdpa
      have hb' : ws.getD p2.2 0 = b.depth := by rw [hws]; exact hdpb
      rw [ha', hb']
    · let xs := List.ofFn (fun j : Fin k => ((if j ∈ (Finset.univ : Finset (Fin k)) then 1 else 0, 0) : Nat × Nat)) ++ [(0, 0), (0, 0)]
      set ws := p2.1.foldl stepZ xs with hws
      have hlen2 : ws.length = k + 2 + p2.1.length := by
        have := foldl_length_add stepZ (fun s g => ⟨_, rfl⟩) p2.1 xs; simpa [ws, xs] using this
      change ((p2.1 ++ [Gate.mk .or [p1.2, p2.2]]).foldl stepZ xs).getD (k + 2 + p2.1.length) (0, 0) = (a.occ.1 + b.occ.1, a.occ.2 + b.occ.2)
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← hws]
      dsimp only [stepZ]
      rw [getD_append_eq, hlen2, if_neg (Nat.lt_irrefl _), if_pos rfl]
      simp only [reduceCtorEq, ↓reduceIte, List.foldl_cons, List.foldl_nil, Nat.zero_add]
      have ha' : ws.getD p1.2 (0, 0) = a.occ := by
        rw [hws, hext2, hprefZ p1.1 ext2 xs p1.2 (by simp [xs]; omega)]; exact hoca
      have hb' : ws.getD p2.2 (0, 0) = b.occ := by rw [hws]; exact hocb
      rw [ha', hb']

private lemma compile_spec {k : Nat} (F : Form k) :
    validC k (compile F) ∧
    (∀ Y : Finset (Fin k), runC (compile F) Y = F.eval Y) ∧
    delayC k 1 1 (compile F) = F.depth ∧
    occC (Finset.univ : Finset (Fin k)) (compile F) = F.occ := by
  obtain ⟨_, hw, hF, hRB, hev, hdp, hoc⟩ := compileAux_spec F [] (by simp) (by simp)
  refine ⟨⟨hF, ?_, hw⟩, hev, hdp, hoc⟩
  intro j hj i hi
  dsimp only [compile] at hj
  have h1 := hRB j hj i
  have hi' : i ∈ ((compileAux F []).1.getD j ⟨.and, []⟩).inputs := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    simpa [compile, NestedCover.gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using hi
  exact h1 hi'

private def balAnd {k : Nat} : List (Form k) → Form k
  | [] => .const true
  | [f] => f
  | a :: b :: rest =>
    let fs := a :: b :: rest
    let m := fs.length / 2
    .and (balAnd (fs.take m)) (balAnd (fs.drop m))
termination_by fs => fs.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

private def balOr {k : Nat} : List (Form k) → Form k
  | [] => .const false
  | [f] => f
  | a :: b :: rest =>
    let fs := a :: b :: rest
    let m := fs.length / 2
    .or (balOr (fs.take m)) (balOr (fs.drop m))
termination_by fs => fs.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

private lemma balAnd_eval {k : Nat} (fs : List (Form k)) (Y : Finset (Fin k)) :
    (balAnd fs).eval Y = fs.all (fun f => f.eval Y) := by
  induction hn : fs.length using Nat.strong_induction_on generalizing fs with
  | _ n ih =>
    match fs with
    | [] => simp [balAnd, Form.eval]
    | [f] => simp [balAnd]
    | f1 :: f2 :: rest =>
      have hlen : (f1 :: f2 :: rest).length ≥ 2 := by simp
      unfold balAnd
      simp only [Form.eval]
      set L := f1 :: f2 :: rest
      set m := L.length / 2
      have h1 : (L.take m).length < n := by rw [← hn, List.length_take]; omega
      have h2 : (L.drop m).length < n := by rw [← hn, List.length_drop]; omega
      rw [ih _ h1 (L.take m) rfl, ih _ h2 (L.drop m) rfl]
      rw [← List.all_append, List.take_append_drop]

private lemma balOr_eval {k : Nat} (fs : List (Form k)) (Y : Finset (Fin k)) :
    (balOr fs).eval Y = fs.any (fun f => f.eval Y) := by
  induction hn : fs.length using Nat.strong_induction_on generalizing fs with
  | _ n ih =>
    match fs with
    | [] => simp [balOr, Form.eval]
    | [f] => simp [balOr]
    | f1 :: f2 :: rest =>
      have hlen : (f1 :: f2 :: rest).length ≥ 2 := by simp
      unfold balOr
      simp only [Form.eval]
      set L := f1 :: f2 :: rest
      set m := L.length / 2
      have h1 : (L.take m).length < n := by rw [← hn, List.length_take]; omega
      have h2 : (L.drop m).length < n := by rw [← hn, List.length_drop]; omega
      rw [ih _ h1 (L.take m) rfl, ih _ h2 (L.drop m) rfl]
      rw [← List.any_append, List.take_append_drop]

private lemma clog2_half_le (n : Nat) (hn : 2 ≤ n) :
    Nat.clog 2 (n / 2) + 1 ≤ Nat.clog 2 n ∧ Nat.clog 2 (n - n / 2) + 1 ≤ Nat.clog 2 n := by
  have h1 : 1 < n := by omega
  rw [Nat.clog_of_one_lt (by omega : 1 < 2) h1]
  have hle1 : n / 2 ≤ (n + 2 - 1) / 2 := by omega
  have hle2 : n - n / 2 ≤ (n + 2 - 1) / 2 := by omega
  exact ⟨Nat.add_le_add_right (Nat.clog_mono_right 2 hle1) 1,
    Nat.add_le_add_right (Nat.clog_mono_right 2 hle2) 1⟩

private lemma balAnd_depth {k : Nat} (fs : List (Form k)) (d : Nat)
    (hd : ∀ f ∈ fs, f.depth ≤ d) :
    (balAnd fs).depth ≤ d + Nat.clog 2 fs.length := by
  induction hn : fs.length using Nat.strong_induction_on generalizing fs with
  | _ n ih =>
    match fs with
    | [] => simp [balAnd, Form.depth]
    | [f] =>
      simp only [balAnd]
      exact (hd f List.mem_cons_self).trans (Nat.le_add_right _ _)
    | f1 :: f2 :: rest =>
      unfold balAnd
      simp only [Form.depth]
      set L := f1 :: f2 :: rest
      set m := L.length / 2
      have h2 : 2 ≤ L.length := by simp [L]
      have hl1 : (L.take m).length = m := by rw [List.length_take]; omega
      have hl2 : (L.drop m).length = L.length - m := List.length_drop
      have ih1 := ih _ (by rw [← hn, hl1]; omega) (L.take m)
        (fun f hf => hd f (List.mem_of_mem_take hf)) rfl
      have ih2 := ih _ (by rw [← hn, hl2]; omega) (L.drop m)
        (fun f hf => hd f (List.mem_of_mem_drop hf)) rfl
      rw [hl1] at ih1; rw [hl2] at ih2
      have ⟨hc1, hc2⟩ := clog2_half_le L.length h2
      rw [← hn]
      dsimp only [m] at ih1 ih2 ⊢
      omega

private lemma balOr_depth {k : Nat} (fs : List (Form k)) (d : Nat)
    (hd : ∀ f ∈ fs, f.depth ≤ d) :
    (balOr fs).depth ≤ d + Nat.clog 2 fs.length := by
  induction hn : fs.length using Nat.strong_induction_on generalizing fs with
  | _ n ih =>
    match fs with
    | [] => simp [balOr, Form.depth]
    | [f] =>
      simp only [balOr]
      exact (hd f List.mem_cons_self).trans (Nat.le_add_right _ _)
    | f1 :: f2 :: rest =>
      unfold balOr
      simp only [Form.depth]
      set L := f1 :: f2 :: rest
      set m := L.length / 2
      have h2 : 2 ≤ L.length := by simp [L]
      have hl1 : (L.take m).length = m := by rw [List.length_take]; omega
      have hl2 : (L.drop m).length = L.length - m := List.length_drop
      have ih1 := ih _ (by rw [← hn, hl1]; omega) (L.take m)
        (fun f hf => hd f (List.mem_of_mem_take hf)) rfl
      have ih2 := ih _ (by rw [← hn, hl2]; omega) (L.drop m)
        (fun f hf => hd f (List.mem_of_mem_drop hf)) rfl
      rw [hl1] at ih1; rw [hl2] at ih2
      have ⟨hc1, hc2⟩ := clog2_half_le L.length h2
      rw [← hn]
      dsimp only [m] at ih1 ih2 ⊢
      omega

private lemma balAnd_occ {k : Nat} (fs : List (Form k)) :
    (balAnd fs).occ.1 + (balAnd fs).occ.2 = (fs.map (fun f => f.occ.1 + f.occ.2)).sum := by
  induction hn : fs.length using Nat.strong_induction_on generalizing fs with
  | _ n ih =>
    match fs with
    | [] => simp [balAnd, Form.occ]
    | [f] => simp [balAnd]
    | f1 :: f2 :: rest =>
      unfold balAnd
      simp only [Form.occ]
      set L := f1 :: f2 :: rest
      set m := L.length / 2
      have h2 : 2 ≤ L.length := by simp [L]
      have h1 : (L.take m).length < n := by rw [← hn, List.length_take]; omega
      have h2' : (L.drop m).length < n := by rw [← hn, List.length_drop]; omega
      have ih1 := ih _ h1 (L.take m) rfl
      have ih2 := ih _ h2' (L.drop m) rfl
      have hsum : (L.take m |>.map (fun f => f.occ.1 + f.occ.2)).sum +
          (L.drop m |>.map (fun f => f.occ.1 + f.occ.2)).sum =
          (L.map (fun f => f.occ.1 + f.occ.2)).sum := by
        rw [← List.sum_append, ← List.map_append, List.take_append_drop]
      omega

private lemma balOr_occ {k : Nat} (fs : List (Form k)) :
    (balOr fs).occ.1 + (balOr fs).occ.2 = (fs.map (fun f => f.occ.1 + f.occ.2)).sum := by
  induction hn : fs.length using Nat.strong_induction_on generalizing fs with
  | _ n ih =>
    match fs with
    | [] => simp [balOr, Form.occ]
    | [f] => simp [balOr]
    | f1 :: f2 :: rest =>
      unfold balOr
      simp only [Form.occ]
      set L := f1 :: f2 :: rest
      set m := L.length / 2
      have h2 : 2 ≤ L.length := by simp [L]
      have h1 : (L.take m).length < n := by rw [← hn, List.length_take]; omega
      have h2' : (L.drop m).length < n := by rw [← hn, List.length_drop]; omega
      have ih1 := ih _ h1 (L.take m) rfl
      have ih2 := ih _ h2' (L.drop m) rfl
      have hsum : (L.take m |>.map (fun f => f.occ.1 + f.occ.2)).sum +
          (L.drop m |>.map (fun f => f.occ.1 + f.occ.2)).sum =
          (L.map (fun f => f.occ.1 + f.occ.2)).sum := by
        rw [← List.sum_append, ← List.map_append, List.take_append_drop]
      omega

private def thrForm {k : Nat} : List (Fin k) → Nat → Form k
  | _, 0 => .const true
  | [], _ + 1 => .const false
  | j :: rest, t + 1 => .or (.and (.lit j true) (thrForm rest t)) (thrForm rest (t + 1))

private lemma thrForm_eval {k : Nat} (L : List (Fin k)) (t : Nat) (Y : Finset (Fin k)) :
    (thrForm L t).eval Y = decide (t ≤ (L.filter (fun j => decide (j ∈ Y))).length) := by
  induction L generalizing t with
  | nil =>
    cases t with
    | zero => simp [thrForm, Form.eval]
    | succ t => simp [thrForm, Form.eval]
  | cons j rest ih =>
    cases t with
    | zero => simp [thrForm, Form.eval]
    | succ t =>
      simp only [thrForm, Form.eval, ↓reduceIte, ih, List.filter_cons]
      by_cases hj : j ∈ Y
      · simp only [hj, decide_true, Bool.true_and, List.length_cons, Bool.or_eq_true, decide_eq_true_eq]
        by_cases h : t + 1 ≤ (rest.filter (fun x => decide (x ∈ Y))).length + 1
        · simp [h]; omega
        · simp [h]; omega
      · simp [hj]

private lemma exists_maximal_finset {n : Nat} (R : Fin n → Fin n → Prop)
    (hrefl : ∀ i, R i i)
    (htrans : ∀ i j h, R i j → R j h → R i h)
    (hanti : ∀ i j, R i j → R j i → i = j)
    (A : Finset (Fin n)) (hne : A.Nonempty) :
    ∃ m ∈ A, ∀ x ∈ A, R m x → x = m := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | _ c ih =>
    obtain ⟨a, ha⟩ := hne
    by_cases hm : ∀ x ∈ A, R a x → x = a
    · exact ⟨a, ha, hm⟩
    · push_neg at hm
      obtain ⟨b, hbA, hab, hba⟩ := hm
      let A' := A.filter (fun x => R b x)
      have hsub : A' ⊆ A.erase a := by
        intro x hx
        obtain ⟨hxA, hbx⟩ := Finset.mem_filter.mp hx
        refine Finset.mem_erase.mpr ⟨?_, hxA⟩
        intro hxa; rw [hxa] at hbx
        exact hba (hanti b a hbx hab)
      have hlt : A'.card < c := by
        rw [← hn]
        calc A'.card ≤ (A.erase a).card := Finset.card_le_card hsub
          _ < A.card := Finset.card_erase_lt_of_mem ha
      have hne' : A'.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hbA, hrefl b⟩⟩
      obtain ⟨m, hmA', hmax⟩ := ih A'.card hlt A' hne' rfl
      obtain ⟨hmA, hbm⟩ := Finset.mem_filter.mp hmA'
      refine ⟨m, hmA, fun x hxA hmx => hmax x (Finset.mem_filter.mpr ⟨hxA, htrans b m x hbm hmx⟩) hmx⟩

private theorem main_clean
    (n k : Nat) (R : Fin n → Fin n → Prop) (S T : Finset (Fin n)) (p q : Fin n → Nat)
    (hrefl : ∀ i, R i i) (htrans : ∀ i j h, R i j → R j h → R i h) (hanti : ∀ i j, R i j → R j i → i = j)
    (hTS : T ⊆ S) (hpq_pos : ∀ i, 0 < p i ∧ 0 < q i) (hS2 : ∀ i ∈ S, p i = 2 ∨ q i = 2)
    (hTpow : ∀ i ∈ T, ∃ u v : Nat, p i = 2 ^ u ∧ q i = 2 ^ v) :
    let ideal := fun (A : Finset (Fin n)) => ∀ i j, j ∈ A → R i j → i ∈ A
    let mono := fun (g : Finset (Fin n) → Finset (Fin k)) => ∀ A B, ideal A → ideal B → A ⊆ B → g A ⊆ g B
    let recovers := fun (g : Finset (Fin n) → Finset (Fin k)) (D : Fin n → Circuit) =>
      (∀ i, validC k (D i)) ∧ ∀ A, ideal A → ∀ Y i, (Y \ g A).card < p i → (g A \ Y).card < q i →
        runC (D i) Y = decide (i ∈ A)
    let limit := fun (D : Fin n → Circuit) => ∀ i ∈ S, if i ∈ T then
      delayC k 1 1 (D i) ≤ Nat.clog 2 (p i) + Nat.clog 2 (q i)
      else let m := occC (Finset.univ : Finset (Fin k)) (D i)
           m.1 + m.2 ≤ p i * q i
    let cost := fun i => if i ∈ S then p i * q i else p i + q i - 1
    (∀ g D, mono g → recovers g D → limit D →
      ∃ W : Fin n → Finset (Fin k), (∀ i ∈ S, (W i).card = p i * q i ∧
        ∀ j ∈ W i, ∀ A, ideal A → (j ∈ g A ↔ i ∈ A)) ∧
        ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (W i) (W j)) ∧
    ((∃ g D, mono g ∧ recovers g D ∧ limit D) ↔ Finset.univ.sum cost ≤ k) := by
  intro ideal mono recovers limit cost

  have hpart1 : ∀ g D, mono g → recovers g D → limit D →
      ∃ W : Fin n → Finset (Fin k), (∀ i ∈ S, (W i).card = p i * q i ∧
        ∀ j ∈ W i, ∀ A, ideal A → (j ∈ g A ↔ i ∈ A)) ∧
        ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (W i) (W j) := by
    intro g D hmono ⟨hval, hrec⟩ hlim

    have hunfold : ∀ i ∈ S, ∃ F : Form k,
        (∀ Y : Finset (Fin k), F.eval Y = runC (D i) Y) ∧ F.occ.1 + F.occ.2 ≤ p i * q i := by
      intro i hiS
      obtain ⟨F, hev, hdp, hoc⟩ := unfold_circuit (k := k) (D i) (hval i).1
      refine ⟨F, hev, ?_⟩
      have hli := hlim i hiS
      by_cases hiT : i ∈ T
      · rw [if_pos hiT] at hli
        obtain ⟨u, v, hpu, hqv⟩ := hTpow i hiT
        have hcu : Nat.clog 2 (p i) = u := by rw [hpu, Nat.clog_pow 2 u (by omega)]
        have hcv : Nat.clog 2 (q i) = v := by rw [hqv, Nat.clog_pow 2 v (by omega)]
        have hdl : F.depth ≤ u + v := by omega
        calc F.occ.1 + F.occ.2 ≤ 2 ^ F.depth := F.occ_le_pow_depth
          _ ≤ 2 ^ (u + v) := Nat.pow_le_pow_right (by omega) hdl
          _ = 2 ^ u * 2 ^ v := Nat.pow_add 2 u v
          _ = p i * q i := by rw [hpu, hqv]
      · rw [if_neg hiT] at hli
        simpa [hoc] using hli

    have hW_ex : ∀ i, ∃ Wi : Finset (Fin k), i ∈ S →
        Wi.card = p i * q i ∧ ∀ j ∈ Wi, ∀ A, ideal A → (j ∈ g A ↔ i ∈ A) := by
      intro i
      by_cases hiS : i ∈ S
      · obtain ⟨F, hev, hocc⟩ := hunfold i hiS
        refine ⟨F.posVars, fun _ => ?_⟩

        let Ilo : Finset (Fin n) := Finset.univ.filter (fun x => R x i)
        let Ilo' : Finset (Fin n) := Ilo.erase i
        have hIlo_id : ideal Ilo := fun a b hb hab => by
          simp only [Ilo, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
          exact htrans a b i hab hb
        have hIlo'_id : ideal Ilo' := fun a b hb hab => by
          obtain ⟨hbne, hbI⟩ := Finset.mem_erase.mp hb
          simp only [Ilo, Finset.mem_filter, Finset.mem_univ, true_and] at hbI
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrans a b i hab hbI⟩⟩
          intro hai; rw [hai] at hab
          exact hbne (hanti b i hbI hab)
        have hi_Ilo : i ∈ Ilo := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrefl i⟩
        have hi_Ilo' : i ∉ Ilo' := Finset.notMem_erase i Ilo
        have hsub_lo : g Ilo' ⊆ g Ilo := hmono Ilo' Ilo hIlo'_id hIlo_id (Finset.erase_subset _ _)
        have hlow_lo : ∀ Y : Finset (Fin k), (Y \ g Ilo').card < p i → (g Ilo' \ Y).card < q i → F.eval Y = false := by
          intro Y h1 h2; rw [hev Y, hrec Ilo' hIlo'_id Y i h1 h2]; simp [hi_Ilo']
        have hhigh_lo : ∀ Y : Finset (Fin k), (Y \ g Ilo).card < p i → (g Ilo \ Y).card < q i → F.eval Y = true := by
          intro Y h1 h2; rw [hev Y, hrec Ilo hIlo_id Y i h1 h2]; simp [hi_Ilo]
        obtain ⟨hcard_W, hsub_Wlo⟩ := exact_margin_two hsub_lo (hpq_pos i).1 (hpq_pos i).2 (hS2 i hiS)
          hlow_lo hhigh_lo hocc

        let Ihi' : Finset (Fin n) := Finset.univ.filter (fun x => ¬ R i x)
        let Ihi : Finset (Fin n) := insert i Ihi'
        have hIhi'_id : ideal Ihi' := fun a b hb hab => by
          simp only [Ihi', Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
          intro hia; exact hb (htrans i a b hia hab)
        have hIhi_id : ideal Ihi := fun a b hb hab => by
          rcases Finset.mem_insert.mp hb with hbi | hb'
          · rw [hbi] at hab
            by_cases hai : a = i
            · rw [hai]; exact Finset.mem_insert_self i _
            · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
              intro hia; exact hai (hanti a i hab hia)
          · exact Finset.mem_insert_of_mem (hIhi'_id a b hb' hab)
        have hi_Ihi' : i ∉ Ihi' := by simp [Ihi', hrefl i]
        have hi_Ihi : i ∈ Ihi := Finset.mem_insert_self i _
        have hsub_hi : g Ihi' ⊆ g Ihi := hmono Ihi' Ihi hIhi'_id hIhi_id (Finset.subset_insert _ _)
        have hlow_hi : ∀ Y : Finset (Fin k), (Y \ g Ihi').card < p i → (g Ihi' \ Y).card < q i → F.eval Y = false := by
          intro Y h1 h2; rw [hev Y, hrec Ihi' hIhi'_id Y i h1 h2]; simp [hi_Ihi']
        have hhigh_hi : ∀ Y : Finset (Fin k), (Y \ g Ihi).card < p i → (g Ihi \ Y).card < q i → F.eval Y = true := by
          intro Y h1 h2; rw [hev Y, hrec Ihi hIhi_id Y i h1 h2]; simp [hi_Ihi]
        obtain ⟨_, hsub_Whi⟩ := exact_margin_two hsub_hi (hpq_pos i).1 (hpq_pos i).2 (hS2 i hiS)
          hlow_hi hhigh_hi hocc
        refine ⟨hcard_W, fun j hjW A hAid => ?_⟩
        constructor
        · intro hjgA
          by_contra hiA
          have hAsub : A ⊆ Ihi' := fun x hxA =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hix => hiA (hAid i x hxA hix)⟩
          have hj_hi' : j ∈ g Ihi' := hmono A Ihi' hAid hIhi'_id hAsub hjgA
          exact (Finset.mem_sdiff.mp (hsub_Whi hjW)).2 hj_hi'
        · intro hiA
          have hIlo_sub : Ilo ⊆ A := fun x hxI =>
            hAid x i hiA (Finset.mem_filter.mp hxI).2
          have hj_lo : j ∈ g Ilo := (Finset.mem_sdiff.mp (hsub_Wlo hjW)).1
          exact hmono Ilo A hIlo_id hAid hIlo_sub hj_lo
      · exact ⟨∅, fun h => (hiS h).elim⟩
    choose W hW using hW_ex
    refine ⟨W, fun i hiS => hW i hiS, fun i hiS j hjS hij => ?_⟩
    rw [Finset.disjoint_left]
    intro x hxi hxj
    by_cases hRij : R i j
    · have hnotRji : ¬ R j i := fun hRji => hij (hanti i j hRij hRji)
      let Ii : Finset (Fin n) := Finset.univ.filter (fun u => R u i)
      have hIi_id : ideal Ii := fun a b hb hab => by
        simp only [Ii, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        exact htrans a b i hab hb
      have hi_mem : i ∈ Ii := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrefl i⟩
      have hj_nmem : j ∉ Ii := by simp [Ii, hnotRji]
      have hx_in : x ∈ g Ii := ((hW i hiS).2 x hxi Ii hIi_id).mpr hi_mem
      have hx_out : x ∉ g Ii := fun h => hj_nmem (((hW j hjS).2 x hxj Ii hIi_id).mp h)
      exact hx_out hx_in
    · let Ij : Finset (Fin n) := Finset.univ.filter (fun u => R u j)
      have hIj_id : ideal Ij := fun a b hb hab => by
        simp only [Ij, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        exact htrans a b j hab hb
      have hj_mem : j ∈ Ij := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrefl j⟩
      have hi_nmem : i ∉ Ij := by simp [Ij, hRij]
      have hx_in : x ∈ g Ij := ((hW j hjS).2 x hxj Ij hIj_id).mpr hj_mem
      have hx_out : x ∉ g Ij := fun h => hi_nmem (((hW i hiS).2 x hxi Ij hIj_id).mp h)
      exact hx_out hx_in
  refine ⟨hpart1, ?_⟩
  constructor
  ·
    rintro ⟨g, D, hmono, hrec, hlim⟩
    obtain ⟨W, hWprop, _⟩ := hpart1 g D hmono hrec hlim
    have hsum_ideal : ∀ A : Finset (Fin n), ideal A → A.sum cost ≤ (g A).card := by
      intro A
      induction hc : A.card using Nat.strong_induction_on generalizing A with
      | _ c ih =>
        intro hAid
        by_cases hAemp : A = ∅
        · subst hAemp; simp
        · have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAemp
          obtain ⟨m, hmA, hmax⟩ := exists_maximal_finset R hrefl htrans hanti A hAne
          let A' := A.erase m
          have hA'_id : ideal A' := fun a b hb hab => by
            obtain ⟨hbne, hbA⟩ := Finset.mem_erase.mp hb
            refine Finset.mem_erase.mpr ⟨?_, hAid a b hbA hab⟩
            intro ham; subst ham
            exact hbne (hmax b hbA hab)
          have hlt : A'.card < c := by rw [← hc]; exact Finset.card_erase_lt_of_mem hmA
          have hih := ih A'.card hlt A' rfl hA'_id
          have hsub : g A' ⊆ g A := hmono A' A hA'_id hAid (Finset.erase_subset _ _)
          have hcard_split : (g A).card = (g A').card + (g A \ g A').card := by
            have := Finset.card_sdiff_add_card_eq_card hsub; omega
          have hstep : cost m ≤ (g A \ g A').card := by
            by_cases hmS : m ∈ S
            · simp only [cost, hmS, ↓reduceIte]
              have hWsub : W m ⊆ g A \ g A' := by
                intro x hxW
                refine Finset.mem_sdiff.mpr ⟨((hWprop m hmS).2 x hxW A hAid).mpr hmA, ?_⟩
                intro hxgA'
                exact Finset.notMem_erase m A (((hWprop m hmS).2 x hxW A' hA'_id).mp hxgA')
              have := Finset.card_le_card hWsub
              rw [(hWprop m hmS).1] at this
              exact this
            · simp only [cost, hmS, ↓reduceIte]
              by_contra hlt_cost
              push_neg at hlt_cost
              let Δ := g A \ g A'
              have hp_pos := (hpq_pos m).1
              have hq_pos := (hpq_pos m).2
              let r := min Δ.card (p m - 1)
              have hr_le : r ≤ Δ.card := Nat.min_le_left _ _
              obtain ⟨X, hXsub, hXcard⟩ := Finset.exists_subset_card_eq hr_le
              let Y := g A' ∪ X
              have hY1 : (Y \ g A').card < p m := by
                have hss : Y \ g A' ⊆ X := by
                  intro x hx
                  simp only [Y, Finset.mem_sdiff, Finset.mem_union] at hx
                  exact hx.1.resolve_left hx.2
                have hle1 : (Y \ g A').card ≤ X.card := Finset.card_le_card hss
                have hle2 : r ≤ p m - 1 := Nat.min_le_right _ _
                omega
              have hY2 : (g A' \ Y).card < q m := by
                have hemp : g A' \ Y = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr Finset.subset_union_left
                rw [hemp]; simp [hq_pos]
              have hY3 : (Y \ g A).card < p m := by
                have hemp : Y \ g A = ∅ := by
                  rw [Finset.sdiff_eq_empty_iff_subset]
                  exact Finset.union_subset hsub (hXsub.trans Finset.sdiff_subset)
                rw [hemp]; simp [hp_pos]
              have hY4 : (g A \ Y).card < q m := by
                have hss : g A \ Y ⊆ Δ \ X := by
                  intro x hx
                  simp only [Y, Δ, Finset.mem_sdiff, Finset.mem_union, not_or] at hx ⊢
                  exact ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩
                have hdiff : (Δ \ X).card = Δ.card - r := by
                  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hXsub, hXcard]
                have hle := Finset.card_le_card hss
                dsimp only [r, Δ] at hdiff hle hr_le ⊢
                omega
              have hf := hrec.2 A' hA'_id Y m hY1 hY2
              have ht := hrec.2 A hAid Y m hY3 hY4
              have hmA' : m ∉ A' := Finset.notMem_erase m A
              simp only [hmA', decide_false] at hf
              simp only [hmA, decide_true] at ht
              rw [hf] at ht; cases ht
          have hsum_split : A.sum cost = A'.sum cost + cost m := by
            rw [Nat.add_comm]; exact (Finset.add_sum_erase A cost hmA).symm
          omega
    have huniv_id : ideal Finset.univ := fun _ _ _ _ => Finset.mem_univ _
    have h1 := hsum_ideal Finset.univ huniv_id
    have h2 : (g Finset.univ).card ≤ k := by
      calc (g Finset.univ).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = k := Fintype.card_fin k
    omega
  ·
    intro hsum_le
    let off : Fin n → Nat := fun i => (Finset.univ.filter (fun j : Fin n => j.val < i.val)).sum cost
    have hoff_step : ∀ i : Fin n, off i + cost i ≤ k := by
      intro i
      have hsub : insert i (Finset.univ.filter (fun j : Fin n => j.val < i.val)) ⊆ Finset.univ := Finset.subset_univ _
      have hnot : i ∉ Finset.univ.filter (fun j : Fin n => j.val < i.val) := by simp
      have h1 : (insert i (Finset.univ.filter (fun j : Fin n => j.val < i.val))).sum cost ≤ Finset.univ.sum cost :=
        Finset.sum_le_sum_of_subset hsub
      have h2 : off i + cost i = (insert i (Finset.univ.filter (fun j : Fin n => j.val < i.val))).sum cost := by
        rw [Finset.sum_insert hnot, Nat.add_comm]
      exact h2.le.trans (h1.trans hsum_le)
    have hoff_mono : ∀ i j : Fin n, i.val < j.val → off i + cost i ≤ off j := by
      intro i j hij
      have hsub : insert i (Finset.univ.filter (fun u : Fin n => u.val < i.val)) ⊆
          Finset.univ.filter (fun u : Fin n => u.val < j.val) := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        rcases hu with rfl | h <;> omega
      have hnot : i ∉ Finset.univ.filter (fun u : Fin n => u.val < i.val) := by simp
      have h1 : (insert i (Finset.univ.filter (fun u : Fin n => u.val < i.val))).sum cost ≤
          (Finset.univ.filter (fun u : Fin n => u.val < j.val)).sum cost :=
        Finset.sum_le_sum_of_subset hsub
      have h2 : off i + cost i = (insert i (Finset.univ.filter (fun u : Fin n => u.val < i.val))).sum cost := by
        rw [Finset.sum_insert hnot, Nat.add_comm]
      exact h2.le.trans h1
    let blk : Fin n → Finset (Fin k) := fun i =>
      Finset.univ.filter (fun x : Fin k => off i ≤ x.val ∧ x.val < off i + cost i)
    have hblk_card : ∀ i : Fin n, (blk i).card = cost i := by
      intro i
      have hle := hoff_step i
      let f : Fin (cost i) → Fin k := fun t => ⟨off i + t.val, by omega⟩
      have hf_inj : Function.Injective f := by
        intro a b hab
        have : off i + a.val = off i + b.val := congrArg Fin.val hab
        exact Fin.ext (by omega)
      have himg : Finset.univ.image f = blk i := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, blk, Finset.mem_filter, f]
        constructor
        · rintro ⟨t, rfl⟩; have := t.isLt; simp only [Fin.val_mk]; omega
        · rintro ⟨h1, h2⟩
          exact ⟨⟨x.val - off i, by omega⟩, Fin.ext (by simp only [Fin.val_mk]; omega)⟩
      rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    have hblk_disj : ∀ i j : Fin n, i ≠ j → Disjoint (blk i) (blk j) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro x hxi hxj
      simp only [blk, Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxj
      rcases Nat.lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
      · have := hoff_mono i j hlt; omega
      · have := hoff_mono j i hgt; omega
    let g : Finset (Fin n) → Finset (Fin k) := fun A => A.biUnion blk
    have hmono : mono g := fun A B _ _ hAB => Finset.biUnion_subset_biUnion_of_subset_left blk hAB

    let formOf : Fin n → Form k := fun i =>
      if hiS : i ∈ S then

        let groups : List (Form k) := (List.finRange (q i)).map fun r =>
          balAnd ((List.finRange (p i)).map fun c =>
            let idx : Nat := off i + r.val * p i + c.val
            if hidx : idx < k then Form.lit ⟨idx, hidx⟩ true else Form.const false)
        balOr groups
      else
        thrForm (blk i).toList (p i)
    let D : Fin n → Circuit := fun i => compile (formOf i)
    refine ⟨g, D, hmono, ⟨fun i => (compile_spec (formOf i)).1, ?_⟩, ?_⟩
    ·
      intro A _ Y i hYadd hYdel
      rw [(compile_spec (formOf i)).2.1 Y]
      have hbi_in : i ∈ A → blk i ⊆ g A := fun hiA => Finset.subset_biUnion_of_mem blk hiA
      have hbi_disj : i ∉ A → Disjoint (blk i) (g A) := by
        intro hiA
        rw [Finset.disjoint_left]
        intro x hxi hxgA
        obtain ⟨j, hjA, hxj⟩ := Finset.mem_biUnion.mp hxgA
        have hij : i ≠ j := fun h => hiA (h ▸ hjA)
        exact Finset.disjoint_left.mp (hblk_disj i j hij) hxi hxj
      by_cases hiS : i ∈ S
      ·
        have hcost : cost i = p i * q i := by simp [cost, hiS]
        have hbound : off i + p i * q i ≤ k := by have := hoff_step i; omega
        have hidx_lt : ∀ (r : Fin (q i)) (c : Fin (p i)), off i + r.val * p i + c.val < k := by
          intro r c
          have h1 : r.val * p i + c.val < q i * p i := by
            have : (r.val + 1) * p i ≤ q i * p i := Nat.mul_le_mul_right (p i) r.isLt
            have : r.val * p i + p i = (r.val + 1) * p i := by ring
            omega
          have : q i * p i = p i * q i := Nat.mul_comm _ _
          omega
        by_cases hiA : i ∈ A
        · simp only [hiA, decide_true, formOf, hiS, ↓reduceDIte, balOr_eval, List.any_map, List.any_eq_true,
            List.mem_finRange, true_and, Function.comp_def, balAnd_eval, List.all_map, List.all_eq_true]
          by_contra hall_miss
          push Not at hall_miss
          have hrow_miss : ∀ r : Fin (q i), ∃ c : Fin (p i), (⟨off i + r.val * p i + c.val, hidx_lt r c⟩ : Fin k) ∈ blk i \ Y := by
            intro r
            obtain ⟨c, hc⟩ := hall_miss r
            have hc' : (⟨off i + r.val * p i + c.val, hidx_lt r c⟩ : Fin k) ∉ Y := by
              simp only [hidx_lt r c, ↓reduceDIte, Form.eval, ↓reduceIte, true_and, ne_eq, decide_eq_true_eq] at hc
              exact hc
            refine ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hc'⟩⟩
            · dsimp only; omega
            · dsimp only
              have h1 : r.val * p i + c.val < q i * p i := by
                have : (r.val + 1) * p i ≤ q i * p i := Nat.mul_le_mul_right (p i) r.isLt
                have : r.val * p i + p i = (r.val + 1) * p i := by ring
                omega
              have : q i * p i = p i * q i := Nat.mul_comm _ _
              omega
          choose cf hcf using hrow_miss
          let emb : Fin (q i) → Fin k := fun r => ⟨off i + r.val * p i + (cf r).val, hidx_lt r (cf r)⟩
          have hemb_inj : Function.Injective emb := by
            intro r1 r2 heq
            have hv : r1.val * p i + (cf r1).val = r2.val * p i + (cf r2).val := by
              have := congrArg Fin.val heq; dsimp only [emb] at this; omega
            have h1 : (r1.val * p i + (cf r1).val) / p i = r1.val := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ (hpq_pos i).1, Nat.div_eq_of_lt (cf r1).isLt, Nat.zero_add]
            have h2 : (r2.val * p i + (cf r2).val) / p i = r2.val := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ (hpq_pos i).1, Nat.div_eq_of_lt (cf r2).isLt, Nat.zero_add]
            exact Fin.ext (by rw [← h1, hv, h2])
          have himg_sub : Finset.univ.image emb ⊆ g A \ Y := by
            intro x hx
            obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
            have hmem := hcf r
            exact Finset.mem_sdiff.mpr ⟨hbi_in hiA (Finset.mem_sdiff.mp hmem).1, (Finset.mem_sdiff.mp hmem).2⟩
          have hge : q i ≤ (g A \ Y).card := by
            calc q i = (Finset.univ.image emb).card := by rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_fin]
              _ ≤ (g A \ Y).card := Finset.card_le_card himg_sub
          omega
        · simp only [hiA, decide_false, Bool.eq_false_iff]
          intro h
          simp only [formOf, hiS, ↓reduceDIte, balOr_eval, List.any_map, List.any_eq_true,
            List.mem_finRange, true_and, Function.comp_def, balAnd_eval, List.all_map, List.all_eq_true] at h
          obtain ⟨r, hr⟩ := h
          let emb : Fin (p i) → Fin k := fun c => ⟨off i + r.val * p i + c.val, hidx_lt r c⟩
          have hemb_inj : Function.Injective emb := by
            intro c1 c2 heq
            have := congrArg Fin.val heq
            dsimp only [emb] at this
            exact Fin.ext (by omega)
          have himg_sub : Finset.univ.image emb ⊆ Y \ g A := by
            intro x hx
            obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
            have hc := hr c
            simp only [hidx_lt r c, ↓reduceDIte, Form.eval, ↓reduceIte, decide_eq_true_eq] at hc
            have hmem_blk : emb c ∈ blk i := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [emb]; omega, ?_⟩
              dsimp only [emb]
              have h1 : r.val * p i + c.val < q i * p i := by
                have : (r.val + 1) * p i ≤ q i * p i := Nat.mul_le_mul_right (p i) r.isLt
                have : r.val * p i + p i = (r.val + 1) * p i := by ring
                omega
              have : q i * p i = p i * q i := Nat.mul_comm _ _
              omega
            exact Finset.mem_sdiff.mpr ⟨hc trivial, Finset.disjoint_left.mp (hbi_disj hiA) hmem_blk⟩
          have hge : p i ≤ (Y \ g A).card := by
            calc p i = (Finset.univ.image emb).card := by rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_fin]
              _ ≤ (Y \ g A).card := Finset.card_le_card himg_sub
          omega
      ·
        simp only [formOf, hiS, ↓reduceDIte, thrForm_eval]
        have hflt_card : ((blk i).toList.filter (fun j => decide (j ∈ Y))).length = (blk i ∩ Y).card := by
          have hnd : ((blk i).toList.filter (fun j => decide (j ∈ Y))).Nodup :=
            (Finset.nodup_toList _).filter _
          rw [← List.toFinset_card_of_nodup hnd]
          congr 1; ext x; simp [Finset.mem_inter, Finset.mem_toList]
        rw [hflt_card]
        have hcost : cost i = p i + q i - 1 := by simp [cost, hiS]
        have hbc : (blk i).card = p i + q i - 1 := by rw [hblk_card i, hcost]
        by_cases hiA : i ∈ A
        · simp only [hiA, decide_true, decide_eq_true_eq]
          have hdel : (blk i \ Y).card < q i :=
            (Finset.card_le_card (Finset.sdiff_subset_sdiff (hbi_in hiA) (Finset.Subset.refl _))).trans_lt hYdel
          have hsplit : (blk i \ Y).card + (blk i ∩ Y).card = (blk i).card := Finset.card_sdiff_add_card_inter (blk i) Y
          have hp_pos := (hpq_pos i).1
          have hq_pos := (hpq_pos i).2
          omega
        · simp only [hiA, decide_false, decide_eq_false_iff_not, not_le]
          have hsub_add : blk i ∩ Y ⊆ Y \ g A := by
            intro x hx
            obtain ⟨hxb, hxY⟩ := Finset.mem_inter.mp hx
            exact Finset.mem_sdiff.mpr ⟨hxY, Finset.disjoint_left.mp (hbi_disj hiA) hxb⟩
          exact (Finset.card_le_card hsub_add).trans_lt hYadd
    ·
      intro i hiS
      have hdp := (compile_spec (formOf i)).2.2.1
      have hoc := (compile_spec (formOf i)).2.2.2
      have hform_dp : (formOf i).depth ≤ Nat.clog 2 (p i) + Nat.clog 2 (q i) := by
        simp only [formOf, hiS, ↓reduceDIte]
        have hinner : ∀ f ∈ (List.finRange (q i)).map (fun r =>
            balAnd ((List.finRange (p i)).map fun c =>
              let idx : Nat := off i + r.val * p i + c.val
              if hidx : idx < k then Form.lit ⟨idx, hidx⟩ true else Form.const false)),
            f.depth ≤ Nat.clog 2 (p i) := by
          intro f hf
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hf
          have h1 := balAnd_depth ((List.finRange (p i)).map fun c =>
              let idx : Nat := off i + r.val * p i + c.val
              if hidx : idx < k then Form.lit ⟨idx, hidx⟩ true else Form.const false) 0 (by
            intro u hu
            obtain ⟨c, _, rfl⟩ := List.mem_map.mp hu
            dsimp only
            split_ifs <;> simp [Form.depth])
          simpa using h1
        have houter := balOr_depth _ (Nat.clog 2 (p i)) hinner
        simpa using houter
      have hform_occ : (formOf i).occ.1 + (formOf i).occ.2 ≤ p i * q i := by
        simp only [formOf, hiS, ↓reduceDIte]
        rw [balOr_occ]
        have hmap : (((List.finRange (q i)).map (fun r =>
            balAnd ((List.finRange (p i)).map fun c =>
              let idx : Nat := off i + r.val * p i + c.val
              if hidx : idx < k then Form.lit ⟨idx, hidx⟩ true else Form.const false))).map
            (fun f => f.occ.1 + f.occ.2)).sum ≤ q i * p i := by
          rw [List.map_map]
          have hle_each : ∀ r ∈ List.finRange (q i),
              (balAnd ((List.finRange (p i)).map fun c =>
                let idx : Nat := off i + r.val * p i + c.val
                if hidx : idx < k then Form.lit ⟨idx, hidx⟩ true else Form.const false)).occ.1 +
              (balAnd ((List.finRange (p i)).map fun c =>
                let idx : Nat := off i + r.val * p i + c.val
                if hidx : idx < k then Form.lit ⟨idx, hidx⟩ true else Form.const false)).occ.2 ≤ p i := by
            intro r _
            rw [balAnd_occ, List.map_map]
            have h1 : ∀ c ∈ List.finRange (p i),
                ((fun c : Fin (p i) =>
                  let idx : Nat := off i + r.val * p i + c.val
                  if hidx : idx < k then Form.lit ⟨idx, hidx⟩ true else Form.const false) c).occ.1 +
                ((fun c : Fin (p i) =>
                  let idx : Nat := off i + r.val * p i + c.val
                  if hidx : idx < k then Form.lit ⟨idx, hidx⟩ true else Form.const false) c).occ.2 ≤ 1 := by
              intro c _; dsimp only; split_ifs <;> simp [Form.occ]
            have hsum_le : ((List.finRange (p i)).map (fun c : Fin (p i) =>
                ((fun c : Fin (p i) =>
                  let idx : Nat := off i + r.val * p i + c.val
                  if hidx : idx < k then Form.lit ⟨idx, hidx⟩ true else Form.const false) c).occ.1 +
                ((fun c : Fin (p i) =>
                  let idx : Nat := off i + r.val * p i + c.val
                  if hidx : idx < k then Form.lit ⟨idx, hidx⟩ true else Form.const false) c).occ.2)).sum ≤
                ((List.finRange (p i)).map (fun _ => 1)).sum :=
              List.sum_le_sum h1
            exact hsum_le.trans (by simp)
          have hsum_le : ((List.finRange (q i)).map (fun r : Fin (q i) =>
              (balAnd ((List.finRange (p i)).map fun c =>
                let idx : Nat := off i + r.val * p i + c.val
                if hidx : idx < k then Form.lit ⟨idx, hidx⟩ true else Form.const false)).occ.1 +
              (balAnd ((List.finRange (p i)).map fun c =>
                let idx : Nat := off i + r.val * p i + c.val
                if hidx : idx < k then Form.lit ⟨idx, hidx⟩ true else Form.const false)).occ.2)).sum ≤
              ((List.finRange (q i)).map (fun _ => p i)).sum :=
            List.sum_le_sum hle_each
          exact hsum_le.trans (by simp)
        exact hmap.trans (by rw [Nat.mul_comm])
      by_cases hiT : i ∈ T
      · dsimp only [D]; rw [if_pos hiT, hdp]; exact hform_dp
      · dsimp only [D]; rw [if_neg hiT, hoc]; exact hform_occ

end Core

end PEqualNP.Outside.L_lib_1463

theorem PEqualNP.Outside.L_lib_1463 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
let valid := fun (k : Nat) (D : PEqualNP.CircuitLowerBounds.Circuit) => PEqualNP.MetaComplexity.FanInTwo D ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack (k+2) D ∧ D.output < k+2+D.size
let run := fun {k : Nat} (D : PEqualNP.CircuitLowerBounds.Circuit) (Y : Finset (Fin k)) =>
  ((D.wires (List.ofFn (fun j : Fin k => decide (j ∈ Y)) ++ [false,true])).getD D.output false)
let delay := fun (k c e : Nat) (D : PEqualNP.CircuitLowerBounds.Circuit) =>
  let times := D.gates.foldl (fun (ts : List Nat) g =>
    let mx := g.inputs.foldl (fun v j => max v (ts.getD j 0)) 0
    ts ++ [if g.op=PEqualNP.CircuitLowerBounds.GateOp.not then ((g.inputs.head?.map (fun j => ts.getD j 0)).getD 0)
      else mx+(if g.op=PEqualNP.CircuitLowerBounds.GateOp.and then c else e)]) (List.replicate (k+2) 0)
  times.getD D.output 0
let occ := fun {k : Nat} (J : Finset (Fin k)) (D : PEqualNP.CircuitLowerBounds.Circuit) =>
  let xs := List.ofFn (fun j : Fin k => ((if j ∈ J then 1 else 0, 0) : Nat × Nat)) ++ [(0,0),(0,0)]
  let ws := D.gates.foldl (fun (zs : List (Nat × Nat)) g =>
    let ab := g.inputs.foldl (fun (acc : Nat × Nat) j =>
      let z := zs.getD j (0,0)
      (acc.1+z.1,acc.2+z.2)) (0,0)
    let h := (g.inputs.head?.map (fun j => zs.getD j (0,0))).getD (0,0)
    zs ++ [if g.op=PEqualNP.CircuitLowerBounds.GateOp.not then (h.2,h.1) else ab]) xs
  ws.getD D.output (0,0)
∀ (n k : Nat) (R : Fin n → Fin n → Prop) (S T : Finset (Fin n)) (p q : Fin n → Nat),
  (∀ i, R i i) → (∀ i j h, R i j → R j h → R i h) → (∀ i j, R i j → R j i → i=j) →
  T ⊆ S → (∀ i, 0<p i ∧ 0<q i) → (∀ i ∈ S, p i=2 ∨ q i=2) →
  (∀ i ∈ T, ∃ u v : Nat, p i=2^u ∧ q i=2^v) →
  let ideal := fun (A : Finset (Fin n)) => ∀ i j, j ∈ A → R i j → i ∈ A
  let mono := fun (g : Finset (Fin n) → Finset (Fin k)) => ∀ A B, ideal A → ideal B → A ⊆ B → g A ⊆ g B
  let recovers := fun (g : Finset (Fin n) → Finset (Fin k)) (D : Fin n → PEqualNP.CircuitLowerBounds.Circuit) =>
    (∀ i, valid k (D i)) ∧ ∀ A, ideal A → ∀ Y i, (Y \ g A).card < p i → (g A \ Y).card < q i →
      run (D i) Y=decide (i ∈ A)
  let limit := fun (D : Fin n → PEqualNP.CircuitLowerBounds.Circuit) => ∀ i ∈ S, if i ∈ T then
    delay k 1 1 (D i) ≤ Nat.clog 2 (p i)+Nat.clog 2 (q i)
    else let m := occ (Finset.univ : Finset (Fin k)) (D i)
         m.1+m.2 ≤ p i*q i
  let cost := fun i => if i ∈ S then p i*q i else p i+q i-1
  (∀ g D, mono g → recovers g D → limit D →
    ∃ W : Fin n → Finset (Fin k), (∀ i ∈ S, (W i).card=p i*q i ∧
      ∀ j ∈ W i, ∀ A, ideal A → (j ∈ g A ↔ i ∈ A)) ∧
      ∀ i ∈ S, ∀ j ∈ S, i≠j → Disjoint (W i) (W j)) ∧
  ((∃ g D, mono g ∧ recovers g D ∧ limit D) ↔ Finset.univ.sum cost ≤ k)) := by
  dsimp only
  intro n k R S T p q hrefl htrans hanti hTS hpq_pos hS2 hTpow
  have h := PEqualNP.Outside.L_lib_1463.main_clean n k R S T p q hrefl htrans hanti hTS hpq_pos hS2 hTpow
  dsimp only [PEqualNP.Outside.L_lib_1463.validC, PEqualNP.Outside.L_lib_1463.runC,
    PEqualNP.Outside.L_lib_1463.delayC, PEqualNP.Outside.L_lib_1463.occC] at h
  convert h using 0
  congr! <;> apply Subsingleton.elim

