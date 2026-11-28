import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1524

noncomputable section Core

open Classical
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.NotBracket

private abbrev Block := Finset (Fin 3)
private abbrev Word (m : Nat) := Fin m → Block

private def meetB (P A B : Block) : Block := ((A ∩ B) \ P) ∪ ((A ∪ B) ∩ P)
private def joinB (P A B : Block) : Block := ((A ∪ B) \ P) ∪ ((A ∩ B) ∩ P)
private def flipB (P A : Block) : Block := (A \ P) ∪ (P \ A)

private lemma mem_flipB (P A : Block) (x : Fin 3) :
    x ∈ flipB P A ↔ (x ∈ A ↔ x ∉ P) := by
  simp only [flipB, Finset.mem_union, Finset.mem_sdiff]
  tauto

private lemma flipB_invol (P A : Block) : flipB P (flipB P A) = A := by
  ext x; simp only [mem_flipB]; tauto

private lemma flipB_meet (P A B : Block) :
    flipB P (meetB P A B) = flipB P A ∩ flipB P B := by
  ext x
  simp only [mem_flipB, meetB, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
  tauto

private lemma flipB_join (P A B : Block) :
    flipB P (joinB P A B) = flipB P A ∪ flipB P B := by
  ext x
  simp only [mem_flipB, joinB, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
  tauto

private lemma card_parity_eq (A : Block) :
    decide (A.card % 2 = 1) =
      xor (decide ((0 : Fin 3) ∈ A)) (xor (decide ((1 : Fin 3) ∈ A)) (decide ((2 : Fin 3) ∈ A))) := by
  have hU : (Finset.univ : Block) = {0, 1, 2} := by
    ext x; fin_cases x <;> simp
  have hA : A = (if (0 : Fin 3) ∈ A then {0} else ∅) ∪
      ((if (1 : Fin 3) ∈ A then {1} else ∅) ∪ (if (2 : Fin 3) ∈ A then {2} else ∅)) := by
    ext x; fin_cases x <;> by_cases h0 : (0 : Fin 3) ∈ A <;> by_cases h1 : (1 : Fin 3) ∈ A <;>
      by_cases h2 : (2 : Fin 3) ∈ A <;> simp [h0, h1, h2]
  by_cases h0 : (0 : Fin 3) ∈ A <;> by_cases h1 : (1 : Fin 3) ∈ A <;> by_cases h2 : (2 : Fin 3) ∈ A <;>
    (rw [hA]; simp [h0, h1, h2])

private lemma parity_flipB (P A : Block) :
    decide ((flipB P A).card % 2 = 1) = xor (decide (A.card % 2 = 1)) (decide (P.card % 2 = 1)) := by
  rw [card_parity_eq (flipB P A), card_parity_eq A, card_parity_eq P]
  have hf : ∀ x : Fin 3, decide (x ∈ flipB P A) = xor (decide (x ∈ A)) (decide (x ∈ P)) := by
    intro x
    by_cases hA : x ∈ A <;> by_cases hP : x ∈ P <;> simp [mem_flipB, hA, hP]
  rw [hf 0, hf 1, hf 2]
  cases decide ((0 : Fin 3) ∈ A) <;> cases decide ((1 : Fin 3) ∈ A) <;> cases decide ((2 : Fin 3) ∈ A) <;>
    cases decide ((0 : Fin 3) ∈ P) <;> cases decide ((1 : Fin 3) ∈ P) <;> cases decide ((2 : Fin 3) ∈ P) <;> rfl

private def antiCore (s' : Bool) (k : Fin 3) : Block :=
  if s' then {k} else Finset.univ.erase k

private lemma antiCore_parity (s' : Bool) (k : Fin 3) :
    decide ((antiCore s' k).card % 2 = 1) = s' := by
  cases s' <;> fin_cases k <;> simp [antiCore]

private lemma antiCore_inter_parity (s' : Bool) (a b : Fin 3) (hab : a ≠ b) :
    decide ((antiCore s' a ∩ antiCore s' b).card % 2 = 1) = !s' := by
  cases s' <;> fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | simp [antiCore]

private def antiB (P : Block) (s : Bool) (k : Fin 3) : Block :=
  flipB P (antiCore (xor s (decide (P.card % 2 = 1))) k)

private lemma antiB_parity (P : Block) (s : Bool) (k : Fin 3) :
    decide ((antiB P s k).card % 2 = 1) = s := by
  unfold antiB
  rw [parity_flipB, antiCore_parity]
  cases s <;> cases decide (P.card % 2 = 1) <;> rfl

private lemma antiB_meet_bad (P : Block) (s : Bool) (a b : Fin 3) (hab : a ≠ b) :
    decide ((meetB P (antiB P s a) (antiB P s b)).card % 2 = 1) ≠ s := by
  have h1 : flipB P (meetB P (antiB P s a) (antiB P s b)) =
      antiCore (xor s (decide (P.card % 2 = 1))) a ∩ antiCore (xor s (decide (P.card % 2 = 1))) b := by
    rw [flipB_meet]; unfold antiB; rw [flipB_invol, flipB_invol]
  have h2 := parity_flipB P (meetB P (antiB P s a) (antiB P s b))
  rw [h1, antiCore_inter_parity _ a b hab] at h2
  cases hm : decide ((meetB P (antiB P s a) (antiB P s b)).card % 2 = 1) <;>
    cases s <;> cases decide (P.card % 2 = 1) <;> simp_all

private def partCore (s' : Bool) (t : Fin 3) : Finset Block :=
  if s' then
    match t with
    | 0 => {{(0 : Fin 3)}, Finset.univ}
    | 1 => {{(1 : Fin 3)}}
    | 2 => {{(2 : Fin 3)}}
  else
    match t with
    | 0 => {∅, {(1 : Fin 3), (2 : Fin 3)}}
    | 1 => {{(0 : Fin 3), (2 : Fin 3)}}
    | 2 => {{(0 : Fin 3), (1 : Fin 3)}}

private lemma partCore_closed (s' : Bool) (t : Fin 3) {A B : Block}
    (hA : A ∈ partCore s' t) (hB : B ∈ partCore s' t) :
    A ∩ B ∈ partCore s' t ∧ A ∪ B ∈ partCore s' t := by
  cases s' <;> fin_cases t <;> simp only [partCore, ↓reduceIte, Bool.false_eq_true, Finset.mem_insert,
    Finset.mem_singleton] at hA hB ⊢ <;>
    rcases hA with rfl | rfl <;> try rcases hB with rfl | rfl <;>
    simp

private lemma exists_fin3 {P : Fin 3 → Prop} : (∃ x : Fin 3, P x) ↔ P 0 ∨ P 1 ∨ P 2 := by
  constructor
  · rintro ⟨x, hx⟩; fin_cases x <;> tauto
  · rintro (h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

private lemma partCore_cover (s' : Bool) (A : Block) :
    decide (A.card % 2 = 1) = s' ↔ ∃ t : Fin 3, A ∈ partCore s' t := by
  have hA : A = (if (0 : Fin 3) ∈ A then {0} else ∅) ∪
      ((if (1 : Fin 3) ∈ A then {1} else ∅) ∪ (if (2 : Fin 3) ∈ A then {2} else ∅)) := by
    ext x; fin_cases x <;> by_cases h0 : (0 : Fin 3) ∈ A <;> by_cases h1 : (1 : Fin 3) ∈ A <;>
      by_cases h2 : (2 : Fin 3) ∈ A <;> simp [h0, h1, h2]
  have hU : (Finset.univ : Block) = {0, 1, 2} := by ext x; fin_cases x <;> simp
  rw [hA, exists_fin3]
  by_cases h0 : (0 : Fin 3) ∈ A <;> by_cases h1 : (1 : Fin 3) ∈ A <;> by_cases h2 : (2 : Fin 3) ∈ A <;>
    cases s' <;> simp [h0, h1, h2, partCore, hU] <;>
    first
    | (left; left; ext x; fin_cases x <;> simp; done)
    | (left; right; ext x; fin_cases x <;> simp; done)
    | (left; ext x; fin_cases x <;> simp; done)
    | (right; left; ext x; fin_cases x <;> simp; done)
    | (right; right; ext x; fin_cases x <;> simp; done)
    | ((repeat' constructor) <;>
       (intro h; have e0 := Finset.ext_iff.mp h 0; have e1 := Finset.ext_iff.mp h 1;
        have e2 := Finset.ext_iff.mp h 2; simp at e0 e1 e2))

private lemma partCore_disj (s' : Bool) (t₁ t₂ : Fin 3) (hne : t₁ ≠ t₂) :
    Disjoint (partCore s' t₁) (partCore s' t₂) := by
  rw [Finset.disjoint_left]
  intro A h1 h2
  have hU : (Finset.univ : Block) = {0, 1, 2} := by ext x; fin_cases x <;> simp
  cases s' <;> fin_cases t₁ <;> fin_cases t₂ <;> first | exact hne rfl |
    (simp only [partCore, ↓reduceIte, Bool.false_eq_true, Finset.mem_insert, Finset.mem_singleton, hU] at h1 h2;
     rcases h1 with rfl | rfl <;> (try rcases h2 with h2 | h2) <;>
     (have e0 := Finset.ext_iff.mp h2 0; have e1 := Finset.ext_iff.mp h2 1; have e2 := Finset.ext_iff.mp h2 2;
      simp at e0 e1 e2))

private def blockPart (P : Block) (s : Bool) (t : Fin 3) : Finset Block :=
  (partCore (xor s (decide (P.card % 2 = 1))) t).image (flipB P)

private lemma mem_blockPart (P : Block) (s : Bool) (t : Fin 3) (A : Block) :
    A ∈ blockPart P s t ↔ flipB P A ∈ partCore (xor s (decide (P.card % 2 = 1))) t := by
  simp only [blockPart, Finset.mem_image]
  constructor
  · rintro ⟨B, hB, rfl⟩; rwa [flipB_invol]
  · intro h; exact ⟨flipB P A, h, flipB_invol P A⟩

private lemma blockPart_closed (P : Block) (s : Bool) (t : Fin 3) {A B : Block}
    (hA : A ∈ blockPart P s t) (hB : B ∈ blockPart P s t) :
    meetB P A B ∈ blockPart P s t ∧ joinB P A B ∈ blockPart P s t := by
  rw [mem_blockPart] at hA hB ⊢
  rw [mem_blockPart, flipB_meet, flipB_join]
  exact partCore_closed _ t hA hB

private lemma blockPart_cover (P : Block) (s : Bool) (A : Block) :
    decide (A.card % 2 = 1) = s ↔ ∃ t : Fin 3, A ∈ blockPart P s t := by
  have hp : decide (A.card % 2 = 1) = s ↔
      decide ((flipB P A).card % 2 = 1) = xor s (decide (P.card % 2 = 1)) := by
    rw [parity_flipB]
    cases decide (A.card % 2 = 1) <;> cases s <;> cases decide (P.card % 2 = 1) <;> decide
  rw [hp, partCore_cover]
  simp only [mem_blockPart]

private lemma blockPart_disj (P : Block) (s : Bool) (t₁ t₂ : Fin 3) (hne : t₁ ≠ t₂) :
    Disjoint (blockPart P s t₁) (blockPart P s t₂) := by
  rw [Finset.disjoint_left]
  intro A h1 h2
  rw [mem_blockPart] at h1 h2
  exact Finset.disjoint_left.mp (partCore_disj _ t₁ t₂ hne) h1 h2

private def stepB (ws : List Bool) (g : Gate) : List Bool :=
  ws ++ [g.op.eval (g.inputs.map (fun i => ws.getD i false))]

private lemma getD_append_eq {α : Type*} (l : List α) (x : α) (w : Nat) (d : α) :
    (l ++ [x]).getD w d = if w < l.length then l.getD w d else if w = l.length then x else d := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases h1 : w < l.length
  · rw [if_pos h1, List.getElem?_append_left h1]
  · rw [if_neg h1, List.getElem?_append_right (by omega)]
    by_cases h2 : w = l.length
    · subst h2; simp
    · rw [if_neg h2]
      have hgt : 1 ≤ w - l.length := by omega
      rw [List.getElem?_eq_none (by simp; omega)]; rfl

private lemma foldl_stepB_length (gs : List Gate) (xs : List Bool) :
    (gs.foldl stepB xs).length = xs.length + gs.length := by
  induction gs generalizing xs with
  | nil => simp
  | cons g rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (stepB xs g)]
    simp only [stepB, List.length_append, List.length_singleton]
    omega

private lemma foldl_stepB_prefix (gs ext : List Gate) (xs : List Bool) (w : Nat)
    (hw : w < xs.length + gs.length) :
    ((gs ++ ext).foldl stepB xs).getD w false = (gs.foldl stepB xs).getD w false := by
  rw [List.foldl_append]
  have haux : ∀ (ext : List Gate) (ws : List Bool), w < ws.length →
      (ext.foldl stepB ws).getD w false = ws.getD w false := by
    intro ext
    induction ext with
    | nil => intro ws _; rfl
    | cons g rest ih =>
      intro ws hlt
      simp only [List.foldl_cons]
      have hlt' : w < (stepB ws g).length := by simp [stepB]; omega
      rw [ih (stepB ws g) hlt']
      simp only [stepB, getD_append_eq, hlt, ↓reduceIte]
  exact haux ext (gs.foldl stepB xs) (by rw [foldl_stepB_length]; exact hw)

private lemma wires_getD_input (C : Circuit) (xs : List Bool) (w : Nat) (hw : w < xs.length) :
    (C.wires xs).getD w false = xs.getD w false := by
  change (C.gates.foldl stepB xs).getD w false = xs.getD w false
  exact foldl_stepB_prefix [] C.gates xs w (by simpa using hw)

private lemma wires_getD_gate (C : Circuit) (xs : List Bool) (k : Nat) (hk : k < C.gates.length)
    (hrb : ∀ i ∈ C.gates[k].inputs, i < xs.length + k) :
    (C.wires xs).getD (xs.length + k) false =
      C.gates[k].op.eval (C.gates[k].inputs.map fun i => (C.wires xs).getD i false) := by
  have hsplit : C.gates = C.gates.take (k + 1) ++ C.gates.drop (k + 1) := (List.take_append_drop _ _).symm
  have htake : C.gates.take (k + 1) = C.gates.take k ++ [C.gates[k]] := List.take_succ_eq_append_getElem hk
  have hlen_tk : (C.gates.take k).length = k := List.length_take_of_le (by omega)
  have h1 : (C.wires xs).getD (xs.length + k) false =
      ((C.gates.take (k + 1)).foldl stepB xs).getD (xs.length + k) false := by
    change (C.gates.foldl stepB xs).getD (xs.length + k) false = _
    conv_lhs => rw [hsplit]
    rw [foldl_stepB_prefix (C.gates.take (k + 1)) (C.gates.drop (k + 1)) xs (xs.length + k)]
    rw [List.length_take_of_le (by omega)]; omega
  rw [h1, htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
  set ws := (C.gates.take k).foldl stepB xs with hws
  have hwslen : ws.length = xs.length + k := by rw [hws, foldl_stepB_length, hlen_tk]
  dsimp only [stepB]
  rw [getD_append_eq, hwslen, if_neg (Nat.lt_irrefl _), if_pos rfl]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi_lt : i < xs.length + k := hrb i hi
  have h2 : (C.wires xs).getD i false = ws.getD i false := by
    change (C.gates.foldl stepB xs).getD i false = _
    conv_lhs => rw [← List.take_append_drop k C.gates]
    rw [foldl_stepB_prefix (C.gates.take k) (C.gates.drop k) xs i (by rw [hlen_tk]; omega)]
  exact h2.symm

private lemma flatten_ofFn3_length {m : Nat} (f : Fin m → Fin 3 → Bool) :
    ((List.ofFn (fun i : Fin m => List.ofFn (fun j : Fin 3 => f i j))).flatten).length = 3 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, List.length_ofFn]
    have h := ih (fun i => f i.succ)
    omega

private lemma flatten_ofFn3_getD {m : Nat} (f : Fin m → Fin 3 → Bool) (i : Fin m) (j : Fin 3) :
    ((List.ofFn (fun i : Fin m => List.ofFn (fun j : Fin 3 => f i j))).flatten).getD
      (3 * i.val + j.val) false = f i j := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.val_zero, Nat.mul_zero, Nat.zero_add, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by simp [j.isLt]), List.getElem?_ofFn]
      simp [j.isLt]
    · intro i'
      simp only [Fin.val_succ, List.getD_eq_getElem?_getD]
      have hge : (List.ofFn (fun j : Fin 3 => f 0 j)).length ≤ 3 * (i'.val + 1) + j.val := by
        simp; omega
      rw [List.getElem?_append_right hge, List.length_ofFn]
      have heq : 3 * (i'.val + 1) + j.val - 3 = 3 * i'.val + j.val := by omega
      rw [heq]
      have h := ih (fun u => f u.succ) i'
      simpa [List.getD_eq_getElem?_getD] using h

private def permList {m : Nat} (ones zeros : Word m) : List Bool :=
  (List.ofFn (fun i : Fin m => List.ofFn (fun j : Fin 3 => decide (j ∈ ones i)))).flatten ++
  (List.ofFn (fun i : Fin m => List.ofFn (fun j : Fin 3 => decide (j ∈ zeros i)))).flatten ++
  [false, true]

private lemma permList_length {m : Nat} (ones zeros : Word m) :
    (permList ones zeros).length = 6 * m + 2 := by
  unfold permList
  rw [List.length_append, List.length_append, flatten_ofFn3_length, flatten_ofFn3_length]
  simp; omega

private lemma permList_getD_one {m : Nat} (ones zeros : Word m) (i : Fin m) (j : Fin 3) :
    (permList ones zeros).getD (3 * i.val + j.val) false = decide (j ∈ ones i) := by
  unfold permList
  have h1 : 3 * i.val + j.val <
      ((List.ofFn (fun i : Fin m => List.ofFn (fun j : Fin 3 => decide (j ∈ ones i)))).flatten).length := by
    rw [flatten_ofFn3_length]; omega
  rw [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_left h1]
  simpa [List.getD_eq_getElem?_getD] using flatten_ofFn3_getD (fun i j => decide (j ∈ ones i)) i j

private lemma permList_getD_zero {m : Nat} (ones zeros : Word m) (i : Fin m) (j : Fin 3) :
    (permList ones zeros).getD (3 * m + 3 * i.val + j.val) false = decide (j ∈ zeros i) := by
  unfold permList
  set L1 := (List.ofFn (fun i : Fin m => List.ofFn (fun j : Fin 3 => decide (j ∈ ones i)))).flatten
  set L2 := (List.ofFn (fun i : Fin m => List.ofFn (fun j : Fin 3 => decide (j ∈ zeros i)))).flatten
  have hL1 : L1.length = 3 * m := flatten_ofFn3_length _
  have hL2 : L2.length = 3 * m := flatten_ofFn3_length _
  rw [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right (by omega), hL1]
  have hsub : 3 * m + 3 * i.val + j.val - 3 * m = 3 * i.val + j.val := by omega
  rw [hsub, List.getElem?_append_left (by omega)]
  simpa [List.getD_eq_getElem?_getD, L2] using flatten_ofFn3_getD (fun i j => decide (j ∈ zeros i)) i j

private lemma permList_getD_true {m : Nat} (ones zeros : Word m) :
    (permList ones zeros).getD (6 * m + 1) false = true := by
  unfold permList
  set L1 := (List.ofFn (fun i : Fin m => List.ofFn (fun j : Fin 3 => decide (j ∈ ones i)))).flatten
  set L2 := (List.ofFn (fun i : Fin m => List.ofFn (fun j : Fin 3 => decide (j ∈ zeros i)))).flatten
  have hL1 : L1.length = 3 * m := flatten_ofFn3_length _
  have hL2 : L2.length = 3 * m := flatten_ofFn3_length _
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_append]; omega)]
  rw [List.length_append, hL1, hL2]
  have hsub : 6 * m + 1 - (3 * m + 3 * m) = 1 := by omega
  rw [hsub]; rfl

private def triple (s : Bool) (k : Fin 4) : Bool × Bool × Bool :=
  if s then
    match k with
    | 0 => (true, false, false)
    | 1 => (false, true, false)
    | 2 => (false, false, true)
    | 3 => (true, true, true)
  else
    match k with
    | 0 => (false, false, false)
    | 1 => (true, true, false)
    | 2 => (true, false, true)
    | 3 => (false, true, true)

private def litW (m i j : Nat) (b : Bool) : Nat :=
  if b then 3 * i + j else 3 * m + 3 * i + j

private def outWire (m : Nat) : Nat :=
  if m = 0 then 6 * m + 1 else (6 * m + 2) + 16 * m - 1

private def tapWire (m : Nat) (i : Fin m) (j : Fin 3) (b : Bool) : Nat :=
  (6 * m + 2) + 16 * m + 6 * i.val + 2 * j.val + (if b then 1 else 0)

private def gateOf (m : Nat) (syndrome : Fin m → Bool) (idx : Fin (22 * m)) : Gate :=
  let N := 6 * m + 2
  if h1 : idx.val < 15 * m then
    let i : Fin m := ⟨idx.val / 15, by omega⟩
    let r := idx.val % 15
    let s := syndrome i
    let base := N + 15 * i.val
    match r with
    | 0 => ⟨.and, [litW m i.val 0 (triple s 0).1, litW m i.val 1 (triple s 0).2.1]⟩
    | 1 => ⟨.and, [base + 0, litW m i.val 2 (triple s 0).2.2]⟩
    | 2 => ⟨.and, [litW m i.val 0 (triple s 1).1, litW m i.val 1 (triple s 1).2.1]⟩
    | 3 => ⟨.and, [base + 2, litW m i.val 2 (triple s 1).2.2]⟩
    | 4 => ⟨.and, [litW m i.val 0 (triple s 2).1, litW m i.val 1 (triple s 2).2.1]⟩
    | 5 => ⟨.and, [base + 4, litW m i.val 2 (triple s 2).2.2]⟩
    | 6 => ⟨.and, [litW m i.val 0 (triple s 3).1, litW m i.val 1 (triple s 3).2.1]⟩
    | 7 => ⟨.and, [base + 6, litW m i.val 2 (triple s 3).2.2]⟩
    | 8 => if s then ⟨.or, [base + 3, base + 5]⟩ else ⟨.or, [base + 1, base + 7]⟩
    | 9 => if s then ⟨.or, [base + 1, base + 7]⟩ else ⟨.or, [base + 3, base + 5]⟩
    | 10 => ⟨.or, [base + 1, base + 5]⟩
    | 11 => ⟨.or, [base + 3, base + 7]⟩
    | 12 => ⟨.or, [base + 1, base + 3]⟩
    | 13 => ⟨.or, [base + 5, base + 7]⟩
    | _ => ⟨.or, [base + 8, base + 9]⟩
  else if h2 : idx.val < 16 * m then
    let i := idx.val - 15 * m
    let prev := if i = 0 then 6 * m + 1 else N + 15 * m + (i - 1)
    let cur := N + 15 * i + 14
    ⟨.and, [prev, cur]⟩
  else
    let off := idx.val - 16 * m
    let i := off / 6
    let rem := off % 6
    ⟨.and, [outWire m, N + 15 * i + 8 + rem]⟩

private def permCircuit (m : Nat) (syndrome : Fin m → Bool) : Circuit :=
  ⟨List.ofFn (gateOf m syndrome), outWire m⟩

private lemma gateOf_op_and_or (m : Nat) (syndrome : Fin m → Bool) (idx : Fin (22 * m)) :
    ((gateOf m syndrome idx).op = GateOp.and ∨ (gateOf m syndrome idx).op = GateOp.or) ∧
    (gateOf m syndrome idx).inputs.length = 2 := by
  unfold gateOf
  split_ifs with h1 h2
  · dsimp only
    rcases (show idx.val % 15 = 0 ∨ idx.val % 15 = 1 ∨ idx.val % 15 = 2 ∨ idx.val % 15 = 3 ∨
      idx.val % 15 = 4 ∨ idx.val % 15 = 5 ∨ idx.val % 15 = 6 ∨ idx.val % 15 = 7 ∨
      idx.val % 15 = 8 ∨ idx.val % 15 = 9 ∨ idx.val % 15 = 10 ∨ idx.val % 15 = 11 ∨
      idx.val % 15 = 12 ∨ idx.val % 15 = 13 ∨ idx.val % 15 = 14 by omega) with
      hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr <;>
      rw [hr] <;> try (split_ifs <;> simp) <;> simp
  · simp
  · simp

private lemma gateOf_readsBack (m : Nat) (syndrome : Fin m → Bool) (idx : Fin (22 * m)) :
    ∀ u ∈ (gateOf m syndrome idx).inputs, u < 6 * m + 2 + idx.val := by
  have hlit : ∀ (i : Nat) (hi : i < m) (j : Nat) (hj : j < 3) (b : Bool),
      litW m i j b < 6 * m + 2 + idx.val := by
    intro i hi j hj b; unfold litW; split_ifs <;> omega
  unfold gateOf
  split_ifs with h1 h2
  · dsimp only
    have hi : idx.val / 15 < m := by omega
    have hdiv : 15 * (idx.val / 15) + idx.val % 15 = idx.val := by omega
    rcases (show idx.val % 15 = 0 ∨ idx.val % 15 = 1 ∨ idx.val % 15 = 2 ∨ idx.val % 15 = 3 ∨
      idx.val % 15 = 4 ∨ idx.val % 15 = 5 ∨ idx.val % 15 = 6 ∨ idx.val % 15 = 7 ∨
      idx.val % 15 = 8 ∨ idx.val % 15 = 9 ∨ idx.val % 15 = 10 ∨ idx.val % 15 = 11 ∨
      idx.val % 15 = 12 ∨ idx.val % 15 = 13 ∨ idx.val % 15 = 14 by omega) with
      hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr <;>
      rw [hr] <;>
      (try split_ifs) <;>
      intro u hu <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu <;>
      rcases hu with rfl | rfl <;>
      first | exact hlit _ hi _ (by omega) _ | omega
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · split_ifs <;> omega
    · omega
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    have hm_pos : 0 < m := by omega
    rcases hu with rfl | rfl
    · unfold outWire; rw [if_neg (by omega)]; omega
    · omega

private def blockOfTriple (t : Bool × Bool × Bool) : Block :=
  Finset.univ.filter (fun j : Fin 3 =>
    match j with
    | 0 => t.1
    | 1 => t.2.1
    | 2 => t.2.2)

private def tripleFits (O Z : Block) (t : Bool × Bool × Bool) : Bool :=
  (if t.1 then decide ((0 : Fin 3) ∈ O) else decide ((0 : Fin 3) ∈ Z)) &&
  (if t.2.1 then decide ((1 : Fin 3) ∈ O) else decide ((1 : Fin 3) ∈ Z)) &&
  (if t.2.2 then decide ((2 : Fin 3) ∈ O) else decide ((2 : Fin 3) ∈ Z))

private lemma forall_fin3 {P : Fin 3 → Prop} : (∀ x : Fin 3, P x) ↔ P 0 ∧ P 1 ∧ P 2 := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ x; fin_cases x <;> assumption

private lemma exists_fin4 {P : Fin 4 → Prop} : (∃ x : Fin 4, P x) ↔ P 0 ∨ P 1 ∨ P 2 ∨ P 3 := by
  constructor
  · rintro ⟨x, hx⟩; fin_cases x <;> tauto
  · rintro (h | h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩

private lemma tripleFits_iff (O Z : Block) (t : Bool × Bool × Bool) :
    tripleFits O Z t = true ↔ blockOfTriple t ⊆ O ∧ Finset.univ \ blockOfTriple t ⊆ Z := by
  rcases t with ⟨b0, b1, b2⟩
  unfold tripleFits blockOfTriple
  simp only [Bool.and_eq_true, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_sdiff]
  rw [forall_fin3, forall_fin3]
  cases b0 <;> cases b1 <;> cases b2 <;> simp <;> tauto

private lemma legal_block_iff_triple (s : Bool) (A : Block) :
    decide (A.card % 2 = 1) = s ↔ ∃ k : Fin 4, A = blockOfTriple (triple s k) := by
  have hA : A = blockOfTriple (decide ((0 : Fin 3) ∈ A), decide ((1 : Fin 3) ∈ A), decide ((2 : Fin 3) ∈ A)) := by
    ext x; fin_cases x <;> simp [blockOfTriple]
  rw [card_parity_eq A]
  constructor
  · intro h
    cases h0 : decide ((0 : Fin 3) ∈ A) <;> cases h1 : decide ((1 : Fin 3) ∈ A) <;>
      cases h2 : decide ((2 : Fin 3) ∈ A) <;> cases s <;>
      simp [h0, h1, h2] at h <;>
      rw [hA, h0, h1, h2]
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩
  · rintro ⟨k, rfl⟩
    cases s <;> fin_cases k <;> simp [triple, blockOfTriple]

private lemma blockOfTriple_mem (t : Bool × Bool × Bool) (j : Fin 3) :
    decide (j ∈ blockOfTriple t) = match j with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2 := by
  fin_cases j <;> simp [blockOfTriple]

private lemma litW_eval {m : Nat} (syndrome : Fin m → Bool) (ones zeros : Word m)
    (i : Fin m) (j : Fin 3) (b : Bool) :
    ((permCircuit m syndrome).wires (permList ones zeros)).getD (litW m i.val j.val b) false =
      if b then decide (j ∈ ones i) else decide (j ∈ zeros i) := by
  have hlt : litW m i.val j.val b < (permList ones zeros).length := by
    rw [permList_length]; unfold litW; split_ifs <;> omega
  rw [wires_getD_input _ _ _ hlt]
  unfold litW
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact permList_getD_zero ones zeros i j
  · simp only [↓reduceIte]
    exact permList_getD_one ones zeros i j

private lemma permCircuit_eval_gate {m : Nat} (syndrome : Fin m → Bool) (ones zeros : Word m)
    (idx : Fin (22 * m)) :
    let ws := (permCircuit m syndrome).wires (permList ones zeros)
    ws.getD (6 * m + 2 + idx.val) false =
      (gateOf m syndrome idx).op.eval ((gateOf m syndrome idx).inputs.map fun u => ws.getD u false) := by
  have hlen : (permList ones zeros).length = 6 * m + 2 := permList_length ones zeros
  have hk : idx.val < (permCircuit m syndrome).gates.length := by
    simp [permCircuit, idx.isLt]
  have hget : (permCircuit m syndrome).gates[idx.val]'hk = gateOf m syndrome idx := by
    simp [permCircuit]
  have h := wires_getD_gate (permCircuit m syndrome) (permList ones zeros) idx.val hk (by
    rw [hget, hlen]; exact gateOf_readsBack m syndrome idx)
  rw [hlen, hget] at h
  exact h

private lemma block_triple_eval {m : Nat} (syndrome : Fin m → Bool) (ones zeros : Word m)
    (i : Fin m) (k : Fin 4) :
    ((permCircuit m syndrome).wires (permList ones zeros)).getD
      (6 * m + 2 + 15 * i.val + (2 * k.val + 1)) false =
      tripleFits (ones i) (zeros i) (triple (syndrome i) k) := by
  set ws := (permCircuit m syndrome).wires (permList ones zeros)
  have hev0 : ∀ r (hr : r < 15),
      ws.getD (6 * m + 2 + (15 * i.val + r)) false =
        (gateOf m syndrome ⟨15 * i.val + r, by omega⟩).op.eval
          ((gateOf m syndrome ⟨15 * i.val + r, by omega⟩).inputs.map fun u => ws.getD u false) :=
    fun r hr => permCircuit_eval_gate syndrome ones zeros ⟨15 * i.val + r, by omega⟩
  have hdiv : ∀ r, r < 15 → (15 * i.val + r) / 15 = i.val := fun r hr => by omega
  have hmod : ∀ r, r < 15 → (15 * i.val + r) % 15 = r := fun r hr => by omega
  have hl0 : ∀ b, ws.getD (litW m i.val 0 b) false = if b then decide ((0 : Fin 3) ∈ ones i) else decide ((0 : Fin 3) ∈ zeros i) :=
    fun b => by simpa [ws] using litW_eval syndrome ones zeros i 0 b
  have hl1 : ∀ b, ws.getD (litW m i.val 1 b) false = if b then decide ((1 : Fin 3) ∈ ones i) else decide ((1 : Fin 3) ∈ zeros i) :=
    fun b => by simpa [ws] using litW_eval syndrome ones zeros i 1 b
  have hl2 : ∀ b, ws.getD (litW m i.val 2 b) false = if b then decide ((2 : Fin 3) ∈ ones i) else decide ((2 : Fin 3) ∈ zeros i) :=
    fun b => by simpa [ws] using litW_eval syndrome ones zeros i 2 b
  fin_cases k <;> dsimp only
  · have h0 := hev0 0 (by omega)
    have h1 := hev0 1 (by omega)
    have hg0 : gateOf m syndrome ⟨15 * i.val + 0, by omega⟩ =
        ⟨.and, [litW m i.val 0 (triple (syndrome i) 0).1, litW m i.val 1 (triple (syndrome i) 0).2.1]⟩ := by
      unfold gateOf; dsimp only; rw [dif_pos (by omega)]
      have hi_eq : (⟨(15 * i.val + 0) / 15, by omega⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
      simp only [hmod 0 (by omega), hdiv 0 (by omega), hi_eq]
    have hg1 : gateOf m syndrome ⟨15 * i.val + 1, by omega⟩ =
        ⟨.and, [6 * m + 2 + 15 * i.val + 0, litW m i.val 2 (triple (syndrome i) 0).2.2]⟩ := by
      unfold gateOf; dsimp only; rw [dif_pos (by omega)]
      have hi_eq : (⟨(15 * i.val + 1) / 15, by omega⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
      simp only [hmod 1 (by omega), hdiv 1 (by omega), hi_eq]
    rw [hg0] at h0; rw [hg1] at h1
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true] at h0 h1
    rw [show 6 * m + 2 + 15 * i.val + (2 * 0 + 1) = 6 * m + 2 + (15 * i.val + 1) by omega, h1]
    rw [show 6 * m + 2 + 15 * i.val + 0 = 6 * m + 2 + (15 * i.val + 0) by omega, h0, hl0, hl1, hl2]
    rfl
  · have h0 := hev0 2 (by omega)
    have h1 := hev0 3 (by omega)
    have hg0 : gateOf m syndrome ⟨15 * i.val + 2, by omega⟩ =
        ⟨.and, [litW m i.val 0 (triple (syndrome i) 1).1, litW m i.val 1 (triple (syndrome i) 1).2.1]⟩ := by
      unfold gateOf; dsimp only; rw [dif_pos (by omega)]
      have hi_eq : (⟨(15 * i.val + 2) / 15, by omega⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
      simp only [hmod 2 (by omega), hdiv 2 (by omega), hi_eq]
    have hg1 : gateOf m syndrome ⟨15 * i.val + 3, by omega⟩ =
        ⟨.and, [6 * m + 2 + 15 * i.val + 2, litW m i.val 2 (triple (syndrome i) 1).2.2]⟩ := by
      unfold gateOf; dsimp only; rw [dif_pos (by omega)]
      have hi_eq : (⟨(15 * i.val + 3) / 15, by omega⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
      simp only [hmod 3 (by omega), hdiv 3 (by omega), hi_eq]
    rw [hg0] at h0; rw [hg1] at h1
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true] at h0 h1
    rw [show 6 * m + 2 + 15 * i.val + (2 * 1 + 1) = 6 * m + 2 + (15 * i.val + 3) by omega, h1]
    rw [show 6 * m + 2 + 15 * i.val + 2 = 6 * m + 2 + (15 * i.val + 2) by omega, h0, hl0, hl1, hl2]
    rfl
  · have h0 := hev0 4 (by omega)
    have h1 := hev0 5 (by omega)
    have hg0 : gateOf m syndrome ⟨15 * i.val + 4, by omega⟩ =
        ⟨.and, [litW m i.val 0 (triple (syndrome i) 2).1, litW m i.val 1 (triple (syndrome i) 2).2.1]⟩ := by
      unfold gateOf; dsimp only; rw [dif_pos (by omega)]
      have hi_eq : (⟨(15 * i.val + 4) / 15, by omega⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
      simp only [hmod 4 (by omega), hdiv 4 (by omega), hi_eq]
    have hg1 : gateOf m syndrome ⟨15 * i.val + 5, by omega⟩ =
        ⟨.and, [6 * m + 2 + 15 * i.val + 4, litW m i.val 2 (triple (syndrome i) 2).2.2]⟩ := by
      unfold gateOf; dsimp only; rw [dif_pos (by omega)]
      have hi_eq : (⟨(15 * i.val + 5) / 15, by omega⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
      simp only [hmod 5 (by omega), hdiv 5 (by omega), hi_eq]
    rw [hg0] at h0; rw [hg1] at h1
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true] at h0 h1
    rw [show 6 * m + 2 + 15 * i.val + (2 * 2 + 1) = 6 * m + 2 + (15 * i.val + 5) by omega, h1]
    rw [show 6 * m + 2 + 15 * i.val + 4 = 6 * m + 2 + (15 * i.val + 4) by omega, h0, hl0, hl1, hl2]
    rfl
  · have h0 := hev0 6 (by omega)
    have h1 := hev0 7 (by omega)
    have hg0 : gateOf m syndrome ⟨15 * i.val + 6, by omega⟩ =
        ⟨.and, [litW m i.val 0 (triple (syndrome i) 3).1, litW m i.val 1 (triple (syndrome i) 3).2.1]⟩ := by
      unfold gateOf; dsimp only; rw [dif_pos (by omega)]
      have hi_eq : (⟨(15 * i.val + 6) / 15, by omega⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
      simp only [hmod 6 (by omega), hdiv 6 (by omega), hi_eq]
    have hg1 : gateOf m syndrome ⟨15 * i.val + 7, by omega⟩ =
        ⟨.and, [6 * m + 2 + 15 * i.val + 6, litW m i.val 2 (triple (syndrome i) 3).2.2]⟩ := by
      unfold gateOf; dsimp only; rw [dif_pos (by omega)]
      have hi_eq : (⟨(15 * i.val + 7) / 15, by omega⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
      simp only [hmod 7 (by omega), hdiv 7 (by omega), hi_eq]
    rw [hg0] at h0; rw [hg1] at h1
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true] at h0 h1
    rw [show 6 * m + 2 + 15 * i.val + (2 * 3 + 1) = 6 * m + 2 + (15 * i.val + 7) by omega, h1]
    rw [show 6 * m + 2 + 15 * i.val + 6 = 6 * m + 2 + (15 * i.val + 6) by omega, h0, hl0, hl1, hl2]
    rfl

private lemma block_localSup_eval {m : Nat} (syndrome : Fin m → Bool) (ones zeros : Word m)
    (i : Fin m) (j : Fin 3) (b : Bool) :
    ((permCircuit m syndrome).wires (permList ones zeros)).getD
      (6 * m + 2 + 15 * i.val + 8 + (2 * j.val + if b then 1 else 0)) false = true ↔
      ∃ A : Block, decide (A.card % 2 = 1) = syndrome i ∧
        (A ⊆ ones i ∧ Finset.univ \ A ⊆ zeros i) ∧ decide (j ∈ A) = b := by
  have ht0 : ((permCircuit m syndrome).wires (permList ones zeros)).getD (6 * m + 2 + 15 * i.val + 1) false =
      tripleFits (ones i) (zeros i) (triple (syndrome i) 0) := block_triple_eval syndrome ones zeros i 0
  have ht1 : ((permCircuit m syndrome).wires (permList ones zeros)).getD (6 * m + 2 + 15 * i.val + 3) false =
      tripleFits (ones i) (zeros i) (triple (syndrome i) 1) := block_triple_eval syndrome ones zeros i 1
  have ht2 : ((permCircuit m syndrome).wires (permList ones zeros)).getD (6 * m + 2 + 15 * i.val + 5) false =
      tripleFits (ones i) (zeros i) (triple (syndrome i) 2) := block_triple_eval syndrome ones zeros i 2
  have ht3 : ((permCircuit m syndrome).wires (permList ones zeros)).getD (6 * m + 2 + 15 * i.val + 7) false =
      tripleFits (ones i) (zeros i) (triple (syndrome i) 3) := block_triple_eval syndrome ones zeros i 3
  have hrhs : (∃ A : Block, decide (A.card % 2 = 1) = syndrome i ∧
      (A ⊆ ones i ∧ Finset.univ \ A ⊆ zeros i) ∧ decide (j ∈ A) = b) ↔
      ∃ k : Fin 4, tripleFits (ones i) (zeros i) (triple (syndrome i) k) = true ∧
        decide (j ∈ blockOfTriple (triple (syndrome i) k)) = b := by
    constructor
    · rintro ⟨A, hleg, hfit, hjb⟩
      obtain ⟨k, rfl⟩ := (legal_block_iff_triple (syndrome i) A).mp hleg
      exact ⟨k, (tripleFits_iff _ _ _).mpr hfit, hjb⟩
    · rintro ⟨k, hfit, hjb⟩
      exact ⟨blockOfTriple (triple (syndrome i) k),
        (legal_block_iff_triple (syndrome i) _).mpr ⟨k, rfl⟩,
        (tripleFits_iff _ _ _).mp hfit, hjb⟩
  rw [hrhs]
  have hdiv : ∀ r, r < 15 → (15 * i.val + r) / 15 = i.val := fun r hr => by omega
  have hmod : ∀ r, r < 15 → (15 * i.val + r) % 15 = r := fun r hr => by omega
  let r : Nat := 8 + (2 * j.val + if b then 1 else 0)
  have hr : r < 15 := by dsimp only [r]; split_ifs <;> omega
  have hstep := permCircuit_eval_gate syndrome ones zeros ⟨15 * i.val + r, by omega⟩
  have heq_w : 6 * m + 2 + 15 * i.val + 8 + (2 * j.val + if b then 1 else 0) = 6 * m + 2 + (15 * i.val + r) := by
    dsimp only [r]; omega
  rw [heq_w, hstep]
  unfold gateOf; dsimp only; rw [dif_pos (by omega)]
  have hi_eq : (⟨(15 * i.val + r) / 15, by omega⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
  simp only [hmod r hr, hdiv r hr, hi_eq]
  fin_cases j <;> cases b <;>
    (dsimp only [r];
     cases hs : syndrome i <;>
       simp only [↓reduceIte, Bool.false_eq_true, GateOp.eval, List.map_cons, List.map_nil,
         List.any_cons, List.any_nil, id_eq, Bool.or_false, Bool.or_eq_true,
         exists_fin4, blockOfTriple_mem, ht0, ht1, ht2, ht3, triple, hs] <;>
       simp [hs])

private lemma block_feas_eval {m : Nat} (syndrome : Fin m → Bool) (ones zeros : Word m)
    (i : Fin m) :
    ((permCircuit m syndrome).wires (permList ones zeros)).getD (6 * m + 2 + 15 * i.val + 14) false = true ↔
      ∃ A : Block, decide (A.card % 2 = 1) = syndrome i ∧ (A ⊆ ones i ∧ Finset.univ \ A ⊆ zeros i) := by
  set ws := (permCircuit m syndrome).wires (permList ones zeros)
  have hstep := permCircuit_eval_gate syndrome ones zeros ⟨15 * i.val + 14, by omega⟩
  have hg : gateOf m syndrome ⟨15 * i.val + 14, by omega⟩ =
      ⟨.or, [6 * m + 2 + 15 * i.val + 8, 6 * m + 2 + 15 * i.val + 9]⟩ := by
    unfold gateOf; dsimp only; rw [dif_pos (by omega)]
    have hdiv : (15 * i.val + 14) / 15 = i.val := by omega
    have hmod : (15 * i.val + 14) % 15 = 14 := by omega
    simp only [hmod, hdiv]
  rw [hg] at hstep
  simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false] at hstep
  rw [show 6 * m + 2 + 15 * i.val + 14 = 6 * m + 2 + (15 * i.val + 14) by omega, hstep, Bool.or_eq_true]
  have hf := block_localSup_eval syndrome ones zeros i 0 false
  have ht := block_localSup_eval syndrome ones zeros i 0 true
  simp only [Fin.val_zero, Nat.mul_zero, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hf ht
  rw [hf, ht]
  constructor
  · rintro (⟨A, h1, h2, _⟩ | ⟨A, h1, h2, _⟩) <;> exact ⟨A, h1, h2⟩
  · rintro ⟨A, h1, h2⟩
    cases hb : decide ((0 : Fin 3) ∈ A)
    · exact Or.inl ⟨A, h1, h2, hb⟩
    · exact Or.inr ⟨A, h1, h2, hb⟩

private lemma chain_eval {m : Nat} (syndrome : Fin m → Bool) (ones zeros : Word m)
    (t : Nat) (ht : t ≤ m) :
    ((permCircuit m syndrome).wires (permList ones zeros)).getD
      (if t = 0 then 6 * m + 1 else 6 * m + 2 + 15 * m + (t - 1)) false = true ↔
      ∀ i : Fin m, i.val < t →
        ∃ A : Block, decide (A.card % 2 = 1) = syndrome i ∧ (A ⊆ ones i ∧ Finset.univ \ A ⊆ zeros i) := by
  induction t with
  | zero =>
    simp only [↓reduceIte, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, iff_true]
    rw [wires_getD_input _ _ _ (by rw [permList_length]; omega)]
    exact permList_getD_true ones zeros
  | succ t ih =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hstep := permCircuit_eval_gate syndrome ones zeros ⟨15 * m + t, by omega⟩
    have hg : gateOf m syndrome ⟨15 * m + t, by omega⟩ =
        ⟨.and, [if t = 0 then 6 * m + 1 else 6 * m + 2 + 15 * m + (t - 1), 6 * m + 2 + 15 * t + 14]⟩ := by
      unfold gateOf; dsimp only
      rw [dif_neg (by omega), dif_pos (by omega)]
      simp only [Nat.add_sub_cancel_left]
    rw [hg] at hstep
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true] at hstep
    rw [show 6 * m + 2 + 15 * m + t = 6 * m + 2 + (15 * m + t) by omega, hstep, Bool.and_eq_true]
    rw [ih (by omega), block_feas_eval syndrome ones zeros ⟨t, by omega⟩]
    constructor
    · rintro ⟨hprev, hcur⟩ i hi
      by_cases hilt : i.val < t
      · exact hprev i hilt
      · have heq : i = ⟨t, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [heq]; exact hcur
    · intro hall
      exact ⟨fun i hi => hall i (by omega), hall ⟨t, by omega⟩ (by dsimp only; omega)⟩

private theorem main_clean (m : Nat) (syndrome : Fin m → Bool) :
    let legal := fun (X : Word m) => ∀ i, decide ((X i).card % 2 = 1) = syndrome i
    let closed := fun (phase : Word m) (F : Finset (Word m)) => ∀ X ∈ F, ∀ Y ∈ F,
      (fun i => meetB (phase i) (X i) (Y i)) ∈ F ∧ (fun i => joinB (phase i) (X i) (Y i)) ∈ F
    let fits := fun (ones zeros X : Word m) => ∀ i, X i ⊆ ones i ∧ Finset.univ \ X i ⊆ zeros i
    (∀ (phase : Word m) (r : Nat) (separate : Bool),
      (∃ pieces : Fin r → Finset (Word m),
        (∀ j, closed phase (pieces j)) ∧ (∀ X, legal X ↔ ∃ j, X ∈ pieces j) ∧
        (separate = true → ∀ j k, j ≠ k → Disjoint (pieces j) (pieces k))) ↔ 3 ^ m ≤ r) ∧
    ∃ (E : Circuit) (tap : Fin m → Fin 3 → Bool → Nat),
      FanInTwo E ∧ NestedCover.ReadsBack (6 * m + 2) E ∧
      notCount E = 0 ∧ E.size ≤ 24 * m ∧ E.output < 6 * m + 2 + E.size ∧
      (∀ i j b, tap i j b < 6 * m + 2 + E.size) ∧
      ∀ ones zeros : Word m, let ws := E.wires (permList ones zeros)
      (ws.getD E.output false = true ↔ ∃ X, legal X ∧ fits ones zeros X) ∧
      ∀ i j b, (ws.getD (tap i j b) false = true ↔
        ∃ X, legal X ∧ fits ones zeros X ∧ decide (j ∈ X i) = b) := by
  intro legal closed fits
  constructor
  · intro phase r separate
    constructor
    · rintro ⟨pieces, hcl, hcov, _⟩
      have hex : ∀ f : Fin m → Fin 3, ∃ j : Fin r, (fun i => antiB (phase i) (syndrome i) (f i)) ∈ pieces j := by
        intro f
        apply (hcov _).mp
        intro i
        exact antiB_parity (phase i) (syndrome i) (f i)
      choose g hg using hex
      have hinj : Function.Injective g := by
        intro f₁ f₂ heq
        by_contra hne
        have ⟨i, hi⟩ : ∃ i : Fin m, f₁ i ≠ f₂ i := by
          by_contra hall; apply hne; funext i; by_contra h; exact hall ⟨i, h⟩
        have h1 : (fun u => antiB (phase u) (syndrome u) (f₁ u)) ∈ pieces (g f₁) := hg f₁
        have h2 : (fun u => antiB (phase u) (syndrome u) (f₂ u)) ∈ pieces (g f₁) := by
          rw [heq]; exact hg f₂
        have hmeet := (hcl (g f₁) _ h1 _ h2).1
        have hleg := (hcov _).mpr ⟨g f₁, hmeet⟩ i
        exact antiB_meet_bad (phase i) (syndrome i) (f₁ i) (f₂ i) hi hleg
      have hcard : Fintype.card (Fin m → Fin 3) ≤ Fintype.card (Fin r) :=
        Fintype.card_le_of_injective g hinj
      simpa [Fintype.card_fun, Fintype.card_fin] using hcard
    · intro hle
      have hcard : Fintype.card (Fin m → Fin 3) = 3 ^ m := by
        simp [Fintype.card_fun, Fintype.card_fin]
      let e : (Fin m → Fin 3) ≃ Fin (3 ^ m) := Fintype.equivFinOfCardEq hcard
      let prodPiece : (Fin m → Fin 3) → Finset (Word m) := fun f =>
        Finset.univ.filter (fun X => ∀ i, X i ∈ blockPart (phase i) (syndrome i) (f i))
      let pieces : Fin r → Finset (Word m) := fun j =>
        if hj : j.val < 3 ^ m then prodPiece (e.symm ⟨j.val, hj⟩) else ∅
      refine ⟨pieces, ?_, ?_, ?_⟩
      · intro j X hX Y hY
        dsimp only [pieces] at hX hY ⊢
        split_ifs at hX hY ⊢ with hj
        · simp only [prodPiece, Finset.mem_filter, Finset.mem_univ, true_and] at hX hY ⊢
          exact ⟨fun i => (blockPart_closed _ _ _ (hX i) (hY i)).1,
            fun i => (blockPart_closed _ _ _ (hX i) (hY i)).2⟩
        · simp at hX
      · intro X
        constructor
        · intro hleg
          have hex : ∀ i : Fin m, ∃ t : Fin 3, X i ∈ blockPart (phase i) (syndrome i) t :=
            fun i => (blockPart_cover (phase i) (syndrome i) (X i)).mp (hleg i)
          choose f hf using hex
          let j : Fin r := ⟨(e f).val, (e f).isLt.trans_le hle⟩
          refine ⟨j, ?_⟩
          simp only [pieces, j, (e f).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply,
            prodPiece, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hf
        · rintro ⟨j, hjX⟩
          dsimp only [pieces] at hjX
          split_ifs at hjX with hj
          · simp only [prodPiece, Finset.mem_filter, Finset.mem_univ, true_and] at hjX
            intro i
            exact (blockPart_cover (phase i) (syndrome i) (X i)).mpr ⟨_, hjX i⟩
          · simp at hjX
      · intro _ j₁ j₂ hne
        rw [Finset.disjoint_left]
        intro X h1 h2
        dsimp only [pieces] at h1 h2
        split_ifs at h1 with hj1
        · split_ifs at h2 with hj2
          · simp only [prodPiece, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            have hfne : e.symm ⟨j₁.val, hj1⟩ ≠ e.symm ⟨j₂.val, hj2⟩ := by
              intro heq
              have := congrArg e heq
              simp only [Equiv.apply_symm_apply] at this
              exact hne (Fin.ext (by simpa using congrArg Fin.val this))
            have ⟨i, hi⟩ : ∃ i : Fin m, e.symm ⟨j₁.val, hj1⟩ i ≠ e.symm ⟨j₂.val, hj2⟩ i := by
              by_contra hall; apply hfne; funext i; by_contra h; exact hall ⟨i, h⟩
            exact Finset.disjoint_left.mp (blockPart_disj (phase i) (syndrome i) _ _ hi) (h1 i) (h2 i)
          · simp at h2
        · simp at h1
  · refine ⟨permCircuit m syndrome, tapWire m, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro g hg
      simp only [permCircuit, List.mem_ofFn] at hg
      obtain ⟨idx, rfl⟩ := hg
      obtain ⟨hop, hlen⟩ := gateOf_op_and_or m syndrome idx
      refine ⟨?_, by omega⟩
      rcases hop with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · intro idx hidx u hu
      have hidx' : idx < 22 * m := by simpa [permCircuit] using hidx
      have hu' : u ∈ (gateOf m syndrome ⟨idx, hidx'⟩).inputs := by
        simpa [permCircuit, NestedCover.gateAt, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hidx, List.getElem_ofFn, hidx'] using hu
      exact gateOf_readsBack m syndrome ⟨idx, hidx'⟩ u hu'
    · unfold notCount permCircuit
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro g hg
      simp only [List.mem_ofFn] at hg
      obtain ⟨idx, rfl⟩ := hg
      obtain ⟨hop, _⟩ := gateOf_op_and_or m syndrome idx
      rcases hop with h | h <;> simp [h]
    · simp [Circuit.size, permCircuit]; omega
    · simp only [Circuit.size, permCircuit, List.length_ofFn]
      unfold outWire; split_ifs <;> omega
    · intro i j b
      simp only [Circuit.size, permCircuit, List.length_ofFn, tapWire]
      split_ifs <;> omega
    · intro ones zeros
      set ws := (permCircuit m syndrome).wires (permList ones zeros)
      have hout : ws.getD (permCircuit m syndrome).output false = true ↔ ∃ X, legal X ∧ fits ones zeros X := by
        have hch := chain_eval syndrome ones zeros m (le_refl m)
        have hidx_eq : (permCircuit m syndrome).output =
            (if m = 0 then 6 * m + 1 else 6 * m + 2 + 15 * m + (m - 1)) := by
          simp only [permCircuit, outWire]
          split_ifs <;> omega
        rw [hidx_eq]
        change ((permCircuit m syndrome).wires (permList ones zeros)).getD _ false = true ↔ _
        rw [hch]
        constructor
        · intro hall
          have hall' : ∀ i : Fin m, ∃ A : Block,
              decide (A.card % 2 = 1) = syndrome i ∧ (A ⊆ ones i ∧ Finset.univ \ A ⊆ zeros i) :=
            fun i => hall i i.isLt
          choose X hX using hall'
          exact ⟨X, fun i => (hX i).1, fun i => (hX i).2⟩
        · rintro ⟨X, hleg, hfit⟩ i _
          exact ⟨X i, hleg i, hfit i⟩
      refine ⟨hout, fun i j b => ?_⟩
      have hm_pos : 0 < m := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 i)
      let tidx : Fin (22 * m) := ⟨16 * m + 6 * i.val + 2 * j.val + (if b then 1 else 0), by split_ifs <;> omega⟩
      have hstep := permCircuit_eval_gate syndrome ones zeros tidx
      have hg : gateOf m syndrome tidx =
          ⟨.and, [outWire m, 6 * m + 2 + 15 * i.val + 8 + (2 * j.val + if b then 1 else 0)]⟩ := by
        unfold gateOf
        have h1 : ¬ tidx.val < 15 * m := by dsimp [tidx]; split_ifs <;> omega
        have h2 : ¬ tidx.val < 16 * m := by dsimp [tidx]; split_ifs <;> omega
        rw [dif_neg h1, dif_neg h2]
        have hoff : tidx.val - 16 * m = 6 * i.val + (2 * j.val + if b then 1 else 0) := by
          dsimp [tidx]; split_ifs <;> omega
        have hdiv : (tidx.val - 16 * m) / 6 = i.val := by
          rw [hoff]; have : 2 * j.val + (if b then 1 else 0) < 6 := by split_ifs <;> omega
          omega
        have hrem : (tidx.val - 16 * m) % 6 = 2 * j.val + (if b then 1 else 0) := by
          rw [hoff]; have : 2 * j.val + (if b then 1 else 0) < 6 := by split_ifs <;> omega
          omega
        simp only [hdiv, hrem]
      rw [hg] at hstep
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true] at hstep
      have htap_eq : tapWire m i j b = 6 * m + 2 + tidx.val := by
        dsimp only [tapWire, tidx]; split_ifs <;> omega
      rw [htap_eq]
      change ((permCircuit m syndrome).wires (permList ones zeros)).getD (6 * m + 2 + tidx.val) false = true ↔ _
      rw [hstep, Bool.and_eq_true]
      have hout' : ((permCircuit m syndrome).wires (permList ones zeros)).getD (outWire m) false = true ↔
          ∃ X, legal X ∧ fits ones zeros X := hout
      rw [hout', block_localSup_eval syndrome ones zeros i j b]
      constructor
      · rintro ⟨⟨X, hXleg, hXfit⟩, ⟨A, hAleg, hAfit, hAjb⟩⟩
        let X' : Word m := fun u => if u = i then A else X u
        refine ⟨X', ?_, ?_, ?_⟩
        · intro u; dsimp only [X']; split_ifs with hu
          · subst hu; exact hAleg
          · exact hXleg u
        · intro u; dsimp only [X']; split_ifs with hu
          · subst hu; exact hAfit
          · exact hXfit u
        · simp [X', hAjb]
      · rintro ⟨X, hXleg, hXfit, hXjb⟩
        exact ⟨⟨X, hXleg, hXfit⟩, ⟨X i, hXleg i, hXfit i, hXjb⟩⟩

end Core

end PEqualNP.Outside.L_lib_1524

theorem PEqualNP.Outside.L_lib_1524 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (m : Nat) (syndrome : Fin m → Bool),
let Block := Finset (Fin 3)
let Word := Fin m → Block
let legal := fun (X : Word) => ∀ i, decide ((X i).card % 2 = 1) = syndrome i
let meet := fun (P A B : Block) => ((A ∩ B) \ P) ∪ ((A ∪ B) ∩ P)
let join := fun (P A B : Block) => ((A ∪ B) \ P) ∪ ((A ∩ B) ∩ P)
let closed := fun (phase : Word) (F : Finset Word) => ∀ X ∈ F, ∀ Y ∈ F,
  (fun i => meet (phase i) (X i) (Y i)) ∈ F ∧ (fun i => join (phase i) (X i) (Y i)) ∈ F
let permissions := fun (ones zeros : Word) =>
  (List.ofFn (fun i => List.ofFn (fun j : Fin 3 => decide (j ∈ ones i)))).flatten ++
  (List.ofFn (fun i => List.ofFn (fun j : Fin 3 => decide (j ∈ zeros i)))).flatten ++ [false,true]
let fits := fun (ones zeros X : Word) => ∀ i, X i ⊆ ones i ∧ Finset.univ \ X i ⊆ zeros i
(∀ (phase : Word) (r : Nat) (separate : Bool),
  (∃ pieces : Fin r → Finset Word,
    (∀ j, closed phase (pieces j)) ∧ (∀ X, legal X ↔ ∃ j, X ∈ pieces j) ∧
    (separate = true → ∀ j k, j ≠ k → Disjoint (pieces j) (pieces k))) ↔ 3^m ≤ r) ∧
∃ (E : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin m → Fin 3 → Bool → Nat),
  PEqualNP.MetaComplexity.FanInTwo E ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (6*m+2) E ∧
  PEqualNP.NotBracket.notCount E = 0 ∧ E.size ≤ 24*m ∧ E.output < 6*m+2+E.size ∧
  (∀ i j b, tap i j b < 6*m+2+E.size) ∧
  ∀ ones zeros : Word, let ws := E.wires (permissions ones zeros)
  (ws.getD E.output false = true ↔ ∃ X, legal X ∧ fits ones zeros X) ∧
  ∀ i j b, (ws.getD (tap i j b) false = true ↔
    ∃ X, legal X ∧ fits ones zeros X ∧ decide (j ∈ X i) = b)) := by
  dsimp only
  intro m syndrome
  have h := PEqualNP.Outside.L_lib_1524.main_clean m syndrome
  dsimp only [PEqualNP.Outside.L_lib_1524.meetB, PEqualNP.Outside.L_lib_1524.joinB,
    PEqualNP.Outside.L_lib_1524.permList] at h
  convert h
