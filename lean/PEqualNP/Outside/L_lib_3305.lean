import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3305

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section GraphWalks

variable {n : ℕ} (H : SimpleGraph (Fin n))

def oddWalk (i j : Fin n) : Prop :=
  ∃ w : H.Walk i j, Odd w.length

def closedSet (S : Finset (Fin (n + 1))) : Prop :=
  Fin.last n ∉ S ∨ ∀ i j : Fin n, oddWalk H i j → ¬(i.castSucc ∈ S ∧ j.castSucc ∈ S)

def fitsRel (n : ℕ) (f : Finset (Fin (n + 1)) → Prop) (v d : ℕ) : Prop :=
  ∃ (G : SimpleGraph (Fin v)) (p : Fin (n + 1) → Fin v),
    Function.Injective p ∧
    (∀ u, (Finset.univ.filter (fun j => @Decidable.decide (G.Adj u j) (Classical.propDecidable _))).card +
      (if ∃ i, p i = u then 1 else 0) ≤ d) ∧
    ∀ S, f S ↔ ∃ (col : Fin v → Fin 3) (a : Fin 3),
      (∀ i j, G.Adj i j → col i ≠ col j) ∧ ∀ i ∈ S, col (p i) ≠ a

lemma fin3_missing_of_not_all_ne {a b c : Fin 3}
    (h : ¬(a ≠ b ∧ a ≠ c ∧ b ≠ c)) :
    ∃ x : Fin 3, a ≠ x ∧ b ≠ x ∧ c ≠ x := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all <;> decide

lemma fin3_eq_of_ne_ne {c0 x y z : Fin 3}
    (hx0 : x ≠ c0) (hy0 : y ≠ c0) (hz0 : z ≠ c0)
    (hxy : x ≠ y) (hyz : y ≠ z) : x = z := by
  fin_cases c0 <;> fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all

lemma fin3_not_all_ne_target {a b c t : Fin 3}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hat : a ≠ t) (hbt : b ≠ t) (hct : c ≠ t) : False := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases t <;> simp_all

lemma edge_triple_distinct {v : ℕ} {G : SimpleGraph (Fin v)} {p : Fin (n + 1) → Fin v}
    {f : Finset (Fin (n + 1)) → Prop}
    (hfits : ∀ S, f S ↔ ∃ (col : Fin v → Fin 3) (a : Fin 3),
      (∀ i j, G.Adj i j → col i ≠ col j) ∧ ∀ i ∈ S, col (p i) ≠ a)
    (hsafe : ∀ i j : Fin n, H.Adj i j → ¬ f {Fin.last n, i.castSucc, j.castSucc})
    {col : Fin v → Fin 3} (hcol : ∀ u w, G.Adj u w → col u ≠ col w)
    {i j : Fin n} (hadj : H.Adj i j) :
    col (p (Fin.last n)) ≠ col (p i.castSucc) ∧
    col (p (Fin.last n)) ≠ col (p j.castSucc) ∧
    col (p i.castSucc) ≠ col (p j.castSucc) := by
  by_contra hnot
  obtain ⟨a, ha0, hai, haj⟩ := fin3_missing_of_not_all_ne hnot
  apply hsafe i j hadj
  rw [hfits]
  refine ⟨col, a, hcol, ?_⟩
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact ha0
  · exact hai
  · exact haj

lemma walk_color_parity {v : ℕ} {G : SimpleGraph (Fin v)} {p : Fin (n + 1) → Fin v}
    {f : Finset (Fin (n + 1)) → Prop}
    (hfits : ∀ S, f S ↔ ∃ (col : Fin v → Fin 3) (a : Fin 3),
      (∀ i j, G.Adj i j → col i ≠ col j) ∧ ∀ i ∈ S, col (p i) ≠ a)
    (hsafe : ∀ i j : Fin n, H.Adj i j → ¬ f {Fin.last n, i.castSucc, j.castSucc})
    {col : Fin v → Fin 3} (hcol : ∀ u w, G.Adj u w → col u ≠ col w)
    {i j : Fin n} (w : H.Walk i j) :
    (Odd w.length →
      col (p i.castSucc) ≠ col (p (Fin.last n)) ∧
      col (p j.castSucc) ≠ col (p (Fin.last n)) ∧
      col (p i.castSucc) ≠ col (p j.castSucc)) ∧
    (Even w.length → 0 < w.length →
      col (p i.castSucc) = col (p j.castSucc) ∧
      col (p i.castSucc) ≠ col (p (Fin.last n))) := by
  induction w with
  | nil =>
    constructor
    · intro hodd; simp at hodd
    · intro _ hpos; simp at hpos
  | @cons u k j hadj w ih =>
    have he := edge_triple_distinct H hfits hsafe hcol hadj
    cases w with
    | nil =>
      constructor
      · intro _
        exact ⟨he.1.symm, he.2.1.symm, he.2.2⟩
      · intro heven _; simp at heven
    | @cons k2 u2 j2 hadj2 w2 =>
      have hwpos : 0 < (SimpleGraph.Walk.cons hadj2 w2).length := by simp
      constructor
      · intro hodd
        have heven : Even (SimpleGraph.Walk.cons hadj2 w2).length := by
          rw [SimpleGraph.Walk.length_cons] at hodd
          exact Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
        obtain ⟨heq, hk0⟩ := ih.2 heven hwpos
        refine ⟨he.1.symm, ?_, ?_⟩
        · rw [← heq]; exact hk0
        · rw [← heq]; exact he.2.2
      · intro heven _
        have hodd : Odd (SimpleGraph.Walk.cons hadj2 w2).length := by
          rw [SimpleGraph.Walk.length_cons] at heven
          exact Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven)
        obtain ⟨hk0, hj0, hkj⟩ := ih.1 hodd
        refine ⟨?_, he.1.symm⟩
        exact fin3_eq_of_ne_ne he.1.symm hk0 hj0 he.2.2 hkj

lemma no_odd_closed_of_safe {v : ℕ} {G : SimpleGraph (Fin v)} {p : Fin (n + 1) → Fin v}
    {f : Finset (Fin (n + 1)) → Prop}
    (hfits : ∀ S, f S ↔ ∃ (col : Fin v → Fin 3) (a : Fin 3),
      (∀ i j, G.Adj i j → col i ≠ col j) ∧ ∀ i ∈ S, col (p i) ≠ a)
    (hf0 : f ∅)
    (hsafe : ∀ i j : Fin n, H.Adj i j → ¬ f {Fin.last n, i.castSucc, j.castSucc}) :
    ∀ i : Fin n, ¬ oddWalk H i i := by
  obtain ⟨col, _, hcol, _⟩ := (hfits ∅).mp hf0
  intro i ⟨w, hodd⟩
  have h := (walk_color_parity H hfits hsafe hcol w).1 hodd
  exact h.2.2 rfl

lemma closed_of_safe {v : ℕ} {G : SimpleGraph (Fin v)} {p : Fin (n + 1) → Fin v}
    {f : Finset (Fin (n + 1)) → Prop}
    (hfits : ∀ S, f S ↔ ∃ (col : Fin v → Fin 3) (a : Fin 3),
      (∀ i j, G.Adj i j → col i ≠ col j) ∧ ∀ i ∈ S, col (p i) ≠ a)
    (hsafe : ∀ i j : Fin n, H.Adj i j → ¬ f {Fin.last n, i.castSucc, j.castSucc})
    (S : Finset (Fin (n + 1))) (hfS : f S) :
    closedSet H S := by
  by_cases hlast : Fin.last n ∈ S
  · right
    intro i j ⟨w, hodd⟩ ⟨hi, hj⟩
    obtain ⟨col, a, hcol, hS⟩ := (hfits S).mp hfS
    obtain ⟨hi0, hj0, hij⟩ := (walk_color_parity H hfits hsafe hcol w).1 hodd
    exact fin3_not_all_ne_target hi0.symm hj0.symm hij
      (hS (Fin.last n) hlast) (hS i.castSucc hi) (hS j.castSucc hj)
  · exact Or.inl hlast

end GraphWalks

section BipartiteStructure

open Classical

variable {n : ℕ} (H : SimpleGraph (Fin n))

noncomputable def compRep (i : Fin n) : Fin n :=
  (Finset.univ.filter (fun j : Fin n => H.Reachable i j)).min'
    ⟨i, by simp⟩

lemma compRep_reachable (i : Fin n) : H.Reachable i (compRep H i) := by
  unfold compRep
  have hm := Finset.min'_mem (Finset.univ.filter (fun j : Fin n => H.Reachable i j))
    ⟨i, by simp⟩
  simpa using hm

lemma compRep_le_of_reachable {i j : Fin n} (h : H.Reachable i j) :
    compRep H i ≤ j := by
  unfold compRep
  apply Finset.min'_le
  simpa using h

lemma compRep_eq_of_reachable {i j : Fin n} (h : H.Reachable i j) :
    compRep H i = compRep H j := by
  apply le_antisymm
  · exact compRep_le_of_reachable H (h.trans (compRep_reachable H j))
  · exact compRep_le_of_reachable H (h.symm.trans (compRep_reachable H i))

lemma reachable_of_compRep_eq {i j : Fin n} (h : compRep H i = compRep H j) :
    H.Reachable i j := by
  have h1 := compRep_reachable H i
  have h2 := compRep_reachable H j
  rw [h] at h1
  exact h1.trans h2.symm

lemma compRep_idem (i : Fin n) : compRep H (compRep H i) = compRep H i :=
  (compRep_eq_of_reachable H (compRep_reachable H i)).symm

noncomputable def compSide (i : Fin n) : Bool :=
  decide (oddWalk H (compRep H i) i)

lemma walk_same_parity_of_no_odd_cycle (hno : ∀ i, ¬ oddWalk H i i)
    {i j : Fin n} (w1 w2 : H.Walk i j) :
    Odd w1.length ↔ Odd w2.length := by
  constructor <;> intro hodd
  · by_contra hnot
    have hev : Even w2.length := Nat.not_odd_iff_even.mp hnot
    have hloop : Odd (w1.append w2.reverse).length := by
      simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
      exact hodd.add_even hev
    exact hno i ⟨w1.append w2.reverse, hloop⟩
  · by_contra hnot
    have hev : Even w1.length := Nat.not_odd_iff_even.mp hnot
    have hloop : Odd (w2.append w1.reverse).length := by
      simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
      exact hodd.add_even hev
    exact hno i ⟨w2.append w1.reverse, hloop⟩

lemma oddWalk_iff_rep_side (hno : ∀ i, ¬ oddWalk H i i) (i j : Fin n) :
    oddWalk H i j ↔ compRep H i = compRep H j ∧ compSide H i ≠ compSide H j := by
  constructor
  · rintro ⟨w, hodd⟩
    have hreach : H.Reachable i j := ⟨w⟩
    have hrep : compRep H i = compRep H j := compRep_eq_of_reachable H hreach
    refine ⟨hrep, ?_⟩
    obtain ⟨w0⟩ := (compRep_reachable H i).symm
    have h1 : compSide H i = decide (Odd w0.length) := by
      simp only [compSide, oddWalk]
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨w', hw'⟩; exact (walk_same_parity_of_no_odd_cycle H hno w' w0).mp hw'
      · intro hw0; exact ⟨w0, hw0⟩
    have h2 : compSide H j = decide (Odd (w0.append w).length) := by
      unfold compSide oddWalk
      rw [← hrep]
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨w', hw'⟩; exact (walk_same_parity_of_no_odd_cycle H hno w' (w0.append w)).mp hw'
      · intro h0; exact ⟨w0.append w, h0⟩
    rw [h1, h2]
    by_cases hw0 : Odd w0.length
    · have hnot : ¬ Odd (w0.append w).length := by
        rw [SimpleGraph.Walk.length_append]
        exact Nat.not_odd_iff_even.mpr (hw0.add_odd hodd)
      rw [decide_eq_true hw0, decide_eq_false hnot]; decide
    · have hev : Even w0.length := Nat.not_odd_iff_even.mp hw0
      have hyes : Odd (w0.append w).length := by
        rw [SimpleGraph.Walk.length_append]
        exact hev.add_odd hodd
      rw [decide_eq_false hw0, decide_eq_true hyes]; decide
  · rintro ⟨hrep, hside⟩
    have hreach_i := (compRep_reachable H i).symm
    have hreach_j := (compRep_reachable H j).symm
    rw [← hrep] at hreach_j
    obtain ⟨wi⟩ := hreach_i
    obtain ⟨wj⟩ := hreach_j
    have hi_iff : Odd wi.length ↔ oddWalk H (compRep H i) i := by
      constructor
      · intro h; exact ⟨wi, h⟩
      · rintro ⟨w', hw'⟩; exact (walk_same_parity_of_no_odd_cycle H hno w' wi).mp hw'
    have hj_iff : Odd wj.length ↔ oddWalk H (compRep H i) j := by
      constructor
      · intro h; exact ⟨wj, h⟩
      · rintro ⟨w', hw'⟩; exact (walk_same_parity_of_no_odd_cycle H hno w' wj).mp hw'
    have hpar : (Odd wi.length ∧ Even wj.length) ∨ (Even wi.length ∧ Odd wj.length) := by
      by_cases h1 : Odd wi.length
      · left
        refine ⟨h1, Nat.not_odd_iff_even.mp fun h2 => hside ?_⟩
        unfold compSide
        rw [← hrep, decide_eq_true (hi_iff.mp h1), decide_eq_true (hj_iff.mp h2)]
      · right
        refine ⟨Nat.not_odd_iff_even.mp h1, ?_⟩
        by_contra h2
        apply hside
        have h1' : ¬ oddWalk H (compRep H i) i := fun h => h1 (hi_iff.mpr h)
        have h2' : ¬ oddWalk H (compRep H i) j := fun h => h2 (hj_iff.mpr h)
        unfold compSide
        rw [← hrep, decide_eq_false h1', decide_eq_false h2']
    refine ⟨wi.reverse.append wj, ?_⟩
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
    rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h1.add_even h2
    · exact h1.add_odd h2

lemma compSide_compRep (hno : ∀ i, ¬ oddWalk H i i) (i : Fin n) :
    compSide H (compRep H i) = false := by
  simp only [compSide, compRep_idem, decide_eq_false_iff_not]
  exact hno (compRep H i)

noncomputable def liveSet : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => ∃ j, H.Adj i j)

lemma mem_live_of_walk {i j : Fin n} (w : H.Walk i j) (hi : i ∈ liveSet H) :
    j ∈ liveSet H := by
  induction w with
  | nil => exact hi
  | cons hadj _ ih =>
    apply ih
    simp only [liveSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨_, hadj.symm⟩

lemma mem_live_of_reachable {i j : Fin n} (h : H.Reachable i j) (hi : i ∈ liveSet H) :
    j ∈ liveSet H := by
  obtain ⟨w⟩ := h
  exact mem_live_of_walk H w hi

lemma mem_live_of_oddWalk {i j : Fin n} (h : oddWalk H i j) :
    i ∈ liveSet H ∧ j ∈ liveSet H := by
  obtain ⟨w, hodd⟩ := h
  cases w with
  | nil => simp at hodd
  | @cons _ v _ hadj w' =>
    have hi : i ∈ liveSet H := by
      simp only [liveSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨v, hadj⟩
    exact ⟨hi, mem_live_of_walk H (SimpleGraph.Walk.cons hadj w') hi⟩

end BipartiteStructure

section GadgetGraph

open Classical

inductive GVert (n : ℕ) where
  | port (i : Fin (n + 1))
  | tri (r : Fin n) (k : Fin 3)
  | cSpine (k : Fin n)
  | cAux (r : Fin n) (b : Bool)
  | pSpine (i : Fin n)
  | pAux (i : Fin n) (b : Bool)
  deriving DecidableEq

def gVertEquiv (n : ℕ) :
    GVert n ≃
      Fin (n + 1) ⊕ (Fin n × Fin 3) ⊕ Fin n ⊕ (Fin n × Bool) ⊕ Fin n ⊕ (Fin n × Bool) where
  toFun
    | .port i => Sum.inl i
    | .tri r k => Sum.inr (Sum.inl (r, k))
    | .cSpine k => Sum.inr (Sum.inr (Sum.inl k))
    | .cAux r b => Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, b))))
    | .pSpine i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
    | .pAux i b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, b)))))
  invFun
    | Sum.inl i => .port i
    | Sum.inr (Sum.inl (r, k)) => .tri r k
    | Sum.inr (Sum.inr (Sum.inl k)) => .cSpine k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, b)))) => .cAux r b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) => .pSpine i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, b))))) => .pAux i b
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with i | ⟨r, k⟩ | k | ⟨r, b⟩ | i | ⟨i, b⟩ <;> rfl

instance instFintypeGVert (n : ℕ) : Fintype (GVert n) :=
  Fintype.ofEquiv _ (gVertEquiv n).symm

lemma card_gVert (n : ℕ) : Fintype.card (GVert n) = 10 * n + 1 := by
  rw [Fintype.card_congr (gVertEquiv n)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

def inCtrl {n : ℕ} (r : Fin n) : GVert n :=
  if h : r.val = 0 then GVert.port (Fin.last n)
  else GVert.cSpine ⟨r.val - 1, by omega⟩

lemma inCtrl_ne_tri {n : ℕ} (r s : Fin n) (k : Fin 3) : inCtrl r ≠ GVert.tri s k := by
  by_cases h : r.val = 0 <;> simp [inCtrl, h]

lemma inCtrl_ne_cAux {n : ℕ} (r s : Fin n) (b : Bool) : inCtrl r ≠ GVert.cAux s b := by
  by_cases h : r.val = 0 <;> simp [inCtrl, h]

noncomputable def prevShoreSet {n : ℕ} (H : SimpleGraph (Fin n)) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n => j < i ∧ compRep H j = compRep H i ∧ compSide H j = compSide H i)

noncomputable def inShore {n : ℕ} (H : SimpleGraph (Fin n)) (i : Fin n) : GVert n :=
  if h : (prevShoreSet H i).Nonempty then
    GVert.pSpine ((prevShoreSet H i).max' h)
  else
    GVert.tri (compRep H i) (if compSide H i then 2 else 1)

lemma inShore_inj {n : ℕ} (H : SimpleGraph (Fin n)) :
    Function.Injective (inShore H) := by
  intro i1 i2 h
  by_cases h1 : (prevShoreSet H i1).Nonempty <;> by_cases h2 : (prevShoreSet H i2).Nonempty
  · simp only [inShore, h1, h2, ↓reduceDIte] at h
    have hmax : (prevShoreSet H i1).max' h1 = (prevShoreSet H i2).max' h2 :=
      GVert.pSpine.inj h
    set j := (prevShoreSet H i1).max' h1
    have hj1 : j ∈ prevShoreSet H i1 := Finset.max'_mem _ h1
    have hj2 : j ∈ prevShoreSet H i2 := hmax ▸ Finset.max'_mem _ h2
    simp only [prevShoreSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    have hrep : compRep H i1 = compRep H i2 := hj1.2.1.symm.trans hj2.2.1
    have hside : compSide H i1 = compSide H i2 := hj1.2.2.symm.trans hj2.2.2
    rcases lt_trichotomy i1 i2 with hlt | heq | hgt
    · have hi1 : i1 ∈ prevShoreSet H i2 := by
        simp only [prevShoreSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hlt, hrep, hside⟩
      have hle : i1 ≤ j := hmax ▸ Finset.le_max' _ i1 hi1
      exact absurd (lt_of_le_of_lt hle hj1.1) (lt_irrefl i1)
    · exact heq
    · have hi2 : i2 ∈ prevShoreSet H i1 := by
        simp only [prevShoreSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hgt, hrep.symm, hside.symm⟩
      have hle : i2 ≤ j := Finset.le_max' _ i2 hi2
      exact absurd (lt_of_le_of_lt hle hj2.1) (lt_irrefl i2)
  · simp only [inShore, h1, h2, ↓reduceDIte] at h; cases h
  · simp only [inShore, h1, h2, ↓reduceDIte] at h; cases h
  · simp only [inShore, h1, h2, ↓reduceDIte] at h
    have hrep : compRep H i1 = compRep H i2 := (GVert.tri.inj h).1
    have hk : (if compSide H i1 then (2 : Fin 3) else 1) = (if compSide H i2 then 2 else 1) :=
      (GVert.tri.inj h).2
    have hside : compSide H i1 = compSide H i2 := by
      cases hs1 : compSide H i1 <;> cases hs2 : compSide H i2 <;> simp [hs1, hs2] at hk <;> rfl
    rcases lt_trichotomy i1 i2 with hlt | heq | hgt
    · exfalso
      apply h2
      exact ⟨i1, by simp [prevShoreSet, hlt, hrep, hside]⟩
    · exact heq
    · exfalso
      apply h1
      exact ⟨i2, by simp [prevShoreSet, hgt, hrep.symm, hside.symm]⟩

lemma inShore_ne_port {n : ℕ} (H : SimpleGraph (Fin n)) (i : Fin n) (j : Fin (n + 1)) :
    inShore H i ≠ GVert.port j := by
  by_cases h : (prevShoreSet H i).Nonempty <;> simp [inShore, h]

lemma inShore_ne_pAux {n : ℕ} (H : SimpleGraph (Fin n)) (i j : Fin n) (b : Bool) :
    inShore H i ≠ GVert.pAux j b := by
  by_cases h : (prevShoreSet H i).Nonempty <;> simp [inShore, h]

lemma inShore_ne_tri_zero {n : ℕ} (H : SimpleGraph (Fin n)) (i r : Fin n) :
    inShore H i ≠ GVert.tri r 0 := by
  by_cases h : (prevShoreSet H i).Nonempty
  · simp [inShore, h]
  · simp only [inShore, h, ↓reduceDIte]
    cases compSide H i <;> intro heq <;> cases heq

def gAdjDir {n : ℕ} (H : SimpleGraph (Fin n)) (u v : GVert n) : Prop :=
  (∃ r k1 k2, k1 ≠ k2 ∧ u = .tri r k1 ∧ v = .tri r k2) ∨
  (∃ r b, u = .cAux r b ∧ (v = .cAux r (!b) ∨ v = inCtrl r ∨ v = .tri r 0 ∨ v = .cSpine r)) ∨
  (∃ i b, i ∈ liveSet H ∧ u = .pAux i b ∧
    (v = .pAux i (!b) ∨ v = inShore H i ∨ v = .port i.castSucc ∨ v = .pSpine i))

def gAdj {n : ℕ} (H : SimpleGraph (Fin n)) (u v : GVert n) : Prop :=
  gAdjDir H u v ∨ gAdjDir H v u

lemma gAdjDir_irrefl {n : ℕ} (H : SimpleGraph (Fin n)) (u : GVert n) : ¬ gAdjDir H u u := by
  rintro (⟨r, k1, k2, hne, h1, h2⟩ | ⟨r, b, h1, h2⟩ | ⟨i, b, _, h1, h2⟩)
  · rw [h1] at h2; exact hne (GVert.tri.inj h2).2
  · rw [h1] at h2
    rcases h2 with h2 | h2 | h2 | h2
    · have hb := (GVert.cAux.inj h2).2; cases b <;> simp at hb
    · exact inCtrl_ne_cAux r r b h2.symm
    · cases h2
    · cases h2
  · rw [h1] at h2
    rcases h2 with h2 | h2 | h2 | h2
    · have hb := (GVert.pAux.inj h2).2; cases b <;> simp at hb
    · exact inShore_ne_pAux H i i b h2.symm
    · cases h2
    · cases h2

def gadgetGraph {n : ℕ} (H : SimpleGraph (Fin n)) : SimpleGraph (GVert n) where
  Adj := gAdj H
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => h.elim (gAdjDir_irrefl H u) (gAdjDir_irrefl H u)⟩

lemma gVert_card_neighbors_le {n : ℕ} (H : SimpleGraph (Fin n)) (u : GVert n) :
    (Finset.univ.filter (fun v => (gadgetGraph H).Adj u v)).card +
      (if ∃ i : Fin (n + 1), GVert.port i = u then 1 else 0) ≤ 4 := by
  cases u with
  | port i =>
    have hport : (if ∃ j : Fin (n + 1), GVert.port j = GVert.port i then 1 else 0) = 1 :=
      if_pos ⟨i, rfl⟩
    rw [hport]
    by_cases hlast : i = Fin.last n
    · subst hlast
      by_cases hn : n = 0
      · have hemp : Finset.univ.filter (fun v => (gadgetGraph H).Adj (GVert.port (Fin.last n)) v) = ∅ := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro (h | h)
          · rcases h with ⟨r, _⟩ | ⟨r, _⟩ | ⟨j, _⟩
            · exact absurd r.isLt (by omega)
            · exact absurd r.isLt (by omega)
            · exact absurd j.isLt (by omega)
          · rcases h with ⟨r, _⟩ | ⟨r, _⟩ | ⟨j, _⟩
            · exact absurd r.isLt (by omega)
            · exact absurd r.isLt (by omega)
            · exact absurd j.isLt (by omega)
        rw [hemp]; simp
      · have hsub : Finset.univ.filter (fun v => (gadgetGraph H).Adj (GVert.port (Fin.last n)) v) ⊆
            {GVert.cAux ⟨0, by omega⟩ false, GVert.cAux ⟨0, by omega⟩ true} := by
          intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hv with (⟨_, _, _, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, _, h1, _⟩) |
                         (⟨_, _, _, _, _, h2⟩ | ⟨r, b, h1, h2⟩ | ⟨j, b, _, h1, h2⟩)
          · cases h1
          · cases h1
          · cases h1
          · cases h2
          · rcases h2 with h2 | h2 | h2 | h2
            · cases h2
            · by_cases hr : r.val = 0
              · have hr0 : r = ⟨0, by omega⟩ := Fin.ext hr
                rw [h1, hr0]; cases b <;> simp
              · simp only [inCtrl, hr, ↓reduceDIte] at h2; cases h2
            · cases h2
            · cases h2
          · rcases h2 with h2 | h2 | h2 | h2
            · cases h2
            · exact absurd h2.symm (inShore_ne_port H j (Fin.last n))
            · have hne : j.castSucc ≠ Fin.last n := Fin.castSucc_ne_last j
              exact absurd (GVert.port.inj h2).symm hne
            · cases h2
        have hle := Finset.card_le_card hsub
        have h2 : ({GVert.cAux ⟨0, by omega⟩ false, GVert.cAux ⟨0, by omega⟩ true} : Finset (GVert n)).card ≤ 2 :=
          Finset.card_le_two
        omega
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hlast
      have hsub : Finset.univ.filter (fun v => (gadgetGraph H).Adj (GVert.port j.castSucc) v) ⊆
          {GVert.pAux j false, GVert.pAux j true} := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hv with (⟨_, _, _, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, _, h1, _⟩) |
                       (⟨_, _, _, _, _, h2⟩ | ⟨r, b, h1, h2⟩ | ⟨j', b, _, h1, h2⟩)
        · cases h1
        · cases h1
        · cases h1
        · cases h2
        · rcases h2 with h2 | h2 | h2 | h2
          · cases h2
          · by_cases hr : r.val = 0
            · simp only [inCtrl, hr, ↓reduceDIte] at h2
              exact absurd (GVert.port.inj h2) (Fin.castSucc_ne_last j)
            · simp only [inCtrl, hr, ↓reduceDIte] at h2; cases h2
          · cases h2
          · cases h2
        · rcases h2 with h2 | h2 | h2 | h2
          · cases h2
          · exact absurd h2.symm (inShore_ne_port H j' j.castSucc)
          · have hjj : j' = j := (Fin.castSucc_inj.mp (GVert.port.inj h2)).symm
            rw [h1, hjj]; cases b <;> simp
          · cases h2
      have hle := Finset.card_le_card hsub
      have h2 : ({GVert.pAux j false, GVert.pAux j true} : Finset (GVert n)).card ≤ 2 :=
        Finset.card_le_two
      omega
  | tri r k =>
    have hnotp : (if ∃ j : Fin (n + 1), GVert.port j = GVert.tri r k then 1 else 0) = 0 :=
      ite_eq_right_iff.mpr fun ⟨j, hj⟩ => by cases hj
    rw [hnotp, Nat.add_zero]
    let triNbrs : Finset (GVert n) :=
      (Finset.univ.filter (fun k' : Fin 3 => k' ≠ k)).image (GVert.tri r)
    have htriCard : triNbrs.card ≤ 2 := by
      calc triNbrs.card ≤ (Finset.univ.filter (fun k' : Fin 3 => k' ≠ k)).card := Finset.card_image_le
        _ = 2 := by fin_cases k <;> decide
    by_cases hk0 : k = 0
    · subst hk0
      have hsub : Finset.univ.filter (fun v => (gadgetGraph H).Adj (GVert.tri r 0) v) ⊆
          triNbrs ∪ {GVert.cAux r false, GVert.cAux r true} := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        rcases hv with (⟨r', k1, k2, hne, h1, h2⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, _, h1, _⟩) |
                       (⟨r', k1, k2, hne, h1, h2⟩ | ⟨r', b, h1, h2⟩ | ⟨i, b, _, h1, h2⟩)
        · left
          obtain ⟨hr, hk1⟩ := GVert.tri.inj h1
          subst hr; subst hk1; subst h2
          exact Finset.mem_image.mpr ⟨k2, by simp [hne.symm], rfl⟩
        · cases h1
        · cases h1
        · left
          obtain ⟨hr, hk2⟩ := GVert.tri.inj h2
          subst hr; subst hk2; subst h1
          exact Finset.mem_image.mpr ⟨k1, by simp [hne], rfl⟩
        · right
          rcases h2 with h2 | h2 | h2 | h2
          · cases h2
          · exact absurd h2.symm (inCtrl_ne_tri r' r 0)
          · have hr : r' = r := (GVert.tri.inj h2).1.symm
            rw [h1, hr]; cases b <;> simp
          · cases h2
        · rcases h2 with h2 | h2 | h2 | h2
          · cases h2
          · exact absurd h2.symm (inShore_ne_tri_zero H i r)
          · cases h2
          · cases h2
      have hle := Finset.card_le_card hsub
      have hun := Finset.card_union_le triNbrs {GVert.cAux r false, GVert.cAux r true}
      have h2 : ({GVert.cAux r false, GVert.cAux r true} : Finset (GVert n)).card ≤ 2 :=
        Finset.card_le_two
      omega
    · by_cases hex : ∃ i : Fin n, inShore H i = GVert.tri r k
      · obtain ⟨i0, hi0⟩ := hex
        have hsub : Finset.univ.filter (fun v => (gadgetGraph H).Adj (GVert.tri r k) v) ⊆
            triNbrs ∪ {GVert.pAux i0 false, GVert.pAux i0 true} := by
          intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          rcases hv with (⟨r', k1, k2, hne, h1, h2⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, _, h1, _⟩) |
                         (⟨r', k1, k2, hne, h1, h2⟩ | ⟨r', b, h1, h2⟩ | ⟨i, b, _, h1, h2⟩)
          · left
            obtain ⟨hr, hk1⟩ := GVert.tri.inj h1
            subst hr; subst hk1; subst h2
            exact Finset.mem_image.mpr ⟨k2, by simp [hne.symm], rfl⟩
          · cases h1
          · cases h1
          · left
            obtain ⟨hr, hk2⟩ := GVert.tri.inj h2
            subst hr; subst hk2; subst h1
            exact Finset.mem_image.mpr ⟨k1, by simp [hne], rfl⟩
          · rcases h2 with h2 | h2 | h2 | h2
            · cases h2
            · exact absurd h2.symm (inCtrl_ne_tri r' r k)
            · exact absurd (GVert.tri.inj h2).2 hk0
            · cases h2
          · right
            rcases h2 with h2 | h2 | h2 | h2
            · cases h2
            · have hii : i = i0 := inShore_inj H (h2.symm.trans hi0.symm)
              rw [h1, hii]; cases b <;> simp
            · cases h2
            · cases h2
        have hle := Finset.card_le_card hsub
        have hun := Finset.card_union_le triNbrs {GVert.pAux i0 false, GVert.pAux i0 true}
        have h2 : ({GVert.pAux i0 false, GVert.pAux i0 true} : Finset (GVert n)).card ≤ 2 :=
          Finset.card_le_two
        omega
      · have hsub : Finset.univ.filter (fun v => (gadgetGraph H).Adj (GVert.tri r k) v) ⊆ triNbrs := by
          intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          rcases hv with (⟨r', k1, k2, hne, h1, h2⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, _, h1, _⟩) |
                         (⟨r', k1, k2, hne, h1, h2⟩ | ⟨r', b, h1, h2⟩ | ⟨i, b, _, h1, h2⟩)
          · obtain ⟨hr, hk1⟩ := GVert.tri.inj h1
            subst hr; subst hk1; subst h2
            exact Finset.mem_image.mpr ⟨k2, by simp [hne.symm], rfl⟩
          · cases h1
          · cases h1
          · obtain ⟨hr, hk2⟩ := GVert.tri.inj h2
            subst hr; subst hk2; subst h1
            exact Finset.mem_image.mpr ⟨k1, by simp [hne], rfl⟩
          · rcases h2 with h2 | h2 | h2 | h2
            · cases h2
            · exact absurd h2.symm (inCtrl_ne_tri r' r k)
            · exact absurd (GVert.tri.inj h2).2 hk0
            · cases h2
          · rcases h2 with h2 | h2 | h2 | h2
            · cases h2
            · exact absurd ⟨i, h2.symm⟩ hex
            · cases h2
            · cases h2
        have hle := Finset.card_le_card hsub
        omega
  | cSpine k =>
    have hnotp : (if ∃ j : Fin (n + 1), GVert.port j = GVert.cSpine k then 1 else 0) = 0 :=
      ite_eq_right_iff.mpr fun ⟨j, hj⟩ => by cases hj
    rw [hnotp, Nat.add_zero]
    by_cases hnext : k.val + 1 < n
    · let r1 : Fin n := ⟨k.val + 1, hnext⟩
      have hsub : Finset.univ.filter (fun v => (gadgetGraph H).Adj (GVert.cSpine k) v) ⊆
          {GVert.cAux k false, GVert.cAux k true} ∪ {GVert.cAux r1 false, GVert.cAux r1 true} := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        rcases hv with (⟨_, _, _, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, _, h1, _⟩) |
                       (⟨_, _, _, _, _, h2⟩ | ⟨r', b, h1, h2⟩ | ⟨i, b, _, h1, h2⟩)
        · cases h1
        · cases h1
        · cases h1
        · cases h2
        · rcases h2 with h2 | h2 | h2 | h2
          · cases h2
          · right
            by_cases hr : r'.val = 0
            · simp only [inCtrl, hr, ↓reduceDIte] at h2; cases h2
            · simp only [inCtrl, hr, ↓reduceDIte] at h2
              have hrv : r'.val - 1 = k.val := congrArg Fin.val (GVert.cSpine.inj h2).symm
              have hrr : r' = r1 := Fin.ext (by simp [r1]; omega)
              rw [h1, hrr]; cases b <;> simp
          · cases h2
          · left
            have hrr : r' = k := (GVert.cSpine.inj h2).symm
            rw [h1, hrr]; cases b <;> simp
        · rcases h2 with h2 | h2 | h2 | h2
          · cases h2
          · by_cases hp : (prevShoreSet H i).Nonempty <;> simp only [inShore, hp, ↓reduceDIte] at h2 <;> cases h2
          · cases h2
          · cases h2
      have hle := Finset.card_le_card hsub
      have hun := Finset.card_union_le
        ({GVert.cAux k false, GVert.cAux k true} : Finset (GVert n))
        ({GVert.cAux r1 false, GVert.cAux r1 true} : Finset (GVert n))
      have h1 : ({GVert.cAux k false, GVert.cAux k true} : Finset (GVert n)).card ≤ 2 := Finset.card_le_two
      have h2 : ({GVert.cAux r1 false, GVert.cAux r1 true} : Finset (GVert n)).card ≤ 2 := Finset.card_le_two
      omega
    · have hsub : Finset.univ.filter (fun v => (gadgetGraph H).Adj (GVert.cSpine k) v) ⊆
          {GVert.cAux k false, GVert.cAux k true} := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hv with (⟨_, _, _, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, _, h1, _⟩) |
                       (⟨_, _, _, _, _, h2⟩ | ⟨r', b, h1, h2⟩ | ⟨i, b, _, h1, h2⟩)
        · cases h1
        · cases h1
        · cases h1
        · cases h2
        · rcases h2 with h2 | h2 | h2 | h2
          · cases h2
          · by_cases hr : r'.val = 0
            · simp only [inCtrl, hr, ↓reduceDIte] at h2; cases h2
            · simp only [inCtrl, hr, ↓reduceDIte] at h2
              have hrv : r'.val - 1 = k.val := congrArg Fin.val (GVert.cSpine.inj h2).symm
              have := r'.isLt; omega
          · cases h2
          · have hrr : r' = k := (GVert.cSpine.inj h2).symm
            rw [h1, hrr]; cases b <;> simp
        · rcases h2 with h2 | h2 | h2 | h2
          · cases h2
          · by_cases hp : (prevShoreSet H i).Nonempty <;> simp only [inShore, hp, ↓reduceDIte] at h2 <;> cases h2
          · cases h2
          · cases h2
      have hle := Finset.card_le_card hsub
      have h1 : ({GVert.cAux k false, GVert.cAux k true} : Finset (GVert n)).card ≤ 2 := Finset.card_le_two
      omega
  | cAux r b =>
    have hnotp : (if ∃ j : Fin (n + 1), GVert.port j = GVert.cAux r b then 1 else 0) = 0 :=
      ite_eq_right_iff.mpr fun ⟨j, hj⟩ => by cases hj
    rw [hnotp, Nat.add_zero]
    have hsub : Finset.univ.filter (fun v => (gadgetGraph H).Adj (GVert.cAux r b) v) ⊆
        {GVert.cAux r (!b), inCtrl r, GVert.tri r 0, GVert.cSpine r} := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hv with (⟨_, _, _, _, h1, _⟩ | ⟨r', b', h1, h2⟩ | ⟨_, _, _, h1, _⟩) |
                     (⟨_, _, _, _, _, h2⟩ | ⟨r', b', h1, h2⟩ | ⟨i, b', _, h1, h2⟩)
      · cases h1
      · obtain ⟨hr, hb⟩ := GVert.cAux.inj h1
        subst hr; subst hb; exact h2
      · cases h1
      · cases h2
      · rcases h2 with h2 | h2 | h2 | h2
        · obtain ⟨hr, hb⟩ := GVert.cAux.inj h2
          have hb' : b' = !b := by cases b <;> cases b' <;> simp at hb ⊢
          left; rw [h1, ← hr, hb']
        · exact absurd h2.symm (inCtrl_ne_cAux r' r b)
        · cases h2
        · cases h2
      · rcases h2 with h2 | h2 | h2 | h2
        · cases h2
        · by_cases hp : (prevShoreSet H i).Nonempty <;> simp only [inShore, hp, ↓reduceDIte] at h2 <;> cases h2
        · cases h2
        · cases h2
    have hle := Finset.card_le_card hsub
    have h4 : ({GVert.cAux r (!b), inCtrl r, GVert.tri r 0, GVert.cSpine r} : Finset (GVert n)).card ≤ 4 := by
      calc _ ≤ ({inCtrl r, GVert.tri r 0, GVert.cSpine r} : Finset (GVert n)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({GVert.tri r 0, GVert.cSpine r} : Finset (GVert n)).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ 2 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right Finset.card_le_two 1) 1
        _ = 4 := rfl
    omega
  | pSpine i =>
    have hnotp : (if ∃ j : Fin (n + 1), GVert.port j = GVert.pSpine i then 1 else 0) = 0 :=
      ite_eq_right_iff.mpr fun ⟨j, hj⟩ => by cases hj
    rw [hnotp, Nat.add_zero]
    by_cases hex : ∃ i' : Fin n, inShore H i' = GVert.pSpine i
    · obtain ⟨i0, hi0⟩ := hex
      have hsub : Finset.univ.filter (fun v => (gadgetGraph H).Adj (GVert.pSpine i) v) ⊆
          {GVert.pAux i false, GVert.pAux i true} ∪ {GVert.pAux i0 false, GVert.pAux i0 true} := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        rcases hv with (⟨_, _, _, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, _, h1, _⟩) |
                       (⟨_, _, _, _, _, h2⟩ | ⟨r', b, h1, h2⟩ | ⟨i', b, _, h1, h2⟩)
        · cases h1
        · cases h1
        · cases h1
        · cases h2
        · rcases h2 with h2 | h2 | h2 | h2
          · cases h2
          · by_cases hr : r'.val = 0 <;> simp only [inCtrl, hr, ↓reduceDIte] at h2 <;> cases h2
          · cases h2
          · cases h2
        · rcases h2 with h2 | h2 | h2 | h2
          · cases h2
          · right
            have hii : i' = i0 := inShore_inj H (h2.symm.trans hi0.symm)
            rw [h1, hii]; cases b <;> simp
          · cases h2
          · left
            have hii : i' = i := (GVert.pSpine.inj h2).symm
            rw [h1, hii]; cases b <;> simp
      have hle := Finset.card_le_card hsub
      have hun := Finset.card_union_le
        ({GVert.pAux i false, GVert.pAux i true} : Finset (GVert n))
        ({GVert.pAux i0 false, GVert.pAux i0 true} : Finset (GVert n))
      have h1 : ({GVert.pAux i false, GVert.pAux i true} : Finset (GVert n)).card ≤ 2 := Finset.card_le_two
      have h2 : ({GVert.pAux i0 false, GVert.pAux i0 true} : Finset (GVert n)).card ≤ 2 := Finset.card_le_two
      omega
    · have hsub : Finset.univ.filter (fun v => (gadgetGraph H).Adj (GVert.pSpine i) v) ⊆
          {GVert.pAux i false, GVert.pAux i true} := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hv with (⟨_, _, _, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, _, h1, _⟩) |
                       (⟨_, _, _, _, _, h2⟩ | ⟨r', b, h1, h2⟩ | ⟨i', b, _, h1, h2⟩)
        · cases h1
        · cases h1
        · cases h1
        · cases h2
        · rcases h2 with h2 | h2 | h2 | h2
          · cases h2
          · by_cases hr : r'.val = 0 <;> simp only [inCtrl, hr, ↓reduceDIte] at h2 <;> cases h2
          · cases h2
          · cases h2
        · rcases h2 with h2 | h2 | h2 | h2
          · cases h2
          · exact absurd ⟨i', h2.symm⟩ hex
          · cases h2
          · have hii : i' = i := (GVert.pSpine.inj h2).symm
            rw [h1, hii]; cases b <;> simp
      have hle := Finset.card_le_card hsub
      have h1 : ({GVert.pAux i false, GVert.pAux i true} : Finset (GVert n)).card ≤ 2 := Finset.card_le_two
      omega
  | pAux i b =>
    have hnotp : (if ∃ j : Fin (n + 1), GVert.port j = GVert.pAux i b then 1 else 0) = 0 :=
      ite_eq_right_iff.mpr fun ⟨j, hj⟩ => by cases hj
    rw [hnotp, Nat.add_zero]
    have hsub : Finset.univ.filter (fun v => (gadgetGraph H).Adj (GVert.pAux i b) v) ⊆
        {GVert.pAux i (!b), inShore H i, GVert.port i.castSucc, GVert.pSpine i} := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hv with (⟨_, _, _, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨i', b', _, h1, h2⟩) |
                     (⟨_, _, _, _, _, h2⟩ | ⟨r', b', h1, h2⟩ | ⟨i', b', _, h1, h2⟩)
      · cases h1
      · cases h1
      · obtain ⟨hi, hb⟩ := GVert.pAux.inj h1
        subst hi; subst hb; exact h2
      · cases h2
      · rcases h2 with h2 | h2 | h2 | h2
        · cases h2
        · by_cases hr : r'.val = 0 <;> simp only [inCtrl, hr, ↓reduceDIte] at h2 <;> cases h2
        · cases h2
        · cases h2
      · rcases h2 with h2 | h2 | h2 | h2
        · obtain ⟨hi, hb⟩ := GVert.pAux.inj h2
          have hb' : b' = !b := by cases b <;> cases b' <;> simp at hb ⊢
          left; rw [h1, ← hi, hb']
        · exact absurd h2.symm (inShore_ne_pAux H i' i b)
        · cases h2
        · cases h2
    have hle := Finset.card_le_card hsub
    have h4 : ({GVert.pAux i (!b), inShore H i, GVert.port i.castSucc, GVert.pSpine i} : Finset (GVert n)).card ≤ 4 := by
      calc _ ≤ ({inShore H i, GVert.port i.castSucc, GVert.pSpine i} : Finset (GVert n)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({GVert.port i.castSucc, GVert.pSpine i} : Finset (GVert n)).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ 2 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right Finset.card_le_two 1) 1
        _ = 4 := rfl
    omega

lemma fin3_eq_of_fork {a b x y : Fin 3} (hxy : x ≠ y)
    (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y) : a = b := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp_all

lemma gadget_ctrl_eq {n : ℕ} (H : SimpleGraph (Fin n))
    {col : GVert n → Fin 3} (hcol : ∀ u v, (gadgetGraph H).Adj u v → col u ≠ col v) :
    ∀ k : ℕ, ∀ hk : k < n,
      col (GVert.tri ⟨k, hk⟩ 0) = col (GVert.port (Fin.last n)) ∧
      col (GVert.cSpine ⟨k, hk⟩) = col (GVert.port (Fin.last n)) := by
  intro k
  induction k with
  | zero =>
    intro hk
    let r : Fin n := ⟨0, hk⟩
    have hxy : col (GVert.cAux r false) ≠ col (GVert.cAux r true) :=
      hcol _ _ (Or.inl (Or.inr (Or.inl ⟨r, false, rfl, Or.inl rfl⟩)))
    have hin0 : inCtrl r = GVert.port (Fin.last n) := by simp [inCtrl, r]
    have hpf : col (GVert.port (Fin.last n)) ≠ col (GVert.cAux r false) := by
      rw [← hin0]; exact (hcol _ _ (Or.inl (Or.inr (Or.inl ⟨r, false, rfl, Or.inr (Or.inl rfl)⟩)))).symm
    have hpt : col (GVert.port (Fin.last n)) ≠ col (GVert.cAux r true) := by
      rw [← hin0]; exact (hcol _ _ (Or.inl (Or.inr (Or.inl ⟨r, true, rfl, Or.inr (Or.inl rfl)⟩)))).symm
    have htf : col (GVert.tri r 0) ≠ col (GVert.cAux r false) :=
      (hcol _ _ (Or.inl (Or.inr (Or.inl ⟨r, false, rfl, Or.inr (Or.inr (Or.inl rfl))⟩)))).symm
    have htt : col (GVert.tri r 0) ≠ col (GVert.cAux r true) :=
      (hcol _ _ (Or.inl (Or.inr (Or.inl ⟨r, true, rfl, Or.inr (Or.inr (Or.inl rfl))⟩)))).symm
    have hsf : col (GVert.cSpine r) ≠ col (GVert.cAux r false) :=
      (hcol _ _ (Or.inl (Or.inr (Or.inl ⟨r, false, rfl, Or.inr (Or.inr (Or.inr rfl))⟩)))).symm
    have hst : col (GVert.cSpine r) ≠ col (GVert.cAux r true) :=
      (hcol _ _ (Or.inl (Or.inr (Or.inl ⟨r, true, rfl, Or.inr (Or.inr (Or.inr rfl))⟩)))).symm
    exact ⟨fin3_eq_of_fork hxy htf htt hpf hpt, fin3_eq_of_fork hxy hsf hst hpf hpt⟩
  | succ k ih =>
    intro hk
    have hk' : k < n := by omega
    have hprev := (ih hk').2
    let r : Fin n := ⟨k + 1, hk⟩
    have hxy : col (GVert.cAux r false) ≠ col (GVert.cAux r true) :=
      hcol _ _ (Or.inl (Or.inr (Or.inl ⟨r, false, rfl, Or.inl rfl⟩)))
    have hin : inCtrl r = GVert.cSpine ⟨k, hk'⟩ := by simp [inCtrl, r]
    have hpf : col (GVert.cSpine ⟨k, hk'⟩) ≠ col (GVert.cAux r false) := by
      rw [← hin]; exact (hcol _ _ (Or.inl (Or.inr (Or.inl ⟨r, false, rfl, Or.inr (Or.inl rfl)⟩)))).symm
    have hpt : col (GVert.cSpine ⟨k, hk'⟩) ≠ col (GVert.cAux r true) := by
      rw [← hin]; exact (hcol _ _ (Or.inl (Or.inr (Or.inl ⟨r, true, rfl, Or.inr (Or.inl rfl)⟩)))).symm
    have htf : col (GVert.tri r 0) ≠ col (GVert.cAux r false) :=
      (hcol _ _ (Or.inl (Or.inr (Or.inl ⟨r, false, rfl, Or.inr (Or.inr (Or.inl rfl))⟩)))).symm
    have htt : col (GVert.tri r 0) ≠ col (GVert.cAux r true) :=
      (hcol _ _ (Or.inl (Or.inr (Or.inl ⟨r, true, rfl, Or.inr (Or.inr (Or.inl rfl))⟩)))).symm
    have hsf : col (GVert.cSpine r) ≠ col (GVert.cAux r false) :=
      (hcol _ _ (Or.inl (Or.inr (Or.inl ⟨r, false, rfl, Or.inr (Or.inr (Or.inr rfl))⟩)))).symm
    have hst : col (GVert.cSpine r) ≠ col (GVert.cAux r true) :=
      (hcol _ _ (Or.inl (Or.inr (Or.inl ⟨r, true, rfl, Or.inr (Or.inr (Or.inr rfl))⟩)))).symm
    exact ⟨(fin3_eq_of_fork hxy htf htt hpf hpt).trans hprev,
           (fin3_eq_of_fork hxy hsf hst hpf hpt).trans hprev⟩

lemma gadget_shore_eq {n : ℕ} (H : SimpleGraph (Fin n))
    {col : GVert n → Fin 3} (hcol : ∀ u v, (gadgetGraph H).Adj u v → col u ≠ col v) :
    ∀ k : ℕ, ∀ hk : k < n, ⟨k, hk⟩ ∈ liveSet H →
      col (GVert.port (Fin.castSucc ⟨k, hk⟩)) =
        col (GVert.tri (compRep H ⟨k, hk⟩) (if compSide H ⟨k, hk⟩ then 2 else 1)) ∧
      col (GVert.pSpine ⟨k, hk⟩) =
        col (GVert.tri (compRep H ⟨k, hk⟩) (if compSide H ⟨k, hk⟩ then 2 else 1)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk hlive
    let i : Fin n := ⟨k, hk⟩
    have hxy : col (GVert.pAux i false) ≠ col (GVert.pAux i true) :=
      hcol _ _ (Or.inl (Or.inr (Or.inr ⟨i, false, hlive, rfl, Or.inl rfl⟩)))
    have hif : col (inShore H i) ≠ col (GVert.pAux i false) :=
      (hcol _ _ (Or.inl (Or.inr (Or.inr ⟨i, false, hlive, rfl, Or.inr (Or.inl rfl)⟩)))).symm
    have hit : col (inShore H i) ≠ col (GVert.pAux i true) :=
      (hcol _ _ (Or.inl (Or.inr (Or.inr ⟨i, true, hlive, rfl, Or.inr (Or.inl rfl)⟩)))).symm
    have hpf : col (GVert.port i.castSucc) ≠ col (GVert.pAux i false) :=
      (hcol _ _ (Or.inl (Or.inr (Or.inr ⟨i, false, hlive, rfl, Or.inr (Or.inr (Or.inl rfl))⟩)))).symm
    have hpt : col (GVert.port i.castSucc) ≠ col (GVert.pAux i true) :=
      (hcol _ _ (Or.inl (Or.inr (Or.inr ⟨i, true, hlive, rfl, Or.inr (Or.inr (Or.inl rfl))⟩)))).symm
    have hsf : col (GVert.pSpine i) ≠ col (GVert.pAux i false) :=
      (hcol _ _ (Or.inl (Or.inr (Or.inr ⟨i, false, hlive, rfl, Or.inr (Or.inr (Or.inr rfl))⟩)))).symm
    have hst : col (GVert.pSpine i) ≠ col (GVert.pAux i true) :=
      (hcol _ _ (Or.inl (Or.inr (Or.inr ⟨i, true, hlive, rfl, Or.inr (Or.inr (Or.inr rfl))⟩)))).symm
    have heq_p : col (GVert.port i.castSucc) = col (inShore H i) := fin3_eq_of_fork hxy hpf hpt hif hit
    have heq_s : col (GVert.pSpine i) = col (inShore H i) := fin3_eq_of_fork hxy hsf hst hif hit
    have hin_eq : col (inShore H i) = col (GVert.tri (compRep H i) (if compSide H i then 2 else 1)) := by
      by_cases hne : (prevShoreSet H i).Nonempty
      · simp only [inShore, hne, ↓reduceDIte]
        set j := (prevShoreSet H i).max' hne
        have hj : j ∈ prevShoreSet H i := Finset.max'_mem _ hne
        simp only [prevShoreSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hjlive : j ∈ liveSet H :=
          mem_live_of_reachable H (reachable_of_compRep_eq H hj.2.1.symm) hlive
        have hih := (ih j.val hj.1 j.isLt hjlive).2
        rw [Fin.eta] at hih
        rw [hih, hj.2.1, hj.2.2]
      · simp only [inShore, hne, ↓reduceDIte]
    exact ⟨heq_p.trans hin_eq, heq_s.trans hin_eq⟩

lemma gadget_closed_iff {n : ℕ} (H : SimpleGraph (Fin n)) (hno : ∀ i, ¬ oddWalk H i i)
    (S : Finset (Fin (n + 1))) :
    closedSet H S ↔
      ∃ (col : GVert n → Fin 3) (a : Fin 3),
        (∀ u v, (gadgetGraph H).Adj u v → col u ≠ col v) ∧
        ∀ i ∈ S, col (GVert.port i) ≠ a := by
  constructor
  · intro hcl
    by_cases hlast : Fin.last n ∈ S
    · have hno_pair : ∀ i j : Fin n, oddWalk H i j → ¬(i.castSucc ∈ S ∧ j.castSucc ∈ S) :=
        hcl.resolve_left (not_not.mpr hlast)
      let cL : Fin n → Fin 3 := fun r =>
        if ∃ j : Fin n, j ∈ liveSet H ∧ compRep H j = r ∧ compSide H j = true ∧ j.castSucc ∈ S
        then 2 else 1
      let cR : Fin n → Fin 3 := fun r =>
        if ∃ j : Fin n, j ∈ liveSet H ∧ compRep H j = r ∧ compSide H j = true ∧ j.castSucc ∈ S
        then 1 else 2
      let col : GVert n → Fin 3
        | .port i =>
          if h : i = Fin.last n then 0
          else
            let j : Fin n := ⟨i.val, by have := i.isLt; have : i.val ≠ n := fun hv => h (Fin.ext hv); omega⟩
            if j ∈ liveSet H then
              if compSide H j then cR (compRep H j) else cL (compRep H j)
            else 0
        | .tri r k =>
          if k = 0 then 0 else if k = 1 then cL r else cR r
        | .cSpine _ => 0
        | .cAux _ b => if b then 2 else 1
        | .pSpine j =>
          if compSide H j then cR (compRep H j) else cL (compRep H j)
        | .pAux j b =>
          let base := if compSide H j then cR (compRep H j) else cL (compRep H j)
          if b then base + 2 else base + 1
      have htri_col : ∀ r : Fin n, ∀ k1 k2 : Fin 3, k1 ≠ k2 → col (.tri r k1) ≠ col (.tri r k2) := by
        intro r k1 k2 hne
        simp only [col, cL, cR]
        split_ifs <;> fin_cases k1 <;> fin_cases k2 <;> simp_all
      have hinCtrl_col : ∀ r : Fin n, col (inCtrl r) = 0 := by
        intro r; by_cases h : r.val = 0 <;> simp [inCtrl, h, col]
      have hinShore_col : ∀ j : Fin n, col (inShore H j) =
          if compSide H j then cR (compRep H j) else cL (compRep H j) := by
        intro j
        by_cases hne : (prevShoreSet H j).Nonempty
        · simp only [inShore, hne, ↓reduceDIte]
          set m := (prevShoreSet H j).max' hne
          have hm : m ∈ prevShoreSet H j := Finset.max'_mem _ hne
          simp only [prevShoreSet, Finset.mem_filter, Finset.mem_univ, true_and] at hm
          simp only [col, hm.2.1, hm.2.2]
        · simp only [inShore, hne, ↓reduceDIte]
          cases hs : compSide H j <;> simp [col, hs]
      have hport_col : ∀ j : Fin n, j ∈ liveSet H →
          col (.port j.castSucc) = if compSide H j then cR (compRep H j) else cL (compRep H j) := by
        intro j hj
        have hne : j.castSucc ≠ Fin.last n := Fin.castSucc_ne_last j
        simp only [col, hne, ↓reduceDIte, Fin.val_castSucc, Fin.eta, hj, ↓reduceIte]
      have hdir : ∀ u v, gAdjDir H u v → col u ≠ col v := by
        intro u v h
        rcases h with ⟨r, k1, k2, hne, rfl, rfl⟩ | ⟨r, b, rfl, h2⟩ | ⟨j, b, hj, rfl, h2⟩
        · exact htri_col r k1 k2 hne
        · rcases h2 with rfl | rfl | rfl | rfl
          · simp only [col]; cases b <;> decide
          · rw [hinCtrl_col r]; simp only [col]; cases b <;> decide
          · simp only [col]; cases b <;> simp
          · simp only [col]; cases b <;> simp
        · rcases h2 with rfl | rfl | rfl | rfl
          · simp only [col]; cases b <;>
              (generalize (if compSide H j then cR (compRep H j) else cL (compRep H j)) = x;
               fin_cases x <;> decide)
          · rw [hinShore_col j]; simp only [col]; cases b <;>
              (generalize (if compSide H j then cR (compRep H j) else cL (compRep H j)) = x;
               fin_cases x <;> decide)
          · rw [hport_col j hj]; simp only [col]; cases b <;>
              (generalize (if compSide H j then cR (compRep H j) else cL (compRep H j)) = x;
               fin_cases x <;> decide)
          · simp only [col]; cases b <;>
              (generalize (if compSide H j then cR (compRep H j) else cL (compRep H j)) = x;
               fin_cases x <;> decide)
      refine ⟨col, 2, fun u v h => h.elim (hdir u v) (fun h' => (hdir v u h').symm), ?_⟩
      intro i hiS
      by_cases hi : i = Fin.last n
      · subst hi; simp [col]
      · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
        by_cases hj : j ∈ liveSet H
        · rw [hport_col j hj]
          cases hs : compSide H j with
          | true =>
            have hex : ∃ j' : Fin n, j' ∈ liveSet H ∧ compRep H j' = compRep H j ∧
                compSide H j' = true ∧ j'.castSucc ∈ S := ⟨j, hj, rfl, hs, hiS⟩
            simp [cR, hex]
          | false =>
            have hnot : ¬ ∃ j' : Fin n, j' ∈ liveSet H ∧ compRep H j' = compRep H j ∧
                compSide H j' = true ∧ j'.castSucc ∈ S := by
              rintro ⟨j', _, hrep, hside, hj'S⟩
              have hodd : oddWalk H j j' := by
                rw [oddWalk_iff_rep_side H hno]
                exact ⟨hrep.symm, by simp [hs, hside]⟩
              exact hno_pair j j' hodd ⟨hiS, hj'S⟩
            simp [cL, hnot]
        · have hne : j.castSucc ≠ Fin.last n := Fin.castSucc_ne_last j
          simp [col, hne, hj]
    · let col : GVert n → Fin 3
        | .port i =>
          if h : i = Fin.last n then 0
          else
            let j : Fin n := ⟨i.val, by have := i.isLt; have : i.val ≠ n := fun hv => h (Fin.ext hv); omega⟩
            if j ∈ liveSet H then (if compSide H j then 2 else 1) else 1
        | .tri _ k => k
        | .cSpine _ => 0
        | .cAux _ b => if b then 2 else 1
        | .pSpine j => if compSide H j then 2 else 1
        | .pAux j b =>
          let base : Fin 3 := if compSide H j then 2 else 1
          if b then base + 2 else base + 1
      have hinCtrl_col : ∀ r : Fin n, col (inCtrl r) = 0 := by
        intro r; by_cases h : r.val = 0 <;> simp [inCtrl, h, col]
      have hinShore_col : ∀ j : Fin n, col (inShore H j) =
          if compSide H j then 2 else 1 := by
        intro j
        by_cases hne : (prevShoreSet H j).Nonempty
        · simp only [inShore, hne, ↓reduceDIte]
          set m := (prevShoreSet H j).max' hne
          have hm : m ∈ prevShoreSet H j := Finset.max'_mem _ hne
          simp only [prevShoreSet, Finset.mem_filter, Finset.mem_univ, true_and] at hm
          simp only [col, hm.2.2]
        · simp only [inShore, hne, ↓reduceDIte]
          cases hs : compSide H j <;> simp [col, hs]
      have hport_col : ∀ j : Fin n, j ∈ liveSet H →
          col (.port j.castSucc) = if compSide H j then 2 else 1 := by
        intro j hj
        have hne : j.castSucc ≠ Fin.last n := Fin.castSucc_ne_last j
        simp only [col, hne, ↓reduceDIte, Fin.val_castSucc, Fin.eta, hj, ↓reduceIte]
      have hdir : ∀ u v, gAdjDir H u v → col u ≠ col v := by
        intro u v h
        rcases h with ⟨r, k1, k2, hne, rfl, rfl⟩ | ⟨r, b, rfl, h2⟩ | ⟨j, b, hj, rfl, h2⟩
        · exact hne
        · rcases h2 with rfl | rfl | rfl | rfl
          · simp only [col]; cases b <;> decide
          · rw [hinCtrl_col r]; simp only [col]; cases b <;> decide
          · simp only [col]; cases b <;> decide
          · simp only [col]; cases b <;> decide
        · rcases h2 with rfl | rfl | rfl | rfl
          · simp only [col]; cases b <;> cases compSide H j <;> decide
          · rw [hinShore_col j]; simp only [col]; cases b <;> cases compSide H j <;> decide
          · rw [hport_col j hj]; simp only [col]; cases b <;> cases compSide H j <;> decide
          · simp only [col]; cases b <;> cases compSide H j <;> decide
      refine ⟨col, 0, fun u v h => h.elim (hdir u v) (fun h' => (hdir v u h').symm), ?_⟩
      intro i hiS
      have hne : i ≠ Fin.last n := fun heq => hlast (heq ▸ hiS)
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
      simp only [col, hne, ↓reduceDIte, Fin.val_castSucc, Fin.eta]
      split_ifs <;> decide
  · rintro ⟨col, a, hcol, hS⟩
    by_cases hlast : Fin.last n ∈ S
    · right
      intro i j hodd ⟨hiS, hjS⟩
      obtain ⟨hiL, hjL⟩ := mem_live_of_oddWalk H hodd
      obtain ⟨hrep, hside⟩ := (oddWalk_iff_rep_side H hno i j).mp hodd
      set r := compRep H i
      have hctrl : col (.tri r 0) = col (.port (Fin.last n)) :=
        (gadget_ctrl_eq H hcol r.val r.isLt).1
      have hi_eq : col (.port i.castSucc) = col (.tri r (if compSide H i then 2 else 1)) := by
        have h := (gadget_shore_eq H hcol i.val i.isLt hiL).1
        simpa [r] using h
      have hj_eq : col (.port j.castSucc) = col (.tri r (if compSide H j then 2 else 1)) := by
        have h := (gadget_shore_eq H hcol j.val j.isLt hjL).1
        simpa [r, ← hrep] using h
      have h01 : col (.tri r 0) ≠ col (.tri r 1) :=
        hcol _ _ (Or.inl (Or.inl ⟨r, 0, 1, by decide, rfl, rfl⟩))
      have h02 : col (.tri r 0) ≠ col (.tri r 2) :=
        hcol _ _ (Or.inl (Or.inl ⟨r, 0, 2, by decide, rfl, rfl⟩))
      have h12 : col (.tri r 1) ≠ col (.tri r 2) :=
        hcol _ _ (Or.inl (Or.inl ⟨r, 1, 2, by decide, rfl, rfl⟩))
      have ha0 : col (.tri r 0) ≠ a := hctrl ▸ hS (Fin.last n) hlast
      have hai : col (.tri r (if compSide H i then 2 else 1)) ≠ a := hi_eq ▸ hS i.castSucc hiS
      have haj : col (.tri r (if compSide H j then 2 else 1)) ≠ a := hj_eq ▸ hS j.castSucc hjS
      cases hsi : compSide H i <;> cases hsj : compSide H j
      · exact absurd (hsi.trans hsj.symm) hside
      · simp only [hsi, hsj, Bool.false_eq_true, ↓reduceIte] at hai haj
        exact fin3_not_all_ne_target h01 h02 h12 ha0 hai haj
      · simp only [hsi, hsj, Bool.false_eq_true, ↓reduceIte] at hai haj
        exact fin3_not_all_ne_target h01 h02 h12 ha0 haj hai
      · exact absurd (hsi.trans hsj.symm) hside
    · exact Or.inl hlast

end GadgetGraph

section CircuitUpperAndLower

open Classical

lemma list_any_congr {α : Type*} {l : List α} {f g : α → Bool}
    (h : ∀ a ∈ l, f a = g a) : l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.any_cons, h a (by simp), ih (fun b hb => h b (by simp [hb]))]

lemma list_map_sum_toList {α : Type*} (s : Finset α) (f : α → ℕ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [Finset.sum_eq_multiset_sum]
  have h : (s.toList : Multiset α) = s.val := Finset.coe_toList s
  rw [← h]; simp

def runGates (gs : List Gate) (init : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) init

lemma runGates_nil (init : List Bool) : runGates [] init = init := rfl

lemma runGates_append (gs hs : List Gate) (init : List Bool) :
    runGates (gs ++ hs) init = runGates hs (runGates gs init) := by
  simp [runGates, List.foldl_append]

lemma runGates_snoc (gs : List Gate) (g : Gate) (init : List Bool) :
    runGates (gs ++ [g]) init =
      runGates gs init ++ [g.op.eval (g.inputs.map fun i => (runGates gs init).getD i false)] := by
  rw [runGates_append]; rfl

lemma runGates_length (gs : List Gate) (init : List Bool) :
    (runGates gs init).length = init.length + gs.length := by
  induction gs generalizing init with
  | nil => simp [runGates]
  | cons g gs ih =>
    change (runGates gs (init ++ [_])).length = _
    rw [ih]; simp; omega

lemma runGates_prefix (gs : List Gate) (init : List Bool) :
    ∃ r, runGates gs init = init ++ r := by
  induction gs generalizing init with
  | nil => exact ⟨[], by simp [runGates]⟩
  | cons g gs ih =>
    obtain ⟨r, hr⟩ := ih (init ++ [g.op.eval (g.inputs.map fun i => init.getD i false)])
    exact ⟨[g.op.eval (g.inputs.map fun i => init.getD i false)] ++ r, by simpa [runGates] using hr⟩

lemma getD_append_lt {α : Type*} (l r : List α) (i : ℕ) (d : α) (h : i < l.length) :
    (l ++ r).getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

lemma runGates_getD_old (gs hs : List Gate) (init : List Bool) (w : ℕ)
    (hw : w < init.length + gs.length) :
    (runGates (gs ++ hs) init).getD w false = (runGates gs init).getD w false := by
  rw [runGates_append]
  obtain ⟨r, hr⟩ := runGates_prefix hs (runGates gs init)
  rw [hr, getD_append_lt _ _ _ _ (by rw [runGates_length]; exact hw)]

lemma runGates_getD_input (gs : List Gate) (init : List Bool) (w : ℕ) (hw : w < init.length) :
    (runGates gs init).getD w false = init.getD w false := by
  obtain ⟨r, hr⟩ := runGates_prefix gs init
  rw [hr, getD_append_lt _ _ _ _ hw]

lemma runGates_getD_last (gs : List Gate) (g : Gate) (init : List Bool) :
    (runGates (gs ++ [g]) init).getD (init.length + gs.length) false =
      g.op.eval (g.inputs.map fun i => (runGates gs init).getD i false) := by
  rw [runGates_snoc]
  have hlen : (runGates gs init).length = init.length + gs.length := runGates_length gs init
  simp [List.getD_eq_getElem?_getD, hlen]

lemma runGates_getD_last_ofFn {m : ℕ} (gs : List Gate) (g : Gate) (x : Fin m → Bool) :
    (runGates (gs ++ [g]) (List.ofFn x)).getD (m + gs.length) false =
      g.op.eval (g.inputs.map fun i => (runGates gs (List.ofFn x)).getD i false) := by
  have h := runGates_getD_last gs g (List.ofFn x)
  simpa only [List.length_ofFn] using h

lemma runGates_getD_gate (gs : List Gate) (init : List Bool) (j : ℕ) (hj : j < gs.length) :
    (runGates gs init).getD (init.length + j) false =
      gs[j].op.eval (gs[j].inputs.map fun i => (runGates (gs.take j) init).getD i false) := by
  have hsplit : gs = gs.take j ++ [gs[j]] ++ gs.drop (j + 1) := by simp
  conv_lhs => rw [hsplit]
  rw [runGates_getD_old (gs.take j ++ [gs[j]]) (gs.drop (j + 1)) init (init.length + j)
      (by simp; omega)]
  have h := runGates_getD_last (gs.take j) gs[j] init
  simpa only [List.length_take, Nat.min_eq_left hj.le] using h

def fanInTwoGates (gs : List Gate) : Prop :=
  ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def orListAux (m : ℕ) (base : List Gate) : List ℕ → List Gate × ℕ
  | [] => (base, 0)
  | [w] => (base, w)
  | w :: w2 :: rest =>
    let res := orListAux m base (w2 :: rest)
    (res.1 ++ [⟨.or, [w, res.2]⟩], m + res.1.length)

lemma orListAux_spec (m : ℕ) (base : List Gate) (ws : List ℕ) (hne : ws ≠ [])
    (hfit : fanInTwoGates base) (hbound : ∀ w ∈ ws, w < m + base.length) :
    let res := orListAux m base ws
    (∃ r, res.1 = base ++ r) ∧
    res.1.length = base.length + (ws.length - 1) ∧
    fanInTwoGates res.1 ∧
    res.2 < m + res.1.length ∧
    ∀ x : Fin m → Bool,
      (runGates res.1 (List.ofFn x)).getD res.2 false =
        ws.any (fun w => (runGates base (List.ofFn x)).getD w false) := by
  induction ws with
  | nil => exact absurd rfl hne
  | cons w tail ih =>
    cases tail with
    | nil =>
      refine ⟨⟨[], by simp [orListAux]⟩, by simp [orListAux], hfit,
        hbound w (by simp), fun x => by simp [orListAux]⟩
    | cons w2 rest =>
      have hne' : w2 :: rest ≠ [] := by simp
      have hbound' : ∀ u ∈ w2 :: rest, u < m + base.length := fun u hu => hbound u (by simp [hu])
      obtain ⟨⟨r1, hr1⟩, hlen1, hfit1, hout1, heval1⟩ := ih hne' hbound'
      set res1 := orListAux m base (w2 :: rest)
      refine ⟨⟨r1 ++ [⟨.or, [w, res1.2]⟩], by simp [orListAux, res1, hr1]⟩,
        by simp [orListAux, res1, hlen1]; omega, ?_, by simp [orListAux, res1], ?_⟩
      · intro g hg
        simp only [orListAux, res1, List.mem_append, List.mem_singleton] at hg
        rcases hg with hg | rfl
        · exact hfit1 g hg
        · simp
      · intro x
        simp only [orListAux, res1]
        rw [runGates_getD_last_ofFn]
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id, Bool.or_false]
        have hw_old : (runGates res1.1 (List.ofFn x)).getD w false =
            (runGates base (List.ofFn x)).getD w false := by
          rw [hr1]
          exact runGates_getD_old base r1 (List.ofFn x) w (by rw [List.length_ofFn]; exact hbound w (by simp))
        rw [hw_old, heval1 x]; simp only [List.any_cons]

def buildComponents (m : ℕ) (base : List Gate) : List (List ℕ × List ℕ) → List Gate × List ℕ
  | [] => (base, [])
  | (L, R) :: rest =>
    let p1 := orListAux m base L
    let p2 := orListAux m p1.1 R
    let gs3 := p2.1 ++ [⟨.and, [p1.2, p2.2]⟩]
    let wC := m + p2.1.length
    let next := buildComponents m gs3 rest
    (next.1, wC :: next.2)

lemma buildComponents_spec (m : ℕ) :
    ∀ (comps : List (List ℕ × List ℕ)) (base : List Gate),
      fanInTwoGates base →
      (∀ p ∈ comps, p.1 ≠ [] ∧ p.2 ≠ [] ∧
        (∀ w ∈ p.1, w < m + base.length) ∧ (∀ w ∈ p.2, w < m + base.length)) →
      let res := buildComponents m base comps
      (∃ r, res.1 = base ++ r) ∧
      res.1.length = base.length + (comps.map (fun p => p.1.length + p.2.length - 1)).sum ∧
      fanInTwoGates res.1 ∧
      res.2.length = comps.length ∧
      (∀ w ∈ res.2, w < m + res.1.length) ∧
      ∀ x : Fin m → Bool,
        res.2.any (fun w => (runGates res.1 (List.ofFn x)).getD w false) =
          comps.any (fun p =>
            p.1.any (fun w => (runGates base (List.ofFn x)).getD w false) &&
            p.2.any (fun w => (runGates base (List.ofFn x)).getD w false)) := by
  intro comps
  induction comps with
  | nil =>
    intro base hfit _
    exact ⟨⟨[], by simp [buildComponents]⟩, by simp [buildComponents], hfit, rfl, by simp [buildComponents],
      fun x => by simp [buildComponents]⟩
  | cons p rest ih =>
    intro base hfit hcomps
    obtain ⟨L, R⟩ := p
    have hp := hcomps (L, R) (by simp)
    obtain ⟨hLne, hRne, hLb, hRb⟩ := hp
    obtain ⟨⟨r1, hr1⟩, hlen1, hfit1, hout1, heval1⟩ := orListAux_spec m base L hLne hfit hLb
    set p1 := orListAux m base L
    have hRb1 : ∀ w ∈ R, w < m + p1.1.length := fun w hw => by have := hRb w hw; omega
    obtain ⟨⟨r2, hr2⟩, hlen2, hfit2, hout2, heval2⟩ := orListAux_spec m p1.1 R hRne hfit1 hRb1
    set p2 := orListAux m p1.1 R
    let gs3 := p2.1 ++ [⟨.and, [p1.2, p2.2]⟩]
    let wC := m + p2.1.length
    have hfit3 : fanInTwoGates gs3 := by
      intro g hg
      simp only [gs3, List.mem_append, List.mem_singleton] at hg
      rcases hg with hg | rfl
      · exact hfit2 g hg
      · simp
    have hgs3_ext : gs3 = base ++ (r1 ++ r2 ++ [⟨.and, [p1.2, p2.2]⟩]) := by
      simp [gs3, hr2, hr1, List.append_assoc]
    have hlen3 : gs3.length = base.length + (L.length + R.length - 1) := by
      have hL1 : 1 ≤ L.length := List.length_pos_of_ne_nil hLne
      have hR1 : 1 ≤ R.length := List.length_pos_of_ne_nil hRne
      simp only [gs3, List.length_append, List.length_singleton, hlen2, hlen1]; omega
    have hrest : ∀ q ∈ rest, q.1 ≠ [] ∧ q.2 ≠ [] ∧
        (∀ w ∈ q.1, w < m + gs3.length) ∧ (∀ w ∈ q.2, w < m + gs3.length) := by
      intro q hq
      obtain ⟨h1, h2, h3, h4⟩ := hcomps q (by simp [hq])
      exact ⟨h1, h2, fun w hw => by have := h3 w hw; omega, fun w hw => by have := h4 w hw; omega⟩
    obtain ⟨⟨r3, hr3⟩, hlen_next, hfit_next, hlen_ws, hwb_next, heval_next⟩ := ih gs3 hfit3 hrest
    set next := buildComponents m gs3 rest
    refine ⟨⟨r1 ++ r2 ++ [⟨.and, [p1.2, p2.2]⟩] ++ r3, ?_⟩, ?_, hfit_next, ?_, ?_, ?_⟩
    · simp only [buildComponents, p1, p2, gs3, next]
      rw [hr3, hgs3_ext, List.append_assoc]
    · simp only [buildComponents, p1, p2, gs3, next, List.map_cons, List.sum_cons]
      rw [hlen_next, hlen3]; omega
    · simp [buildComponents, p1, p2, gs3, next, hlen_ws]
    · intro w hw
      simp only [buildComponents, p1, p2, gs3, next, List.mem_cons] at hw
      rcases hw with rfl | hw
      · change m + p2.1.length < m + next.1.length
        have : p2.1.length < gs3.length := by simp [gs3]
        omega
      · exact hwb_next w hw
    · intro x
      have hlenx : (List.ofFn x).length = m := List.length_ofFn
      simp only [buildComponents, p1, p2, gs3, List.any_cons]
      have hwC_val : (runGates next.1 (List.ofFn x)).getD wC false =
          (L.any (fun w => (runGates base (List.ofFn x)).getD w false) &&
           R.any (fun w => (runGates base (List.ofFn x)).getD w false)) := by
        rw [hr3, runGates_getD_old gs3 r3 (List.ofFn x) wC (by rw [hlenx]; simp [gs3, wC])]
        have h1 : (runGates gs3 (List.ofFn x)).getD wC false =
            ((runGates p2.1 (List.ofFn x)).getD p1.2 false &&
             (runGates p2.1 (List.ofFn x)).getD p2.2 false) := by
          simp only [gs3, wC]
          rw [runGates_getD_last_ofFn]
          simp [GateOp.eval]
        rw [h1]
        have hp1_old : (runGates p2.1 (List.ofFn x)).getD p1.2 false =
            (runGates p1.1 (List.ofFn x)).getD p1.2 false := by
          rw [hr2]
          exact runGates_getD_old p1.1 r2 (List.ofFn x) p1.2 (by rw [hlenx]; exact hout1)
        rw [hp1_old, heval1 x, heval2 x]
        congr 1
        apply list_any_congr
        intro w hw
        rw [hr1]
        exact runGates_getD_old base r1 (List.ofFn x) w (by rw [hlenx]; exact hRb w hw)
      change ((runGates next.1 (List.ofFn x)).getD wC false ||
        next.2.any (fun w => (runGates next.1 (List.ofFn x)).getD w false)) = _
      rw [hwC_val, heval_next x]
      congr 1
      apply list_any_congr
      intro q hq
      obtain ⟨_, _, hq1, hq2⟩ := hcomps q (by simp [hq])
      have hold : ∀ w, w < m + base.length →
          (runGates gs3 (List.ofFn x)).getD w false = (runGates base (List.ofFn x)).getD w false := by
        intro w hw
        rw [hgs3_ext]
        exact runGates_getD_old base _ (List.ofFn x) w (by rw [hlenx]; exact hw)
      congr 1
      · exact list_any_congr fun w hw => hold w (hq1 w hw)
      · exact list_any_congr fun w hw => hold w (hq2 w hw)

lemma upper_circuit_size {n : ℕ} (H : SimpleGraph (Fin n))
    (hno : ∀ i, ¬ oddWalk H i i) (hedge : ∃ i j, H.Adj i j) :
    HasCircuitSize (n + 1)
      (fun x => decide (closedSet H (Finset.univ.filter (fun i => x i = true))))
      ((liveSet H).card + 1) := by
  let repsF : Finset (Fin n) := (liveSet H).image (compRep H)
  have hlive_ne : (liveSet H).Nonempty := by
    obtain ⟨i, j, hij⟩ := hedge
    exact ⟨i, by simp [liveSet]; exact ⟨j, hij⟩⟩
  have hreps_ne : repsF.Nonempty := hlive_ne.image _
  let Lset : Fin n → Finset (Fin n) := fun r =>
    (liveSet H).filter (fun i => compRep H i = r ∧ compSide H i = false)
  let Rset : Fin n → Finset (Fin n) := fun r =>
    (liveSet H).filter (fun i => compRep H i = r ∧ compSide H i = true)
  have hL_ne : ∀ r ∈ repsF, (Lset r).Nonempty := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    refine ⟨compRep H i, ?_⟩
    simp only [Lset, Finset.mem_filter]
    exact ⟨mem_live_of_reachable H (compRep_reachable H i) hi, compRep_idem H i, compSide_compRep H hno i⟩
  have hR_ne : ∀ r ∈ repsF, (Rset r).Nonempty := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    have hr_live : compRep H i ∈ liveSet H := mem_live_of_reachable H (compRep_reachable H i) hi
    simp only [liveSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr_live
    obtain ⟨j, hj⟩ := hr_live
    have hodd : oddWalk H (compRep H i) j := ⟨SimpleGraph.Walk.cons hj .nil, by simp⟩
    obtain ⟨hrep, hside⟩ := (oddWalk_iff_rep_side H hno (compRep H i) j).mp hodd
    have hsr : compSide H (compRep H i) = false := compSide_compRep H hno i
    have hsj : compSide H j = true := by
      cases h : compSide H j
      · exact absurd (hsr.trans h.symm) hside
      · rfl
    refine ⟨j, ?_⟩
    simp only [Rset, Finset.mem_filter]
    exact ⟨mem_live_of_reachable H (SimpleGraph.Adj.reachable hj)
      (mem_live_of_reachable H (compRep_reachable H i) hi),
      by rw [← hrep, compRep_idem], hsj⟩
  let comps : List (List ℕ × List ℕ) :=
    repsF.toList.map (fun r => ((Lset r).toList.map Fin.val, (Rset r).toList.map Fin.val))
  have hcomps_ok : ∀ p ∈ comps, p.1 ≠ [] ∧ p.2 ≠ [] ∧
      (∀ w ∈ p.1, w < n + 1 + ([] : List Gate).length) ∧
      (∀ w ∈ p.2, w < n + 1 + ([] : List Gate).length) := by
    intro p hp
    simp only [comps, List.mem_map, Finset.mem_toList] at hp
    obtain ⟨r, hr, rfl⟩ := hp
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; simp only [List.map_eq_nil_iff, Finset.toList_eq_nil] at h
      exact (hL_ne r hr).ne_empty h
    · intro h; simp only [List.map_eq_nil_iff, Finset.toList_eq_nil] at h
      exact (hR_ne r hr).ne_empty h
    · intro w hw; simp only [List.mem_map] at hw
      obtain ⟨i, _, rfl⟩ := hw; have := i.isLt; change i.val < n + 1 + 0; omega
    · intro w hw; simp only [List.mem_map] at hw
      obtain ⟨i, _, rfl⟩ := hw; have := i.isLt; change i.val < n + 1 + 0; omega
  obtain ⟨_, hlen_c, hfit_c, hlen_ws, hwb_c, heval_c⟩ :=
    buildComponents_spec (n + 1) comps [] (by simp [fanInTwoGates]) hcomps_ok
  set resC := buildComponents (n + 1) [] comps
  have hws_ne : resC.2 ≠ [] := by
    intro h
    have h0 : comps.length = 0 := by rw [← hlen_ws, h]; rfl
    simp only [comps, List.length_map, Finset.length_toList] at h0
    exact hreps_ne.ne_empty (Finset.card_eq_zero.mp h0)
  obtain ⟨⟨rO, hrO⟩, hlen_o, hfit_o, hout_o, heval_o⟩ :=
    orListAux_spec (n + 1) resC.1 resC.2 hws_ne hfit_c hwb_c
  set resO := orListAux (n + 1) resC.1 resC.2
  let gs1 := resO.1 ++ [⟨.and, [n, resO.2]⟩]
  let wBad := n + 1 + resO.1.length
  let gs2 := gs1 ++ [⟨.not, [wBad]⟩]
  let wOut := n + 1 + gs1.length
  have hsum_card : (∑ r ∈ repsF, ((Lset r).card + (Rset r).card)) = (liveSet H).card := by
    have hpart : (liveSet H) = repsF.biUnion (fun r => Lset r ∪ Rset r) := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_union, Lset, Rset, repsF, Finset.mem_image,
        Finset.mem_filter]
      constructor
      · intro hi
        refine ⟨compRep H i, ⟨i, hi, rfl⟩, ?_⟩
        cases hs : compSide H i
        · left; exact ⟨hi, rfl, rfl⟩
        · right; exact ⟨hi, rfl, rfl⟩
      · rintro ⟨r, _, ⟨hi, _, _⟩ | ⟨hi, _, _⟩⟩ <;> exact hi
    conv_rhs => rw [hpart]
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro r _
      rw [Finset.card_union_of_disjoint]
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Lset, Rset, Finset.mem_filter] at h1 h2
      exact absurd (h1.2.2.symm.trans h2.2.2) (by decide)
    · intro r1 _ r2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Finset.mem_union, Lset, Rset, Finset.mem_filter] at h1 h2
      have hr1 : compRep H i = r1 := h1.elim (fun h => h.2.1) (fun h => h.2.1)
      have hr2 : compRep H i = r2 := h2.elim (fun h => h.2.1) (fun h => h.2.1)
      exact hne (hr1.symm.trans hr2)
  have hsum_comps : (comps.map (fun p => p.1.length + p.2.length - 1)).sum + repsF.card = (liveSet H).card := by
    have hmap : (comps.map (fun p => p.1.length + p.2.length - 1)).sum =
        ∑ r ∈ repsF, ((Lset r).card + (Rset r).card - 1) := by
      simp only [comps, List.map_map, Function.comp_def, List.length_map, Finset.length_toList]
      exact list_map_sum_toList repsF (fun r => (Lset r).card + (Rset r).card - 1)
    rw [hmap, ← hsum_card]
    have hadd : (∑ r ∈ repsF, ((Lset r).card + (Rset r).card - 1)) + ∑ _r ∈ repsF, 1 =
        ∑ r ∈ repsF, ((Lset r).card + (Rset r).card) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      have h1 : 1 ≤ (Lset r).card := Finset.card_pos.mpr (hL_ne r hr)
      omega
    simpa [Finset.sum_const] using hadd
  have hreps_pos : 1 ≤ repsF.card := Finset.card_pos.mpr hreps_ne
  have hlive_pos : 1 ≤ (liveSet H).card := Finset.card_pos.mpr hlive_ne
  have hlen_gs2 : gs2.length = (liveSet H).card + 1 := by
    have hlen_c' : resC.1.length = (comps.map (fun p => p.1.length + p.2.length - 1)).sum := by
      simpa using hlen_c
    have hws_len : resC.2.length = repsF.card := by
      rw [hlen_ws]; simp [comps]
    simp only [gs2, gs1, List.length_append, List.length_singleton, hlen_o, hlen_c', hws_len]
    omega
  refine ⟨⟨gs2, wOut⟩, ?_, by simp [Circuit.size, hlen_gs2], ?_⟩
  · intro g hg
    simp only [gs2, gs1, List.mem_append, List.mem_singleton] at hg
    rcases hg with (hg | rfl) | rfl
    · exact hfit_o g hg
    · simp
    · simp
  · intro x
    have hlenx : (List.ofFn x).length = n + 1 := List.length_ofFn
    change (runGates gs2 (List.ofFn x)).getD wOut false = _
    have hout_eq : (runGates gs2 (List.ofFn x)).getD wOut false =
        !(x (Fin.last n) && (runGates resO.1 (List.ofFn x)).getD resO.2 false) := by
      simp only [gs2, wOut]
      rw [runGates_getD_last_ofFn]
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.headD_cons]
      simp only [gs1, wBad]
      rw [runGates_getD_last_ofFn]
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id, Bool.and_true]
      have hn_val : (runGates resO.1 (List.ofFn x)).getD n false = x (Fin.last n) := by
        rw [runGates_getD_input resO.1 (List.ofFn x) n (by rw [hlenx]; omega)]
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        simp [Fin.last]
      rw [hn_val]
    rw [hout_eq, heval_o x, heval_c x]
    have hbase_in : ∀ i : Fin n, (runGates [] (List.ofFn x)).getD i.val false = x i.castSucc := by
      intro i
      change (List.ofFn x).getD i.val false = x i.castSucc
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      have hlt : i.val < n + 1 := Nat.lt_succ_of_lt i.isLt
      simp only [hlt, ↓reduceDIte, Option.getD_some]
      exact congrArg x (Fin.ext rfl)
    apply Bool.eq_iff_iff.mpr
    rw [Bool.not_eq_true', Bool.and_eq_false_iff]
    simp only [Bool.eq_false_iff, decide_eq_true_eq,
      closedSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      rcases h with hlast | hno_comp
      · exact Or.inl hlast
      · right
        intro i j hodd ⟨hi, hj⟩
        apply hno_comp
        obtain ⟨hiL, hjL⟩ := mem_live_of_oddWalk H hodd
        obtain ⟨hrep, hside⟩ := (oddWalk_iff_rep_side H hno i j).mp hodd
        set r := compRep H i
        have hr : r ∈ repsF := Finset.mem_image.mpr ⟨i, hiL, rfl⟩
        rw [List.any_eq_true]
        refine ⟨((Lset r).toList.map Fin.val, (Rset r).toList.map Fin.val),
          List.mem_map.mpr ⟨r, Finset.mem_toList.mpr hr, rfl⟩, ?_⟩
        simp only [Bool.and_eq_true, List.any_eq_true]
        cases hsi : compSide H i <;> cases hsj : compSide H j
        · exact absurd (hsi.trans hsj.symm) hside
        · constructor
          · refine ⟨i.val, List.mem_map.mpr ⟨i, Finset.mem_toList.mpr ?_, rfl⟩, ?_⟩
            · simp [Lset, hiL, r, hsi]
            · rw [hbase_in i]; exact hi
          · refine ⟨j.val, List.mem_map.mpr ⟨j, Finset.mem_toList.mpr ?_, rfl⟩, ?_⟩
            · simp [Rset, hjL, r, ← hrep, hsj]
            · rw [hbase_in j]; exact hj
        · constructor
          · refine ⟨j.val, List.mem_map.mpr ⟨j, Finset.mem_toList.mpr ?_, rfl⟩, ?_⟩
            · simp [Lset, hjL, r, ← hrep, hsj]
            · rw [hbase_in j]; exact hj
          · refine ⟨i.val, List.mem_map.mpr ⟨i, Finset.mem_toList.mpr ?_, rfl⟩, ?_⟩
            · simp [Rset, hiL, r, hsi]
            · rw [hbase_in i]; exact hi
        · exact absurd (hsi.trans hsj.symm) hside
    · intro h
      rcases h with hlast | hno_pair
      · exact Or.inl hlast
      · right
        intro hcomp
        rw [List.any_eq_true] at hcomp
        obtain ⟨p, hp, hLR⟩ := hcomp
        simp only [comps, List.mem_map, Finset.mem_toList] at hp
        obtain ⟨r, _, rfl⟩ := hp
        simp only [Bool.and_eq_true, List.any_eq_true] at hLR
        obtain ⟨⟨w1, hw1, hx1⟩, ⟨w2, hw2, hx2⟩⟩ := hLR
        simp only [List.mem_map, Finset.mem_toList] at hw1 hw2
        obtain ⟨i, hi, rfl⟩ := hw1
        obtain ⟨j, hj, rfl⟩ := hw2
        rw [hbase_in i] at hx1
        rw [hbase_in j] at hx2
        simp only [Lset, Rset, Finset.mem_filter] at hi hj
        have hodd : oddWalk H i j := by
          rw [oddWalk_iff_rep_side H hno]
          exact ⟨hi.2.1.trans hj.2.1.symm, by simp [hi.2.2, hj.2.2]⟩
        exact hno_pair i j hodd ⟨hx1, hx2⟩

def effInputs (m : ℕ) (C : Circuit) (w : ℕ) : Finset ℕ :=
  if w < m then ∅
  else if h : w - m < C.gates.length then
    let g := C.gates[w - m]
    match g.op with
    | .not =>
      match g.inputs with
      | a :: _ => if a < w then {a} else ∅
      | [] => ∅
    | _ => (g.inputs.filter (fun a => decide (a < w))).toFinset
  else ∅

lemma effInputs_lt {m : ℕ} {C : Circuit} {w a : ℕ} (ha : a ∈ effInputs m C w) : a < w := by
  unfold effInputs at ha
  split_ifs at ha with h1 h2
  · simp at ha
  · generalize C.gates[w - m] = g at ha
    cases ho : g.op <;> simp only [ho] at ha
    · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at ha; exact ha.2
    · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at ha; exact ha.2
    · cases hi : g.inputs with
      | nil => simp [hi] at ha
      | cons b bs =>
        simp only [hi] at ha
        split_ifs at ha with hb
        · simp at ha; subst ha; exact hb
        · simp at ha
    · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at ha; exact ha.2
    · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at ha; exact ha.2
  · simp at ha

lemma effInputs_card_le {m : ℕ} {C : Circuit} (hfit : FanInTwo C) (w : ℕ)
    (hw1 : m ≤ w) (hw2 : w < m + C.gates.length) :
    (effInputs m C w).card ≤ if C.gates[w - m].op = .not then 1 else 2 := by
  have hwm : w - m < C.gates.length := by omega
  have hg := hfit C.gates[w - m] (List.getElem_mem hwm)
  unfold effInputs
  rw [if_neg (by omega), dif_pos hwm]
  cases ho : C.gates[w - m].op
  · simp only [ho, reduceCtorEq, ↓reduceIte]
    calc ((C.gates[w - m].inputs.filter _).toFinset).card
        ≤ (C.gates[w - m].inputs.filter _).length := List.toFinset_card_le _
      _ ≤ C.gates[w - m].inputs.length := List.length_filter_le _ _
      _ ≤ 2 := hg.2
  · simp only [ho, reduceCtorEq, ↓reduceIte]
    calc ((C.gates[w - m].inputs.filter _).toFinset).card
        ≤ (C.gates[w - m].inputs.filter _).length := List.toFinset_card_le _
      _ ≤ C.gates[w - m].inputs.length := List.length_filter_le _ _
      _ ≤ 2 := hg.2
  · simp only [ho, ↓reduceIte]
    cases hi : C.gates[w - m].inputs with
    | nil => simp
    | cons a as => dsimp only; split_ifs <;> simp
  · exfalso; have := hg.1; simp [ho] at this
  · exfalso; have := hg.1; simp [ho] at this

lemma wire_eq_of_effInputs {m : ℕ} {C : Circuit} {x y : Fin m → Bool} {w : ℕ}
    (hw : w < m + C.gates.length)
    (hin : ∀ hlt : w < m, x ⟨w, hlt⟩ = y ⟨w, hlt⟩)
    (heff : ∀ a ∈ effInputs m C w,
      (runGates C.gates (List.ofFn x)).getD a false =
      (runGates C.gates (List.ofFn y)).getD a false) :
    (runGates C.gates (List.ofFn x)).getD w false =
    (runGates C.gates (List.ofFn y)).getD w false := by
  have hlenx : (List.ofFn x).length = m := List.length_ofFn
  have hleny : (List.ofFn y).length = m := List.length_ofFn
  by_cases hlt : w < m
  · rw [runGates_getD_input _ _ _ (by rw [hlenx]; exact hlt),
        runGates_getD_input _ _ _ (by rw [hleny]; exact hlt)]
    simp [List.getD_eq_getElem?_getD, hlt, hin hlt]
  · have hwm : w - m < C.gates.length := by omega
    have hw_eq : m + (w - m) = w := by omega
    have hx := runGates_getD_gate C.gates (List.ofFn x) (w - m) hwm
    have hy := runGates_getD_gate C.gates (List.ofFn y) (w - m) hwm
    rw [hlenx, hw_eq] at hx
    rw [hleny, hw_eq] at hy
    rw [hx, hy]
    have harg : ∀ a, a < w →
        (runGates (C.gates.take (w - m)) (List.ofFn x)).getD a false =
          (runGates C.gates (List.ofFn x)).getD a false := by
      intro a ha
      have hsp := List.take_append_drop (w - m) C.gates
      conv_rhs => rw [← hsp]
      symm
      exact runGates_getD_old (C.gates.take (w - m)) (C.gates.drop (w - m)) (List.ofFn x) a
        (by rw [hlenx, List.length_take]; omega)
    have harg_y : ∀ a, a < w →
        (runGates (C.gates.take (w - m)) (List.ofFn y)).getD a false =
          (runGates C.gates (List.ofFn y)).getD a false := by
      intro a ha
      have hsp := List.take_append_drop (w - m) C.gates
      conv_rhs => rw [← hsp]
      symm
      exact runGates_getD_old (C.gates.take (w - m)) (C.gates.drop (w - m)) (List.ofFn y) a
        (by rw [hleny, List.length_take]; omega)
    have harg_ge : ∀ (z : Fin m → Bool) (a : ℕ), w ≤ a →
        (runGates (C.gates.take (w - m)) (List.ofFn z)).getD a false = false := by
      intro z a ha
      have hl : (runGates (C.gates.take (w - m)) (List.ofFn z)).length = w := by
        rw [runGates_length, List.length_ofFn, List.length_take]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : _ ≤ a)]
      rfl
    have hmem_nonnot : C.gates[w - m].op ≠ .not → ∀ a ∈ C.gates[w - m].inputs, a < w →
        a ∈ effInputs m C w := by
      intro hnn a ha haw
      unfold effInputs
      rw [if_neg hlt, dif_pos hwm]
      cases ho : C.gates[w - m].op
      · simp [ha, haw]
      · simp [ha, haw]
      · exact absurd ho hnn
      · simp [ha, haw]
      · simp [ha, haw]
    cases ho : C.gates[w - m].op
    · congr 1
      apply List.map_congr_left
      intro a ha
      by_cases haw : a < w
      · rw [harg a haw, harg_y a haw]
        exact heff a (hmem_nonnot (by simp [ho]) a ha haw)
      · rw [harg_ge x a (by omega), harg_ge y a (by omega)]
    · congr 1
      apply List.map_congr_left
      intro a ha
      by_cases haw : a < w
      · rw [harg a haw, harg_y a haw]
        exact heff a (hmem_nonnot (by simp [ho]) a ha haw)
      · rw [harg_ge x a (by omega), harg_ge y a (by omega)]
    · cases hi : C.gates[w - m].inputs with
      | nil => simp [GateOp.eval]
      | cons a as =>
        simp only [GateOp.eval, List.map_cons, List.headD_cons]
        congr 1
        by_cases haw : a < w
        · rw [harg a haw, harg_y a haw]
          apply heff a
          unfold effInputs; rw [if_neg hlt, dif_pos hwm]; dsimp only; rw [ho, hi]
          simp [haw]
        · rw [harg_ge x a (by omega), harg_ge y a (by omega)]
    · congr 1
      apply List.map_congr_left
      intro a ha
      by_cases haw : a < w
      · rw [harg a haw, harg_y a haw]
        exact heff a (hmem_nonnot (by simp [ho]) a ha haw)
      · rw [harg_ge x a (by omega), harg_ge y a (by omega)]
    · congr 1
      apply List.map_congr_left
      intro a ha
      by_cases haw : a < w
      · rw [harg a haw, harg_y a haw]
        exact heff a (hmem_nonnot (by simp [ho]) a ha haw)
      · rw [harg_ge x a (by omega), harg_ge y a (by omega)]

lemma wire_mono_of_effInputs {m : ℕ} {C : Circuit} (hfit : FanInTwo C)
    {x y : Fin m → Bool} (hxy : ∀ i, x i ≤ y i) {w : ℕ}
    (hw : w < m + C.gates.length)
    (hnot : ∀ hw' : w - m < C.gates.length, m ≤ w → C.gates[w - m].op ≠ .not)
    (heff : ∀ a ∈ effInputs m C w,
      (runGates C.gates (List.ofFn x)).getD a false ≤
      (runGates C.gates (List.ofFn y)).getD a false) :
    (runGates C.gates (List.ofFn x)).getD w false ≤
    (runGates C.gates (List.ofFn y)).getD w false := by
  have hlenx : (List.ofFn x).length = m := List.length_ofFn
  have hleny : (List.ofFn y).length = m := List.length_ofFn
  by_cases hlt : w < m
  · rw [runGates_getD_input _ _ _ (by rw [hlenx]; exact hlt),
        runGates_getD_input _ _ _ (by rw [hleny]; exact hlt)]
    simp [List.getD_eq_getElem?_getD, hlt, hxy ⟨w, hlt⟩]
  · have hwm : w - m < C.gates.length := by omega
    have hw_eq : m + (w - m) = w := by omega
    have hx := runGates_getD_gate C.gates (List.ofFn x) (w - m) hwm
    have hy := runGates_getD_gate C.gates (List.ofFn y) (w - m) hwm
    rw [hlenx, hw_eq] at hx
    rw [hleny, hw_eq] at hy
    rw [hx, hy]
    have hg_fit := (hfit C.gates[w - m] (List.getElem_mem hwm)).1
    have hg_not : C.gates[w - m].op ≠ .not := hnot hwm (by omega)
    have hpt : ∀ a ∈ C.gates[w - m].inputs,
        (runGates (C.gates.take (w - m)) (List.ofFn x)).getD a false ≤
        (runGates (C.gates.take (w - m)) (List.ofFn y)).getD a false := by
      intro a ha
      by_cases haw : a < w
      · have hargx : (runGates (C.gates.take (w - m)) (List.ofFn x)).getD a false =
            (runGates C.gates (List.ofFn x)).getD a false := by
          have hsp := List.take_append_drop (w - m) C.gates
          conv_rhs => rw [← hsp]
          symm
          exact runGates_getD_old _ _ _ a (by rw [hlenx, List.length_take]; omega)
        have hargy : (runGates (C.gates.take (w - m)) (List.ofFn y)).getD a false =
            (runGates C.gates (List.ofFn y)).getD a false := by
          have hsp := List.take_append_drop (w - m) C.gates
          conv_rhs => rw [← hsp]
          symm
          exact runGates_getD_old _ _ _ a (by rw [hleny, List.length_take]; omega)
        rw [hargx, hargy]
        apply heff a
        unfold effInputs; rw [if_neg hlt, dif_pos hwm]
        cases ho : C.gates[w - m].op
        · simp [ha, haw]
        · simp [ha, haw]
        · exact absurd ho hg_not
        · simp [ho] at hg_fit
        · simp [ho] at hg_fit
      · have hlx : (runGates (C.gates.take (w - m)) (List.ofFn x)).length = w := by
          rw [runGates_length, List.length_ofFn, List.length_take]; omega
        have hly : (runGates (C.gates.take (w - m)) (List.ofFn y)).length = w := by
          rw [runGates_length, List.length_ofFn, List.length_take]; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : _ ≤ a),
            List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : _ ≤ a)]
    cases ho : C.gates[w - m].op
    · simp only [GateOp.eval]
      cases hval : (C.gates[w - m].inputs.map fun i => (runGates (C.gates.take (w - m)) (List.ofFn x)).getD i false).all id
      · exact Bool.false_le _
      · apply le_of_eq; symm
        rw [List.all_eq_true] at hval ⊢
        intro b hb
        simp only [List.mem_map] at hb
        obtain ⟨a, ha, rfl⟩ := hb
        have hx1 := hval _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
        exact Bool.eq_true_of_true_le (hx1 ▸ hpt a ha)
    · simp only [GateOp.eval]
      cases hval : (C.gates[w - m].inputs.map fun i => (runGates (C.gates.take (w - m)) (List.ofFn x)).getD i false).any id
      · exact Bool.false_le _
      · apply le_of_eq; symm
        rw [List.any_eq_true] at hval ⊢
        obtain ⟨b, hb, hbt⟩ := hval
        simp only [List.mem_map] at hb
        obtain ⟨a, ha, rfl⟩ := hb
        refine ⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, ?_⟩
        exact Bool.eq_true_of_true_le (hbt ▸ hpt a ha)
    · exact absurd ho hg_not
    · simp [ho] at hg_fit
    · simp [ho] at hg_fit

lemma lower_circuit_size {n : ℕ} (H : SimpleGraph (Fin n))
    (hno : ∀ i, ¬ oddWalk H i i) (hedge : ∃ i j, H.Adj i j)
    {k : ℕ} (hhas : HasCircuitSize (n + 1)
      (fun x => decide (closedSet H (Finset.univ.filter (fun i => x i = true)))) k) :
    (liveSet H).card + 1 ≤ k := by
  obtain ⟨C, hfit, hsize, heval⟩ := hhas
  set m := n + 1
  set F : (Fin m → Bool) → Bool :=
    fun x => decide (closedSet H (Finset.univ.filter (fun i => x i = true)))
  have hF0 : F (fun _ => false) = true := by
    simp [F, closedSet]
  obtain ⟨i0, j0, hij0⟩ := hedge
  have hFbad : F (fun t => decide (t = Fin.last n ∨ t = i0.castSucc ∨ t = j0.castSucc)) = false := by
    simp only [F, decide_eq_false_iff_not, closedSet, not_or, not_not]
    refine ⟨by simp, ?_⟩
    push Not
    refine ⟨i0, j0, ⟨SimpleGraph.Walk.cons hij0 .nil, by simp⟩, by simp, by simp⟩
  have hout_lt : C.output < m + C.gates.length := by
    by_contra hge
    have hlen : (runGates C.gates (List.ofFn (fun _ : Fin m => false))).length = m + C.gates.length := by
      rw [runGates_length, List.length_ofFn]
    have hfalse : C.eval (List.ofFn (fun _ : Fin m => false)) = false := by
      change (runGates C.gates (List.ofFn (fun _ : Fin m => false))).getD C.output false = false
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : _ ≤ C.output)]
      rfl
    have h1 := heval (fun _ => false)
    rw [hfalse, hF0] at h1
    exact Bool.false_ne_true h1
  let reach : ℕ → Prop := Relation.ReflTransGen (fun u v => v ∈ effInputs m C u) C.output
  have hreach_le : ∀ w, reach w → w ≤ C.output := by
    intro w hw
    induction hw with
    | refl => exact le_rfl
    | tail _ hstep ih => exact le_trans (le_of_lt (effInputs_lt hstep)) ih
  let U : Finset ℕ := (Finset.range (m + C.gates.length)).filter reach
  have hout_U : C.output ∈ U := by
    simp only [U, Finset.mem_filter, Finset.mem_range]
    exact ⟨hout_lt, .refl⟩
  have hU_closed : ∀ u ∈ U, ∀ a ∈ effInputs m C u, a ∈ U := by
    intro u hu a ha
    simp only [U, Finset.mem_filter, Finset.mem_range] at hu ⊢
    exact ⟨lt_trans (effInputs_lt ha) hu.1, hu.2.tail ha⟩
  let I : Finset ℕ := U.filter (· < m)
  let G1 : Finset ℕ := U.filter (fun w => m ≤ w ∧ C.gates[w - m]?.map Gate.op = some .not)
  let G2 : Finset ℕ := U.filter (fun w => m ≤ w ∧ C.gates[w - m]?.map Gate.op ≠ some .not)
  have hU_erase : U.erase C.output ⊆ U.biUnion (effInputs m C) := by
    intro w hw
    simp only [Finset.mem_erase, U, Finset.mem_filter, Finset.mem_range] at hw
    obtain ⟨hne, _, hrew⟩ := hw
    cases hrew with
    | refl => exact absurd rfl hne
    | @tail u _ hru hstep =>
      refine Finset.mem_biUnion.mpr ⟨u, ?_, hstep⟩
      simp only [U, Finset.mem_filter, Finset.mem_range]
      exact ⟨lt_of_le_of_lt (hreach_le u hru) hout_lt, hru⟩
  have hcard_U : U.card = I.card + G1.card + G2.card := by
    have hG12_disj : Disjoint G1 G2 := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      simp only [G1, G2, Finset.mem_filter] at h1 h2
      exact h2.2.2 h1.2.2
    have hI_disj : Disjoint I (G1 ∪ G2) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      simp only [I, G1, G2, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h2 with h2 | h2 <;> omega
    have hU_eq : U = I ∪ (G1 ∪ G2) := by
      ext w
      simp only [I, G1, G2, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hw
        by_cases hlt : w < m
        · exact Or.inl ⟨hw, hlt⟩
        · by_cases hnot : C.gates[w - m]?.map Gate.op = some .not
          · exact Or.inr (Or.inl ⟨hw, by omega, hnot⟩)
          · exact Or.inr (Or.inr ⟨hw, by omega, hnot⟩)
      · rintro (⟨hw, _⟩ | ⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    conv_lhs => rw [hU_eq]
    rw [Finset.card_union_of_disjoint hI_disj, Finset.card_union_of_disjoint hG12_disj]
    omega
  have hsum_eff : (∑ u ∈ U, (effInputs m C u).card) ≤ G1.card + 2 * G2.card := by
    have hU_eq : U = I ∪ (G1 ∪ G2) := by
      ext w
      simp only [I, G1, G2, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hw
        by_cases hlt : w < m
        · exact Or.inl ⟨hw, hlt⟩
        · by_cases hnot : C.gates[w - m]?.map Gate.op = some .not
          · exact Or.inr (Or.inl ⟨hw, by omega, hnot⟩)
          · exact Or.inr (Or.inr ⟨hw, by omega, hnot⟩)
      · rintro (⟨hw, _⟩ | ⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    have hG12_disj : Disjoint G1 G2 := by
      rw [Finset.disjoint_left]; intro w h1 h2
      simp only [G1, G2, Finset.mem_filter] at h1 h2; exact h2.2.2 h1.2.2
    have hI_disj : Disjoint I (G1 ∪ G2) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      simp only [I, G1, G2, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h2 with h2 | h2 <;> omega
    rw [hU_eq, Finset.sum_union hI_disj, Finset.sum_union hG12_disj]
    have hI0 : ∑ u ∈ I, (effInputs m C u).card = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      simp only [I, Finset.mem_filter] at hu
      simp [effInputs, hu.2]
    have hG1le : ∑ u ∈ G1, (effInputs m C u).card ≤ G1.card := by
      calc ∑ u ∈ G1, (effInputs m C u).card
          ≤ ∑ _u ∈ G1, 1 := by
            apply Finset.sum_le_sum
            intro u hu
            simp only [G1, U, Finset.mem_filter, Finset.mem_range] at hu
            have hle := effInputs_card_le hfit u hu.2.1 hu.1.1
            have hwm : u - m < C.gates.length := by omega
            have hop : C.gates[u - m].op = .not := by
              have := hu.2.2
              rw [getElem?_pos C.gates (u - m) hwm] at this
              simpa using this
            simpa [hop] using hle
        _ = G1.card := by simp
    have hG2le : ∑ u ∈ G2, (effInputs m C u).card ≤ 2 * G2.card := by
      calc ∑ u ∈ G2, (effInputs m C u).card
          ≤ ∑ _u ∈ G2, 2 := by
            apply Finset.sum_le_sum
            intro u hu
            simp only [G2, U, Finset.mem_filter, Finset.mem_range] at hu
            have hle := effInputs_card_le hfit u hu.2.1 hu.1.1
            have hwm : u - m < C.gates.length := by omega
            have hop : C.gates[u - m].op ≠ .not := by
              have := hu.2.2
              rw [getElem?_pos C.gates (u - m) hwm] at this
              simpa using this
            simpa [hop] using hle
        _ = 2 * G2.card := by simp [Nat.mul_comm]
    omega
  have hI_le : I.card ≤ G2.card + 1 := by
    have h1 : U.card - 1 ≤ ∑ u ∈ U, (effInputs m C u).card := by
      calc U.card - 1 = (U.erase C.output).card := (Finset.card_erase_of_mem hout_U).symm
        _ ≤ (U.biUnion (effInputs m C)).card := Finset.card_le_card hU_erase
        _ ≤ ∑ u ∈ U, (effInputs m C u).card := Finset.card_biUnion_le
    omega
  have hG1_pos : 1 ≤ G1.card := by
    by_contra h0
    have hG1e : G1 = ∅ := Finset.card_eq_zero.mp (by omega)
    have hmono : ∀ w, w ∈ U →
        (runGates C.gates (List.ofFn (fun _ : Fin m => false))).getD w false ≤
        (runGates C.gates (List.ofFn (fun t : Fin m => decide (t = Fin.last n ∨ t = i0.castSucc ∨ t = j0.castSucc)))).getD w false := by
      intro w
      induction w using Nat.strong_induction_on with
      | _ w ih =>
        intro hwU
        have hwlt : w < m + C.gates.length := (Finset.mem_range.mp (Finset.mem_filter.mp hwU).1)
        apply wire_mono_of_effInputs hfit (fun _ => Bool.false_le _) hwlt
        · intro hwm hge hop
          have hwG1 : w ∈ G1 := by
            simp only [G1, Finset.mem_filter]
            refine ⟨hwU, hge, ?_⟩
            rw [getElem?_pos C.gates (w - m) hwm]
            simp [hop]
          rw [hG1e] at hwG1; exact Finset.notMem_empty _ hwG1
        · intro a ha
          exact ih a (effInputs_lt ha) (hU_closed w hwU a ha)
    have hmo := hmono C.output hout_U
    have h1 : (runGates C.gates (List.ofFn (fun _ : Fin m => false))).getD C.output false = true :=
      (heval _).trans hF0
    have h2 : (runGates C.gates (List.ofFn (fun t : Fin m => decide (t = Fin.last n ∨ t = i0.castSucc ∨ t = j0.castSucc)))).getD C.output false = false :=
      (heval _).trans hFbad
    rw [h1, h2] at hmo
    exact absurd hmo (by decide)
  have hess : ∀ t : Fin m,
      (∃ x y : Fin m → Bool, (∀ i, i ≠ t → x i = y i) ∧ F x ≠ F y) → t.val ∈ I := by
    intro t ⟨x, y, hagree, hneq⟩
    by_contra hnotI
    have hwire_eq : ∀ w, w ∈ U →
        (runGates C.gates (List.ofFn x)).getD w false =
        (runGates C.gates (List.ofFn y)).getD w false := by
      intro w
      induction w using Nat.strong_induction_on with
      | _ w ih =>
        intro hwU
        have hwlt : w < m + C.gates.length := (Finset.mem_range.mp (Finset.mem_filter.mp hwU).1)
        apply wire_eq_of_effInputs hwlt
        · intro hlt
          apply hagree ⟨w, hlt⟩
          intro heq
          apply hnotI
          have hw_eq : t.val = w := by rw [← heq]
          rw [hw_eq]
          simp only [I, Finset.mem_filter]
          exact ⟨hwU, hlt⟩
        · intro a ha
          exact ih a (effInputs_lt ha) (hU_closed w hwU a ha)
    have heq := hwire_eq C.output hout_U
    have hx : (runGates C.gates (List.ofFn x)).getD C.output false = F x := heval x
    have hy : (runGates C.gates (List.ofFn y)).getD C.output false = F y := heval y
    rw [hx, hy] at heq
    exact hneq heq
  let E : Finset ℕ := insert n ((liveSet H).image Fin.val)
  have hE_sub : E ⊆ I := by
    intro w hw
    simp only [E, Finset.mem_insert, Finset.mem_image] at hw
    rcases hw with hw_eq | ⟨i, hi, hw_eq⟩
    · rw [hw_eq]
      change (Fin.last n).val ∈ I
      apply hess (Fin.last n)
      refine ⟨fun t => decide (t = i0.castSucc ∨ t = j0.castSucc),
              fun t => decide (t = Fin.last n ∨ t = i0.castSucc ∨ t = j0.castSucc), ?_, ?_⟩
      · intro s hs; simp [hs]
      · have h1 : F (fun t => decide (t = i0.castSucc ∨ t = j0.castSucc)) = true := by
          simp only [F, decide_eq_true_eq, closedSet]
          left
          simp [Ne.symm (Fin.castSucc_ne_last _)]
        rw [h1, hFbad]; decide
    · rw [← hw_eq]
      have hi' := hi
      simp only [liveSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi'
      obtain ⟨j, hij⟩ := hi'
      change i.castSucc.val ∈ I
      apply hess i.castSucc
      refine ⟨fun t => decide (t = Fin.last n ∨ t = j.castSucc),
              fun t => decide (t = Fin.last n ∨ t = i.castSucc ∨ t = j.castSucc), ?_, ?_⟩
      · intro s hs; simp [hs]
      · have h1 : F (fun t => decide (t = Fin.last n ∨ t = j.castSucc)) = true := by
          simp only [F, decide_eq_true_eq, closedSet]
          right
          intro a b hab ⟨ha, hb⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          have ha' : a = j := by
            rcases ha with ha | ha
            · exact absurd ha (Fin.castSucc_ne_last a)
            · exact Fin.castSucc_inj.mp ha
          have hb' : b = j := by
            rcases hb with hb | hb
            · exact absurd hb (Fin.castSucc_ne_last b)
            · exact Fin.castSucc_inj.mp hb
          rw [ha', hb'] at hab
          exact hno j hab
        have h2 : F (fun t => decide (t = Fin.last n ∨ t = i.castSucc ∨ t = j.castSucc)) = false := by
          simp only [F, decide_eq_false_iff_not, closedSet, not_or, not_not]
          refine ⟨by simp, ?_⟩
          push Not
          exact ⟨i, j, ⟨SimpleGraph.Walk.cons hij .nil, by simp⟩, by simp, by simp⟩
        rw [h1, h2]; decide
  have hE_card : E.card = (liveSet H).card + 1 := by
    have hnot : n ∉ (liveSet H).image Fin.val := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro i _; exact ne_of_lt i.isLt
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ Fin.val_injective]
  have hG12_le : G1.card + G2.card ≤ C.gates.length := by
    have hG12_disj : Disjoint G1 G2 := by
      rw [Finset.disjoint_left]; intro w h1 h2
      simp only [G1, G2, Finset.mem_filter] at h1 h2; exact h2.2.2 h1.2.2
    have hsub : G1 ∪ G2 ⊆ Finset.Ico m (m + C.gates.length) := by
      intro w hw
      simp only [Finset.mem_union, G1, G2, U, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hw ⊢
      rcases hw with ⟨⟨hlt, _⟩, hge, _⟩ | ⟨⟨hlt, _⟩, hge, _⟩ <;> exact ⟨hge, hlt⟩
    calc G1.card + G2.card = (G1 ∪ G2).card := (Finset.card_union_of_disjoint hG12_disj).symm
      _ ≤ (Finset.Ico m (m + C.gates.length)).card := Finset.card_le_card hsub
      _ = C.gates.length := by simp
  have hI_ge : (liveSet H).card + 1 ≤ I.card := hE_card ▸ Finset.card_le_card hE_sub
  have hsz : C.size = C.gates.length := rfl
  omega

end CircuitUpperAndLower

open Classical in
lemma main_proof :
    ∃ c : ℕ, 0 < c ∧ ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
      ((∃ f v d, fitsRel n f v d ∧ f ∅ ∧
          ∀ i j : Fin n, H.Adj i j → ¬ f {Fin.last n, i.castSucc, j.castSucc}) ↔
        ∀ i, ¬ oddWalk H i i) ∧
      (∀ f v d, fitsRel n f v d →
        (f ∅ ∧ ∀ i j : Fin n, H.Adj i j → ¬ f {Fin.last n, i.castSucc, j.castSucc}) →
        ∀ S, f S → closedSet H S) ∧
      ((∀ i, ¬ oddWalk H i i) →
        (∃ v ≤ c * (n + 1), fitsRel n (closedSet H) v 4 ∧
          closedSet H ∅ ∧ ∀ i j : Fin n, H.Adj i j → ¬ closedSet H {Fin.last n, i.castSucc, j.castSucc}) ∧
        ((∃ i j, H.Adj i j) → ∀ k : ℕ,
          HasCircuitSize (n + 1)
            (fun x => @Decidable.decide (closedSet H (Finset.univ.filter (fun i => x i = true)))
              (Classical.propDecidable _)) k ↔
          (liveSet H).card + 1 ≤ k)) := by
  refine ⟨10, by omega, fun n H => ?_⟩
  have hbuild : (∀ i, ¬ oddWalk H i i) →
      ∃ v ≤ 10 * (n + 1), fitsRel n (closedSet H) v 4 ∧
        closedSet H ∅ ∧ ∀ i j : Fin n, H.Adj i j → ¬ closedSet H {Fin.last n, i.castSucc, j.castSucc} := by
    intro hno
    let e := Fintype.equivFin (GVert n)
    let v := Fintype.card (GVert n)
    have hv : v ≤ 10 * (n + 1) := by
      change Fintype.card (GVert n) ≤ 10 * (n + 1)
      rw [card_gVert]; omega
    let G : SimpleGraph (Fin v) := (gadgetGraph H).map e.toEmbedding
    let p : Fin (n + 1) → Fin v := fun i => e (GVert.port i)
    have hp_inj : Function.Injective p := by
      intro i j hij
      exact GVert.port.inj (e.injective hij)
    have hdeg : ∀ u : Fin v,
        (Finset.univ.filter (fun j => @Decidable.decide (G.Adj u j) (Classical.propDecidable _))).card +
          (if ∃ i, p i = u then 1 else 0) ≤ 4 := by
      intro u
      let u0 := e.symm u
      have hu : e u0 = u := e.apply_symm_apply u
      have hcard_eq :
          (Finset.univ.filter (fun j => @Decidable.decide (G.Adj u j) (Classical.propDecidable _))).card =
          (Finset.univ.filter (fun w => (gadgetGraph H).Adj u0 w)).card := by
        apply Finset.card_bij (fun j _ => e.symm j)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hj ⊢
          rw [SimpleGraph.map_adj] at hj
          rcases hj with ⟨a, b, hab, ha, hb⟩
          have ha' : a = u0 := e.injective (ha.trans hu.symm)
          have hb' : b = e.symm j := e.injective (hb.trans (e.apply_symm_apply j).symm)
          rw [← ha', ← hb']; exact hab
        · intro j1 _ j2 _ h; exact e.symm.injective h
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          refine ⟨e w, ?_, e.symm_apply_apply w⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
          rw [SimpleGraph.map_adj]
          exact ⟨u0, w, hw, hu, rfl⟩
      have hite_eq :
          (if ∃ i, p i = u then 1 else 0) = (if ∃ i : Fin (n + 1), GVert.port i = u0 then 1 else 0) := by
        have hiff : (∃ i, p i = u) ↔ (∃ i : Fin (n + 1), GVert.port i = u0) := by
          constructor <;> rintro ⟨i, hi⟩
          · exact ⟨i, e.injective (hi.trans hu.symm)⟩
          · exact ⟨i, by simp [p, hi, hu]⟩
        by_cases h : ∃ i, p i = u
        · rw [if_pos h, if_pos (hiff.mp h)]
        · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
      rw [hcard_eq, hite_eq]
      exact gVert_card_neighbors_le H u0
    have hiff : ∀ S, closedSet H S ↔ ∃ (col : Fin v → Fin 3) (a : Fin 3),
        (∀ i j, G.Adj i j → col i ≠ col j) ∧ ∀ i ∈ S, col (p i) ≠ a := by
      intro S
      rw [gadget_closed_iff H hno S]
      constructor
      · rintro ⟨col, a, hcol, hS⟩
        refine ⟨fun u => col (e.symm u), a, ?_, ?_⟩
        · intro u1 u2 hadj
          rw [SimpleGraph.map_adj] at hadj
          rcases hadj with ⟨x, y, hxy, rfl, rfl⟩
          simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
          exact hcol x y hxy
        · intro i hi
          simpa [p] using hS i hi
      · rintro ⟨col, a, hcol, hS⟩
        refine ⟨fun u => col (e u), a, ?_, ?_⟩
        · intro x y hxy
          apply hcol (e x) (e y)
          rw [SimpleGraph.map_adj]
          exact ⟨x, y, hxy, rfl, rfl⟩
        · intro i hi
          exact hS i hi
    have hsafe_closed : closedSet H ∅ ∧
        ∀ i j : Fin n, H.Adj i j → ¬ closedSet H {Fin.last n, i.castSucc, j.castSucc} := by
      refine ⟨Or.inl (by simp), ?_⟩
      intro i j hij hcl
      rcases hcl with hlast | hno_p
      · simp at hlast
      · exact hno_p i j ⟨SimpleGraph.Walk.cons hij .nil, by simp⟩ ⟨by simp, by simp⟩
    exact ⟨v, hv, ⟨G, p, hp_inj, hdeg, hiff⟩, hsafe_closed⟩
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rintro ⟨f, v, d, ⟨G, p, _, _, hfits⟩, hf0, hsafe⟩
      exact no_odd_closed_of_safe H hfits hf0 hsafe
    · intro hno
      obtain ⟨v, _, hfits, hsafe⟩ := hbuild hno
      exact ⟨closedSet H, v, 4, hfits, hsafe⟩
  · rintro f v d ⟨G, p, _, _, hfits⟩ ⟨_, hsafe⟩ S hfS
    exact closed_of_safe H hfits hsafe S hfS
  · intro hno
    refine ⟨hbuild hno, ?_⟩
    intro hedge k
    have hfun_eq :
        (fun x : Fin (n + 1) → Bool => @Decidable.decide (closedSet H (Finset.univ.filter (fun i => x i = true)))
          (Classical.propDecidable _)) =
        (fun x : Fin (n + 1) → Bool => decide (closedSet H (Finset.univ.filter (fun i => x i = true)))) := by
      funext x
      congr 1
    rw [hfun_eq]
    constructor
    · exact lower_circuit_size H hno hedge
    · intro hk
      obtain ⟨C, hfit, hsize, heval⟩ := upper_circuit_size H hno hedge
      exact ⟨C, hfit, le_trans hsize hk, heval⟩

end PEqualNP.Outside.L_lib_3305

theorem PEqualNP.Outside.L_lib_3305 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∃ c : Nat, 0 < c ∧ ∀ (n : Nat) (H : SimpleGraph (Fin n)),
  let oddWalk := fun i j => ∃ w : H.Walk i j, Odd w.length
  let closed := fun (S : Finset (Fin (n+1))) =>
    Fin.last n ∉ S ∨ ∀ i j : Fin n, oddWalk i j → ¬(i.castSucc ∈ S ∧ j.castSucc ∈ S)
  let fits := fun (f : Finset (Fin (n+1)) → Prop) (v d : Nat) =>
    ∃ (G : SimpleGraph (Fin v)) (p : Fin (n+1) → Fin v),
      Function.Injective p ∧ (∀ u, (Finset.univ.filter (fun j => G.Adj u j)).card +
        (if ∃ i, p i = u then 1 else 0) ≤ d) ∧
      ∀ S, f S ↔ ∃ (col : Fin v → Fin 3) (a : Fin 3),
        (∀ i j, G.Adj i j → col i ≠ col j) ∧ ∀ i ∈ S, col (p i) ≠ a
  let safe := fun (f : Finset (Fin (n+1)) → Prop) =>
    f ∅ ∧ ∀ i j : Fin n, H.Adj i j → ¬ f {Fin.last n, i.castSucc, j.castSucc}
  let live := Finset.univ.filter (fun i : Fin n => ∃ j, H.Adj i j)
  ((∃ f v d, fits f v d ∧ safe f) ↔ ∀ i, ¬oddWalk i i) ∧
  (∀ f v d, fits f v d → safe f → ∀ S, f S → closed S) ∧
  ((∀ i, ¬oddWalk i i) →
    (∃ v ≤ c*(n+1), fits closed v 4 ∧ safe closed) ∧
    ((∃ i j, H.Adj i j) → ∀ k : Nat, PEqualNP.MetaComplexity.HasCircuitSize (n+1)
      (fun x => decide (closed (Finset.univ.filter (fun i => x i = true)))) k ↔
      live.card+1 ≤ k))) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  obtain ⟨c, hc, hmain⟩ := PEqualNP.Outside.L_lib_3305.main_proof
  refine ⟨c, hc, fun n H => ?_⟩
  have hm := hmain n H
  have hfits_eq : ∀ f v d,
      (∃ (G : SimpleGraph (Fin v)) (p : Fin (n + 1) → Fin v),
        Function.Injective p ∧
        (∀ u, (Finset.univ.filter (fun j => G.Adj u j)).card + (if ∃ i, p i = u then 1 else 0) ≤ d) ∧
        ∀ S, f S ↔ ∃ (col : Fin v → Fin 3) (a : Fin 3),
          (∀ i j, G.Adj i j → col i ≠ col j) ∧ ∀ i ∈ S, col (p i) ≠ a) ↔
      PEqualNP.Outside.L_lib_3305.fitsRel n f v d := by
    intro f v d
    unfold PEqualNP.Outside.L_lib_3305.fitsRel
    constructor <;> rintro ⟨G, p, hinj, hdeg, hiff⟩ <;> refine ⟨G, p, hinj, ?_, hiff⟩
    · intro u
      have h2 := hdeg u
      have hc : (Finset.univ.filter (fun j => G.Adj u j)).card =
          (@Finset.filter (Fin v) (fun j => @Decidable.decide (G.Adj u j) (Classical.propDecidable _) = true)
            (fun j => instDecidableEqBool _ true) Finset.univ).card := by
        apply congrArg Finset.card; ext j; simp
      by_cases hp : ∃ i, p i = u
      · simp only [hp, ↓reduceIte] at h2 ⊢; rw [← hc]; exact h2
      · simp only [hp, ↓reduceIte] at h2 ⊢; rw [← hc]; exact h2
    · intro u
      have h2 := hdeg u
      have hc : (Finset.univ.filter (fun j => G.Adj u j)).card =
          (@Finset.filter (Fin v) (fun j => @Decidable.decide (G.Adj u j) (Classical.propDecidable _) = true)
            (fun j => instDecidableEqBool _ true) Finset.univ).card := by
        apply congrArg Finset.card; ext j; simp
      by_cases hp : ∃ i, p i = u
      · simp only [hp, ↓reduceIte] at h2 ⊢; rw [hc]; exact h2
      · simp only [hp, ↓reduceIte] at h2 ⊢; rw [hc]; exact h2
  have hsafe_eq : ∀ f : Finset (Fin (n + 1)) → Prop,
      (f ∅ ∧ ∀ i j : Fin n, H.Adj i j → ¬ f {Fin.last n, i.castSucc, j.castSucc}) ↔
      (f ∅ ∧ ∀ i j : Fin n, H.Adj i j → ¬ f (@insert (Fin (n + 1)) (Finset (Fin (n + 1)))
        (@Finset.instInsert _ (instDecidableEqFin (n + 1))) (Fin.last n)
        (@insert (Fin (n + 1)) (Finset (Fin (n + 1)))
          (@Finset.instInsert _ (instDecidableEqFin (n + 1))) i.castSucc {j.castSucc}))) := by
    intro f
    have htr : ∀ i j : Fin n,
        ({Fin.last n, i.castSucc, j.castSucc} : Finset (Fin (n + 1))) =
        @insert (Fin (n + 1)) (Finset (Fin (n + 1)))
          (@Finset.instInsert _ (instDecidableEqFin (n + 1))) (Fin.last n)
          (@insert (Fin (n + 1)) (Finset (Fin (n + 1)))
            (@Finset.instInsert _ (instDecidableEqFin (n + 1))) i.castSucc {j.castSucc}) := by
      intro i j
      ext x
      simp only [@Finset.mem_insert _ (fun a b => Classical.propDecidable (a = b)),
        @Finset.mem_insert _ (instDecidableEqFin (n + 1)), Finset.mem_singleton]
    constructor <;> rintro ⟨h0, h1⟩ <;> refine ⟨h0, fun i j hij => ?_⟩
    · rw [← htr i j]; exact h1 i j hij
    · rw [htr i j]; exact h1 i j hij
  have hlive_eq : (Finset.univ.filter (fun i : Fin n => ∃ j, H.Adj i j)).card =
      (PEqualNP.Outside.L_lib_3305.liveSet H).card := by
    unfold PEqualNP.Outside.L_lib_3305.liveSet
    congr 1; ext i; simp
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rintro ⟨f, v, d, hf, hs⟩
      exact hm.1.mp ⟨f, v, d, (hfits_eq f v d).mp hf, (hsafe_eq f).mp hs⟩
    · intro hno
      obtain ⟨f, v, d, hf, hs⟩ := hm.1.mpr hno
      exact ⟨f, v, d, (hfits_eq f v d).mpr hf, (hsafe_eq f).mpr hs⟩
  · intro f v d hf hs S hfS
    exact hm.2.1 f v d ((hfits_eq f v d).mp hf) ((hsafe_eq f).mp hs) S hfS
  · intro hno
    obtain ⟨⟨v, hv, hf, hs⟩, hckt⟩ := hm.2.2 hno
    refine ⟨⟨v, hv, (hfits_eq _ v 4).mpr hf, (hsafe_eq _).mpr hs⟩, ?_⟩
    intro hedge k
    have hk := hckt hedge k
    rw [hlive_eq]
    have hfun_eq :
        (fun x : Fin (n + 1) → Bool =>
          decide ((fun S : Finset (Fin (n + 1)) =>
            Fin.last n ∉ S ∨ ∀ i j : Fin n, (fun i j => ∃ w : H.Walk i j, Odd w.length) i j →
              ¬(i.castSucc ∈ S ∧ j.castSucc ∈ S))
            (Finset.univ.filter (fun i => x i = true)))) =
        (fun x : Fin (n + 1) → Bool =>
          @Decidable.decide (PEqualNP.Outside.L_lib_3305.closedSet H
            (@Finset.filter (Fin (n + 1)) (fun i => x i = true) (fun i => instDecidableEqBool (x i) true) Finset.univ))
            (Classical.propDecidable _)) := by
      funext x
      have hfilt : (Finset.univ.filter (fun i : Fin (n + 1) => x i = true)) =
          @Finset.filter (Fin (n + 1)) (fun i => x i = true) (fun i => instDecidableEqBool (x i) true) Finset.univ := by
        ext i; simp
      change @Decidable.decide (PEqualNP.Outside.L_lib_3305.closedSet H
          (Finset.univ.filter (fun i => x i = true))) (Classical.propDecidable _) = _
      rw [hfilt]
    rw [hfun_eq]
    exact hk
