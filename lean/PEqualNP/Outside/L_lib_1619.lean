import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1619

open scoped Classical

section Tree

variable {t : ℕ}

private def anc (par : Fin (t + 1) → Fin (t + 1)) (e f : Fin (t + 1)) : Prop :=
  ∃ m : ℕ, (par^[m]) e = f

private lemma par_le (par : Fin (t + 1) → Fin (t + 1)) (h0 : par 0 = 0)
    (hdec : ∀ e, e ≠ 0 → par e < e) (e : Fin (t + 1)) : par e ≤ e := by
  by_cases he : e = 0
  · subst he; rw [h0]
  · exact le_of_lt (hdec e he)

private lemma iter_le (par : Fin (t + 1) → Fin (t + 1)) (h0 : par 0 = 0)
    (hdec : ∀ e, e ≠ 0 → par e < e) : ∀ (m : ℕ) (e : Fin (t + 1)), (par^[m]) e ≤ e := by
  intro m
  induction m with
  | zero => intro e; exact le_rfl
  | succ m ih =>
    intro e
    rw [Function.iterate_succ_apply']
    exact le_trans (par_le par h0 hdec _) (ih e)

private lemma anc_le (par : Fin (t + 1) → Fin (t + 1)) (h0 : par 0 = 0)
    (hdec : ∀ e, e ≠ 0 → par e < e) {e f : Fin (t + 1)} (h : anc par e f) : f ≤ e := by
  rcases h with ⟨m, rfl⟩
  exact iter_le par h0 hdec m e

private lemma anc_refl (par : Fin (t + 1) → Fin (t + 1)) (e : Fin (t + 1)) : anc par e e :=
  ⟨0, rfl⟩

private lemma anc_trans (par : Fin (t + 1) → Fin (t + 1)) {a b c : Fin (t + 1)}
    (h1 : anc par a b) (h2 : anc par b c) : anc par a c := by
  rcases h1 with ⟨m1, rfl⟩
  rcases h2 with ⟨m2, rfl⟩
  exact ⟨m2 + m1, by rw [Function.iterate_add_apply]⟩

private lemma anc_zero (par : Fin (t + 1) → Fin (t + 1)) (h0 : par 0 = 0)
    (hdec : ∀ e, e ≠ 0 → par e < e) : ∀ e : Fin (t + 1), anc par e 0 := by
  have hstrong : ∀ k : ℕ, ∀ e : Fin (t + 1), e.val ≤ k → anc par e 0 := by
    intro k
    induction k with
    | zero =>
      intro e he
      have : e = 0 := Fin.ext (Nat.eq_zero_of_le_zero he)
      subst this; exact anc_refl par 0
    | succ k ih =>
      intro e he
      by_cases he0 : e = 0
      · subst he0; exact anc_refl par 0
      · have hlt := hdec e he0
        have hval : (par e).val ≤ k := by
          have : (par e).val < e.val := hlt
          omega
        rcases ih (par e) hval with ⟨m, hm⟩
        exact ⟨m + 1, by rw [Function.iterate_succ_apply, hm]⟩
  intro e
  exact hstrong e.val e le_rfl

private lemma anc_of_zero_eq_zero (par : Fin (t + 1) → Fin (t + 1)) (h0 : par 0 = 0)
    {f : Fin (t + 1)} (h : anc par 0 f) : f = 0 := by
  rcases h with ⟨m, hm⟩
  have hiter : ∀ k : ℕ, (par^[k]) 0 = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, h0]
  rw [hiter m] at hm
  exact hm.symm

private lemma anc_par_iff (par : Fin (t + 1) → Fin (t + 1)) {e f : Fin (t + 1)} (hne : e ≠ f) :
    anc par e f ↔ anc par (par e) f := by
  constructor
  · rintro ⟨m, hm⟩
    cases m with
    | zero => exact absurd hm hne
    | succ m' =>
      rw [Function.iterate_succ_apply] at hm
      exact ⟨m', hm⟩
  · rintro ⟨m, hm⟩
    exact ⟨m + 1, by rw [Function.iterate_succ_apply, hm]⟩

private lemma anc_total_of_anc (par : Fin (t + 1) → Fin (t + 1)) {x a b : Fin (t + 1)}
    (ha : anc par x a) (hb : anc par x b) : anc par a b ∨ anc par b a := by
  rcases ha with ⟨m1, rfl⟩
  rcases hb with ⟨m2, rfl⟩
  rcases le_total m1 m2 with h | h
  · left
    refine ⟨m2 - m1, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h]
  · right
    refine ⟨m1 - m2, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h]

private lemma exists_child_of_anc_ne (par : Fin (t + 1) → Fin (t + 1)) (h0 : par 0 = 0)
    {x e : Fin (t + 1)} (hanc : anc par x e) (hne : x ≠ e) :
    ∃ c : Fin (t + 1), c ≠ 0 ∧ par c = e ∧ anc par x c := by
  rcases hanc with ⟨m, hm⟩
  induction m with
  | zero => exact absurd hm hne
  | succ m ih =>
    by_cases hprev : (par^[m]) x = e
    · exact ih hprev
    · refine ⟨(par^[m]) x, ?_, ?_, ⟨m, rfl⟩⟩
      · intro hzero
        rw [Function.iterate_succ_apply', hzero, h0] at hm
        exact hprev (hzero.trans hm)
      · rw [Function.iterate_succ_apply'] at hm
        exact hm

private lemma children_anc_disjoint (par : Fin (t + 1) → Fin (t + 1)) (h0 : par 0 = 0)
    (hdec : ∀ e, e ≠ 0 → par e < e) {e c1 c2 x : Fin (t + 1)}
    (hc1_0 : c1 ≠ 0) (hc1_p : par c1 = e) (hc2_0 : c2 ≠ 0) (hc2_p : par c2 = e)
    (h1 : anc par x c1) (h2 : anc par x c2) : c1 = c2 := by
  by_contra hne
  rcases anc_total_of_anc par h1 h2 with h12 | h21
  · have hpe : anc par e c2 := hc1_p ▸ (anc_par_iff par hne).mp h12
    have hle : c2 ≤ e := anc_le par h0 hdec hpe
    have hlt : e < c2 := hc2_p ▸ hdec c2 hc2_0
    exact not_lt_of_ge hle hlt
  · have hpe : anc par e c1 := hc2_p ▸ (anc_par_iff par (Ne.symm hne)).mp h21
    have hle : c1 ≤ e := anc_le par h0 hdec hpe
    have hlt : e < c1 := hc1_p ▸ hdec c1 hc1_0
    exact not_lt_of_ge hle hlt

end Tree

section Definitions

variable {n t : ℕ}

private noncomputable def rowsFn (par : Fin (t + 1) → Fin (t + 1)) (home : Fin n → Fin (t + 1))
    (e : Fin (t + 1)) : Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n => ∃ m : ℕ, (par^[m]) (home j) = e)

private def wordFn (x : Fin n → Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.image (fun j => (j, x j))

private def massFn (W : Fin n → Fin n → ℕ) (π : Equiv.Perm (Fin n)) : ℕ :=
  ∏ j : Fin n, W j (π j)

private noncomputable def stateFn (par : Fin (t + 1) → Fin (t + 1)) (home : Fin n → Fin (t + 1))
    (e : Fin (t + 1)) (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  (rowsFn par home e).image (fun j => π j)

private def keptFn (par : Fin (t + 1) → Fin (t + 1)) (home : Fin n → Fin (t + 1))
    (S : Fin (t + 1) → Finset (Finset (Fin n))) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ e : Fin (t + 1), e ≠ 0 → stateFn par home e π ∈ S e

private noncomputable def pruneFn (W : Fin n → Fin n → ℕ) (par : Fin (t + 1) → Fin (t + 1))
    (home : Fin n → Fin (t + 1)) (S : Fin (t + 1) → Finset (Finset (Fin n)))
    (X : Finset (Fin n × Fin n)) : ℕ :=
  ∑ π : Equiv.Perm (Fin n),
    if wordFn (fun j => π j) = X ∧ keptFn par home S π then massFn W π else 0

private noncomputable def cutsFn (par : Fin (t + 1) → Fin (t + 1)) (home : Fin n → Fin (t + 1))
    (x : Fin n → Fin n) : ℕ :=
  (Finset.univ.filter (fun e : Fin (t + 1) =>
    e ≠ 0 ∧ ¬ Function.Injective x ∧
      Set.InjOn x (↑(rowsFn par home e) : Set (Fin n)) ∧
      Set.InjOn x (↑(rowsFn par home e) : Set (Fin n))ᶜ)).card

private def coverFn {v : ℕ} (G : SimpleGraph (Fin v)) (C : Finset (Fin v)) : Prop :=
  ∀ a b, G.Adj a b → a ∈ C ∨ b ∈ C

private def hostFn (par : Fin (t + 1) → Fin (t + 1)) (home : Fin n → Fin (t + 1))
    (h : Fin (t + 1) → ℕ) (clean : Bool) (F : Finset (Fin n × Fin n) → ℕ) : Prop :=
  ∃ (v K : ℕ) (G : SimpleGraph (Fin v)) (w : Fin v → ℕ)
    (p : Fin n × Fin n → Fin v) (I O : Finset (Fin v))
    (D A : Fin (t + 1) → Finset (Fin v)),
    Function.Injective p ∧ (∀ e z, p z ∉ D e) ∧ (∀ e, (D e).card ≤ h e) ∧
    (∀ e : Fin (t + 1), e ≠ 0 → (∀ j c, p (j, c) ∈ A e ↔ j ∈ rowsFn par home e) ∧
      ∀ a b, G.Adj a b → a ∉ D e → b ∉ D e → (a ∈ A e ↔ b ∈ A e)) ∧
    (clean = true → I = ∅ ∧ O = ∅ ∧ (∀ z, 0 < w z) ∧ (∀ z, w (p z) = 1) ∧
      ∀ e f, e ≠ f → Disjoint (D e) (D f)) ∧
    (∃ C, coverFn G C ∧ C.sum w = K) ∧ (∀ C, coverFn G C → K ≤ C.sum w) ∧
    ∀ X, F X = (Finset.univ.filter (fun C : Finset (Fin v) =>
      coverFn G C ∧ C.sum w = K ∧ I ⊆ C ∧ Disjoint C O ∧
      ∀ z, z ∈ X ↔ p z ∈ C)).card

private lemma wordFn_inj : Function.Injective (@wordFn n) := by
  intro x y h
  funext j
  have hm : (j, x j) ∈ wordFn y := by
    rw [← h]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  rcases Finset.mem_image.mp hm with ⟨j', _, hpair⟩
  have hj : j' = j := congrArg Prod.fst hpair
  subst hj
  exact (congrArg Prod.snd hpair).symm

private lemma mem_wordFn_iff (x : Fin n → Fin n) (j c : Fin n) :
    (j, c) ∈ wordFn x ↔ x j = c := by
  simp only [wordFn, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨j', rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨j, rfl, rfl⟩

end Definitions

section CutAnalysis

private lemma strict_majority_unique {α : Type*} [DecidableEq α] [Fintype α]
    (cnt : α → ℕ) {u1 u2 : α} (h1 : (∑ u : α, cnt u) < 2 * cnt u1)
    (h2 : (∑ u : α, cnt u) < 2 * cnt u2) : u1 = u2 := by
  by_contra hne
  have hsub : ({u1, u2} : Finset α) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset (f := cnt) hsub
  rw [Finset.sum_pair hne] at hle
  omega

private lemma cut_majority_bound {n t : ℕ}
    (par : Fin (t + 1) → Fin (t + 1)) (home : Fin n → Fin (t + 1))
    (h : Fin (t + 1) → ℕ) (F : Finset (Fin n × Fin n) → ℕ)
    (hhost : hostFn par home h false F) :
    ∃ S : Fin (t + 1) → Finset (Finset (Fin n)),
      (∀ e, (S e).card ≤ 2 ^ h e) ∧
      ∀ e : Fin (t + 1), e ≠ 0 →
        (∑ π : Equiv.Perm (Fin n),
          if stateFn par home e π ∉ S e then F (wordFn (fun j => π j)) else 0) ≤
        ∑ x : Fin n → Fin n,
          if ¬ Function.Injective x ∧
              Set.InjOn x (↑(rowsFn par home e) : Set (Fin n)) ∧
              Set.InjOn x (↑(rowsFn par home e) : Set (Fin n))ᶜ
          then F (wordFn x) else 0 := by
  classical
  rcases hhost with ⟨v, K, G, w, p, I, O, D, A, hp_inj, hp_notD, hD_card, hsep, _, hK_ex, hK_min, hF_eq⟩
  let GoodC : Finset (Fin v) → Prop := fun C =>
    coverFn G C ∧ C.sum w = K ∧ I ⊆ C ∧ Disjoint C O
  have hF_good : ∀ X, F X = (Finset.univ.filter (fun C : Finset (Fin v) =>
      GoodC C ∧ ∀ z, z ∈ X ↔ p z ∈ C)).card := by
    intro X; rw [hF_eq X]; apply congrArg Finset.card; ext C
    simp only [GoodC, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
  have hcut : ∀ e : Fin (t + 1), e ≠ 0 →
      ∃ Se : Finset (Finset (Fin n)), Se.card ≤ 2 ^ h e ∧
        (∑ π : Equiv.Perm (Fin n),
          if stateFn par home e π ∉ Se then F (wordFn (fun j => π j)) else 0) ≤
        ∑ x : Fin n → Fin n,
          if ¬ Function.Injective x ∧
              Set.InjOn x (↑(rowsFn par home e) : Set (Fin n)) ∧
              Set.InjOn x (↑(rowsFn par home e) : Set (Fin n))ᶜ
          then F (wordFn x) else 0 := by
    intro e he0
    rcases hsep e he0 with ⟨hpA, hGsep⟩
    let Rw := rowsFn par home e
    let SideL : Finset (Fin v) := A e \ D e
    let SideR : Finset (Fin v) := (Finset.univ \ A e) \ D e
    have hdisj_LD : Disjoint SideL (D e) := Finset.sdiff_disjoint
    have hdisj_RD : Disjoint SideR (D e) := Finset.sdiff_disjoint
    have hdisj_LR : Disjoint SideL SideR := by
      rw [Finset.disjoint_left]
      intro a h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2 (Finset.mem_sdiff.mp h1).1
    have hpart_univ : ∀ a : Fin v, a ∈ SideL ∨ a ∈ D e ∨ a ∈ SideR := by
      intro a
      by_cases haD : a ∈ D e
      · exact Or.inr (Or.inl haD)
      · by_cases haA : a ∈ A e
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨haA, haD⟩)
        · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haA⟩, haD⟩))
    have hC_split : ∀ C : Finset (Fin v),
        C = (C ∩ SideL) ∪ (C ∩ D e) ∪ (C ∩ SideR) := by
      intro C; ext a
      simp only [Finset.mem_union, Finset.mem_inter]
      rcases hpart_univ a with h1 | h2 | h3 <;> tauto
    have hC_sum_split : ∀ C : Finset (Fin v),
        C.sum w = (C ∩ SideL).sum w + (C ∩ D e).sum w + (C ∩ SideR).sum w := by
      intro C
      have hd1 : Disjoint (C ∩ SideL) (C ∩ D e) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_LD
      have hd2 : Disjoint ((C ∩ SideL) ∪ (C ∩ D e)) (C ∩ SideR) := by
        rw [Finset.disjoint_union_left]
        exact ⟨Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_LR,
          Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_RD.symm⟩
      conv_lhs => rw [hC_split C]
      rw [Finset.sum_union hd2, Finset.sum_union hd1]
    have hswap : ∀ C1 C2 : Finset (Fin v),
        GoodC C1 → GoodC C2 → C1 ∩ D e = C2 ∩ D e →
        GoodC ((C1 ∩ SideL) ∪ (C1 ∩ D e) ∪ (C2 ∩ SideR)) := by
      intro C1 C2 h1 h2 hD_eq
      let C12 := (C1 ∩ SideL) ∪ (C1 ∩ D e) ∪ (C2 ∩ SideR)
      let C21 := (C2 ∩ SideL) ∪ (C2 ∩ D e) ∪ (C1 ∩ SideR)
      have hcov_gen : ∀ X Y : Finset (Fin v), coverFn G X → coverFn G Y → X ∩ D e = Y ∩ D e →
          coverFn G ((X ∩ SideL) ∪ (X ∩ D e) ∪ (Y ∩ SideR)) := by
        intro X Y hX hY hXY a b hab
        by_cases haD : a ∈ D e
        · by_cases haX : a ∈ X
          · left; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨haX, haD⟩))
          · have haY : a ∉ Y := fun h => haX (Finset.mem_inter.mp (hXY ▸ Finset.mem_inter.mpr ⟨h, haD⟩)).1
            have hbX : b ∈ X := (hX a b hab).resolve_left haX
            have hbY : b ∈ Y := (hY a b hab).resolve_left haY
            right
            rcases hpart_univ b with hL | hD | hR
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hbX, hL⟩))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hbX, hD⟩))
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hbY, hR⟩)
        · by_cases hbD : b ∈ D e
          · by_cases hbX : b ∈ X
            · right; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hbX, hbD⟩))
            · have hbY : b ∉ Y := fun h => hbX (Finset.mem_inter.mp (hXY ▸ Finset.mem_inter.mpr ⟨h, hbD⟩)).1
              have haX : a ∈ X := (hX a b hab).resolve_right hbX
              have haY : a ∈ Y := (hY a b hab).resolve_right hbY
              left
              rcases hpart_univ a with hL | hD | hR
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨haX, hL⟩))
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨haX, hD⟩))
              · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨haY, hR⟩)
          · have hsame := hGsep a b hab haD hbD
            by_cases haA : a ∈ A e
            · have hbA : b ∈ A e := hsame.mp haA
              rcases hX a b hab with haX | hbX
              · left; exact Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_inter.mpr ⟨haX, Finset.mem_sdiff.mpr ⟨haA, haD⟩⟩))
              · right; exact Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_inter.mpr ⟨hbX, Finset.mem_sdiff.mpr ⟨hbA, hbD⟩⟩))
            · have hbA : b ∉ A e := fun h => haA (hsame.mpr h)
              rcases hY a b hab with haY | hbY
              · left; exact Finset.mem_union_right _
                  (Finset.mem_inter.mpr ⟨haY, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haA⟩, haD⟩⟩)
              · right; exact Finset.mem_union_right _
                  (Finset.mem_inter.mpr ⟨hbY, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hbA⟩, hbD⟩⟩)
      have hcov12 : coverFn G C12 := hcov_gen C1 C2 h1.1 h2.1 hD_eq
      have hcov21 : coverFn G C21 := hcov_gen C2 C1 h2.1 h1.1 hD_eq.symm
      have hsum12 : C12.sum w = (C1 ∩ SideL).sum w + (C1 ∩ D e).sum w + (C2 ∩ SideR).sum w := by
        have hd1 : Disjoint (C1 ∩ SideL) (C1 ∩ D e) :=
          Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_LD
        have hd2 : Disjoint ((C1 ∩ SideL) ∪ (C1 ∩ D e)) (C2 ∩ SideR) := by
          rw [Finset.disjoint_union_left]
          exact ⟨Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_LR,
            Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_RD.symm⟩
        dsimp only [C12]
        rw [Finset.sum_union hd2, Finset.sum_union hd1]
      have hsum21 : C21.sum w = (C2 ∩ SideL).sum w + (C2 ∩ D e).sum w + (C1 ∩ SideR).sum w := by
        have hd1 : Disjoint (C2 ∩ SideL) (C2 ∩ D e) :=
          Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_LD
        have hd2 : Disjoint ((C2 ∩ SideL) ∪ (C2 ∩ D e)) (C1 ∩ SideR) := by
          rw [Finset.disjoint_union_left]
          exact ⟨Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_LR,
            Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_RD.symm⟩
        dsimp only [C21]
        rw [Finset.sum_union hd2, Finset.sum_union hd1]
      have htot : C12.sum w + C21.sum w = K + K := by
        have hs1 := hC_sum_split C1
        have hs2 := hC_sum_split C2
        rw [h1.2.1] at hs1
        rw [h2.2.1] at hs2
        omega
      have hge12 : K ≤ C12.sum w := hK_min C12 hcov12
      have hge21 : K ≤ C21.sum w := hK_min C21 hcov21
      have heq12 : C12.sum w = K := by omega
      have hI12 : I ⊆ C12 := by
        intro a ha
        rcases hpart_univ a with hL | hD | hR
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h1.2.2.1 ha, hL⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h1.2.2.1 ha, hD⟩))
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h2.2.2.1 ha, hR⟩)
      have hO12 : Disjoint C12 O := by
        rw [Finset.disjoint_left]
        intro a ha haO
        simp only [C12, Finset.mem_union, Finset.mem_inter] at ha
        rcases ha with (⟨ha1, _⟩ | ⟨ha1, _⟩) | ⟨ha2, _⟩
        · exact Finset.disjoint_left.mp h1.2.2.2 ha1 haO
        · exact Finset.disjoint_left.mp h1.2.2.2 ha1 haO
        · exact Finset.disjoint_left.mp h2.2.2.2 ha2 haO
      exact ⟨hcov12, heq12, hI12, hO12⟩
    let Gσ (σ : Finset (Fin v)) : Finset (Finset (Fin v)) :=
      Finset.univ.filter (fun C => GoodC C ∧ C ∩ D e = σ)
    let Lσ (σ : Finset (Fin v)) : Finset (Finset (Fin v)) := (Gσ σ).image (fun C => C ∩ SideL)
    let Rσ (σ : Finset (Fin v)) : Finset (Finset (Fin v)) := (Gσ σ).image (fun C => C ∩ SideR)
    let matchesL (CL : Finset (Fin v)) (U : Finset (Fin n)) : Prop :=
      ∃ f : Fin n → Fin n, Set.InjOn f (↑Rw : Set (Fin n)) ∧ Rw.image f = U ∧
        ∀ j ∈ Rw, ∀ c : Fin n, p (j, c) ∈ CL ↔ f j = c
    let matchesR (CR : Finset (Fin v)) (V : Finset (Fin n)) : Prop :=
      ∃ g : Fin n → Fin n, Set.InjOn g (↑Rw : Set (Fin n))ᶜ ∧ Rwᶜ.image g = V ∧
        ∀ j ∉ Rw, ∀ c : Fin n, p (j, c) ∈ CR ↔ g j = c
    have hL_uniq : ∀ CL U1 U2, matchesL CL U1 → matchesL CL U2 → U1 = U2 := by
      rintro CL U1 U2 ⟨f1, _, rfl, hf1⟩ ⟨f2, _, rfl, hf2⟩
      apply Finset.image_congr
      intro j hj
      exact (hf1 j hj (f2 j)).mp ((hf2 j hj (f2 j)).mpr rfl)
    have hR_uniq : ∀ CR V1 V2, matchesR CR V1 → matchesR CR V2 → V1 = V2 := by
      rintro CR V1 V2 ⟨g1, _, rfl, hg1⟩ ⟨g2, _, rfl, hg2⟩
      apply Finset.image_congr
      intro j hj
      have hj' : j ∉ Rw := Finset.mem_compl.mp hj
      exact (hg1 j hj' (g2 j)).mp ((hg2 j hj' (g2 j)).mpr rfl)
    let Lcnt (σ : Finset (Fin v)) (U : Finset (Fin n)) : ℕ :=
      ((Lσ σ).filter (fun CL => matchesL CL U)).card
    let Rcnt (σ : Finset (Fin v)) (V : Finset (Fin n)) : ℕ :=
      ((Rσ σ).filter (fun CR => matchesR CR V)).card
    let Se : Finset (Finset (Fin n)) := Finset.univ.filter (fun U : Finset (Fin n) =>
      ∃ σ ∈ (D e).powerset, (∑ U' : Finset (Fin n), Lcnt σ U') < 2 * Lcnt σ U)
    have hSe_card : Se.card ≤ 2 ^ h e := by
      let f_pick : Finset (Fin n) → Finset (Fin v) := fun U =>
        if hU : ∃ σ ∈ (D e).powerset, (∑ U' : Finset (Fin n), Lcnt σ U') < 2 * Lcnt σ U
        then Classical.choose hU else ∅
      have hinj : Set.InjOn f_pick Se := by
        intro U1 h1 U2 h2 heq
        have hU1 := (Finset.mem_filter.mp h1).2
        have hU2 := (Finset.mem_filter.mp h2).2
        simp only [f_pick, hU1, hU2, ↓reduceDIte] at heq
        have hs1 := (Classical.choose_spec hU1).2
        have hs2 := (Classical.choose_spec hU2).2
        rw [heq] at hs1
        exact strict_majority_unique (Lcnt (Classical.choose hU2)) hs1 hs2
      have hmaps : Se.image f_pick ⊆ (D e).powerset := by
        intro σ hσ
        rcases Finset.mem_image.mp hσ with ⟨U, hU, rfl⟩
        have hU' := (Finset.mem_filter.mp hU).2
        simp only [f_pick, hU', ↓reduceDIte]
        exact (Classical.choose_spec hU').1
      calc Se.card = (Se.image f_pick).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (D e).powerset.card := Finset.card_le_card hmaps
        _ = 2 ^ (D e).card := Finset.card_powerset _
        _ ≤ 2 ^ h e := Nat.pow_le_pow_right (by omega) (hD_card e)
    have hpair_prod : ∀ (σ : Finset (Fin v)) (U V : Finset (Fin n)),
        σ ∈ (D e).powerset →
        ((Gσ σ).filter (fun C => matchesL (C ∩ SideL) U ∧ matchesR (C ∩ SideR) V)).card =
        Lcnt σ U * Rcnt σ V := by
      intro σ U V _
      rw [← Finset.card_product]
      apply Finset.card_bij (fun C _ => (C ∩ SideL, C ∩ SideR))
      · intro C hC
        rcases Finset.mem_filter.mp hC with ⟨hCG, hL, hR⟩
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hCG, hL⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hCG, hR⟩⟩
      · intro C1 hC1 C2 hC2 heq
        have hD1 : C1 ∩ D e = σ := (Finset.mem_filter.mp (Finset.mem_filter.mp hC1).1).2.2
        have hD2 : C2 ∩ D e = σ := (Finset.mem_filter.mp (Finset.mem_filter.mp hC2).1).2.2
        have hL : C1 ∩ SideL = C2 ∩ SideL := congrArg Prod.fst heq
        have hR : C1 ∩ SideR = C2 ∩ SideR := congrArg Prod.snd heq
        rw [hC_split C1, hC_split C2, hL, hR, hD1, hD2]
      · rintro ⟨CL, CR⟩ hpair
        rcases Finset.mem_product.mp hpair with ⟨hCL, hCR⟩
        rcases Finset.mem_filter.mp hCL with ⟨hCL_im, hLm⟩
        rcases Finset.mem_filter.mp hCR with ⟨hCR_im, hRm⟩
        rcases Finset.mem_image.mp hCL_im with ⟨C1, hC1, rfl⟩
        rcases Finset.mem_image.mp hCR_im with ⟨C2, hC2, rfl⟩
        rcases Finset.mem_filter.mp hC1 with ⟨_, hG1, hD1⟩
        rcases Finset.mem_filter.mp hC2 with ⟨_, hG2, hD2⟩
        let C12 := (C1 ∩ SideL) ∪ (C1 ∩ D e) ∪ (C2 ∩ SideR)
        have hC12_L : C12 ∩ SideL = C1 ∩ SideL := by
          ext a; simp only [C12, Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨(⟨h1, h2⟩ | ⟨_, h2⟩) | ⟨_, h2⟩, hL⟩
            · exact ⟨h1, h2⟩
            · exact False.elim (Finset.disjoint_left.mp hdisj_LD hL h2)
            · exact False.elim (Finset.disjoint_left.mp hdisj_LR hL h2)
          · rintro ⟨h1, h2⟩; exact ⟨Or.inl (Or.inl ⟨h1, h2⟩), h2⟩
        have hC12_D : C12 ∩ D e = σ := by
          rw [← hD1]
          ext a; simp only [C12, Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨(⟨_, h2⟩ | ⟨h1, h2⟩) | ⟨_, h2⟩, hD⟩
            · exact False.elim (Finset.disjoint_left.mp hdisj_LD h2 hD)
            · exact ⟨h1, h2⟩
            · exact False.elim (Finset.disjoint_left.mp hdisj_RD h2 hD)
          · rintro ⟨h1, h2⟩; exact ⟨Or.inl (Or.inr ⟨h1, h2⟩), h2⟩
        have hC12_R : C12 ∩ SideR = C2 ∩ SideR := by
          ext a; simp only [C12, Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨(⟨_, h2⟩ | ⟨_, h2⟩) | ⟨h1, h2⟩, hR⟩
            · exact False.elim (Finset.disjoint_left.mp hdisj_LR h2 hR)
            · exact False.elim (Finset.disjoint_left.mp hdisj_RD hR h2)
            · exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨Or.inr ⟨h1, h2⟩, h2⟩
        have hG12 : GoodC C12 := hswap C1 C2 hG1 hG2 (hD1.trans hD2.symm)
        refine ⟨C12, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG12, hC12_D⟩,
          hC12_L.symm ▸ hLm, hC12_R.symm ▸ hRm⟩, Prod.ext hC12_L hC12_R⟩
    have hC_word_iff : ∀ (C : Finset (Fin v)) (x : Fin n → Fin n),
        (∀ z, z ∈ wordFn x ↔ p z ∈ C) ↔
        (∀ j ∈ Rw, ∀ c, p (j, c) ∈ C ∩ SideL ↔ x j = c) ∧
        (∀ j ∉ Rw, ∀ c, p (j, c) ∈ C ∩ SideR ↔ x j = c) := by
      intro C x
      constructor
      · intro hC
        constructor
        · intro j hj c
          have hpL : p (j, c) ∈ SideL := Finset.mem_sdiff.mpr ⟨(hpA j c).mpr hj, hp_notD e (j, c)⟩
          simp only [Finset.mem_inter, hpL, and_true, ← hC, mem_wordFn_iff]
        · intro j hj c
          have hpR : p (j, c) ∈ SideR := Finset.mem_sdiff.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hj ((hpA j c).mp h)⟩, hp_notD e (j, c)⟩
          simp only [Finset.mem_inter, hpR, and_true, ← hC, mem_wordFn_iff]
      · rintro ⟨hL, hR⟩ ⟨j, c⟩
        rw [mem_wordFn_iff]
        by_cases hj : j ∈ Rw
        · have hpL : p (j, c) ∈ SideL := Finset.mem_sdiff.mpr ⟨(hpA j c).mpr hj, hp_notD e (j, c)⟩
          have := hL j hj c
          simp only [Finset.mem_inter, hpL, and_true] at this
          exact this.symm
        · have hpR : p (j, c) ∈ SideR := Finset.mem_sdiff.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hj ((hpA j c).mp h)⟩, hp_notD e (j, c)⟩
          have := hR j hj c
          simp only [Finset.mem_inter, hpR, and_true] at this
          exact this.symm
    have hperm_fiber : ∀ U : Finset (Fin n),
        (∑ π : Equiv.Perm (Fin n), if stateFn par home e π = U then F (wordFn (fun j => π j)) else 0) =
        ∑ σ ∈ (D e).powerset, Lcnt σ U * Rcnt σ Uᶜ := by
      intro U
      let S_perm : Finset (Finset (Fin v)) := Finset.univ.filter (fun C =>
        GoodC C ∧ ∃ π : Equiv.Perm (Fin n), stateFn par home e π = U ∧ ∀ z, z ∈ wordFn (fun j => π j) ↔ p z ∈ C)
      have hLHS : (∑ π : Equiv.Perm (Fin n), if stateFn par home e π = U then F (wordFn (fun j => π j)) else 0) =
          S_perm.card := by
        have hfilt : (∑ π : Equiv.Perm (Fin n), if stateFn par home e π = U then F (wordFn (fun j => π j)) else 0) =
            ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => stateFn par home e π = U),
              (S_perm.filter (fun C => ∀ z, z ∈ wordFn (fun j => π j) ↔ p z ∈ C)).card := by
          rw [← Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro π hπ
          have hst := (Finset.mem_filter.mp hπ).2
          rw [hF_good]
          congr 1; ext C
          simp only [S_perm, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨hG, hw⟩ => ⟨⟨hG, ⟨π, hst, hw⟩⟩, hw⟩, fun ⟨⟨hG, _⟩, hw⟩ => ⟨hG, hw⟩⟩
        rw [hfilt]
        have hpart : ∀ C ∈ S_perm, ∃! π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => stateFn par home e π = U),
            ∀ z, z ∈ wordFn (fun j => π j) ↔ p z ∈ C := by
          intro C hC
          rcases (Finset.mem_filter.mp hC).2.2 with ⟨π, hst, hw⟩
          refine ⟨π, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst⟩, hw⟩, ?_⟩
          rintro π' ⟨_, hw'⟩
          have hweq : wordFn (fun j => π' j) = wordFn (fun j => π j) := by
            ext z; exact (hw' z).trans (hw z).symm
          exact Equiv.ext (congrFun (wordFn_inj hweq))
        symm
        rw [Finset.card_eq_sum_ones]
        have hbi : ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => stateFn par home e π = U),
              (S_perm.filter (fun C => ∀ z, z ∈ wordFn (fun j => π j) ↔ p z ∈ C)).card =
            ∑ C ∈ S_perm, ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => stateFn par home e π = U),
              if ∀ z, z ∈ wordFn (fun j => π j) ↔ p z ∈ C then 1 else 0 := by
          simp only [Finset.card_filter]
          exact Finset.sum_comm
        rw [hbi]
        apply Finset.sum_congr rfl
        intro C hC
        rcases hpart C hC with ⟨π, ⟨hπmem, hπw⟩, huniq⟩
        rw [Finset.sum_eq_single π]
        · simp [hπw]
        · intro π' hπ' hne
          have : ¬ (∀ z, z ∈ wordFn (fun j => π' j) ↔ p z ∈ C) := fun h => hne (huniq π' ⟨hπ', h⟩)
          rw [if_neg this]
        · intro hnot; exact absurd hπmem hnot
      have hS_eq : S_perm = Finset.univ.filter (fun C =>
          GoodC C ∧ matchesL (C ∩ SideL) U ∧ matchesR (C ∩ SideR) Uᶜ) := by
        ext C
        simp only [S_perm, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hG, π, hst, hw⟩
          rcases (hC_word_iff C (fun j => π j)).mp hw with ⟨hL, hR⟩
          refine ⟨hG, ⟨fun j => π j, π.injective.injOn, hst, hL⟩,
            ⟨fun j => π j, π.injective.injOn, ?_, hR⟩⟩
          ext c
          simp only [Finset.mem_image, Finset.mem_compl, ← hst, stateFn, Rw]
          constructor
          · rintro ⟨j, hj, rfl⟩ ⟨j', hj', heq⟩
            exact hj ((π.injective heq) ▸ hj')
          · intro hc
            refine ⟨π.symm c, ?_, π.apply_symm_apply c⟩
            intro hmem
            exact hc ⟨π.symm c, hmem, π.apply_symm_apply c⟩
        · rintro ⟨hG, ⟨f, hf_inj, hf_im, hf_m⟩, ⟨g, hg_inj, hg_im, hg_m⟩⟩
          let x : Fin n → Fin n := fun j => if j ∈ Rw then f j else g j
          have hx_inj : Function.Injective x := by
            intro j1 j2 heq
            by_cases h1 : j1 ∈ Rw <;> by_cases h2 : j2 ∈ Rw
            · simp only [x, h1, h2, ↓reduceIte] at heq
              exact hf_inj h1 h2 heq
            · exfalso
              simp only [x, h1, h2, ↓reduceIte] at heq
              have hm1 : f j1 ∈ U := hf_im ▸ Finset.mem_image_of_mem f h1
              have hm2 : g j2 ∈ Uᶜ := hg_im ▸ Finset.mem_image_of_mem g (Finset.mem_compl.mpr h2)
              rw [heq] at hm1
              exact (Finset.mem_compl.mp hm2) hm1
            · exfalso
              simp only [x, h1, h2, ↓reduceIte] at heq
              have hm1 : g j1 ∈ Uᶜ := hg_im ▸ Finset.mem_image_of_mem g (Finset.mem_compl.mpr h1)
              have hm2 : f j2 ∈ U := hf_im ▸ Finset.mem_image_of_mem f h2
              rw [← heq] at hm2
              exact (Finset.mem_compl.mp hm1) hm2
            · simp only [x, h1, h2, ↓reduceIte] at heq
              exact hg_inj (by simpa using h1) (by simpa using h2) heq
          let π : Equiv.Perm (Fin n) := Equiv.ofBijective x ⟨hx_inj, Finite.injective_iff_surjective.mp hx_inj⟩
          refine ⟨hG, π, ?_, ?_⟩
          · rw [← hf_im]
            apply Finset.image_congr
            intro j hj
            change j ∈ Rw at hj
            change x j = f j
            simp [x, hj]
          · rw [hC_word_iff]
            have hπ_eq : ∀ j, π j = x j := fun _ => rfl
            refine ⟨fun j hj c => ?_, fun j hj c => ?_⟩
            · simpa [hπ_eq, x, hj] using hf_m j hj c
            · simpa [hπ_eq, x, hj] using hg_m j hj c
      rw [hLHS, hS_eq]
      have hmaps : ∀ C ∈ Finset.univ.filter (fun C => GoodC C ∧ matchesL (C ∩ SideL) U ∧ matchesR (C ∩ SideR) Uᶜ),
          C ∩ D e ∈ (D e).powerset := fun C _ => Finset.mem_powerset.mpr Finset.inter_subset_right
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
      apply Finset.sum_congr rfl
      intro σ hσ
      rw [← hpair_prod σ U Uᶜ hσ, Finset.card_eq_sum_ones]
      congr 1; ext C
      simp only [Gσ, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨hG, hL, hR⟩, hD⟩ => ⟨⟨hG, hD⟩, hL, hR⟩,
        fun ⟨⟨hG, hD⟩, hL, hR⟩ => ⟨⟨hG, hL, hR⟩, hD⟩⟩
    have hspill_eq :
        (∑ x : Fin n → Fin n,
          if ¬ Function.Injective x ∧
              Set.InjOn x (↑Rw : Set (Fin n)) ∧
              Set.InjOn x (↑Rw : Set (Fin n))ᶜ
          then F (wordFn x) else 0) =
        ∑ σ ∈ (D e).powerset, ∑ U : Finset (Fin n), ∑ V : Finset (Fin n),
          if V ≠ Uᶜ then Lcnt σ U * Rcnt σ V else 0 := by
      let S_bad : Finset (Finset (Fin v)) := Finset.univ.filter (fun C =>
        GoodC C ∧ ∃ x : Fin n → Fin n,
          (¬ Function.Injective x ∧ Set.InjOn x (↑Rw : Set (Fin n)) ∧ Set.InjOn x (↑Rw : Set (Fin n))ᶜ) ∧
          ∀ z, z ∈ wordFn x ↔ p z ∈ C)
      have hLHS : (∑ x : Fin n → Fin n,
          if ¬ Function.Injective x ∧ Set.InjOn x (↑Rw : Set (Fin n)) ∧ Set.InjOn x (↑Rw : Set (Fin n))ᶜ
          then F (wordFn x) else 0) = S_bad.card := by
        let BadX := Finset.univ.filter (fun x : Fin n → Fin n =>
          ¬ Function.Injective x ∧ Set.InjOn x (↑Rw : Set (Fin n)) ∧ Set.InjOn x (↑Rw : Set (Fin n))ᶜ)
        have hfilt : (∑ x : Fin n → Fin n,
            if ¬ Function.Injective x ∧ Set.InjOn x (↑Rw : Set (Fin n)) ∧ Set.InjOn x (↑Rw : Set (Fin n))ᶜ
            then F (wordFn x) else 0) =
            ∑ x ∈ BadX, (S_bad.filter (fun C => ∀ z, z ∈ wordFn x ↔ p z ∈ C)).card := by
          rw [← Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro x hx
          have hxb := (Finset.mem_filter.mp hx).2
          rw [hF_good]
          congr 1; ext C
          simp only [S_bad, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨hG, hw⟩ => ⟨⟨hG, ⟨x, hxb, hw⟩⟩, hw⟩, fun ⟨⟨hG, _⟩, hw⟩ => ⟨hG, hw⟩⟩
        rw [hfilt]
        have hpart : ∀ C ∈ S_bad, ∃! x ∈ BadX, ∀ z, z ∈ wordFn x ↔ p z ∈ C := by
          intro C hC
          rcases (Finset.mem_filter.mp hC).2.2 with ⟨x, hxb, hw⟩
          refine ⟨x, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxb⟩, hw⟩, ?_⟩
          rintro x' ⟨_, hw'⟩
          have hweq : wordFn x' = wordFn x := by ext z; exact (hw' z).trans (hw z).symm
          exact wordFn_inj hweq
        symm
        rw [Finset.card_eq_sum_ones]
        have hbi : ∑ x ∈ BadX, (S_bad.filter (fun C => ∀ z, z ∈ wordFn x ↔ p z ∈ C)).card =
            ∑ C ∈ S_bad, ∑ x ∈ BadX, if ∀ z, z ∈ wordFn x ↔ p z ∈ C then 1 else 0 := by
          simp only [Finset.card_filter]
          exact Finset.sum_comm
        rw [hbi]
        apply Finset.sum_congr rfl
        intro C hC
        rcases hpart C hC with ⟨x, ⟨hxmem, hxw⟩, huniq⟩
        rw [Finset.sum_eq_single x]
        · simp [hxw]
        · intro x' hx' hne
          have : ¬ (∀ z, z ∈ wordFn x' ↔ p z ∈ C) := fun h => hne (huniq x' ⟨hx', h⟩)
          rw [if_neg this]
        · intro hnot; exact absurd hxmem hnot
      have hS_eq : S_bad = Finset.univ.filter (fun C =>
          GoodC C ∧ ∃ U V : Finset (Fin n), V ≠ Uᶜ ∧ matchesL (C ∩ SideL) U ∧ matchesR (C ∩ SideR) V) := by
        ext C
        simp only [S_bad, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hG, x, ⟨hninj, hinjL, hinjR⟩, hw⟩
          rcases (hC_word_iff C x).mp hw with ⟨hL, hR⟩
          refine ⟨hG, Rw.image x, Rwᶜ.image x, ?_, ⟨x, hinjL, rfl, hL⟩, ⟨x, hinjR, rfl, hR⟩⟩
          intro hcompl
          apply hninj
          intro j1 j2 heq
          by_cases h1 : j1 ∈ Rw <;> by_cases h2 : j2 ∈ Rw
          · exact hinjL h1 h2 heq
          · exfalso
            have hm1 : x j1 ∈ Rw.image x := Finset.mem_image_of_mem x h1
            have hm2 : x j2 ∈ (Rw.image x)ᶜ := hcompl ▸ Finset.mem_image_of_mem x (Finset.mem_compl.mpr h2)
            rw [heq] at hm1
            exact (Finset.mem_compl.mp hm2) hm1
          · exfalso
            have hm1 : x j1 ∈ (Rw.image x)ᶜ := hcompl ▸ Finset.mem_image_of_mem x (Finset.mem_compl.mpr h1)
            have hm2 : x j2 ∈ Rw.image x := Finset.mem_image_of_mem x h2
            rw [← heq] at hm2
            exact (Finset.mem_compl.mp hm1) hm2
          · exact hinjR (by simpa using h1) (by simpa using h2) heq
        · rintro ⟨hG, U, V, hne, ⟨f, hf_inj, hf_im, hf_m⟩, ⟨g, hg_inj, hg_im, hg_m⟩⟩
          let x : Fin n → Fin n := fun j => if j ∈ Rw then f j else g j
          have hinjL : Set.InjOn x (↑Rw : Set (Fin n)) := by
            intro j1 h1 j2 h2 heq
            have h1' : j1 ∈ Rw := h1
            have h2' : j2 ∈ Rw := h2
            simp only [x, h1', h2', ↓reduceIte] at heq
            exact hf_inj h1 h2 heq
          have hinjR : Set.InjOn x (↑Rw : Set (Fin n))ᶜ := by
            intro j1 h1 j2 h2 heq
            have h1' : j1 ∉ Rw := h1
            have h2' : j2 ∉ Rw := h2
            simp only [x, h1', h2', ↓reduceIte] at heq
            exact hg_inj h1 h2 heq
          have hninj : ¬ Function.Injective x := by
            intro hinj
            apply hne
            have hcardU : U.card = Rw.card := by
              rw [← hf_im]; exact Finset.card_image_of_injOn hf_inj
            have hcardV : V.card = Rwᶜ.card := by
              rw [← hg_im]
              apply Finset.card_image_of_injOn
              intro j1 h1 j2 h2 heq
              exact hg_inj (by simpa using Finset.mem_compl.mp h1) (by simpa using Finset.mem_compl.mp h2) heq
            have hdisjUV : Disjoint U V := by
              rw [Finset.disjoint_left]
              intro c hcU hcV
              rw [← hf_im] at hcU; rw [← hg_im] at hcV
              rcases Finset.mem_image.mp hcU with ⟨j1, hj1, rfl⟩
              rcases Finset.mem_image.mp hcV with ⟨j2, hj2, heq⟩
              have hj2' : j2 ∉ Rw := Finset.mem_compl.mp hj2
              have hxe : x j1 = x j2 := by simp [x, hj1, hj2', heq]
              exact hj2' (hinj hxe ▸ hj1)
            have hsub : V ⊆ Uᶜ := Finset.subset_compl_iff_disjoint_left.mpr hdisjUV
            have hcard_eq : V.card = Uᶜ.card := by
              rw [hcardV, Finset.card_compl, Finset.card_compl, hcardU]
            exact Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
          refine ⟨hG, x, ⟨hninj, hinjL, hinjR⟩, ?_⟩
          rw [hC_word_iff]
          exact ⟨fun j hj c => by simpa [x, hj] using hf_m j hj c,
            fun j hj c => by simpa [x, hj] using hg_m j hj c⟩
      rw [hLHS, hS_eq]
      have hmaps : ∀ C ∈ Finset.univ.filter (fun C => GoodC C ∧ ∃ U V, V ≠ Uᶜ ∧
          matchesL (C ∩ SideL) U ∧ matchesR (C ∩ SideR) V), C ∩ D e ∈ (D e).powerset :=
        fun C _ => Finset.mem_powerset.mpr Finset.inter_subset_right
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
      apply Finset.sum_congr rfl
      intro σ hσ
      have hfib_sum : (∑ C ∈ (Finset.univ.filter (fun C => GoodC C ∧ ∃ U V, V ≠ Uᶜ ∧
            matchesL (C ∩ SideL) U ∧ matchesR (C ∩ SideR) V)).filter (fun C => C ∩ D e = σ), 1) =
          ∑ U : Finset (Fin n), ∑ V : Finset (Fin n),
            if V ≠ Uᶜ then ((Gσ σ).filter (fun C => matchesL (C ∩ SideL) U ∧ matchesR (C ∩ SideR) V)).card else 0 := by
        let F_bad := (Finset.univ.filter (fun C => GoodC C ∧ ∃ U V, V ≠ Uᶜ ∧
          matchesL (C ∩ SideL) U ∧ matchesR (C ∩ SideR) V)).filter (fun C => C ∩ D e = σ)
        have hrew : (∑ U : Finset (Fin n), ∑ V : Finset (Fin n),
            if V ≠ Uᶜ then ((Gσ σ).filter (fun C => matchesL (C ∩ SideL) U ∧ matchesR (C ∩ SideR) V)).card else 0) =
            ∑ C ∈ F_bad, ∑ U : Finset (Fin n), ∑ V : Finset (Fin n),
              if V ≠ Uᶜ ∧ matchesL (C ∩ SideL) U ∧ matchesR (C ∩ SideR) V then 1 else 0 := by
          have h1 : ∀ U V : Finset (Fin n),
              (if V ≠ Uᶜ then ((Gσ σ).filter (fun C => matchesL (C ∩ SideL) U ∧ matchesR (C ∩ SideR) V)).card else 0) =
              ∑ C ∈ F_bad, if V ≠ Uᶜ ∧ matchesL (C ∩ SideL) U ∧ matchesR (C ∩ SideR) V then 1 else 0 := by
            intro U V
            by_cases hne : V ≠ Uᶜ
            · rw [if_pos hne]
              simp only [hne, true_and, Finset.sum_boole, Nat.cast_id]
              apply congrArg Finset.card; ext C
              simp only [F_bad, Gσ, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨⟨hG, hD⟩, hL, hR⟩; exact ⟨⟨⟨hG, ⟨U, V, hne, hL, hR⟩⟩, hD⟩, hne, hL, hR⟩
              · rintro ⟨⟨⟨hG, _⟩, hD⟩, _, hL, hR⟩; exact ⟨⟨hG, hD⟩, hL, hR⟩
            · simp [hne]
          simp_rw [h1]
          trans (∑ U : Finset (Fin n), ∑ C ∈ F_bad, ∑ V : Finset (Fin n),
            if V ≠ Uᶜ ∧ matchesL (C ∩ SideL) U ∧ matchesR (C ∩ SideR) V then 1 else 0)
          · apply Finset.sum_congr rfl; intro U _; exact Finset.sum_comm
          · exact Finset.sum_comm
        rw [hrew]
        apply Finset.sum_congr rfl
        intro C hC
        rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).2.2 with ⟨U0, V0, hne0, hL0, hR0⟩
        symm
        rw [Finset.sum_eq_single U0]
        · rw [Finset.sum_eq_single V0]
          · simp [hne0, hL0, hR0]
          · intro V _ hVne
            have : ¬ matchesR (C ∩ SideR) V := fun hR => hVne (hR_uniq _ _ _ hR hR0)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ V0) h
        · intro U _ hUne
          apply Finset.sum_eq_zero
          intro V _
          have : ¬ matchesL (C ∩ SideL) U := fun hL => hUne (hL_uniq _ _ _ hL hL0)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ U0) h
      rw [hfib_sum]
      apply Finset.sum_congr rfl; intro U _
      apply Finset.sum_congr rfl; intro V _
      split_ifs
      · exact hpair_prod σ U V hσ
      · rfl
    refine ⟨Se, hSe_card, ?_⟩
    have hLHS_split :
        (∑ π : Equiv.Perm (Fin n), if stateFn par home e π ∉ Se then F (wordFn (fun j => π j)) else 0) =
        ∑ U : Finset (Fin n), if U ∉ Se then ∑ σ ∈ (D e).powerset, Lcnt σ U * Rcnt σ Uᶜ else 0 := by
      have h1 : (∑ π : Equiv.Perm (Fin n), if stateFn par home e π ∉ Se then F (wordFn (fun j => π j)) else 0) =
          ∑ U : Finset (Fin n), if U ∉ Se then
            ∑ π : Equiv.Perm (Fin n), if stateFn par home e π = U then F (wordFn (fun j => π j)) else 0
          else 0 := by
        rw [← Finset.sum_filter,
          ← Finset.sum_fiberwise_of_maps_to (g := stateFn par home e) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        apply Finset.sum_congr rfl
        intro U _
        by_cases hU : U ∉ Se
        · simp only [hU, ↓reduceIte, ← Finset.sum_filter]
          congr 1; ext π
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨_, heq⟩ => heq, fun heq => ⟨heq.symm ▸ hU, heq⟩⟩
        · simp only [hU, ↓reduceIte]
          apply Finset.sum_eq_zero
          intro π hπ
          rcases Finset.mem_filter.mp hπ with ⟨hπ1, heq⟩
          have hπ2 := (Finset.mem_filter.mp hπ1).2
          rw [heq] at hπ2
          exact absurd hπ2 hU
      rw [h1]
      apply Finset.sum_congr rfl; intro U _
      by_cases hU : U ∉ Se
      · simp only [hU, ↓reduceIte]; exact hperm_fiber U
      · simp only [hU, ↓reduceIte]
    rw [hLHS_split, hspill_eq]
    have hswap_sum : (∑ U : Finset (Fin n), if U ∉ Se then ∑ σ ∈ (D e).powerset, Lcnt σ U * Rcnt σ Uᶜ else 0) =
        ∑ σ ∈ (D e).powerset, ∑ U : Finset (Fin n), if U ∉ Se then Lcnt σ U * Rcnt σ Uᶜ else 0 := by
      trans (∑ U : Finset (Fin n), ∑ σ ∈ (D e).powerset, if U ∉ Se then Lcnt σ U * Rcnt σ Uᶜ else 0)
      · apply Finset.sum_congr rfl; intro U _
        by_cases hU : U ∉ Se <;> simp [hU]
      · exact Finset.sum_comm
    rw [hswap_sum]
    apply Finset.sum_le_sum
    intro σ hσ
    have hpt : ∀ U : Finset (Fin n),
        (if U ∉ Se then Lcnt σ U * Rcnt σ Uᶜ else 0) ≤
        ∑ U' : Finset (Fin n), if Uᶜ ≠ U'ᶜ then Lcnt σ U' * Rcnt σ Uᶜ else 0 := by
      intro U
      by_cases hU : U ∉ Se
      · simp only [hU, ↓reduceIte]
        have hnot_maj : 2 * Lcnt σ U ≤ ∑ U' : Finset (Fin n), Lcnt σ U' := by
          by_contra hlt
          push Not at hlt
          exact hU (Finset.mem_filter.mpr ⟨Finset.mem_univ U, ⟨σ, hσ, hlt⟩⟩)
        have hsum_split : (∑ U' : Finset (Fin n), Lcnt σ U') =
            Lcnt σ U + ∑ U' : Finset (Fin n), if U' ≠ U then Lcnt σ U' else 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ U)]
          congr 1
          rw [← Finset.sum_filter]
          congr 1; ext U'; simp [Finset.mem_erase]
        have hle_others : Lcnt σ U ≤ ∑ U' : Finset (Fin n), if U' ≠ U then Lcnt σ U' else 0 := by omega
        calc Lcnt σ U * Rcnt σ Uᶜ
            ≤ (∑ U' : Finset (Fin n), if U' ≠ U then Lcnt σ U' else 0) * Rcnt σ Uᶜ :=
              Nat.mul_le_mul_right _ hle_others
          _ = ∑ U' : Finset (Fin n), (if U' ≠ U then Lcnt σ U' else 0) * Rcnt σ Uᶜ := Finset.sum_mul _ _ _
          _ = ∑ U' : Finset (Fin n), if Uᶜ ≠ U'ᶜ then Lcnt σ U' * Rcnt σ Uᶜ else 0 := by
              apply Finset.sum_congr rfl; intro U' _
              have hiff : U' ≠ U ↔ Uᶜ ≠ U'ᶜ := by
                constructor <;> intro h h'
                · exact h (compl_injective h'.symm)
                · exact h (congrArg compl h'.symm)
              by_cases hne : U' ≠ U
              · simp [hne, hiff.mp hne]
              · simp [hne, mt hiff.mpr hne]
      · simp [hU]
    calc (∑ U : Finset (Fin n), if U ∉ Se then Lcnt σ U * Rcnt σ Uᶜ else 0)
        ≤ ∑ U : Finset (Fin n), ∑ U' : Finset (Fin n), if Uᶜ ≠ U'ᶜ then Lcnt σ U' * Rcnt σ Uᶜ else 0 :=
          Finset.sum_le_sum (fun U _ => hpt U)
      _ = ∑ U' : Finset (Fin n), ∑ U : Finset (Fin n), if Uᶜ ≠ U'ᶜ then Lcnt σ U' * Rcnt σ Uᶜ else 0 :=
          Finset.sum_comm
      _ = ∑ U' : Finset (Fin n), ∑ V : Finset (Fin n), if V ≠ U'ᶜ then Lcnt σ U' * Rcnt σ V else 0 := by
          apply Finset.sum_congr rfl; intro U' _
          apply Finset.sum_nbij compl
          · intro _ _; exact Finset.mem_univ _
          · intro _ _ _ _ h; exact compl_injective h
          · intro V _; exact ⟨Vᶜ, Finset.mem_coe.mpr (Finset.mem_univ _), compl_compl V⟩
          · intro U _; rfl
  let S : Fin (t + 1) → Finset (Finset (Fin n)) := fun e =>
    if he : e = 0 then {Finset.univ} else Classical.choose (hcut e he)
  refine ⟨S, ?_, ?_⟩
  · intro e
    by_cases he : e = 0
    · simp only [S, he, ↓reduceDIte, Finset.card_singleton]; exact Nat.one_le_two_pow
    · simp only [S, he, ↓reduceDIte]
      exact (Classical.choose_spec (hcut e he)).1
  · intro e he
    simp only [S, he, ↓reduceDIte]
    exact (Classical.choose_spec (hcut e he)).2

end CutAnalysis

section CleanHost

private structure LocalCfg {n t : ℕ}
    (par : Fin (t + 1) → Fin (t + 1)) (home : Fin n → Fin (t + 1))
    (W : Fin n → Fin n → ℕ) (S : Fin (t + 1) → Finset (Finset (Fin n)))
    (e : Fin (t + 1)) where
  U : Finset (Fin n)
  hU : U ∈ S e
  ch : (c : {c : Fin (t + 1) // c ≠ 0 ∧ par c = e}) → Finset (Fin n)
  hch : ∀ c, ch c ∈ S c.1
  col : (j : {j : Fin n // home j = e}) → Fin n
  hinj : Function.Injective col
  hdisj_cc : ∀ c1 c2, c1 ≠ c2 → Disjoint (ch c1) (ch c2)
  hdisj_cl : ∀ c j, col j ∉ ch c
  hunion : U = (Finset.univ.image col) ∪ Finset.univ.biUnion ch
  hpos : 0 < ∏ j : {j : Fin n // home j = e}, W j.1 (col j)

private def LocalCfg.wt {n t : ℕ} {par : Fin (t + 1) → Fin (t + 1)} {home : Fin n → Fin (t + 1)}
    {W : Fin n → Fin n → ℕ} {S : Fin (t + 1) → Finset (Finset (Fin n))} {e : Fin (t + 1)}
    (σ : LocalCfg par home W S e) : ℕ :=
  ∏ j : {j : Fin n // home j = e}, W j.1 (σ.col j)

private lemma LocalCfg.ext {n t : ℕ} {par : Fin (t + 1) → Fin (t + 1)} {home : Fin n → Fin (t + 1)}
    {W : Fin n → Fin n → ℕ} {S : Fin (t + 1) → Finset (Finset (Fin n))} {e : Fin (t + 1)}
    {a b : LocalCfg par home W S e} (hU : a.U = b.U) (hch : a.ch = b.ch) (hcol : a.col = b.col) :
    a = b := by
  cases a; cases b
  dsimp only at hU hch hcol
  subst hU; subst hch; subst hcol; rfl

private lemma localCfg_finite {n t : ℕ}
    (par : Fin (t + 1) → Fin (t + 1)) (home : Fin n → Fin (t + 1))
    (W : Fin n → Fin n → ℕ) (S : Fin (t + 1) → Finset (Finset (Fin n))) (e : Fin (t + 1)) :
    Finite (LocalCfg par home W S e) := by
  let emb : LocalCfg par home W S e →
      Finset (Fin n) × ((c : {c : Fin (t + 1) // c ≠ 0 ∧ par c = e}) → Finset (Fin n)) ×
      ((j : {j : Fin n // home j = e}) → Fin n) :=
    fun σ => (σ.U, σ.ch, σ.col)
  have hinj : Function.Injective emb := by
    intro a b h
    exact LocalCfg.ext (congrArg Prod.fst h) (congrArg (fun p => p.2.1) h) (congrArg (fun p => p.2.2) h)
  exact Finite.of_injective emb hinj

private inductive HostVtx {n t : ℕ}
    (par : Fin (t + 1) → Fin (t + 1)) (home : Fin n → Fin (t + 1))
    (W : Fin n → Fin n → ℕ) (h : Fin (t + 1) → ℕ)
    (S : Fin (t + 1) → Finset (Finset (Fin n))) : Type where
  | pin : Fin n × Fin n → HostVtx par home W h S
  | pbar : Fin n × Fin n → HostVtx par home W h S
  | bit1 : (e : {e : Fin (t + 1) // e ≠ 0}) → Fin (h e.1) → HostVtx par home W h S
  | bit0in : (e : {e : Fin (t + 1) // e ≠ 0}) → Fin (h e.1) → HostVtx par home W h S
  | bit0out : (e : {e : Fin (t + 1) // e ≠ 0}) → Fin (h e.1) → HostVtx par home W h S
  | choice : (e : Fin (t + 1)) → (σ : LocalCfg par home W S e) → Fin σ.wt → HostVtx par home W h S

private lemma hostVtx_finite {n t : ℕ}
    (par : Fin (t + 1) → Fin (t + 1)) (home : Fin n → Fin (t + 1))
    (W : Fin n → Fin n → ℕ) (h : Fin (t + 1) → ℕ)
    (S : Fin (t + 1) → Finset (Finset (Fin n))) :
    Finite (HostVtx par home W h S) := by
  haveI : ∀ e, Finite (LocalCfg par home W S e) := localCfg_finite par home W S
  let T := (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕
    (Σ e : {e : Fin (t + 1) // e ≠ 0}, Fin (h e.1)) ⊕
    (Σ e : {e : Fin (t + 1) // e ≠ 0}, Fin (h e.1)) ⊕
    (Σ e : {e : Fin (t + 1) // e ≠ 0}, Fin (h e.1)) ⊕
    (Σ e : Fin (t + 1), Σ σ : LocalCfg par home W S e, Fin σ.wt)
  let emb : HostVtx par home W h S → T
    | .pin z => Sum.inl z
    | .pbar z => Sum.inr (Sum.inl z)
    | .bit1 e b => Sum.inr (Sum.inr (Sum.inl ⟨e, b⟩))
    | .bit0in e b => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨e, b⟩)))
    | .bit0out e b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨e, b⟩))))
    | .choice e σ k => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨e, σ, k⟩))))
  have hinj : Function.Injective emb := by
    intro a b hab
    cases a <;> cases b <;> dsimp only [T, emb] at hab <;> simp at hab
    · exact congrArg HostVtx.pin hab
    · exact congrArg HostVtx.pbar hab
    · rcases hab with ⟨rfl, hb⟩; exact congrArg _ (eq_of_heq hb)
    · rcases hab with ⟨rfl, hb⟩; exact congrArg _ (eq_of_heq hb)
    · rcases hab with ⟨rfl, hb⟩; exact congrArg _ (eq_of_heq hb)
    · rcases hab with ⟨rfl, hsig⟩
      rcases Sigma.mk.inj_iff.mp (eq_of_heq hsig) with ⟨rfl, hk⟩
      exact congrArg _ (eq_of_heq hk)
  exact Finite.of_injective emb hinj

private def hostWtV {n t : ℕ} {par : Fin (t + 1) → Fin (t + 1)} {home : Fin n → Fin (t + 1)}
    {W : Fin n → Fin n → ℕ} {h : Fin (t + 1) → ℕ} {S' : Fin (t + 1) → Finset (Finset (Fin n))} :
    HostVtx par home W h S' → ℕ
  | .pin _ => 1
  | .pbar _ => 1
  | .bit1 _ _ => 2
  | .bit0in _ _ => 1
  | .bit0out _ _ => 1
  | .choice _ _ _ => 1

private lemma hostVtx_sum_wtV {n t : ℕ} (par : Fin (t + 1) → Fin (t + 1))
    (home : Fin n → Fin (t + 1)) (W : Fin n → Fin n → ℕ) (h : Fin (t + 1) → ℕ)
    (S' : Fin (t + 1) → Finset (Finset (Fin n))) [Fintype (HostVtx par home W h S')]
    (CV : Finset (HostVtx par home W h S')) :
    CV.sum hostWtV =
      (∑ z : Fin n × Fin n, ((if HostVtx.pin z ∈ CV then 1 else 0) + (if HostVtx.pbar z ∈ CV then 1 else 0))) +
      (∑ e : {e : Fin (t + 1) // e ≠ 0}, ∑ b : Fin (h e.1),
        ((if HostVtx.bit1 e b ∈ CV then 2 else 0) +
         (if HostVtx.bit0in e b ∈ CV then 1 else 0) +
         (if HostVtx.bit0out e b ∈ CV then 1 else 0))) +
      ∑ e : Fin (t + 1),
        (CV ∩ Finset.univ.filter (fun x : HostVtx par home W h S' =>
          match x with | .choice e' _ _ => e' = e | _ => False)).card := by
  let V := HostVtx par home W h S'
  let sPin : Finset V := Finset.univ.filter (fun x => match x with | .pin _ => True | _ => False)
  let sPbar : Finset V := Finset.univ.filter (fun x => match x with | .pbar _ => True | _ => False)
  let sB1 : Finset V := Finset.univ.filter (fun x => match x with | .bit1 _ _ => True | _ => False)
  let sB0i : Finset V := Finset.univ.filter (fun x => match x with | .bit0in _ _ => True | _ => False)
  let sB0o : Finset V := Finset.univ.filter (fun x => match x with | .bit0out _ _ => True | _ => False)
  let sCh : Finset V := Finset.univ.filter (fun x => match x with | .choice _ _ _ => True | _ => False)
  have hsum_all : CV.sum hostWtV =
      (CV ∩ sPin).sum hostWtV + (CV ∩ sPbar).sum hostWtV + (CV ∩ sB1).sum hostWtV +
      (CV ∩ sB0i).sum hostWtV + (CV ∩ sB0o).sum hostWtV + (CV ∩ sCh).sum hostWtV := by
    have htot : ∀ x : V,
        (if x ∈ CV then hostWtV x else 0) =
        (if x ∈ CV ∩ sPin then hostWtV x else 0) + (if x ∈ CV ∩ sPbar then hostWtV x else 0) +
        (if x ∈ CV ∩ sB1 then hostWtV x else 0) + (if x ∈ CV ∩ sB0i then hostWtV x else 0) +
        (if x ∈ CV ∩ sB0o then hostWtV x else 0) + (if x ∈ CV ∩ sCh then hostWtV x else 0) := by
      intro x; by_cases hx : x ∈ CV <;> cases x <;>
        simp only [Finset.mem_inter, sPin, sPbar, sB1, sB0i, sB0o, sCh, Finset.mem_filter,
          Finset.mem_univ, true_and, hx, and_true, and_false, ↓reduceIte, add_zero, zero_add]
    have hrew : ∀ s : Finset V, s.sum hostWtV = ∑ x : V, if x ∈ s then hostWtV x else 0 := fun s => by
      rw [← Finset.sum_filter]; simp
    rw [hrew CV, hrew (CV ∩ sPin), hrew (CV ∩ sPbar), hrew (CV ∩ sB1),
      hrew (CV ∩ sB0i), hrew (CV ∩ sB0o), hrew (CV ∩ sCh)]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => htot x)
  have hsPin : (CV ∩ sPin).sum hostWtV = ∑ z : Fin n × Fin n, if HostVtx.pin z ∈ CV then 1 else 0 := by
    rw [← Finset.sum_filter]; symm
    apply Finset.sum_bij (fun z _ => HostVtx.pin z)
    · intro z hz
      exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hz).2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩⟩
    · intro z1 _ z2 _ h; cases h; rfl
    · intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hx1, hx2⟩
      cases x with
      | pin z => exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩, rfl⟩
      | _ => exact (Finset.mem_filter.mp hx2).2.elim
    · intro _ _; rfl
  have hsPbar : (CV ∩ sPbar).sum hostWtV = ∑ z : Fin n × Fin n, if HostVtx.pbar z ∈ CV then 1 else 0 := by
    rw [← Finset.sum_filter]; symm
    apply Finset.sum_bij (fun z _ => HostVtx.pbar z)
    · intro z hz
      exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hz).2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩⟩
    · intro z1 _ z2 _ h; cases h; rfl
    · intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hx1, hx2⟩
      cases x with
      | pbar z => exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩, rfl⟩
      | _ => exact (Finset.mem_filter.mp hx2).2.elim
    · intro _ _; rfl
  have hsB1 : (CV ∩ sB1).sum hostWtV =
      ∑ e : {e : Fin (t + 1) // e ≠ 0}, ∑ b : Fin (h e.1), if HostVtx.bit1 e b ∈ CV then 2 else 0 := by
    let fB1 : {e : Fin (t + 1) // e ≠ 0} → Finset V :=
      fun e => (CV ∩ sB1).filter (fun x => match x with | .bit1 e' _ => e' = e | _ => False)
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset {e : Fin (t + 1) // e ≠ 0}) fB1 := by
      intro e1 _ e2 _ hne
      rw [Function.onFun, Finset.disjoint_left]; intro x h1 h2
      cases x with
      | bit1 e b =>
        have he1 : e = e1 := (Finset.mem_filter.mp h1).2
        have he2 : e = e2 := (Finset.mem_filter.mp h2).2
        exact hne (he1.symm.trans he2)
      | _ => exact (Finset.mem_filter.mp h1).2.elim
    have hbiu : (Finset.univ : Finset {e : Fin (t + 1) // e ≠ 0}).biUnion fB1 = CV ∩ sB1 := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fB1, Finset.mem_filter, Finset.mem_inter, sB1]
      cases x <;> simp
    have hfib : (CV ∩ sB1).sum hostWtV = ∑ e : {e : Fin (t + 1) // e ≠ 0}, (fB1 e).sum hostWtV := by
      rw [← hbiu, Finset.sum_biUnion hdisj]
    rw [hfib]; apply Finset.sum_congr rfl; intro e _
    rw [← Finset.sum_filter]; symm
    apply Finset.sum_bij (fun b _ => HostVtx.bit1 e b)
    · intro b hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hb).2,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩⟩, rfl⟩
    · intro b1 _ b2 _ heq; exact eq_of_heq (HostVtx.bit1.inj heq).2
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hx1, hx2⟩
      cases x with
      | bit1 e' b =>
        dsimp only at hx2; subst hx2
        exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hx1).1⟩, rfl⟩
      | _ => exact hx2.elim
    · intro _ _; rfl
  have hsB0i : (CV ∩ sB0i).sum hostWtV =
      ∑ e : {e : Fin (t + 1) // e ≠ 0}, ∑ b : Fin (h e.1), if HostVtx.bit0in e b ∈ CV then 1 else 0 := by
    let fB0i : {e : Fin (t + 1) // e ≠ 0} → Finset V :=
      fun e => (CV ∩ sB0i).filter (fun x => match x with | .bit0in e' _ => e' = e | _ => False)
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset {e : Fin (t + 1) // e ≠ 0}) fB0i := by
      intro e1 _ e2 _ hne
      rw [Function.onFun, Finset.disjoint_left]; intro x h1 h2
      cases x with
      | bit0in e b =>
        have he1 : e = e1 := (Finset.mem_filter.mp h1).2
        have he2 : e = e2 := (Finset.mem_filter.mp h2).2
        exact hne (he1.symm.trans he2)
      | _ => exact (Finset.mem_filter.mp h1).2.elim
    have hbiu : (Finset.univ : Finset {e : Fin (t + 1) // e ≠ 0}).biUnion fB0i = CV ∩ sB0i := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fB0i, Finset.mem_filter, Finset.mem_inter, sB0i]
      cases x <;> simp
    have hfib : (CV ∩ sB0i).sum hostWtV = ∑ e : {e : Fin (t + 1) // e ≠ 0}, (fB0i e).sum hostWtV := by
      rw [← hbiu, Finset.sum_biUnion hdisj]
    rw [hfib]; apply Finset.sum_congr rfl; intro e _
    rw [← Finset.sum_filter]; symm
    apply Finset.sum_bij (fun b _ => HostVtx.bit0in e b)
    · intro b hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hb).2,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩⟩, rfl⟩
    · intro b1 _ b2 _ heq; exact eq_of_heq (HostVtx.bit0in.inj heq).2
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hx1, hx2⟩
      cases x with
      | bit0in e' b =>
        dsimp only at hx2; subst hx2
        exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hx1).1⟩, rfl⟩
      | _ => exact hx2.elim
    · intro _ _; rfl
  have hsB0o : (CV ∩ sB0o).sum hostWtV =
      ∑ e : {e : Fin (t + 1) // e ≠ 0}, ∑ b : Fin (h e.1), if HostVtx.bit0out e b ∈ CV then 1 else 0 := by
    let fB0o : {e : Fin (t + 1) // e ≠ 0} → Finset V :=
      fun e => (CV ∩ sB0o).filter (fun x => match x with | .bit0out e' _ => e' = e | _ => False)
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset {e : Fin (t + 1) // e ≠ 0}) fB0o := by
      intro e1 _ e2 _ hne
      rw [Function.onFun, Finset.disjoint_left]; intro x h1 h2
      cases x with
      | bit0out e b =>
        have he1 : e = e1 := (Finset.mem_filter.mp h1).2
        have he2 : e = e2 := (Finset.mem_filter.mp h2).2
        exact hne (he1.symm.trans he2)
      | _ => exact (Finset.mem_filter.mp h1).2.elim
    have hbiu : (Finset.univ : Finset {e : Fin (t + 1) // e ≠ 0}).biUnion fB0o = CV ∩ sB0o := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fB0o, Finset.mem_filter, Finset.mem_inter, sB0o]
      cases x <;> simp
    have hfib : (CV ∩ sB0o).sum hostWtV = ∑ e : {e : Fin (t + 1) // e ≠ 0}, (fB0o e).sum hostWtV := by
      rw [← hbiu, Finset.sum_biUnion hdisj]
    rw [hfib]; apply Finset.sum_congr rfl; intro e _
    rw [← Finset.sum_filter]; symm
    apply Finset.sum_bij (fun b _ => HostVtx.bit0out e b)
    · intro b hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hb).2,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩⟩, rfl⟩
    · intro b1 _ b2 _ heq; exact eq_of_heq (HostVtx.bit0out.inj heq).2
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hx1, hx2⟩
      cases x with
      | bit0out e' b =>
        dsimp only at hx2; subst hx2
        exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hx1).1⟩, rfl⟩
      | _ => exact hx2.elim
    · intro _ _; rfl
  have hsCh : (CV ∩ sCh).sum hostWtV =
      ∑ e : Fin (t + 1),
        (CV ∩ Finset.univ.filter (fun x : HostVtx par home W h S' =>
          match x with | .choice e' _ _ => e' = e | _ => False)).card := by
    let fCh : Fin (t + 1) → Finset V :=
      fun e => (CV ∩ sCh).filter (fun x => match x with | .choice e' _ _ => e' = e | _ => False)
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (t + 1))) fCh := by
      intro e1 _ e2 _ hne
      rw [Function.onFun, Finset.disjoint_left]; intro x h1 h2
      cases x with
      | choice e _ _ =>
        have he1 : e = e1 := (Finset.mem_filter.mp h1).2
        have he2 : e = e2 := (Finset.mem_filter.mp h2).2
        exact hne (he1.symm.trans he2)
      | _ => exact (Finset.mem_filter.mp h1).2.elim
    have hbiu : (Finset.univ : Finset (Fin (t + 1))).biUnion fCh = CV ∩ sCh := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fCh, Finset.mem_filter, Finset.mem_inter, sCh]
      cases x <;> simp
    have hfib : (CV ∩ sCh).sum hostWtV = ∑ e : Fin (t + 1), (fCh e).sum hostWtV := by
      rw [← hbiu, Finset.sum_biUnion hdisj]
    rw [hfib]; apply Finset.sum_congr rfl; intro e _
    have hset : fCh e =
        CV ∩ Finset.univ.filter (fun x : HostVtx par home W h S' =>
          match x with | .choice e' _ _ => e' = e | _ => False) := by
      ext x; simp only [fCh, Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and, sCh]
      cases x <;> simp
    rw [hset, Finset.card_eq_sum_ones]
    apply Finset.sum_congr rfl; intro x hx
    have hx2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2
    cases x with
    | choice _ _ _ => rfl
    | _ => exact hx2.elim
  rw [hsum_all, hsPin, hsPbar, hsB1, hsB0i, hsB0o, hsCh]
  simp only [Finset.sum_add_distrib]
  ring

private lemma hostRows0 {n t : ℕ} (par : Fin (t + 1) → Fin (t + 1)) (home : Fin n → Fin (t + 1))
    (hpar0 : par 0 = 0) (hdec : ∀ e, e ≠ 0 → par e < e) :
    rowsFn par home 0 = Finset.univ := by
  ext j; simp only [rowsFn, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact anc_zero par hpar0 hdec (home j)

private lemma hostRowsPart {n t : ℕ} (par : Fin (t + 1) → Fin (t + 1)) (home : Fin n → Fin (t + 1))
    (hpar0 : par 0 = 0) (e : Fin (t + 1)) :
    rowsFn par home e = (Finset.univ.filter (fun j : Fin n => home j = e)) ∪
      (Finset.univ.filter (fun c : Fin (t + 1) => c ≠ 0 ∧ par c = e)).biUnion (rowsFn par home) := by
  ext j
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, rowsFn]
  constructor
  · intro hanc
    by_cases hje : home j = e
    · exact Or.inl hje
    · right
      rcases exists_child_of_anc_ne par hpar0 hanc hje with ⟨c, hc0, hcp, hjc⟩
      exact ⟨c, ⟨hc0, hcp⟩, hjc⟩
  · rintro (rfl | ⟨c, ⟨_, rfl⟩, hjc⟩)
    · exact anc_refl par (home j)
    · exact anc_trans par hjc ⟨1, rfl⟩

private lemma hostRowsDisjCC {n t : ℕ} (par : Fin (t + 1) → Fin (t + 1)) (home : Fin n → Fin (t + 1))
    (hpar0 : par 0 = 0) (hdec : ∀ e, e ≠ 0 → par e < e) {e c1 c2 : Fin (t + 1)}
    (hc10 : c1 ≠ 0) (hc1p : par c1 = e) (hc20 : c2 ≠ 0) (hc2p : par c2 = e) (hne : c1 ≠ c2) :
    Disjoint (rowsFn par home c1) (rowsFn par home c2) := by
  rw [Finset.disjoint_left]
  intro j h1 h2
  simp only [rowsFn, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact hne (children_anc_disjoint par hpar0 hdec hc10 hc1p hc20 hc2p h1 h2)

private lemma hostRowsDisjCL {n t : ℕ} (par : Fin (t + 1) → Fin (t + 1)) (home : Fin n → Fin (t + 1))
    (hpar0 : par 0 = 0) (hdec : ∀ e, e ≠ 0 → par e < e) {e c : Fin (t + 1)} {j : Fin n}
    (hc0 : c ≠ 0) (hcp : par c = e) (hje : home j = e) : j ∉ rowsFn par home c := by
  intro hjc
  simp only [rowsFn, Finset.mem_filter, Finset.mem_univ, true_and] at hjc
  have hanc : anc par e c := hje ▸ hjc
  have hle : c ≤ e := anc_le par hpar0 hdec hanc
  have hlt : e < c := hcp ▸ hdec c hc0
  exact not_lt_of_ge hle hlt

private noncomputable def hostS' {n t : ℕ} (S : Fin (t + 1) → Finset (Finset (Fin n))) :
    Fin (t + 1) → Finset (Finset (Fin n)) :=
  fun e => if e = 0 then {Finset.univ} else S e

private noncomputable def hostCfgOfPerm {n t : ℕ} (W : Fin n → Fin n → ℕ)
    (par : Fin (t + 1) → Fin (t + 1)) (home : Fin n → Fin (t + 1))
    (hpar0 : par 0 = 0) (hdec : ∀ e, e ≠ 0 → par e < e)
    (S : Fin (t + 1) → Finset (Finset (Fin n)))
    (π : Equiv.Perm (Fin n)) (hkept : keptFn par home S π) (hpos : 0 < massFn W π)
    (e : Fin (t + 1)) : LocalCfg par home W (hostS' S) e :=
  { U := stateFn par home e π
    hU := by
      by_cases he : e = 0
      · subst he
        simp only [hostS', ↓reduceIte, Finset.mem_singleton, stateFn, hostRows0 par home hpar0 hdec]
        ext c; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact ⟨π.symm c, π.apply_symm_apply c⟩
      · simp only [hostS', he, ↓reduceIte]; exact hkept e he
    ch := fun c => stateFn par home c.1 π
    hch := fun c => by simp only [hostS', c.2.1, ↓reduceIte]; exact hkept c.1 c.2.1
    col := fun j => π j.1
    hinj := fun j1 j2 h => Subtype.ext (π.injective h)
    hdisj_cc := fun c1 c2 hne => by
      rw [Finset.disjoint_left]
      intro col h1 h2
      rcases Finset.mem_image.mp h1 with ⟨j1, hj1, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨j2, hj2, heq⟩
      have hjj : j2 = j1 := π.injective heq
      subst hjj
      exact Finset.disjoint_left.mp (hostRowsDisjCC par home hpar0 hdec c1.2.1 c1.2.2 c2.2.1 c2.2.2
        (fun h => hne (Subtype.ext h))) hj1 hj2
    hdisj_cl := fun c j hmem => by
      rcases Finset.mem_image.mp hmem with ⟨j', hj', heq⟩
      have hjj : j' = j.1 := π.injective heq
      subst hjj
      exact hostRowsDisjCL par home hpar0 hdec c.2.1 c.2.2 j.2 hj'
    hunion := by
      dsimp only [stateFn]
      rw [hostRowsPart par home hpar0 e]
      ext col
      simp only [Finset.mem_image, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, Subtype.exists]
      constructor
      · rintro ⟨j, hj | ⟨c, ⟨hc0, hcp⟩, hjc⟩, rfl⟩
        · exact Or.inl ⟨j, hj, rfl⟩
        · exact Or.inr ⟨c, ⟨hc0, hcp⟩, j, hjc, rfl⟩
      · rintro (⟨j, hj, rfl⟩ | ⟨c, ⟨hc0, hcp⟩, j, hjc, rfl⟩)
        · exact ⟨j, Or.inl hj, rfl⟩
        · exact ⟨j, Or.inr ⟨c, ⟨hc0, hcp⟩, hjc⟩, rfl⟩
    hpos := by
      apply Finset.prod_pos
      intro j _
      by_contra h0
      have hw0 : W j.1 (π j.1) = 0 := by omega
      have hprod0 : massFn W π = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j.1) hw0
      omega }

private def hostDirAdj {n t : ℕ} {par : Fin (t + 1) → Fin (t + 1)} {home : Fin n → Fin (t + 1)}
    {W : Fin n → Fin n → ℕ} {h : Fin (t + 1) → ℕ} {S' : Fin (t + 1) → Finset (Finset (Fin n))}
    (code : ∀ e : Fin (t + 1), Finset (Fin n) → (Fin (h e) → Bool)) :
    HostVtx par home W h S' → HostVtx par home W h S' → Prop
  | .pin z1, .pbar z2 => z1 = z2
  | .bit0in e1 b1, .bit1 e2 b2 => e1 = e2 ∧ HEq b1 b2
  | .bit0out e1 b1, .bit1 e2 b2 => e1 = e2 ∧ HEq b1 b2
  | .choice e1 σ1 k1, .choice e2 σ2 k2 => e1 = e2 ∧ ¬ (HEq σ1 σ2 ∧ HEq k1 k2)
  | .choice e σ _, .pin (j, c) => ∃ hj : home j = e, σ.col ⟨j, hj⟩ = c
  | .choice e σ _, .pbar (j, c) => ∃ hj : home j = e, σ.col ⟨j, hj⟩ ≠ c
  | .choice e σ _, .bit1 c b =>
      (e = c.1 ∧ code c.1 σ.U b = true) ∨
      (∃ hpc : par c.1 = e, code c.1 (σ.ch ⟨c.1, c.2, hpc⟩) b = true)
  | .choice e σ _, .bit0in c b => e = c.1 ∧ code c.1 σ.U b = false
  | .choice e σ _, .bit0out c b => ∃ hpc : par c.1 = e, code c.1 (σ.ch ⟨c.1, c.2, hpc⟩) b = false
  | _, _ => False

private lemma hostDirAdj_irrefl {n t : ℕ} {par : Fin (t + 1) → Fin (t + 1)}
    {home : Fin n → Fin (t + 1)} {W : Fin n → Fin n → ℕ} {h : Fin (t + 1) → ℕ}
    {S' : Fin (t + 1) → Finset (Finset (Fin n))}
    (code : ∀ e : Fin (t + 1), Finset (Fin n) → (Fin (h e) → Bool))
    (x : HostVtx par home W h S') : ¬ hostDirAdj code x x := by
  cases x <;> simp [hostDirAdj]

private def hostGV {n t : ℕ} {par : Fin (t + 1) → Fin (t + 1)} {home : Fin n → Fin (t + 1)}
    {W : Fin n → Fin n → ℕ} {h : Fin (t + 1) → ℕ} {S' : Fin (t + 1) → Finset (Finset (Fin n))}
    (code : ∀ e : Fin (t + 1), Finset (Fin n) → (Fin (h e) → Bool)) :
    SimpleGraph (HostVtx par home W h S') :=
  { Adj := fun x y => hostDirAdj code x y ∨ hostDirAdj code y x
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun x h => h.elim (hostDirAdj_irrefl code x) (hostDirAdj_irrefl code x)⟩ }

private noncomputable def hostChSet {n t : ℕ} (par : Fin (t + 1) → Fin (t + 1))
    (home : Fin n → Fin (t + 1)) (W : Fin n → Fin n → ℕ) (h : Fin (t + 1) → ℕ)
    (S' : Fin (t + 1) → Finset (Finset (Fin n))) [Fintype (HostVtx par home W h S')]
    (e : Fin (t + 1)) : Finset (HostVtx par home W h S') :=
  Finset.univ.filter (fun x : HostVtx par home W h S' =>
    match x with | .choice e' _ _ => e' = e | _ => False)

private noncomputable def hostK {n t : ℕ} (par : Fin (t + 1) → Fin (t + 1))
    (home : Fin n → Fin (t + 1)) (W : Fin n → Fin n → ℕ) (h : Fin (t + 1) → ℕ)
    (S' : Fin (t + 1) → Finset (Finset (Fin n))) [Fintype (HostVtx par home W h S')] : ℕ :=
  n * n + (∑ e : {e : Fin (t + 1) // e ≠ 0}, 2 * h e.1) +
    ∑ e : Fin (t + 1), ((hostChSet par home W h S' e).card - 1)

private noncomputable def hostMakeCV {n t : ℕ} (W : Fin n → Fin n → ℕ)
    (par : Fin (t + 1) → Fin (t + 1)) (home : Fin n → Fin (t + 1)) (h : Fin (t + 1) → ℕ)
    (hpar0 : par 0 = 0) (hdec : ∀ e, e ≠ 0 → par e < e)
    (S : Fin (t + 1) → Finset (Finset (Fin n)))
    (code : ∀ e : Fin (t + 1), Finset (Fin n) → (Fin (h e) → Bool))
    [Fintype (HostVtx par home W h (hostS' S))]
    (π : Equiv.Perm (Fin n)) (hkept : keptFn par home S π) (hpos : 0 < massFn W π)
    (copy : ∀ e : Fin (t + 1), Fin (hostCfgOfPerm W par home hpar0 hdec S π hkept hpos e).wt) :
    Finset (HostVtx par home W h (hostS' S)) :=
  Finset.univ.filter (fun x =>
    match x with
    | .pin (j, c) => π j = c
    | .pbar (j, c) => π j ≠ c
    | .bit1 e b => code e.1 (stateFn par home e.1 π) b = true
    | .bit0in e b => code e.1 (stateFn par home e.1 π) b = false
    | .bit0out e b => code e.1 (stateFn par home e.1 π) b = false
    | .choice e σ k => ¬ (σ = hostCfgOfPerm W par home hpar0 hdec S π hkept hpos e ∧ HEq k (copy e)))

private lemma host_cov_ge_K {n t : ℕ} (W : Fin n → Fin n → ℕ)
    (par : Fin (t + 1) → Fin (t + 1)) (home : Fin n → Fin (t + 1)) (h : Fin (t + 1) → ℕ)
    (S' : Fin (t + 1) → Finset (Finset (Fin n)))
    (code : ∀ e : Fin (t + 1), Finset (Fin n) → (Fin (h e) → Bool))
    [Fintype (HostVtx par home W h S')]
    (CV : Finset (HostVtx par home W h S'))
    (hCV : ∀ x y, (hostGV code).Adj x y → x ∈ CV ∨ y ∈ CV) :
    hostK par home W h S' ≤ CV.sum hostWtV := by
  rw [hostVtx_sum_wtV par home W h S' CV]
  have h1 : n * n ≤ ∑ z : Fin n × Fin n,
      ((if HostVtx.pin z ∈ CV then 1 else 0) + (if HostVtx.pbar z ∈ CV then 1 else 0)) := by
    calc n * n = ∑ _z : Fin n × Fin n, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun z _ => by
        have hadj : (@hostGV _ _ par home W h S' code).Adj (.pin z) (.pbar z) := Or.inl rfl
        rcases hCV (.pin z) (.pbar z) hadj with h | h <;> simp [h])
  have h2 : (∑ e : {e : Fin (t + 1) // e ≠ 0}, 2 * h e.1) ≤
      ∑ e : {e : Fin (t + 1) // e ≠ 0}, ∑ b : Fin (h e.1),
        ((if HostVtx.bit1 e b ∈ CV then 2 else 0) +
         (if HostVtx.bit0in e b ∈ CV then 1 else 0) +
         (if HostVtx.bit0out e b ∈ CV then 1 else 0)) := by
    apply Finset.sum_le_sum; intro e _
    calc 2 * h e.1 = ∑ _b : Fin (h e.1), 2 := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun b _ => by
        by_cases h1b : HostVtx.bit1 e b ∈ CV
        · simp [h1b]; omega
        · have hi : HostVtx.bit0in e b ∈ CV :=
            (hCV (.bit0in e b) (.bit1 e b) (Or.inl ⟨rfl, HEq.rfl⟩)).resolve_right h1b
          have ho : HostVtx.bit0out e b ∈ CV :=
            (hCV (.bit0out e b) (.bit1 e b) (Or.inl ⟨rfl, HEq.rfl⟩)).resolve_right h1b
          simp [h1b, hi, ho])
  have h3 : (∑ e : Fin (t + 1), ((hostChSet par home W h S' e).card - 1)) ≤
      ∑ e : Fin (t + 1), (CV ∩ hostChSet par home W h S' e).card := by
    apply Finset.sum_le_sum; intro e _
    have hle1 : (hostChSet par home W h S' e \ CV).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      rcases Finset.mem_sdiff.mp hx with ⟨hxC, hxN⟩
      rcases Finset.mem_sdiff.mp hy with ⟨hyC, hyN⟩
      by_contra hne
      cases x with
      | choice ex σx kx =>
        cases y with
        | choice ey σy ky =>
          have hex : ex = e := (Finset.mem_filter.mp hxC).2
          have hey : ey = e := (Finset.mem_filter.mp hyC).2
          subst hex; subst hey
          have hadj : (hostGV code).Adj (.choice ey σx kx) (.choice ey σy ky) :=
            Or.inl ⟨rfl, fun ⟨hσ, hk⟩ => by
              cases eq_of_heq hσ; cases eq_of_heq hk; exact hne rfl⟩
          exact (hCV _ _ hadj).elim hxN hyN
        | _ => exact (Finset.mem_filter.mp hyC).2.elim
      | _ => exact (Finset.mem_filter.mp hxC).2.elim
    have hcard_split : (hostChSet par home W h S' e).card =
        (CV ∩ hostChSet par home W h S' e).card + (hostChSet par home W h S' e \ CV).card := by
      have := Finset.card_sdiff_add_card_inter (hostChSet par home W h S' e) CV
      rw [Finset.inter_comm] at this
      omega
    omega
  dsimp only [hostK, hostChSet] at h3 ⊢
  omega

private lemma host_makeCV_valid {n t : ℕ} (W : Fin n → Fin n → ℕ)
    (par : Fin (t + 1) → Fin (t + 1)) (home : Fin n → Fin (t + 1)) (h : Fin (t + 1) → ℕ)
    (hpar0 : par 0 = 0) (hdec : ∀ e, e ≠ 0 → par e < e)
    (S : Fin (t + 1) → Finset (Finset (Fin n)))
    (code : ∀ e : Fin (t + 1), Finset (Fin n) → (Fin (h e) → Bool))
    [Fintype (HostVtx par home W h (hostS' S))]
    (π : Equiv.Perm (Fin n)) (hkept : keptFn par home S π) (hpos : 0 < massFn W π)
    (copy : ∀ e : Fin (t + 1), Fin (hostCfgOfPerm W par home hpar0 hdec S π hkept hpos e).wt) :
    let CV := hostMakeCV W par home h hpar0 hdec S code π hkept hpos copy
    (∀ x y, (hostGV code).Adj x y → x ∈ CV ∨ y ∈ CV) ∧
    CV.sum hostWtV = hostK par home W h (hostS' S) ∧
    (∀ z, z ∈ wordFn (fun j => π j) ↔ HostVtx.pin z ∈ CV) := by
  dsimp only
  let CV := hostMakeCV W par home h hpar0 hdec S code π hkept hpos copy
  have hdir_cov : ∀ x y, hostDirAdj code x y → x ∈ CV ∨ y ∈ CV := by
    intro x y hxy
    cases x with
    | pin z1 =>
      cases y with
      | pbar z2 =>
        rcases hxy with rfl
        rcases z1 with ⟨j, c⟩
        by_cases h : π j = c
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      | _ => exact False.elim hxy
    | bit0in e1 b1 =>
      cases y with
      | bit1 e2 b2 =>
        rcases hxy with ⟨rfl, hb⟩
        cases eq_of_heq hb
        cases hcb : code e1.1 (stateFn par home e1.1 π) b1
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcb⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcb⟩)
      | _ => exact False.elim hxy
    | bit0out e1 b1 =>
      cases y with
      | bit1 e2 b2 =>
        rcases hxy with ⟨rfl, hb⟩
        cases eq_of_heq hb
        cases hcb : code e1.1 (stateFn par home e1.1 π) b1
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcb⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcb⟩)
      | _ => exact False.elim hxy
    | choice e1 σ1 k1 =>
      by_cases hx : HostVtx.choice e1 σ1 k1 ∈ CV
      · exact Or.inl hx
      · have hx' : σ1 = hostCfgOfPerm W par home hpar0 hdec S π hkept hpos e1 ∧ HEq k1 (copy e1) := by
          by_contra hnot
          exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
        rcases hx' with ⟨rfl, hk1⟩
        cases eq_of_heq hk1
        right
        cases y with
        | choice e2 σ2 k2 =>
          rcases hxy with ⟨rfl, hne⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ⟨hσ, hk⟩ => ?_⟩
          exact hne ⟨by subst hσ; rfl, hk.symm⟩
        | pin z =>
          rcases z with ⟨j, c⟩
          rcases hxy with ⟨hj, hcol⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol⟩
        | pbar z =>
          rcases z with ⟨j, c⟩
          rcases hxy with ⟨hj, hcol⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol⟩
        | bit1 c b =>
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hxy with ⟨he, hc⟩ | ⟨hpc, hc⟩
          · subst he; exact hc
          · exact hc
        | bit0in c b =>
          rcases hxy with ⟨he, hc⟩
          subst he
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
        | bit0out c b =>
          rcases hxy with ⟨hpc, hc⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
    | pbar _ => cases y <;> exact False.elim hxy
    | bit1 _ _ => cases y <;> exact False.elim hxy
  refine ⟨fun x y h => h.elim (hdir_cov x y) (fun hyx => (hdir_cov y x hyx).symm), ?_, ?_⟩
  · rw [hostVtx_sum_wtV par home W h (hostS' S) CV]
    have h1 : (∑ z : Fin n × Fin n,
        ((if HostVtx.pin z ∈ CV then 1 else 0) + (if HostVtx.pbar z ∈ CV then 1 else 0))) = n * n := by
      have ht : ∀ z : Fin n × Fin n,
          (if HostVtx.pin z ∈ CV then 1 else 0) + (if HostVtx.pbar z ∈ CV then 1 else 0) = 1 := by
        rintro ⟨j, c⟩
        by_cases hj : π j = c
        · have hp : HostVtx.pin (j, c) ∈ CV := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
          have hb : HostVtx.pbar (j, c) ∉ CV := fun hm => (Finset.mem_filter.mp hm).2 hj
          rw [if_pos hp, if_neg hb]
        · have hp : HostVtx.pin (j, c) ∉ CV := fun hm => hj (Finset.mem_filter.mp hm).2
          have hb : HostVtx.pbar (j, c) ∈ CV := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
          rw [if_neg hp, if_pos hb]
      rw [Finset.sum_congr rfl (fun z _ => ht z)]; simp
    have h2 : (∑ e : {e : Fin (t + 1) // e ≠ 0}, ∑ b : Fin (h e.1),
        ((if HostVtx.bit1 e b ∈ CV then 2 else 0) +
         (if HostVtx.bit0in e b ∈ CV then 1 else 0) +
         (if HostVtx.bit0out e b ∈ CV then 1 else 0))) =
        ∑ e : {e : Fin (t + 1) // e ≠ 0}, 2 * h e.1 := by
      apply Finset.sum_congr rfl; intro e _
      have ht : ∀ b : Fin (h e.1),
          (if HostVtx.bit1 e b ∈ CV then 2 else 0) +
          (if HostVtx.bit0in e b ∈ CV then 1 else 0) +
          (if HostVtx.bit0out e b ∈ CV then 1 else 0) = 2 := by
        intro b
        cases hcb : code e.1 (stateFn par home e.1 π) b
        · have h1 : HostVtx.bit1 e b ∉ CV := fun hm => by
            have h' := (Finset.mem_filter.mp hm).2; dsimp only at h'; rw [hcb] at h'; exact Bool.false_ne_true h'
          have h2 : HostVtx.bit0in e b ∈ CV := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcb⟩
          have h3 : HostVtx.bit0out e b ∈ CV := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcb⟩
          rw [if_neg h1, if_pos h2, if_pos h3]
        · have h1 : HostVtx.bit1 e b ∈ CV := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcb⟩
          have h2 : HostVtx.bit0in e b ∉ CV := fun hm => by
            have h' := (Finset.mem_filter.mp hm).2; dsimp only at h'; rw [hcb] at h'; exact Bool.noConfusion h'
          have h3 : HostVtx.bit0out e b ∉ CV := fun hm => by
            have h' := (Finset.mem_filter.mp hm).2; dsimp only at h'; rw [hcb] at h'; exact Bool.noConfusion h'
          rw [if_pos h1, if_neg h2, if_neg h3]
      rw [Finset.sum_congr rfl (fun b _ => ht b)]; simp [Nat.mul_comm]
    have h3 : (∑ e : Fin (t + 1), (CV ∩ hostChSet par home W h (hostS' S) e).card) =
        ∑ e : Fin (t + 1), ((hostChSet par home W h (hostS' S) e).card - 1) := by
      apply Finset.sum_congr rfl; intro e _
      let x0 : HostVtx par home W h (hostS' S) :=
        HostVtx.choice e (hostCfgOfPerm W par home hpar0 hdec S π hkept hpos e) (copy e)
      have hx0_mem : x0 ∈ hostChSet par home W h (hostS' S) e :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have heq : CV ∩ hostChSet par home W h (hostS' S) e = (hostChSet par home W h (hostS' S) e).erase x0 := by
        ext x
        cases x with
        | choice e' σ k =>
          simp only [CV, hostMakeCV, hostChSet, x0, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_erase]
          constructor
          · rintro ⟨hnot, rfl⟩
            refine ⟨fun h => ?_, rfl⟩
            cases h; exact hnot ⟨rfl, HEq.rfl⟩
          · rintro ⟨hne, rfl⟩
            refine ⟨fun ⟨hσ, hk⟩ => ?_, rfl⟩
            subst hσ; cases eq_of_heq hk; exact hne rfl
        | _ =>
          exact ⟨fun hm => (Finset.mem_filter.mp (Finset.mem_inter.mp hm).2).2.elim,
            fun hm => (Finset.mem_filter.mp (Finset.mem_erase.mp hm).2).2.elim⟩
      rw [heq, Finset.card_erase_of_mem hx0_mem]
    dsimp only [hostK, hostChSet] at h3 ⊢
    rw [h1, h2, h3]
  · rintro ⟨j, c⟩
    simp only [CV, hostMakeCV, Finset.mem_filter, Finset.mem_univ, true_and, mem_wordFn_iff]

private lemma host_min_char {n t : ℕ} (W : Fin n → Fin n → ℕ)
    (par : Fin (t + 1) → Fin (t + 1)) (home : Fin n → Fin (t + 1)) (h : Fin (t + 1) → ℕ)
    (hpar0 : par 0 = 0) (hdec : ∀ e, e ≠ 0 → par e < e)
    (S : Fin (t + 1) → Finset (Finset (Fin n)))
    (code : ∀ e : Fin (t + 1), Finset (Fin n) → (Fin (h e) → Bool))
    (hcode_inj : ∀ e, Set.InjOn (code e) (hostS' S e))
    [Fintype (HostVtx par home W h (hostS' S))]
    (hCh_pos : ∀ e : Fin (t + 1), 1 ≤ (hostChSet par home W h (hostS' S) e).card)
    (CV : Finset (HostVtx par home W h (hostS' S)))
    (hCV : ∀ x y, (hostGV code).Adj x y → x ∈ CV ∨ y ∈ CV)
    (hsumK : CV.sum hostWtV = hostK par home W h (hostS' S)) :
    ∃ (π : Equiv.Perm (Fin n)) (hkept : keptFn par home S π) (hpos : 0 < massFn W π)
      (copy : ∀ e : Fin (t + 1), Fin (hostCfgOfPerm W par home hpar0 hdec S π hkept hpos e).wt),
      CV = hostMakeCV W par home h hpar0 hdec S code π hkept hpos copy := by
  let S' := hostS' S
  let V := HostVtx par home W h S'
  let ChSet := hostChSet par home W h S'
  have hS'_ne0 : ∀ e, e ≠ 0 → S' e = S e := fun e he => if_neg he
  have hrows0 : rowsFn par home 0 = Finset.univ := hostRows0 par home hpar0 hdec
  have hrows_part := hostRowsPart par home hpar0
  have hpin_ge : ∀ z : Fin n × Fin n,
      1 ≤ (if HostVtx.pin z ∈ CV then 1 else 0) + (if HostVtx.pbar z ∈ CV then 1 else 0) := by
    intro z
    rcases hCV _ _ (Or.inl rfl : (hostGV code).Adj (.pin z) (.pbar z)) with h | h <;> simp [h]
  have hbit_ge : ∀ (e : {e : Fin (t + 1) // e ≠ 0}) (b : Fin (h e.1)),
      2 ≤ (if HostVtx.bit1 e b ∈ CV then 2 else 0) +
          (if HostVtx.bit0in e b ∈ CV then 1 else 0) +
          (if HostVtx.bit0out e b ∈ CV then 1 else 0) := by
    intro e b
    by_cases h1b : HostVtx.bit1 e b ∈ CV
    · simp [h1b]; omega
    · have hi : HostVtx.bit0in e b ∈ CV :=
        (hCV (.bit0in e b) (.bit1 e b) (Or.inl ⟨rfl, HEq.rfl⟩)).resolve_right h1b
      have ho : HostVtx.bit0out e b ∈ CV :=
        (hCV (.bit0out e b) (.bit1 e b) (Or.inl ⟨rfl, HEq.rfl⟩)).resolve_right h1b
      simp [h1b, hi, ho]
  have hch_ge : ∀ e : Fin (t + 1), (ChSet e).card - 1 ≤ (CV ∩ ChSet e).card := by
    intro e
    have hle1 : (ChSet e \ CV).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      rcases Finset.mem_sdiff.mp hx with ⟨hxC, hxN⟩
      rcases Finset.mem_sdiff.mp hy with ⟨hyC, hyN⟩
      by_contra hne
      cases x with
      | choice ex σx kx =>
        cases y with
        | choice ey σy ky =>
          have hex : ex = e := (Finset.mem_filter.mp hxC).2
          have hey : ey = e := (Finset.mem_filter.mp hyC).2
          subst hex; subst hey
          exact (hCV (.choice ey σx kx) (.choice ey σy ky) (Or.inl ⟨rfl, fun ⟨hσ, hk⟩ => by
            cases eq_of_heq hσ; cases eq_of_heq hk; exact hne rfl⟩)).elim hxN hyN
        | _ => exact (Finset.mem_filter.mp hyC).2.elim
      | _ => exact (Finset.mem_filter.mp hxC).2.elim
    have hcard_split : (ChSet e).card = (CV ∩ ChSet e).card + (ChSet e \ CV).card := by
      have := Finset.card_sdiff_add_card_inter (ChSet e) CV
      rw [Finset.inter_comm] at this; omega
    omega
  have h1_ge : n * n ≤ ∑ z : Fin n × Fin n,
      ((if HostVtx.pin z ∈ CV then 1 else 0) + (if HostVtx.pbar z ∈ CV then 1 else 0)) := by
    calc n * n = ∑ _z : Fin n × Fin n, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun z _ => hpin_ge z)
  have h2_ge : (∑ e : {e : Fin (t + 1) // e ≠ 0}, 2 * h e.1) ≤
      ∑ e : {e : Fin (t + 1) // e ≠ 0}, ∑ b : Fin (h e.1),
        ((if HostVtx.bit1 e b ∈ CV then 2 else 0) +
         (if HostVtx.bit0in e b ∈ CV then 1 else 0) +
         (if HostVtx.bit0out e b ∈ CV then 1 else 0)) := by
    apply Finset.sum_le_sum; intro e _
    calc 2 * h e.1 = ∑ _b : Fin (h e.1), 2 := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun b _ => hbit_ge e b)
  have h3_ge : (∑ e : Fin (t + 1), ((ChSet e).card - 1)) ≤ ∑ e : Fin (t + 1), (CV ∩ ChSet e).card :=
    Finset.sum_le_sum (fun e _ => hch_ge e)
  rw [hostVtx_sum_wtV par home W h S' CV] at hsumK
  dsimp only [hostK, hostChSet, ChSet, S'] at hsumK h3_ge
  have h1_eq : (∑ z : Fin n × Fin n,
      ((if HostVtx.pin z ∈ CV then 1 else 0) + (if HostVtx.pbar z ∈ CV then 1 else 0))) = n * n := by omega
  have h2_eq : (∑ e : {e : Fin (t + 1) // e ≠ 0}, ∑ b : Fin (h e.1),
      ((if HostVtx.bit1 e b ∈ CV then 2 else 0) +
       (if HostVtx.bit0in e b ∈ CV then 1 else 0) +
       (if HostVtx.bit0out e b ∈ CV then 1 else 0))) =
      ∑ e : {e : Fin (t + 1) // e ≠ 0}, 2 * h e.1 := by omega
  have h3_eq : (∑ e : Fin (t + 1), (CV ∩ ChSet e).card) = ∑ e : Fin (t + 1), ((ChSet e).card - 1) := by
    dsimp only [ChSet, hostChSet, S']; omega
  have hpin_tight : ∀ z : Fin n × Fin n, HostVtx.pin z ∈ CV ↔ HostVtx.pbar z ∉ CV := by
    intro z
    have hle : (if HostVtx.pin z ∈ CV then 1 else 0) + (if HostVtx.pbar z ∈ CV then 1 else 0) = 1 := by
      have hsum_eq : ∑ z' : Fin n × Fin n,
          ((if HostVtx.pin z' ∈ CV then 1 else 0) + (if HostVtx.pbar z' ∈ CV then 1 else 0)) =
          ∑ _z' : Fin n × Fin n, 1 := by rw [h1_eq]; simp
      exact (Finset.sum_eq_sum_iff_of_le (fun z' _ => hpin_ge z')).mp hsum_eq.symm z (Finset.mem_univ z) |>.symm
    by_cases h1 : HostVtx.pin z ∈ CV <;> by_cases h2 : HostVtx.pbar z ∈ CV <;> simp [h1, h2] at hle ⊢
  have hbit_tight : ∀ (e : {e : Fin (t + 1) // e ≠ 0}) (b : Fin (h e.1)),
      (HostVtx.bit1 e b ∈ CV ∧ HostVtx.bit0in e b ∉ CV ∧ HostVtx.bit0out e b ∉ CV) ∨
      (HostVtx.bit1 e b ∉ CV ∧ HostVtx.bit0in e b ∈ CV ∧ HostVtx.bit0out e b ∈ CV) := by
    intro e b
    have he_eq : (∑ b' : Fin (h e.1),
        ((if HostVtx.bit1 e b' ∈ CV then 2 else 0) +
         (if HostVtx.bit0in e b' ∈ CV then 1 else 0) +
         (if HostVtx.bit0out e b' ∈ CV then 1 else 0))) = ∑ _b' : Fin (h e.1), 2 := by
      have hsum_eq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
        (f := fun e' : {e : Fin (t + 1) // e ≠ 0} => 2 * h e'.1)
        (g := fun e' => ∑ b' : Fin (h e'.1),
          ((if HostVtx.bit1 e' b' ∈ CV then 2 else 0) +
           (if HostVtx.bit0in e' b' ∈ CV then 1 else 0) +
           (if HostVtx.bit0out e' b' ∈ CV then 1 else 0)))
        (fun e' _ => by
          calc 2 * h e'.1 = ∑ _b' : Fin (h e'.1), 2 := by simp [Nat.mul_comm]
            _ ≤ _ := Finset.sum_le_sum (fun b' _ => hbit_ge e' b'))).mp h2_eq.symm e (Finset.mem_univ e)
      rw [← hsum_eq]; simp [Nat.mul_comm]
    have hb_eq : (if HostVtx.bit1 e b ∈ CV then 2 else 0) +
        (if HostVtx.bit0in e b ∈ CV then 1 else 0) +
        (if HostVtx.bit0out e b ∈ CV then 1 else 0) = 2 :=
      ((Finset.sum_eq_sum_iff_of_le (fun b' _ => hbit_ge e b')).mp he_eq.symm b (Finset.mem_univ b)).symm
    by_cases h1 : HostVtx.bit1 e b ∈ CV <;> by_cases h2 : HostVtx.bit0in e b ∈ CV <;>
    by_cases h3 : HostVtx.bit0out e b ∈ CV <;> simp [h1, h2, h3] at hb_eq ⊢
  have hch_omit : ∀ e : Fin (t + 1), ∃ (σ : LocalCfg par home W S' e) (k : Fin σ.wt),
      HostVtx.choice e σ k ∉ CV ∧
      ∀ (σ' : LocalCfg par home W S' e) (k' : Fin σ'.wt),
        HostVtx.choice e σ' k' ∉ CV → σ' = σ ∧ HEq k' k := by
    intro e
    have he_eq : (CV ∩ ChSet e).card = (ChSet e).card - 1 :=
      ((Finset.sum_eq_sum_iff_of_le (fun e' _ => hch_ge e')).mp h3_eq.symm e (Finset.mem_univ e)).symm
    have hdiff_card : (ChSet e \ CV).card = 1 := by
      have hpos : 1 ≤ (ChSet e).card := hCh_pos e
      have hsplit := Finset.card_sdiff_add_card_inter (ChSet e) CV
      rw [Finset.inter_comm] at hsplit
      omega
    rcases Finset.card_eq_one.mp hdiff_card with ⟨x0, hx0⟩
    have hx0_mem : x0 ∈ ChSet e \ CV := by rw [hx0]; exact Finset.mem_singleton_self x0
    rcases Finset.mem_sdiff.mp hx0_mem with ⟨hx0_ch, hx0_not⟩
    cases x0 with
    | choice e0 σ0 k0 =>
      have he0 : e0 = e := (Finset.mem_filter.mp hx0_ch).2
      subst he0
      refine ⟨σ0, k0, hx0_not, fun σ' k' hnot => ?_⟩
      have hm' : HostVtx.choice e0 σ' k' ∈ ChSet e0 \ CV :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hnot⟩
      rw [hx0, Finset.mem_singleton] at hm'
      cases hm'; exact ⟨rfl, HEq.rfl⟩
    | _ => exact (Finset.mem_filter.mp hx0_ch).2.elim
  let σPick (e : Fin (t + 1)) : LocalCfg par home W S' e := Classical.choose (hch_omit e)
  let kPick (e : Fin (t + 1)) : Fin (σPick e).wt := Classical.choose (Classical.choose_spec (hch_omit e))
  have hnotPick : ∀ e, HostVtx.choice e (σPick e) (kPick e) ∉ CV :=
    fun e => (Classical.choose_spec (Classical.choose_spec (hch_omit e))).1
  have huniqPick : ∀ e σ' k', HostVtx.choice e σ' k' ∉ CV → σ' = σPick e ∧ HEq k' (kPick e) :=
    fun e => (Classical.choose_spec (Classical.choose_spec (hch_omit e))).2
  have hcompat : ∀ (c : {c : Fin (t + 1) // c ≠ 0}),
      (σPick (par c.1)).ch ⟨c.1, c.2, rfl⟩ = (σPick c.1).U := by
    intro c
    apply hcode_inj c.1 ((σPick (par c.1)).hch ⟨c.1, c.2, rfl⟩) (σPick c.1).hU
    funext b
    cases hb1 : code c.1 ((σPick (par c.1)).ch ⟨c.1, c.2, rfl⟩) b <;>
    cases hb2 : code c.1 (σPick c.1).U b
    · rfl
    · exfalso
      have h0out : HostVtx.bit0out c b ∈ CV :=
        (hCV (.choice (par c.1) (σPick (par c.1)) (kPick (par c.1))) (.bit0out c b)
          (Or.inl ⟨rfl, hb1⟩)).resolve_left (hnotPick (par c.1))
      have h1bit : HostVtx.bit1 c b ∈ CV :=
        (hCV (.choice c.1 (σPick c.1) (kPick c.1)) (.bit1 c b)
          (Or.inl (Or.inl ⟨rfl, hb2⟩))).resolve_left (hnotPick c.1)
      rcases hbit_tight c b with ⟨_, _, hno⟩ | ⟨hn1, _, _⟩
      · exact hno h0out
      · exact hn1 h1bit
    · exfalso
      have h1bit : HostVtx.bit1 c b ∈ CV :=
        (hCV (.choice (par c.1) (σPick (par c.1)) (kPick (par c.1))) (.bit1 c b)
          (Or.inl (Or.inr ⟨rfl, hb1⟩))).resolve_left (hnotPick (par c.1))
      have h0in : HostVtx.bit0in c b ∈ CV :=
        (hCV (.choice c.1 (σPick c.1) (kPick c.1)) (.bit0in c b)
          (Or.inl ⟨rfl, hb2⟩)).resolve_left (hnotPick c.1)
      rcases hbit_tight c b with ⟨_, hni, _⟩ | ⟨hn1, _, _⟩
      · exact hni h0in
      · exact hn1 h1bit
    · rfl
  let x : Fin n → Fin n := fun j => (σPick (home j)).col ⟨j, rfl⟩
  have hx_sub : ∀ (d : ℕ) (e : Fin (t + 1)), t - e.val ≤ d →
      Set.InjOn x (↑(rowsFn par home e) : Set (Fin n)) ∧
      (rowsFn par home e).image x = (σPick e).U := by
    intro d
    induction d with
    | zero =>
      intro e he
      have hno_child : ∀ c : Fin (t + 1), c ≠ 0 → par c = e → False := by
        intro c hc0 hcp
        have hlt := hdec c hc0
        rw [hcp] at hlt
        have : c.val < t + 1 := c.isLt
        have : e.val < c.val := hlt
        omega
      have hrows_loc : rowsFn par home e = Finset.univ.filter (fun j : Fin n => home j = e) := by
        rw [hrows_part e]
        have hempty : Finset.univ.filter (fun c : Fin (t + 1) => c ≠ 0 ∧ par c = e) = ∅ := by
          ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨hc0, hcp⟩; exact hno_child c hc0 hcp
        rw [hempty, Finset.biUnion_empty, Finset.union_empty]
      constructor
      · intro j1 h1 j2 h2 hxeq
        have h1' : home j1 = e := by rw [hrows_loc] at h1; exact (Finset.mem_filter.mp h1).2
        have h2' : home j2 = e := by rw [hrows_loc] at h2; exact (Finset.mem_filter.mp h2).2
        have hc1 : x j1 = (σPick e).col ⟨j1, h1'⟩ := by subst h1'; rfl
        have hc2 : x j2 = (σPick e).col ⟨j2, h2'⟩ := by subst h2'; rfl
        rw [hc1, hc2] at hxeq
        exact congrArg Subtype.val ((σPick e).hinj hxeq)
      · rw [hrows_loc, (σPick e).hunion]
        have hbi_empty : Finset.univ.biUnion (σPick e).ch = ∅ := by
          ext col; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨c, _⟩; exact hno_child c.1 c.2.1 c.2.2
        rw [hbi_empty, Finset.union_empty]
        ext col
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
        constructor
        · rintro ⟨j, hj, rfl⟩; refine ⟨j, hj, ?_⟩; subst hj; rfl
        · rintro ⟨j, hj, rfl⟩; refine ⟨j, hj, ?_⟩; subst hj; rfl
    | succ d ih =>
      intro e he
      have hch_ih : ∀ c : {c : Fin (t + 1) // c ≠ 0 ∧ par c = e},
          Set.InjOn x (↑(rowsFn par home c.1) : Set (Fin n)) ∧
          (rowsFn par home c.1).image x = (σPick e).ch c := by
        intro c
        have hlt : e.val < c.1.val := by
          have h' : (par c.1).val < c.1.val := hdec c.1 c.2.1
          rwa [c.2.2] at h'
        have hres := ih c.1 (by omega)
        have hch_eq : (σPick e).ch c = (σPick c.1).U := by
          rcases c with ⟨c1, hc0, rfl⟩
          exact hcompat ⟨c1, hc0⟩
        rw [hch_eq]
        exact hres
      constructor
      · intro j1 h1 j2 h2 hxeq
        have h1' : j1 ∈ rowsFn par home e := h1
        have h2' : j2 ∈ rowsFn par home e := h2
        rw [hrows_part e] at h1' h2'
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and] at h1' h2'
        rcases h1' with hj1 | ⟨c1, hc1, hj1⟩
        · rcases h2' with hj2 | ⟨c2, hc2, hj2⟩
          · have h1c : x j1 = (σPick e).col ⟨j1, hj1⟩ := by subst hj1; rfl
            have h2c : x j2 = (σPick e).col ⟨j2, hj2⟩ := by subst hj2; rfl
            rw [h1c, h2c] at hxeq
            exact congrArg Subtype.val ((σPick e).hinj hxeq)
          · exfalso
            have h1c : x j1 = (σPick e).col ⟨j1, hj1⟩ := by subst hj1; rfl
            have h2in : x j2 ∈ (σPick e).ch ⟨c2, hc2⟩ :=
              (hch_ih ⟨c2, hc2⟩).2 ▸ Finset.mem_image_of_mem x hj2
            rw [← hxeq, h1c] at h2in
            exact (σPick e).hdisj_cl ⟨c2, hc2⟩ ⟨j1, hj1⟩ h2in
        · rcases h2' with hj2 | ⟨c2, hc2, hj2⟩
          · exfalso
            have h2c : x j2 = (σPick e).col ⟨j2, hj2⟩ := by subst hj2; rfl
            have h1in : x j1 ∈ (σPick e).ch ⟨c1, hc1⟩ :=
              (hch_ih ⟨c1, hc1⟩).2 ▸ Finset.mem_image_of_mem x hj1
            rw [hxeq, h2c] at h1in
            exact (σPick e).hdisj_cl ⟨c1, hc1⟩ ⟨j2, hj2⟩ h1in
          · by_cases hce : c1 = c2
            · subst hce
              exact (hch_ih ⟨c1, hc1⟩).1 hj1 hj2 hxeq
            · exfalso
              have h1in : x j1 ∈ (σPick e).ch ⟨c1, hc1⟩ :=
                (hch_ih ⟨c1, hc1⟩).2 ▸ Finset.mem_image_of_mem x hj1
              have h2in : x j2 ∈ (σPick e).ch ⟨c2, hc2⟩ :=
                (hch_ih ⟨c2, hc2⟩).2 ▸ Finset.mem_image_of_mem x hj2
              rw [hxeq] at h1in
              exact Finset.disjoint_left.mp
                ((σPick e).hdisj_cc ⟨c1, hc1⟩ ⟨c2, hc2⟩ (fun h => hce (congrArg Subtype.val h)))
                h1in h2in
      · rw [hrows_part e, (σPick e).hunion]
        ext col
        simp only [Finset.mem_image, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and, Subtype.exists]
        constructor
        · rintro ⟨j, hj | ⟨c, hc, hjc⟩, rfl⟩
          · left; refine ⟨j, hj, ?_⟩; subst hj; rfl
          · right; refine ⟨c, hc, ?_⟩
            rw [← (hch_ih ⟨c, hc⟩).2]
            exact Finset.mem_image_of_mem x hjc
        · rintro (⟨j, hj, rfl⟩ | ⟨c, hc, hcol⟩)
          · refine ⟨j, Or.inl hj, ?_⟩; subst hj; rfl
          · rw [← (hch_ih ⟨c, hc⟩).2] at hcol
            rcases Finset.mem_image.mp hcol with ⟨j, hjc, rfl⟩
            exact ⟨j, Or.inr ⟨c, hc, hjc⟩, rfl⟩
  have hx_root := hx_sub t 0 (by omega)
  have hx_inj : Function.Injective x := by
    intro j1 j2 heq
    have h1 : j1 ∈ rowsFn par home 0 := by rw [hrows0]; exact Finset.mem_univ j1
    have h2 : j2 ∈ rowsFn par home 0 := by rw [hrows0]; exact Finset.mem_univ j2
    exact hx_root.1 h1 h2 heq
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective x ⟨hx_inj, Finite.injective_iff_surjective.mp hx_inj⟩
  have hst_eq : ∀ e : Fin (t + 1), stateFn par home e π = (σPick e).U := by
    intro e
    exact (hx_sub t e (by omega)).2
  have hkept_π : keptFn par home S π := by
    intro e he
    rw [hst_eq e, ← hS'_ne0 e he]
    exact (σPick e).hU
  have hpos_π : 0 < massFn W π := by
    apply Finset.prod_pos
    intro j _
    have hp := (σPick (home j)).hpos
    by_contra h0
    have hw0 : W j (π j) = 0 := by omega
    have hprod0 : (∏ i : {i : Fin n // home i = home j}, W i.1 ((σPick (home j)).col i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨j, rfl⟩) hw0
    omega
  have hσ_eq : ∀ e : Fin (t + 1), σPick e = hostCfgOfPerm W par home hpar0 hdec S π hkept_π hpos_π e := by
    intro e
    apply LocalCfg.ext
    · exact (hst_eq e).symm
    · funext c
      rcases c with ⟨c1, hc0, rfl⟩
      exact (hcompat ⟨c1, hc0⟩).trans (hst_eq c1).symm
    · funext j
      rcases j with ⟨j1, rfl⟩
      rfl
  let copy : ∀ e : Fin (t + 1), Fin (hostCfgOfPerm W par home hpar0 hdec S π hkept_π hpos_π e).wt :=
    fun e => (hσ_eq e) ▸ kPick e
  have hcopy_heq : ∀ e : Fin (t + 1), HEq (copy e) (kPick e) := by
    intro e
    have haux : ∀ {σ1 σ2 : LocalCfg par home W S' e} (h : σ1 = σ2) (k : Fin σ1.wt),
        HEq (h ▸ k : Fin σ2.wt) k := by rintro σ1 _ rfl k; rfl
    exact haux (hσ_eq e) (kPick e)
  refine ⟨π, hkept_π, hpos_π, copy, ?_⟩
  ext v0
  cases v0 with
  | pin z =>
    rcases z with ⟨j, c⟩
    simp only [hostMakeCV, Finset.mem_filter, Finset.mem_univ, true_and]
    have hj_eq : (σPick (home j)).col ⟨j, rfl⟩ = π j := rfl
    by_cases hc : π j = c
    · simp only [hc, iff_true]
      exact (hCV (.choice (home j) (σPick (home j)) (kPick (home j))) (.pin (j, c))
        (Or.inl ⟨rfl, hj_eq.trans hc⟩)).resolve_left (hnotPick (home j))
    · simp only [hc, iff_false]
      have hpbar : HostVtx.pbar (j, c) ∈ CV :=
        (hCV (.choice (home j) (σPick (home j)) (kPick (home j))) (.pbar (j, c))
          (Or.inl ⟨rfl, by rw [hj_eq]; exact hc⟩)).resolve_left (hnotPick (home j))
      exact fun hpin => (hpin_tight (j, c)).mp hpin hpbar
  | pbar z =>
    rcases z with ⟨j, c⟩
    simp only [hostMakeCV, Finset.mem_filter, Finset.mem_univ, true_and]
    have hj_eq : (σPick (home j)).col ⟨j, rfl⟩ = π j := rfl
    by_cases hc : π j = c
    · simp only [hc, ne_eq, not_true_eq_false, iff_false]
      have hpin : HostVtx.pin (j, c) ∈ CV :=
        (hCV (.choice (home j) (σPick (home j)) (kPick (home j))) (.pin (j, c))
          (Or.inl ⟨rfl, hj_eq.trans hc⟩)).resolve_left (hnotPick (home j))
      exact (hpin_tight (j, c)).mp hpin
    · simp only [hc, ne_eq, not_false_eq_true, iff_true]
      exact (hCV (.choice (home j) (σPick (home j)) (kPick (home j))) (.pbar (j, c))
        (Or.inl ⟨rfl, by rw [hj_eq]; exact hc⟩)).resolve_left (hnotPick (home j))
  | bit1 e b =>
    simp only [hostMakeCV, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hcb : code e.1 (stateFn par home e.1 π) b
    · simp only [Bool.false_eq_true, iff_false]
      have hcb' : code e.1 (σPick e.1).U b = false := by rw [← hst_eq e.1]; exact hcb
      have h0in : HostVtx.bit0in e b ∈ CV :=
        (hCV (.choice e.1 (σPick e.1) (kPick e.1)) (.bit0in e b)
          (Or.inl ⟨rfl, hcb'⟩)).resolve_left (hnotPick e.1)
      rcases hbit_tight e b with ⟨_, hni, _⟩ | ⟨hn1, _, _⟩
      · exact absurd h0in hni
      · exact hn1
    · simp only [iff_true]
      have hcb' : code e.1 (σPick e.1).U b = true := by rw [← hst_eq e.1]; exact hcb
      exact (hCV (.choice e.1 (σPick e.1) (kPick e.1)) (.bit1 e b)
        (Or.inl (Or.inl ⟨rfl, hcb'⟩))).resolve_left (hnotPick e.1)
  | bit0in e b =>
    simp only [hostMakeCV, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hcb : code e.1 (stateFn par home e.1 π) b
    · simp only [iff_true]
      have hcb' : code e.1 (σPick e.1).U b = false := by rw [← hst_eq e.1]; exact hcb
      exact (hCV (.choice e.1 (σPick e.1) (kPick e.1)) (.bit0in e b)
        (Or.inl ⟨rfl, hcb'⟩)).resolve_left (hnotPick e.1)
    · simp only [Bool.true_eq_false, iff_false]
      have hcb' : code e.1 (σPick e.1).U b = true := by rw [← hst_eq e.1]; exact hcb
      have h1b : HostVtx.bit1 e b ∈ CV :=
        (hCV (.choice e.1 (σPick e.1) (kPick e.1)) (.bit1 e b)
          (Or.inl (Or.inl ⟨rfl, hcb'⟩))).resolve_left (hnotPick e.1)
      rcases hbit_tight e b with ⟨_, hni, _⟩ | ⟨hn1, _, _⟩
      · exact hni
      · exact absurd h1b hn1
  | bit0out e b =>
    simp only [hostMakeCV, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hcb : code e.1 (stateFn par home e.1 π) b
    · simp only [iff_true]
      have hcb' : code e.1 (σPick e.1).U b = false := by rw [← hst_eq e.1]; exact hcb
      have h0in : HostVtx.bit0in e b ∈ CV :=
        (hCV (.choice e.1 (σPick e.1) (kPick e.1)) (.bit0in e b)
          (Or.inl ⟨rfl, hcb'⟩)).resolve_left (hnotPick e.1)
      rcases hbit_tight e b with ⟨_, hni, _⟩ | ⟨_, _, ho⟩
      · exact absurd h0in hni
      · exact ho
    · simp only [Bool.true_eq_false, iff_false]
      have hcb' : code e.1 (σPick e.1).U b = true := by rw [← hst_eq e.1]; exact hcb
      have h1b : HostVtx.bit1 e b ∈ CV :=
        (hCV (.choice e.1 (σPick e.1) (kPick e.1)) (.bit1 e b)
          (Or.inl (Or.inl ⟨rfl, hcb'⟩))).resolve_left (hnotPick e.1)
      rcases hbit_tight e b with ⟨_, _, hno⟩ | ⟨hn1, _, _⟩
      · exact hno
      · exact absurd h1b hn1
  | choice e σ k =>
    simp only [hostMakeCV, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hmem ⟨hσ, hk⟩
      have hσ' : σ = σPick e := hσ.trans (hσ_eq e).symm
      have hk' : HEq k (kPick e) := hk.trans (hcopy_heq e)
      have hnot := hnotPick e
      subst hσ'
      cases eq_of_heq hk'
      exact hnot hmem
    · intro hnot
      by_contra hnotCV
      rcases huniqPick e σ k hnotCV with ⟨hσ, hk⟩
      apply hnot
      exact ⟨hσ.trans (hσ_eq e), hk.trans (hcopy_heq e).symm⟩

private lemma build_clean_host {n t : ℕ} (W : Fin n → Fin n → ℕ)
    (par : Fin (t + 1) → Fin (t + 1)) (home : Fin n → Fin (t + 1)) (h : Fin (t + 1) → ℕ)
    (hpar0 : par 0 = 0) (hdec : ∀ e, e ≠ 0 → par e < e) (hh0 : h 0 = 0)
    (S : Fin (t + 1) → Finset (Finset (Fin n))) (hScard : ∀ e, (S e).card ≤ 2 ^ h e)
    (hlive : ∃ π : Equiv.Perm (Fin n), keptFn par home S π ∧ 0 < massFn W π) :
    hostFn par home h true (pruneFn W par home S) := by
  let S' := hostS' S
  have hS'_card : ∀ e, (S' e).card ≤ 2 ^ h e := by
    intro e; by_cases he : e = 0
    · simp [S', hostS', he, hh0]
    · simp only [S', hostS', he, ↓reduceIte]; exact hScard e
  have hex_code : ∀ e : Fin (t + 1), ∃ code : Finset (Fin n) → (Fin (h e) → Bool),
      Set.InjOn code (S' e) := by
    intro e
    have hle : Fintype.card (S' e) ≤ Fintype.card (Fin (h e) → Bool) := by
      simp only [Fintype.card_coe, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      exact hS'_card e
    rcases Function.Embedding.nonempty_of_card_le hle with ⟨emb⟩
    refine ⟨fun U => if hU : U ∈ S' e then emb ⟨U, hU⟩ else (fun _ => false), ?_⟩
    intro U1 hU1 U2 hU2 heq
    have h1 : U1 ∈ S' e := hU1
    have h2 : U2 ∈ S' e := hU2
    simp only [h1, h2, ↓reduceDIte] at heq
    exact congrArg Subtype.val (emb.injective heq)
  let code (e : Fin (t + 1)) : Finset (Fin n) → (Fin (h e) → Bool) := Classical.choose (hex_code e)
  have hcode_inj : ∀ e, Set.InjOn (code e) (S' e) := fun e => Classical.choose_spec (hex_code e)
  let cfgOfPerm := hostCfgOfPerm W par home hpar0 hdec S
  haveI : Finite (HostVtx par home W h S') := hostVtx_finite par home W h S'
  haveI : Fintype (HostVtx par home W h S') := Fintype.ofFinite _
  haveI : ∀ e, Finite (LocalCfg par home W S' e) := localCfg_finite par home W S'
  haveI : ∀ e, Fintype (LocalCfg par home W S' e) := fun e => Fintype.ofFinite _
  let V := HostVtx par home W h S'
  let eFin : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let v := Fintype.card V
  let nodeOf : V → Fin (t + 1)
    | .pin (j, _) => home j
    | .pbar (j, _) => home j
    | .bit1 e _ => e.1
    | .bit0in e _ => e.1
    | .bit0out e _ => par e.1
    | .choice e _ _ => e
  let wtV : V → ℕ := hostWtV
  let dirAdj : V → V → Prop := hostDirAdj code
  let GV : SimpleGraph V := hostGV code
  let G : SimpleGraph (Fin v) := GV.map eFin.toEmbedding
  have hG_adj : ∀ a b : Fin v, G.Adj a b ↔ GV.Adj (eFin.symm a) (eFin.symm b) := by
    intro a b
    dsimp only [G]
    rw [SimpleGraph.map_adj]
    constructor
    · rintro ⟨x, y, hxy, hx, hy⟩
      have hx' : x = eFin.symm a := by rw [← hx]; exact (eFin.symm_apply_apply x).symm
      have hy' : y = eFin.symm b := by rw [← hy]; exact (eFin.symm_apply_apply y).symm
      rwa [hx', hy'] at hxy
    · intro hxy
      exact ⟨eFin.symm a, eFin.symm b, hxy, eFin.apply_symm_apply a, eFin.apply_symm_apply b⟩
  let w : Fin v → ℕ := fun a => wtV (eFin.symm a)
  let p : Fin n × Fin n → Fin v := fun z => eFin (.pin z)
  let D : Fin (t + 1) → Finset (Fin v) := fun e =>
    if he : e = 0 then ∅
    else (Finset.univ : Finset (Fin (h e))).image (fun b => eFin (.bit1 ⟨e, he⟩ b))
  let A : Fin (t + 1) → Finset (Fin v) := fun f =>
    Finset.univ.filter (fun a : Fin v => anc par (nodeOf (eFin.symm a)) f)
  let ChSet := hostChSet par home W h S'
  have hCh_pos : ∀ e : Fin (t + 1), 1 ≤ (ChSet e).card := by
    intro e
    rcases hlive with ⟨π0, hkept0, hpos0⟩
    let σ0 := cfgOfPerm π0 hkept0 hpos0 e
    have hmem : HostVtx.choice e σ0 ⟨0, σ0.hpos⟩ ∈ ChSet e :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    exact Finset.card_pos.mpr ⟨_, hmem⟩
  let K : ℕ := hostK par home W h S'
  let toV (C : Finset (Fin v)) : Finset V := C.map eFin.symm.toEmbedding
  have htoV_mem : ∀ C x, x ∈ toV C ↔ eFin x ∈ C := by
    intro C x
    simp only [toV, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨a, ha, rfl⟩; simpa using ha
    · intro h; exact ⟨eFin x, h, eFin.symm_apply_apply x⟩
  have htoV_sum : ∀ C : Finset (Fin v), C.sum w = (toV C).sum wtV := by
    intro C
    dsimp only [toV, w]
    rw [Finset.sum_map]
    rfl
  have htoV_cov : ∀ C : Finset (Fin v), coverFn G C ↔ (∀ x y : V, GV.Adj x y → x ∈ toV C ∨ y ∈ toV C) := by
    intro C
    constructor
    · intro hC x y hxy
      have hadj : G.Adj (eFin x) (eFin y) := (hG_adj _ _).mpr (by simpa using hxy)
      rcases hC _ _ hadj with h1 | h2
      · exact Or.inl ((htoV_mem C x).mpr h1)
      · exact Or.inr ((htoV_mem C y).mpr h2)
    · intro hC a b hab
      rcases hC (eFin.symm a) (eFin.symm b) ((hG_adj a b).mp hab) with h1 | h2
      · left; simpa [htoV_mem] using h1
      · right; simpa [htoV_mem] using h2
  let makeCV := hostMakeCV W par home h hpar0 hdec S code
  have hcov_ge_K : ∀ CV : Finset V, (∀ x y, GV.Adj x y → x ∈ CV ∨ y ∈ CV) → K ≤ CV.sum wtV :=
    host_cov_ge_K W par home h S' code
  have hmakeCV_valid := host_makeCV_valid W par home h hpar0 hdec S code
  have hmin_char := host_min_char W par home h hpar0 hdec S code hcode_inj hCh_pos

  refine ⟨v, K, G, w, p, ∅, ∅, D, A, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro z1 z2 h
    have := eFin.injective h
    cases this; rfl
  ·
    intro e z hmem
    by_cases he : e = 0
    · simp [D, he] at hmem
    · simp only [D, he, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and] at hmem
      rcases hmem with ⟨b, hb⟩
      have := eFin.injective hb
      cases this
  ·
    intro e
    by_cases he : e = 0
    · simp [D, he]
    · simp only [D, he, ↓reduceDIte]
      rw [Finset.card_image_of_injective _ (fun b1 b2 hb => by
        have := eFin.injective hb; cases this; rfl)]
      simp
  ·
    intro f hf0
    constructor
    · intro j c
      simp only [A, p, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply,
        nodeOf, rowsFn]
      rfl
    · intro a b hab haD hbD
      have hadj : GV.Adj (eFin.symm a) (eFin.symm b) := (hG_adj a b).mp hab
      have hnotD_V : ∀ x : V, eFin x ∉ D f → ∀ (e : {e : Fin (t + 1) // e ≠ 0}) (b : Fin (h e.1)),
          x = HostVtx.bit1 e b → e.1 ≠ f := by
        intro x hx e b hxb heq
        apply hx
        simp only [D, hf0, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨heq ▸ b, ?_⟩
        congr 1; subst hxb; cases e; dsimp only at heq; subst heq; rfl
      have hdir_sep : ∀ x y : V, dirAdj x y → eFin x ∉ D f → eFin y ∉ D f →
          (anc par (nodeOf x) f ↔ anc par (nodeOf y) f) := by
        intro x y hxy hxD hyD
        cases x with
        | pin z1 =>
          cases y with
          | pbar z2 => rcases hxy with rfl; rfl
          | _ => exact False.elim hxy
        | bit0in e1 b1 =>
          cases y with
          | bit1 e2 b2 => rcases hxy with ⟨rfl, _⟩; rfl
          | _ => exact False.elim hxy
        | bit0out e1 b1 =>
          cases y with
          | bit1 e2 b2 =>
            rcases hxy with ⟨rfl, _⟩
            have hne : e1.1 ≠ f := hnotD_V _ hyD e1 b2 rfl
            exact (anc_par_iff par hne).symm
          | _ => exact False.elim hxy
        | choice e1 σ1 k1 =>
          cases y with
          | choice e2 σ2 k2 => rcases hxy with ⟨rfl, _⟩; rfl
          | pin z => rcases z with ⟨j, c⟩; rcases hxy with ⟨rfl, _⟩; rfl
          | pbar z => rcases z with ⟨j, c⟩; rcases hxy with ⟨rfl, _⟩; rfl
          | bit1 c b =>
            rcases hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · rfl
            · have hne : c.1 ≠ f := hnotD_V _ hyD c b rfl
              exact (anc_par_iff par hne).symm
          | bit0in c b => rcases hxy with ⟨rfl, _⟩; rfl
          | bit0out c b => rcases hxy with ⟨rfl, _⟩; rfl
        | _ => cases y <;> exact False.elim hxy
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      have haD' : eFin (eFin.symm a) ∉ D f := by simpa using haD
      have hbD' : eFin (eFin.symm b) ∉ D f := by simpa using hbD
      rcases hadj with h1 | h2
      · exact hdir_sep _ _ h1 haD' hbD'
      · exact (hdir_sep _ _ h2 hbD' haD').symm
  ·
    intro _
    refine ⟨rfl, rfl, ?_, ?_, ?_⟩
    · intro a; dsimp only [w]; cases eFin.symm a <;> simp [wtV, hostWtV]
    · intro z; simp [w, p, wtV, hostWtV]
    · intro e1 e2 hne
      rw [Finset.disjoint_left]
      intro a h1 h2
      by_cases he1 : e1 = 0
      · simp [D, he1] at h1
      · by_cases he2 : e2 = 0
        · simp [D, he2] at h2
        · simp only [D, he1, he2, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
          rcases h1 with ⟨b1, rfl⟩
          rcases h2 with ⟨b2, heq⟩
          have := eFin.injective heq
          cases this; exact hne rfl
  ·
    rcases hlive with ⟨π0, hkept0, hpos0⟩
    let copy0 : ∀ e : Fin (t + 1), Fin (cfgOfPerm π0 hkept0 hpos0 e).wt :=
      fun e => ⟨0, (cfgOfPerm π0 hkept0 hpos0 e).hpos⟩
    let CV0 := makeCV π0 hkept0 hpos0 copy0
    let C0 : Finset (Fin v) := CV0.map eFin.toEmbedding
    have htoV0 : toV C0 = CV0 := by
      ext x; simp [htoV_mem, C0]
    have hv0 := hmakeCV_valid π0 hkept0 hpos0 copy0
    exact ⟨C0, (htoV_cov C0).mpr (htoV0.symm ▸ hv0.1), (htoV_sum C0).trans (htoV0.symm ▸ hv0.2.1)⟩
  ·
    intro C hC
    rw [htoV_sum C]
    exact hcov_ge_K (toV C) ((htoV_cov C).mp hC)
  ·
    intro X
    dsimp only [pruneFn]
    by_cases hX : ∃ π : Equiv.Perm (Fin n), wordFn (fun j => π j) = X ∧ keptFn par home S π ∧ 0 < massFn W π
    · rcases hX with ⟨π, hπX, hkept_π, hpos_π⟩
      have hLHS : (∑ π' : Equiv.Perm (Fin n),
          if wordFn (fun j => π' j) = X ∧ keptFn par home S π' then massFn W π' else 0) = massFn W π := by
        rw [Finset.sum_eq_single π]
        · simp [hπX, hkept_π]
        · intro π' _ hne
          have : ¬ (wordFn (fun j => π' j) = X ∧ keptFn par home S π') := fun ⟨hw, _⟩ =>
            hne (Equiv.ext (congrFun (wordFn_inj (hw.trans hπX.symm))))
          simp [this]
        · intro h; exact absurd (Finset.mem_univ π) h
      rw [hLHS]
      have hmass_prod : massFn W π = ∏ e : Fin (t + 1), (cfgOfPerm π hkept_π hpos_π e).wt := by
        dsimp only [massFn, LocalCfg.wt, cfgOfPerm, hostCfgOfPerm]
        rw [← Finset.prod_fiberwise_of_maps_to (g := home) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        apply Finset.prod_congr rfl; intro e _
        symm
        apply Finset.prod_bij (fun (j : {j : Fin n // home j = e}) _ => j.1)
        · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
        · intro j1 _ j2 _ h; exact Subtype.ext h
        · intro j hj; exact ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [hmass_prod]
      have hcard_copies : (∏ e : Fin (t + 1), (cfgOfPerm π hkept_π hpos_π e).wt) =
          Fintype.card (∀ e : Fin (t + 1), Fin (cfgOfPerm π hkept_π hpos_π e).wt) := by
        simp [Fintype.card_pi]
      rw [hcard_copies, ← Finset.card_univ]
      apply Finset.card_bij (fun copy _ => (makeCV π hkept_π hpos_π copy).map eFin.toEmbedding)
      · intro copy _
        let C := (makeCV π hkept_π hpos_π copy).map eFin.toEmbedding
        have htoVC : toV C = makeCV π hkept_π hpos_π copy := by ext x; simp [htoV_mem, C]
        have hv := hmakeCV_valid π hkept_π hpos_π copy
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (htoV_cov C).mpr (htoVC.symm ▸ hv.1),
          (htoV_sum C).trans (htoVC.symm ▸ hv.2.1), Finset.empty_subset _, Finset.disjoint_empty_right _,
          fun z => ?_⟩
        rw [← hπX, hv.2.2 z]
        simp only [C, p, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.apply_eq_iff_eq, exists_eq_right]
        rfl
      · intro copy1 _ copy2 _ heq
        have hCV_eq : makeCV π hkept_π hpos_π copy1 = makeCV π hkept_π hpos_π copy2 := by
          ext x
          have h := Finset.ext_iff.mp heq (eFin x)
          simpa using h
        funext e
        have hnot1 : HostVtx.choice e (cfgOfPerm π hkept_π hpos_π e) (copy1 e) ∉
            makeCV π hkept_π hpos_π copy1 := fun hm => (Finset.mem_filter.mp hm).2 ⟨rfl, HEq.rfl⟩
        rw [hCV_eq] at hnot1
        have h1' : cfgOfPerm π hkept_π hpos_π e = cfgOfPerm π hkept_π hpos_π e ∧ HEq (copy1 e) (copy2 e) := by
          by_contra hnot
          exact hnot1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
        exact eq_of_heq h1'.2
      · intro C hC
        rcases Finset.mem_filter.mp hC with ⟨_, hcov, hsum, _, _, hmatch⟩
        rcases hmin_char (toV C) ((htoV_cov C).mp hcov) ((htoV_sum C).symm.trans hsum) with
          ⟨π', hkept', hpos', copy', hCV_eq⟩
        have hπ_eq : π' = π := by
          have hw_eq : wordFn (fun j => π' j) = wordFn (fun j => π j) := by
            ext z
            rw [(hmakeCV_valid π' hkept' hpos' copy').2.2 z, ← hCV_eq, htoV_mem, ← hmatch z, ← hπX]
          exact Equiv.ext (congrFun (wordFn_inj hw_eq))
        subst hπ_eq
        refine ⟨copy', Finset.mem_univ _, ?_⟩
        ext a
        have h := Finset.ext_iff.mp hCV_eq (eFin.symm a)
        simp only [htoV_mem, Equiv.apply_symm_apply] at h
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact (h.mpr (by simpa using hx))
        · intro ha; exact ⟨eFin.symm a, h.mp ha, eFin.apply_symm_apply a⟩
    · have hLHS : (∑ π' : Equiv.Perm (Fin n),
          if wordFn (fun j => π' j) = X ∧ keptFn par home S π' then massFn W π' else 0) = 0 := by
        apply Finset.sum_eq_zero; intro π' _
        split_ifs with hcond
        · by_contra hne
          exact hX ⟨π', hcond.1, hcond.2, Nat.pos_of_ne_zero hne⟩
        · rfl
      rw [hLHS]; symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro C _ hcond
      rcases hcond with ⟨hcov, hsum, _, _, hmatch⟩
      rcases hmin_char (toV C) ((htoV_cov C).mp hcov) ((htoV_sum C).symm.trans hsum) with
        ⟨π', hkept', hpos', copy', hCV_eq⟩
      apply hX
      refine ⟨π', ?_, hkept', hpos'⟩
      ext z
      rw [(hmakeCV_valid π' hkept' hpos' copy').2.2 z, ← hCV_eq, htoV_mem, ← hmatch z]

end CleanHost

private lemma main_clean (n t : ℕ) (W : Fin n → Fin n → ℕ)
    (par : Fin (t + 1) → Fin (t + 1)) (home : Fin n → Fin (t + 1)) (h : Fin (t + 1) → ℕ)
    (hpar0 : par 0 = 0) (hdec : ∀ e, e ≠ 0 → par e < e) (hh0 : h 0 = 0)
    (hlive : ∃ π : Equiv.Perm (Fin n), 0 < massFn W π)
    (F : Finset (Fin n × Fin n) → ℕ) (hhost : hostFn par home h false F) :
    ∃ S : Fin (t + 1) → Finset (Finset (Fin n)), (∀ e, (S e).card ≤ 2 ^ h e) ∧
      hostFn par home h true (pruneFn W par home S) ∧
      (∑ π : Equiv.Perm (Fin n), if keptFn par home S π then 0 else massFn W π) ≤
        (∑ π : Equiv.Perm (Fin n), (massFn W π - F (wordFn (fun j => π j)))) +
        ∑ x : Fin n → Fin n, cutsFn par home x * F (wordFn x) := by
  classical
  rcases cut_majority_bound par home h F hhost with ⟨S0, hS0_card, hS0_cut⟩
  have hS0_loss :
      (∑ π : Equiv.Perm (Fin n), if keptFn par home S0 π then 0 else massFn W π) ≤
        (∑ π : Equiv.Perm (Fin n), (massFn W π - F (wordFn (fun j => π j)))) +
        ∑ x : Fin n → Fin n, cutsFn par home x * F (wordFn x) := by
    have h1 : (∑ π : Equiv.Perm (Fin n), if keptFn par home S0 π then 0 else massFn W π) ≤
        (∑ π : Equiv.Perm (Fin n), (massFn W π - F (wordFn (fun j => π j)))) +
        (∑ π : Equiv.Perm (Fin n), if keptFn par home S0 π then 0 else F (wordFn (fun j => π j))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro π _
      by_cases hk : keptFn par home S0 π <;> simp [hk] <;> omega
    have h2 : (∑ π : Equiv.Perm (Fin n), if keptFn par home S0 π then 0 else F (wordFn (fun j => π j))) ≤
        ∑ e ∈ Finset.univ.filter (fun e : Fin (t + 1) => e ≠ 0),
          ∑ π : Equiv.Perm (Fin n), if stateFn par home e π ∉ S0 e then F (wordFn (fun j => π j)) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum; intro π _
      by_cases hk : keptFn par home S0 π
      · simp [hk]
      · simp only [hk, ↓reduceIte]
        have hex : ∃ e : Fin (t + 1), e ≠ 0 ∧ stateFn par home e π ∉ S0 e := by
          dsimp only [keptFn] at hk
          push Not at hk; exact hk
        rcases hex with ⟨e0, he0, hnot⟩
        have he0_mem : e0 ∈ Finset.univ.filter (fun e : Fin (t + 1) => e ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ e0, he0⟩
        have hle := Finset.single_le_sum
          (f := fun e : Fin (t + 1) => if stateFn par home e π ∉ S0 e then F (wordFn (fun j => π j)) else 0)
          (fun _ _ => Nat.zero_le _) he0_mem
        simpa [hnot] using hle
    have h3 : (∑ e ∈ Finset.univ.filter (fun e : Fin (t + 1) => e ≠ 0),
          ∑ π : Equiv.Perm (Fin n), if stateFn par home e π ∉ S0 e then F (wordFn (fun j => π j)) else 0) ≤
        ∑ x : Fin n → Fin n, cutsFn par home x * F (wordFn x) := by
      calc _ ≤ ∑ e ∈ Finset.univ.filter (fun e : Fin (t + 1) => e ≠ 0),
            ∑ x : Fin n → Fin n,
              if ¬ Function.Injective x ∧ Set.InjOn x (↑(rowsFn par home e) : Set (Fin n)) ∧
                  Set.InjOn x (↑(rowsFn par home e) : Set (Fin n))ᶜ
              then F (wordFn x) else 0 :=
            Finset.sum_le_sum (fun e he => hS0_cut e (Finset.mem_filter.mp he).2)
        _ = ∑ x : Fin n → Fin n,
            ∑ e ∈ Finset.univ.filter (fun e : Fin (t + 1) => e ≠ 0),
              if ¬ Function.Injective x ∧ Set.InjOn x (↑(rowsFn par home e) : Set (Fin n)) ∧
                  Set.InjOn x (↑(rowsFn par home e) : Set (Fin n))ᶜ
              then F (wordFn x) else 0 := Finset.sum_comm
        _ = ∑ x : Fin n → Fin n, cutsFn par home x * F (wordFn x) := by
            apply Finset.sum_congr rfl; intro x _
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
            apply congrArg (· * F (wordFn x))
            dsimp only [cutsFn]
            apply congrArg Finset.card
            ext e
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  by_cases hsurv : ∃ π : Equiv.Perm (Fin n), keptFn par home S0 π ∧ 0 < massFn W π
  · exact ⟨S0, hS0_card, build_clean_host W par home h hpar0 hdec hh0 S0 hS0_card hsurv, hS0_loss⟩
  · push Not at hsurv
    rcases hlive with ⟨π0, hpos0⟩
    let S1 : Fin (t + 1) → Finset (Finset (Fin n)) := fun e => {stateFn par home e π0}
    have hS1_card : ∀ e, (S1 e).card ≤ 2 ^ h e := fun e => by
      simp only [S1, Finset.card_singleton]; exact Nat.one_le_two_pow
    have hS1_live : ∃ π : Equiv.Perm (Fin n), keptFn par home S1 π ∧ 0 < massFn W π :=
      ⟨π0, fun e _ => Finset.mem_singleton_self _, hpos0⟩
    have hS1_le_S0 :
        (∑ π : Equiv.Perm (Fin n), if keptFn par home S1 π then 0 else massFn W π) ≤
        (∑ π : Equiv.Perm (Fin n), if keptFn par home S0 π then 0 else massFn W π) := by
      apply Finset.sum_le_sum; intro π _
      by_cases h0 : keptFn par home S0 π
      · have hm0 : massFn W π = 0 := Nat.eq_zero_of_le_zero (hsurv π h0)
        simp [h0, hm0]
      · simp only [h0, ↓reduceIte]
        split_ifs <;> omega
    exact ⟨S1, hS1_card, build_clean_host W par home h hpar0 hdec hh0 S1 hS1_card hS1_live,
      le_trans hS1_le_S0 hS0_loss⟩

end PEqualNP.Outside.L_lib_1619

theorem PEqualNP.Outside.L_lib_1619 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n t : Nat) (W : Fin n → Fin n → Nat),
  let J := Fin (t+1)
  ∀ (par : J → J) (home : Fin n → J) (h : J → Nat),
  par 0 = 0 → (∀ e, e ≠ 0 → par e < e) → h 0 = 0 →
  let rows := fun e : J => Finset.univ.filter (fun j : Fin n =>
    ∃ m : Nat, (par^[m]) (home j) = e)
  let word := fun (x : Fin n → Fin n) => Finset.univ.image (fun j => (j, x j))
  let mass := fun π : Equiv.Perm (Fin n) => ∏ j, W j (π j)
  (∃ π, 0 < mass π) →
  let state := fun (e : J) (π : Equiv.Perm (Fin n)) => (rows e).image (fun j => π j)
  let kept := fun (S : J → Finset (Finset (Fin n))) (π : Equiv.Perm (Fin n)) =>
    ∀ e : J, e ≠ 0 → state e π ∈ S e
  let prune := fun (S : J → Finset (Finset (Fin n))) (X : Finset (Fin n × Fin n)) =>
    ∑ π : Equiv.Perm (Fin n), if word (fun j => π j) = X ∧ kept S π then mass π else 0
  let cuts := fun x : Fin n → Fin n => (Finset.univ.filter (fun e : J =>
    e ≠ 0 ∧ ¬ Function.Injective x ∧ Set.InjOn x (↑(rows e) : Set (Fin n)) ∧
      Set.InjOn x (↑(rows e) : Set (Fin n))ᶜ)).card
  let host := fun (clean : Bool) (F : Finset (Fin n × Fin n) → Nat) =>
    ∃ (v K : Nat) (G : SimpleGraph (Fin v)) (w : Fin v → Nat)
      (p : Fin n × Fin n → Fin v) (I O : Finset (Fin v)) (D A : J → Finset (Fin v)),
      Function.Injective p ∧ (∀ e z, p z ∉ D e) ∧ (∀ e, (D e).card ≤ h e) ∧
      (∀ e : J, e ≠ 0 → (∀ j c, p (j,c) ∈ A e ↔ j ∈ rows e) ∧
        ∀ a b, G.Adj a b → a ∉ D e → b ∉ D e → (a ∈ A e ↔ b ∈ A e)) ∧
      (clean = true → I = ∅ ∧ O = ∅ ∧ (∀ z, 0 < w z) ∧ (∀ z, w (p z) = 1) ∧
        ∀ e f, e ≠ f → Disjoint (D e) (D f)) ∧
      let cover := fun C : Finset (Fin v) => ∀ a b, G.Adj a b → a ∈ C ∨ b ∈ C
      (∃ C, cover C ∧ C.sum w = K) ∧ (∀ C, cover C → K ≤ C.sum w) ∧
      ∀ X, F X = (Finset.univ.filter (fun C : Finset (Fin v) =>
        cover C ∧ C.sum w = K ∧ I ⊆ C ∧ Disjoint C O ∧
        ∀ z, z ∈ X ↔ p z ∈ C)).card
  ∀ F, host false F →
    ∃ S : J → Finset (Finset (Fin n)), (∀ e, (S e).card ≤ 2 ^ h e) ∧
      host true (prune S) ∧
      (∑ π : Equiv.Perm (Fin n), if kept S π then 0 else mass π) ≤
        (∑ π : Equiv.Perm (Fin n), (mass π - F (word (fun j => π j)))) +
        ∑ x : Fin n → Fin n, cuts x * F (word x)) := by
  dsimp only
  intro n t W par home h hpar0 hdec hh0 hlive F hhost
  have hsum_eq : ∀ {α : Type} {i1 i2 : Fintype α} {f g : α → ℕ},
      (∀ a, f a = g a) →
      @Finset.sum _ _ _ (@Finset.univ α i1) f = @Finset.sum _ _ _ (@Finset.univ α i2) g := by
    intro α i1 i2 f g hfg
    exact Finset.sum_congr (by ext a; simp) (fun a _ => hfg a)
  have hcard_filt : ∀ {α : Type} {i1 i2 : Fintype α} {p q : α → Prop}
      {dp : DecidablePred p} {dq : DecidablePred q},
      (∀ a, p a ↔ q a) →
      (@Finset.filter α p dp (@Finset.univ α i1)).card =
      (@Finset.filter α q dq (@Finset.univ α i2)).card := by
    intro α i1 i2 p q dp dq hpq
    apply congrArg Finset.card; ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hpq a
  have hrows_eq : ∀ e : Fin (t + 1),
      @Finset.filter (Fin n) (fun j => ∃ m : ℕ, (par^[m]) (home j) = e)
        (fun j => Classical.propDecidable _) Finset.univ =
      PEqualNP.Outside.L_lib_1619.rowsFn par home e := by
    intro e; ext j
    simp only [PEqualNP.Outside.L_lib_1619.rowsFn, Finset.mem_filter, Finset.mem_univ, true_and]
  have hword_eq : ∀ x : Fin n → Fin n,
      @Finset.image (Fin n) (Fin n × Fin n) (fun a b => Classical.propDecidable (a = b))
        (fun j => (j, x j)) Finset.univ = PEqualNP.Outside.L_lib_1619.wordFn x := by
    intro x; ext z
    simp only [PEqualNP.Outside.L_lib_1619.wordFn, Finset.mem_image, Finset.mem_univ, true_and]
  have hstate_eq : ∀ (e : Fin (t + 1)) (π : Equiv.Perm (Fin n)),
      @Finset.image (Fin n) (Fin n) (fun a b => Classical.propDecidable (a = b)) (fun j => π j)
        (@Finset.filter (Fin n) (fun j => ∃ m : ℕ, (par^[m]) (home j) = e)
          (fun j => Classical.propDecidable _) Finset.univ) =
      PEqualNP.Outside.L_lib_1619.stateFn par home e π := by
    intro e π; ext c
    simp only [PEqualNP.Outside.L_lib_1619.stateFn, Finset.mem_image, hrows_eq]
  have hkept_eq : ∀ (S : Fin (t + 1) → Finset (Finset (Fin n))) (π : Equiv.Perm (Fin n)),
      (∀ e : Fin (t + 1), e ≠ 0 →
        @Finset.image (Fin n) (Fin n) (fun a b => Classical.propDecidable (a = b)) (fun j => π j)
          (@Finset.filter (Fin n) (fun j => ∃ m : ℕ, (par^[m]) (home j) = e)
            (fun j => Classical.propDecidable _) Finset.univ) ∈ S e) ↔
      PEqualNP.Outside.L_lib_1619.keptFn par home S π := by
    intro S π
    simp only [PEqualNP.Outside.L_lib_1619.keptFn, hstate_eq]
  have hcuts_eq : ∀ x : Fin n → Fin n,
      (@Finset.filter (Fin (t + 1)) (fun e =>
        e ≠ 0 ∧ ¬ Function.Injective x ∧
        Set.InjOn x (↑(@Finset.filter (Fin n) (fun j => ∃ m : ℕ, (par^[m]) (home j) = e)
          (fun j => Classical.propDecidable _) Finset.univ) : Set (Fin n)) ∧
        Set.InjOn x (↑(@Finset.filter (Fin n) (fun j => ∃ m : ℕ, (par^[m]) (home j) = e)
          (fun j => Classical.propDecidable _) Finset.univ) : Set (Fin n))ᶜ)
        (fun e => Classical.propDecidable _) Finset.univ).card =
      PEqualNP.Outside.L_lib_1619.cutsFn par home x := by
    intro x
    dsimp only [PEqualNP.Outside.L_lib_1619.cutsFn]
    exact hcard_filt (fun e => by rw [hrows_eq e])
  have hhost_in : PEqualNP.Outside.L_lib_1619.hostFn par home h false F := by
    rcases hhost with ⟨v, K, G, w, p, I, O, D, A, h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨v, K, G, w, p, I, O, D, A, h1, h2, h3, ?_, h5, h6, h7, ?_⟩
    · intro e he; simpa only [hrows_eq] using h4 e he
    · intro X; rw [h8 X]; exact hcard_filt (fun C => Iff.rfl)
  rcases PEqualNP.Outside.L_lib_1619.main_clean n t W par home h hpar0 hdec hh0 hlive F hhost_in with
    ⟨S, hScard, hShost, hSbound⟩
  refine ⟨S, hScard, ?_, ?_⟩
  · rcases hShost with ⟨v, K, G, w, p, I, O, D, A, h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨v, K, G, w, p, I, O, D, A, h1, h2, h3, ?_, h5, h6, h7, ?_⟩
    · intro e he; simpa only [hrows_eq] using h4 e he
    · intro X
      trans (PEqualNP.Outside.L_lib_1619.pruneFn W par home S X)
      · dsimp only [PEqualNP.Outside.L_lib_1619.pruneFn, PEqualNP.Outside.L_lib_1619.massFn]
        refine hsum_eq (fun π => ?_)
        have hiff : (@Finset.image (Fin n) (Fin n × Fin n) (fun a b => Classical.propDecidable (a = b))
              (fun j => (j, π j)) Finset.univ = X ∧
            ∀ e : Fin (t + 1), e ≠ 0 →
              @Finset.image (Fin n) (Fin n) (fun a b => Classical.propDecidable (a = b)) (fun j => π j)
                (@Finset.filter (Fin n) (fun j => ∃ m : ℕ, (par^[m]) (home j) = e)
                  (fun j => Classical.propDecidable _) Finset.univ) ∈ S e) ↔
            (PEqualNP.Outside.L_lib_1619.wordFn (fun j => π j) = X ∧
              PEqualNP.Outside.L_lib_1619.keptFn par home S π) := by
          rw [hword_eq, hkept_eq]
        by_cases hc : PEqualNP.Outside.L_lib_1619.wordFn (fun j => π j) = X ∧
            PEqualNP.Outside.L_lib_1619.keptFn par home S π
        · rw [if_pos (hiff.mpr hc), if_pos hc]
        · rw [if_neg (mt hiff.mp hc), if_neg hc]
      · rw [h8 X]; exact hcard_filt (fun C => Iff.rfl)
  · refine le_trans (le_of_eq ?_) (le_trans hSbound (le_of_eq (congrArg₂ (· + ·) ?_ ?_)))
    · refine hsum_eq (fun π => ?_)
      by_cases hk : PEqualNP.Outside.L_lib_1619.keptFn par home S π
      · rw [if_pos ((hkept_eq S π).mpr hk), if_pos hk]
      · rw [if_neg (mt (hkept_eq S π).mp hk), if_neg hk]; rfl
    · refine hsum_eq (fun π => ?_)
      rw [hword_eq]; rfl
    · refine hsum_eq (fun x => ?_)
      rw [hcuts_eq x, hword_eq x]
