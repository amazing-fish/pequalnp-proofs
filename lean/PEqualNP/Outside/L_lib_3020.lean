import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Relation
import Mathlib.Tactic

namespace PEqualNP.Outside.L_lib_3020

section Core

variable {n d : ℕ} (part : Fin n → Fin d)

abbrev Edge (part : Fin n → Fin d) := {v : Fin n × Fin n // part v.1 < part v.2}
abbrev Orient (part : Fin n → Fin d) := Edge part → Bool

def shore (i : Fin d) : Finset (Fin n) :=
  Finset.univ.filter (fun v => part v = i)

def ind (A : Finset (Edge part)) (S : Finset (Fin n)) : Prop :=
  ∀ e ∈ A, e.val.1 ∉ S ∨ e.val.2 ∉ S

open Classical in
noncomputable def alpha (A : Finset (Edge part)) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin n))).filter (ind part A)).sup Finset.card

open Classical in
noncomputable def src (o : Orient part) (A : Finset (Edge part)) : ℕ :=
  n - (A.image (fun e => if o e then e.val.1 else e.val.2)).card

def line (C : Finset (Finset (Fin n))) : Prop :=
  ∃ i : Fin d, ∀ S ∈ C, ∀ T ∈ C, ∀ v, part v ≠ i → (v ∈ S ↔ v ∈ T)

def promised (F : Finset (Finset (Fin n))) (A : Finset (Edge part)) : Prop :=
  ∃ S ∈ F, ind part A S ∧ S.card = alpha part A

def adj (F : Finset (Finset (Fin n))) (x y : {S : Finset (Fin n) // S ∈ F}) : Prop :=
  x ≠ y ∧ line part {x.val, y.val}

def win (M : Finset (Orient part)) (A : Finset (Edge part)) : Prop :=
  ∃ o ∈ M, src part o A = alpha part A

def doubleMatching (F : Finset (Finset (Fin n)))
    (M : Finset ({S // S ∈ F} × {S // S ∈ F})) : Prop :=
  (∀ e ∈ M, adj part F e.1 e.2) ∧
  ∀ e ∈ M, ∀ f ∈ M, (e.1 = f.1 ∨ e.2 = f.2) → e = f

open Classical in
noncomputable def maxDM (F : Finset (Finset (Fin n))) : ℕ :=
  ((Finset.univ : Finset (Finset ({S // S ∈ F} × {S // S ∈ F}))).filter
    (doubleMatching part F)).sup Finset.card

private lemma adj_symm {F : Finset (Finset (Fin n))} {x y : {S // S ∈ F}}
    (h : adj part F x y) : adj part F y x := by
  refine ⟨h.1.symm, ?_⟩
  obtain ⟨i, hi⟩ := h.2
  refine ⟨i, fun S hS T hT v hv => ?_⟩
  have hS' : S ∈ ({x.val, y.val} : Finset (Finset (Fin n))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS ⊢; tauto
  have hT' : T ∈ ({x.val, y.val} : Finset (Finset (Fin n))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT ⊢; tauto
  exact hi S hS' T hT' v hv

private lemma ind_le_alpha {A : Finset (Edge part)} {S : Finset (Fin n)}
    (h : ind part A S) : S.card ≤ alpha part A := by
  classical
  unfold alpha
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, h⟩)

private lemma src_le_alpha (o : Orient part) (A : Finset (Edge part)) :
    src part o A ≤ alpha part A := by
  classical
  let tgts := A.image (fun e => if o e then e.val.1 else e.val.2)
  let srcs := Finset.univ \ tgts
  have hind : ind part A srcs := by
    intro e he
    by_cases ho : o e = true
    · left
      intro hmem
      have htg : e.val.1 ∈ tgts := Finset.mem_image.mpr ⟨e, he, by simp [ho]⟩
      exact (Finset.mem_sdiff.mp hmem).2 htg
    · right
      intro hmem
      have htg : e.val.2 ∈ tgts := Finset.mem_image.mpr ⟨e, he, by simp [ho]⟩
      exact (Finset.mem_sdiff.mp hmem).2 htg
  have hcard : srcs.card = src part o A := by
    unfold src
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [← hcard]
  exact ind_le_alpha part hind

open Classical in
private noncomputable def avoidEdges (S : Finset (Fin n)) : Finset (Edge part) :=
  Finset.univ.filter (fun e => e.val.1 ∉ S ∨ e.val.2 ∉ S)

private lemma ind_avoidEdges (S : Finset (Fin n)) : ind part (avoidEdges part S) S := by
  classical
  intro e he
  exact (Finset.mem_filter.mp he).2

private lemma alpha_avoidEdges {S : Finset (Fin n)}
    (hshore : ∀ i : Fin d, (shore part i).card < S.card) :
    alpha part (avoidEdges part S) = S.card := by
  classical
  apply le_antisymm
  · unfold alpha
    apply Finset.sup_le
    intro T hT
    have hindT : ind part (avoidEdges part S) T := (Finset.mem_filter.mp hT).2
    by_cases hsub : T ⊆ S
    · exact Finset.card_le_card hsub
    · obtain ⟨u, huT, huS⟩ := Finset.not_subset.mp hsub
      have hTshore : T ⊆ shore part (part u) := by
        intro v hvT
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · let e : Edge part := ⟨(v, u), hlt⟩
          have he : e ∈ avoidEdges part S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr huS⟩
          rcases hindT e he with hv | hu
          · exact hv hvT
          · exact hu huT
        · let e : Edge part := ⟨(u, v), hgt⟩
          have he : e ∈ avoidEdges part S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl huS⟩
          rcases hindT e he with hu | hv
          · exact hu huT
          · exact hv hvT
      exact le_of_lt (lt_of_le_of_lt (Finset.card_le_card hTshore) (hshore (part u)))
  · exact ind_le_alpha part (ind_avoidEdges part S)

private lemma promised_avoidEdges {F : Finset (Finset (Fin n))} {S : Finset (Fin n)}
    (hSF : S ∈ F) (hshore : ∀ i : Fin d, (shore part i).card < S.card) :
    promised part F (avoidEdges part S) :=
  ⟨S, hSF, ind_avoidEdges part S, (alpha_avoidEdges part hshore).symm⟩

private lemma orient_away_of_win_avoid {o : Orient part} {S : Finset (Fin n)}
    (hshore : ∀ i : Fin d, (shore part i).card < S.card)
    (hwin : src part o (avoidEdges part S) = alpha part (avoidEdges part S)) :
    ∀ e : Edge part,
      (e.val.1 ∈ S → e.val.2 ∉ S → o e = false) ∧
      (e.val.2 ∈ S → e.val.1 ∉ S → o e = true) := by
  classical
  let tgts := (avoidEdges part S).image (fun e => if o e then e.val.1 else e.val.2)
  let srcs := Finset.univ \ tgts
  have hind : ind part (avoidEdges part S) srcs := by
    intro e he
    by_cases ho : o e = true
    · left; intro hm; exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_image.mpr ⟨e, he, by simp [ho]⟩)
    · right; intro hm; exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_image.mpr ⟨e, he, by simp [ho]⟩)
  have hsrcs_card : srcs.card = S.card := by
    have h1 : srcs.card = src part o (avoidEdges part S) := by
      unfold src
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    rw [h1, hwin, alpha_avoidEdges part hshore]
  have hsrcs_sub : srcs ⊆ S := by
    by_contra hnot
    obtain ⟨u, huSrc, huS⟩ := Finset.not_subset.mp hnot
    have hsh : srcs ⊆ shore part (part u) := by
      intro v hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · let e : Edge part := ⟨(v, u), hlt⟩
        have he : e ∈ avoidEdges part S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr huS⟩
        rcases hind e he with hv' | hu'
        · exact hv' hv
        · exact hu' huSrc
      · let e : Edge part := ⟨(u, v), hgt⟩
        have he : e ∈ avoidEdges part S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl huS⟩
        rcases hind e he with hu' | hv'
        · exact hu' huSrc
        · exact hv' hv
    have hlt := lt_of_le_of_lt (Finset.card_le_card hsh) (hshore (part u))
    omega
  have hsrcs_eq : srcs = S := Finset.eq_of_subset_of_card_le hsrcs_sub (le_of_eq hsrcs_card.symm)
  intro e
  constructor
  · intro h1 h2
    have he : e ∈ avoidEdges part S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h2⟩
    by_contra hne
    have hot : o e = true := by cases h : o e <;> simp_all
    have htg : e.val.1 ∈ tgts := Finset.mem_image.mpr ⟨e, he, by simp [hot]⟩
    have hsrc : e.val.1 ∈ srcs := hsrcs_eq.symm ▸ h1
    exact (Finset.mem_sdiff.mp hsrc).2 htg
  · intro h2 h1
    have he : e ∈ avoidEdges part S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h1⟩
    by_contra hne
    have hof : o e = false := by cases h : o e <;> simp_all
    have htg : e.val.2 ∈ tgts := Finset.mem_image.mpr ⟨e, he, by simp [hof]⟩
    have hsrc : e.val.2 ∈ srcs := hsrcs_eq.symm ▸ h2
    exact (Finset.mem_sdiff.mp hsrc).2 htg

private lemma adj_of_both_win_avoid {rank : Fin d → ℕ} {F : Finset (Finset (Fin n))}
    (hF : ∀ S ∈ F, ∀ i : Fin d, (S ∩ shore part i).card = rank i ∧ (shore part i).card < S.card)
    {o : Orient part} {x y : {S // S ∈ F}} (hne : x ≠ y)
    (hx : src part o (avoidEdges part x.val) = alpha part (avoidEdges part x.val))
    (hy : src part o (avoidEdges part y.val) = alpha part (avoidEdges part y.val)) :
    adj part F x y := by
  classical
  have hox := orient_away_of_win_avoid part (fun i => (hF x.val x.2 i).2) hx
  have hoy := orient_away_of_win_avoid part (fun i => (hF y.val y.2 i).2) hy
  have hsame_part : ∀ u ∈ x.val \ y.val, ∀ v ∈ y.val \ x.val, part u = part v := by
    intro u hu v hv
    have hu1 := (Finset.mem_sdiff.mp hu).1; have hu2 := (Finset.mem_sdiff.mp hu).2
    have hv1 := (Finset.mem_sdiff.mp hv).1; have hv2 := (Finset.mem_sdiff.mp hv).2
    by_contra hne_p
    rcases lt_or_gt_of_ne hne_p with hlt | hgt
    · let e : Edge part := ⟨(u, v), hlt⟩
      have h1 : o e = false := (hox e).1 hu1 hv2
      have h2 : o e = true := (hoy e).2 hv1 hu2
      rw [h1] at h2; exact Bool.false_ne_true h2
    · let e : Edge part := ⟨(v, u), hgt⟩
      have h1 : o e = true := (hox e).2 hu1 hv2
      have h2 : o e = false := (hoy e).1 hv1 hu2
      rw [h1] at h2; exact Bool.false_ne_true h2.symm

  have hdiff_ex : ∃ u : Fin n, (u ∈ x.val ∧ u ∉ y.val) ∨ (u ∈ y.val ∧ u ∉ x.val) := by
    by_contra hall
    push Not at hall
    apply hne
    apply Subtype.ext
    ext u
    have := hall u
    tauto
  have hdiff_shore : ∃ i0 : Fin d, ∃ u ∈ x.val \ y.val, part u = i0 := by
    obtain ⟨w, hw⟩ := hdiff_ex
    rcases hw with ⟨hwx, hwy⟩ | ⟨hwy, hwx⟩
    · exact ⟨part w, w, Finset.mem_sdiff.mpr ⟨hwx, hwy⟩, rfl⟩
    ·
      have hcard_eq : (x.val ∩ shore part (part w)).card = (y.val ∩ shore part (part w)).card := by
        rw [(hF x.val x.2 (part w)).1, (hF y.val y.2 (part w)).1]
      have hnot_sub : ¬ (y.val ∩ shore part (part w) ⊆ x.val ∩ shore part (part w)) := by
        intro hsub
        have hw1 : w ∈ y.val ∩ shore part (part w) :=
          Finset.mem_inter.mpr ⟨hwy, Finset.mem_filter.mpr ⟨Finset.mem_univ w, rfl⟩⟩
        exact hwx (Finset.mem_inter.mp (hsub hw1)).1
      have hnot_sub2 : ¬ (x.val ∩ shore part (part w) ⊆ y.val ∩ shore part (part w)) := by
        intro hsub
        have hEq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
        exact hnot_sub (hEq ▸ Finset.Subset.refl _)
      obtain ⟨u, hu1, hu2⟩ := Finset.not_subset.mp hnot_sub2
      have hux := (Finset.mem_inter.mp hu1).1
      have hup : part u = part w := (Finset.mem_filter.mp (Finset.mem_inter.mp hu1).2).2
      have huy : u ∉ y.val := fun hyu =>
        hu2 (Finset.mem_inter.mpr ⟨hyu, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hup⟩⟩)
      exact ⟨part w, u, Finset.mem_sdiff.mpr ⟨hux, huy⟩, hup⟩
  obtain ⟨i0, u0, hu0, hu0p⟩ := hdiff_shore

  have hv0_ex : ∃ v0 ∈ y.val \ x.val, part v0 = i0 := by
    have hcard_eq : (x.val ∩ shore part i0).card = (y.val ∩ shore part i0).card := by
      rw [(hF x.val x.2 i0).1, (hF y.val y.2 i0).1]
    have hnot_sub : ¬ (x.val ∩ shore part i0 ⊆ y.val ∩ shore part i0) := by
      intro hsub
      have h1 : u0 ∈ x.val ∩ shore part i0 :=
        Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hu0).1, Finset.mem_filter.mpr ⟨Finset.mem_univ u0, hu0p⟩⟩
      exact (Finset.mem_sdiff.mp hu0).2 (Finset.mem_inter.mp (hsub h1)).1
    have hnot_sub2 : ¬ (y.val ∩ shore part i0 ⊆ x.val ∩ shore part i0) := by
      intro hsub
      have hEq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq)
      exact hnot_sub (hEq ▸ Finset.Subset.refl _)
    obtain ⟨v0, hv1, hv2⟩ := Finset.not_subset.mp hnot_sub2
    have hvy := (Finset.mem_inter.mp hv1).1
    have hvp : part v0 = i0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hv1).2).2
    have hvx : v0 ∉ x.val := fun hxv =>
      hv2 (Finset.mem_inter.mpr ⟨hxv, Finset.mem_filter.mpr ⟨Finset.mem_univ v0, hvp⟩⟩)
    exact ⟨v0, Finset.mem_sdiff.mpr ⟨hvy, hvx⟩, hvp⟩
  obtain ⟨v0, hv0, hv0p⟩ := hv0_ex
  refine ⟨hne, i0, ?_⟩
  intro S hS T hT w hwp
  have hxy_w : w ∈ x.val ↔ w ∈ y.val := by
    constructor
    · intro hwx
      by_contra hwy
      have hp := hsame_part w (Finset.mem_sdiff.mpr ⟨hwx, hwy⟩) v0 hv0
      exact hwp (hp.trans hv0p)
    · intro hwy
      by_contra hwx
      have hp := hsame_part u0 hu0 w (Finset.mem_sdiff.mpr ⟨hwy, hwx⟩)
      exact hwp (hp.symm.trans hu0p)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hS hT
  rcases hS with rfl | rfl <;> rcases hT with rfl | rfl <;> tauto

private lemma exists_unique_shore_of_adj {F : Finset (Finset (Fin n))}
    {x y : {S // S ∈ F}} (h : adj part F x y) :
    ∃! i : Fin d, ∀ v : Fin n, part v ≠ i → (v ∈ x.val ↔ v ∈ y.val) := by
  obtain ⟨hne, i, hi⟩ := h
  refine ⟨i, fun v hv => hi x.val (Finset.mem_insert_self _ _) y.val
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) v hv, ?_⟩
  intro j hj
  by_contra hji
  apply hne
  apply Subtype.ext
  ext v
  by_cases hvi : part v = i
  · exact hj v (by rw [hvi]; exact fun h => hji h.symm)
  · exact hi x.val (Finset.mem_insert_self _ _) y.val
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) v hvi

private lemma orient_wins_card_le_two {rank : Fin d → ℕ} {F : Finset (Finset (Fin n))}
    (hF : ∀ S ∈ F, ∀ i : Fin d, (S ∩ shore part i).card = rank i ∧ (shore part i).card < S.card)
    (hline2 : ∀ C : Finset (Finset (Fin n)), C ⊆ F → line part C → C.card ≤ 2)
    (o : Orient part) :
    (Finset.univ.filter (fun x : {S // S ∈ F} =>
      src part o (avoidEdges part x.val) = alpha part (avoidEdges part x.val))).card ≤ 2 := by
  classical
  set W := Finset.univ.filter (fun x : {S // S ∈ F} =>
    src part o (avoidEdges part x.val) = alpha part (avoidEdges part x.val))
  by_contra hgt
  have h3 : 3 ≤ W.card := by omega
  obtain ⟨W3, hW3sub, hW3card⟩ := Finset.exists_subset_card_eq h3

  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < W3.card)
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx]; omega : 0 < (W3.erase x).card)
  have hyne : y ≠ x := (Finset.mem_erase.mp hy).1
  have hyW : y ∈ W3 := (Finset.mem_erase.mp hy).2
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx]; omega : 0 < ((W3.erase x).erase y).card)
  have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
  have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
  have hzW : z ∈ W3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
  have hwx := (Finset.mem_filter.mp (hW3sub hx)).2
  have hwy := (Finset.mem_filter.mp (hW3sub hyW)).2
  have hwz := (Finset.mem_filter.mp (hW3sub hzW)).2
  have hxy := adj_of_both_win_avoid part hF hyne.symm hwx hwy
  have hxz := adj_of_both_win_avoid part hF hzx.symm hwx hwz
  have hyz := adj_of_both_win_avoid part hF hzy.symm hwy hwz
  obtain ⟨ixy, hixy, _⟩ := exists_unique_shore_of_adj part hxy
  obtain ⟨ixz, hixz, _⟩ := exists_unique_shore_of_adj part hxz
  obtain ⟨iyz, hiyz, _⟩ := exists_unique_shore_of_adj part hyz
  have hsame : ixy = ixz := by
    by_contra hdiff

    have h1 : ∀ v, part v ≠ ixy → (v ∈ x.val ↔ v ∈ y.val) := hixy
    have h2 : ∀ v, part v ≠ ixz → (v ∈ x.val ↔ v ∈ z.val) := hixz
    have h3 : ∀ v, part v ≠ iyz → (v ∈ y.val ↔ v ∈ z.val) := hiyz

    by_cases h4 : iyz = ixy
    · subst h4

      apply hzx.symm
      apply Subtype.ext; ext v
      by_cases hv : part v = ixz
      · exact (h1 v (by rw [hv]; exact fun h => hdiff h.symm)).trans (h3 v (by rw [hv]; exact fun h => hdiff h.symm))
      · exact h2 v hv
    · apply hyne.symm
      apply Subtype.ext; ext v
      by_cases hv : part v = ixy
      · exact (h2 v (by rw [hv]; exact hdiff)).trans (h3 v (by rw [hv]; exact fun h => h4 h.symm)).symm
      · exact h1 v hv
  subst hsame
  set C : Finset (Finset (Fin n)) := {x.val, y.val, z.val}
  have hCsub : C ⊆ F := by
    intro S hS
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl
    · exact x.2
    · exact y.2
    · exact z.2
  have hCline : line part C := by
    refine ⟨ixy, fun S hS T hT v hv => ?_⟩
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hS hT
    have h1 := hixy v hv
    have h2 := hixz v hv
    rcases hS with rfl | rfl | rfl <;> rcases hT with rfl | rfl | rfl
    · exact Iff.rfl
    · exact h1
    · exact h2
    · exact h1.symm
    · exact Iff.rfl
    · exact h1.symm.trans h2
    · exact h2.symm
    · exact h2.symm.trans h1
    · exact Iff.rfl
  have hCcard : C.card = 3 := by
    have hxy' : x.val ≠ y.val := fun h => hyne (Subtype.ext h).symm
    have hxz' : x.val ≠ z.val := fun h => hzx (Subtype.ext h).symm
    have hyz' : y.val ≠ z.val := fun h => hzy (Subtype.ext h).symm
    simp only [C]
    rw [Finset.card_insert_of_notMem (by
          intro hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact hxy' h
          · exact hxz' h),
        Finset.card_insert_of_notMem (by
          intro hm
          exact hyz' (Finset.mem_singleton.mp hm)),
        Finset.card_singleton]
  have hle2 := hline2 C hCsub hCline
  omega

private lemma exists_orient_singleton (S : Finset (Fin n)) :
    ∃ o : Orient part, ∀ A : Finset (Edge part),
      ind part A S → S.card = alpha part A → src part o A = alpha part A := by
  classical
  let o : Orient part := fun e => decide (e.val.2 ∈ S)
  refine ⟨o, fun A hind hcard => ?_⟩
  apply le_antisymm (src_le_alpha part o A)
  rw [← hcard]
  let tgts := A.image (fun e => if o e then e.val.1 else e.val.2)
  have hdisj : Disjoint S tgts := by
    rw [Finset.disjoint_left]
    intro u huS huT
    obtain ⟨e, heA, heq⟩ := Finset.mem_image.mp huT
    rcases hind e heA with h1 | h2
    · by_cases h2S : e.val.2 ∈ S
      · simp only [o, h2S, decide_true, ↓reduceIte] at heq
        exact h1 (heq ▸ huS)
      · simp only [o, h2S, decide_false, Bool.false_eq_true, ↓reduceIte] at heq
        exact h2S (heq ▸ huS)
    · simp only [o, h2, decide_false, Bool.false_eq_true, ↓reduceIte] at heq
      exact h2 (heq ▸ huS)
  have hsub : S ⊆ Finset.univ \ tgts := fun u hu =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, Finset.disjoint_left.mp hdisj hu⟩
  calc S.card ≤ (Finset.univ \ tgts).card := Finset.card_le_card hsub
    _ = src part o A := by
        unfold src
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

private lemma exists_orient_pair {F : Finset (Finset (Fin n))} {x y : {S // S ∈ F}}
    (hadj : adj part F x y) :
    ∃ o : Orient part,
      (∀ A : Finset (Edge part), ind part A x.val → x.val.card = alpha part A → src part o A = alpha part A) ∧
      (∀ A : Finset (Edge part), ind part A y.val → y.val.card = alpha part A → src part o A = alpha part A) := by
  classical
  obtain ⟨i0, hi0, _⟩ := exists_unique_shore_of_adj part hadj
  let S := x.val
  let T := y.val

  let o : Orient part := fun e =>
    if e.val.1 ∈ S ∩ T then false
    else if e.val.2 ∈ S ∩ T then true
    else if e.val.1 ∈ S ∪ T then false
    else true
  have haux : ∀ (P Q : Finset (Fin n)),
      (P = S ∧ Q = T ∨ P = T ∧ Q = S) →
      ∀ A : Finset (Edge part), ind part A P → P.card = alpha part A → src part o A = alpha part A := by
    intro P Q hPQ A hind hcard
    have hST_inter : P ∩ Q = S ∩ T := by rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; rfl; exact Finset.inter_comm _ _
    have hST_union : P ∪ Q = S ∪ T := by rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; rfl; exact Finset.union_comm _ _
    have hPQ_iff : ∀ v : Fin n, part v ≠ i0 → (v ∈ P ↔ v ∈ Q) := by
      intro v hv
      rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hi0 v hv
      · exact (hi0 v hv).symm
    apply le_antisymm (src_le_alpha part o A)
    rw [← hcard]
    let tgts := A.image (fun e => if o e then e.val.1 else e.val.2)
    have hdisj : Disjoint P tgts := by
      rw [Finset.disjoint_left]
      intro u huP huT
      obtain ⟨e, heA, heq⟩ := Finset.mem_image.mp huT

      have htgt_notP : (if o e then e.val.1 else e.val.2) ∉ P := by
        rcases hind e heA with h1nP | h2nP
        ·
          by_cases h2P : e.val.2 ∈ P
          ·
            have h1nST : e.val.1 ∉ S ∩ T := by rw [← hST_inter]; intro h; exact h1nP (Finset.mem_inter.mp h).1
            by_cases h2Q : e.val.2 ∈ Q
            · have h2ST : e.val.2 ∈ S ∩ T := by rw [← hST_inter]; exact Finset.mem_inter.mpr ⟨h2P, h2Q⟩
              simp only [o, h1nST, h2ST, ↓reduceIte]
              exact h1nP
            ·
              have hp2 : part e.val.2 = i0 := by
                by_contra hne; exact h2Q ((hPQ_iff e.val.2 hne).mp h2P)
              have hp1 : part e.val.1 ≠ i0 := by
                have hlt := e.2; omega
              have h1nQ : e.val.1 ∉ Q := fun h => h1nP ((hPQ_iff e.val.1 hp1).mpr h)
              have h2nST : e.val.2 ∉ S ∩ T := by rw [← hST_inter]; intro h; exact h2Q (Finset.mem_inter.mp h).2
              have h1nU : e.val.1 ∉ S ∪ T := by
                rw [← hST_union]; simp [h1nP, h1nQ]
              simp only [o, h1nST, h2nST, h1nU, ↓reduceIte]
              exact h1nP
          ·
            split_ifs <;> assumption
        ·
          by_cases h1P : e.val.1 ∈ P
          ·
            have h2nST : e.val.2 ∉ S ∩ T := by rw [← hST_inter]; intro h; exact h2nP (Finset.mem_inter.mp h).1
            by_cases h1Q : e.val.1 ∈ Q
            · have h1ST : e.val.1 ∈ S ∩ T := by rw [← hST_inter]; exact Finset.mem_inter.mpr ⟨h1P, h1Q⟩
              simp only [o, h1ST, ↓reduceIte, Bool.false_eq_true]
              exact h2nP
            · have h1nST : e.val.1 ∉ S ∩ T := by rw [← hST_inter]; intro h; exact h1Q (Finset.mem_inter.mp h).2
              have h1U : e.val.1 ∈ S ∪ T := by rw [← hST_union]; exact Finset.mem_union_left _ h1P
              simp only [o, h1nST, h2nST, h1U, ↓reduceIte, Bool.false_eq_true]
              exact h2nP
          · split_ifs <;> assumption
      exact htgt_notP (heq.symm ▸ huP)
    have hsub : P ⊆ Finset.univ \ tgts := fun u hu =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, Finset.disjoint_left.mp hdisj hu⟩
    calc P.card ≤ (Finset.univ \ tgts).card := Finset.card_le_card hsub
      _ = src part o A := by
          unfold src
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  exact ⟨o, haux S T (Or.inl ⟨rfl, rfl⟩), haux T S (Or.inr ⟨rfl, rfl⟩)⟩

open Classical in
private lemma menu_extract_matching {rank : Fin d → ℕ} {F : Finset (Finset (Fin n))}
    (hF : ∀ S ∈ F, ∀ i : Fin d, (S ∩ shore part i).card = rank i ∧ (shore part i).card < S.card)
    (hline2 : ∀ C : Finset (Finset (Fin n)), C ⊆ F → line part C → C.card ≤ 2)
    (M : Finset (Orient part)) :
    let W := Finset.univ.filter (fun x : {S // S ∈ F} => win part M (avoidEdges part x.val))
    ∃ P : Finset (Finset {S // S ∈ F}),
      (∀ e ∈ P, ∃ x y, x ≠ y ∧ adj part F x y ∧ e = {x, y} ∧ x ∈ W ∧ y ∈ W) ∧
      (∀ e1 ∈ P, ∀ e2 ∈ P, e1 ≠ e2 → Disjoint e1 e2) ∧
      W.card ≤ M.card + P.card := by
  induction M using Finset.induction with
  | empty =>
    refine ⟨∅, by simp, by simp, ?_⟩
    have hW : (Finset.univ.filter (fun x : {S // S ∈ F} => win part ∅ (avoidEdges part x.val))) = ∅ := by
      ext x; simp [win]
    rw [hW]; simp
  | insert o M' hoM' ih =>
    set W' := Finset.univ.filter (fun x : {S // S ∈ F} => win part M' (avoidEdges part x.val))
    set W := Finset.univ.filter (fun x : {S // S ∈ F} => win part (insert o M') (avoidEdges part x.val))
    set Wo := Finset.univ.filter (fun x : {S // S ∈ F} =>
      src part o (avoidEdges part x.val) = alpha part (avoidEdges part x.val))
    obtain ⟨P', hP'e, hP'd, hP'c⟩ := ih
    have hW_eq : W = W' ∪ Wo := by
      ext x
      constructor
      · intro hx
        obtain ⟨o', ho', hsrc⟩ := (Finset.mem_filter.mp hx).2
        rcases Finset.mem_insert.mp ho' with rfl | hm'
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hsrc⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, o', hm', hsrc⟩)
      · intro hx
        rcases Finset.mem_union.mp hx with h1 | h2
        · obtain ⟨o', hm', hsrc⟩ := (Finset.mem_filter.mp h1).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, o', Finset.mem_insert_of_mem hm', hsrc⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, o, Finset.mem_insert_self _ _, (Finset.mem_filter.mp h2).2⟩
    have hW'subW : W' ⊆ W := by rw [hW_eq]; exact Finset.subset_union_left
    have hWo_le2 : Wo.card ≤ 2 := orient_wins_card_le_two part hF hline2 o
    by_cases hnew : (Wo \ W').card = 2
    ·
      have hWo_card2 : Wo.card = 2 := by
        have := Finset.card_le_card (Finset.sdiff_subset (s := Wo) (t := W'))
        omega
      have hdisj_Wo : Disjoint Wo W' := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have hsub : Wo \ W' ⊆ Wo.erase x := fun y hy =>
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hy).2 (h ▸ hx2), (Finset.mem_sdiff.mp hy).1⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hx1] at hle
        omega
      obtain ⟨x, y, hxy, hWo_eq⟩ := Finset.card_eq_two.mp hWo_card2
      have hxWo : x ∈ Wo := by rw [hWo_eq]; simp
      have hyWo : y ∈ Wo := by rw [hWo_eq]; simp
      have hadj_xy : adj part F x y :=
        adj_of_both_win_avoid part hF hxy (Finset.mem_filter.mp hxWo).2 (Finset.mem_filter.mp hyWo).2
      have hWo_notP' : Wo ∉ P' := by
        intro hmem
        obtain ⟨u, v, _, _, heq, huW', _⟩ := hP'e Wo hmem
        have huWo : u ∈ Wo := by rw [heq]; simp
        exact Finset.disjoint_left.mp hdisj_Wo huWo huW'
      refine ⟨insert Wo P', ?_, ?_, ?_⟩
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | he'
        · exact ⟨x, y, hxy, hadj_xy, hWo_eq, hW_eq.symm ▸ Finset.mem_union_right _ hxWo,
            hW_eq.symm ▸ Finset.mem_union_right _ hyWo⟩
        · obtain ⟨u, v, huv, hadj, heq, hu, hv⟩ := hP'e e he'
          exact ⟨u, v, huv, hadj, heq, hW'subW hu, hW'subW hv⟩
      · intro e1 he1 e2 he2 hne
        rcases Finset.mem_insert.mp he1 with rfl | he1' <;> rcases Finset.mem_insert.mp he2 with rfl | he2'
        · exact False.elim (hne rfl)
        · obtain ⟨u, v, _, _, heq, hu, hv⟩ := hP'e e2 he2'
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          rw [heq] at hz2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
          rcases hz2 with rfl | rfl
          · exact Finset.disjoint_left.mp hdisj_Wo hz1 hu
          · exact Finset.disjoint_left.mp hdisj_Wo hz1 hv
        · obtain ⟨u, v, _, _, heq, hu, hv⟩ := hP'e e1 he1'
          rw [Finset.disjoint_right]
          intro z hz2 hz1
          rw [heq] at hz1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
          rcases hz1 with rfl | rfl
          · exact Finset.disjoint_left.mp hdisj_Wo hz2 hu
          · exact Finset.disjoint_left.mp hdisj_Wo hz2 hv
        · exact hP'd e1 he1' e2 he2' hne
      · rw [Finset.card_insert_of_notMem hoM', Finset.card_insert_of_notMem hWo_notP', hW_eq,
            Finset.card_union_of_disjoint hdisj_Wo.symm, hWo_card2]
        omega
    ·
      have hnew_le1 : (Wo \ W').card ≤ 1 := by
        have := Finset.card_le_card (Finset.sdiff_subset (s := Wo) (t := W'))
        omega
      refine ⟨P', ?_, hP'd, ?_⟩
      · intro e he
        obtain ⟨u, v, huv, hadj, heq, hu, hv⟩ := hP'e e he
        exact ⟨u, v, huv, hadj, heq, hW'subW hu, hW'subW hv⟩
      · have hW_card : W.card = W'.card + (Wo \ W').card := by
          rw [hW_eq, ← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint disjoint_sdiff_self_right]
        rw [hW_card, Finset.card_insert_of_notMem hoM']
        omega

private lemma konig_vertex_cover {α : Type*} [Fintype α] [DecidableEq α]
    (R : α → α → Prop) [DecidableRel R] :
    let q := ((Finset.univ : Finset (Finset (α × α))).filter
      (fun M => (∀ e ∈ M, R e.1 e.2) ∧
        ∀ e ∈ M, ∀ f ∈ M, (e.1 = f.1 ∨ e.2 = f.2) → e = f)).sup Finset.card
    ∃ UL UR : Finset α, (∀ x y : α, R x y → x ∈ UL ∨ y ∈ UR) ∧ UL.card + UR.card ≤ q := by
  classical
  dsimp only
  set q := ((Finset.univ : Finset (Finset (α × α))).filter
    (fun M => (∀ e ∈ M, R e.1 e.2) ∧
      ∀ e ∈ M, ∀ f ∈ M, (e.1 = f.1 ∨ e.2 = f.2) → e = f)).sup Finset.card
  let nbr : α → Finset α := fun x => Finset.univ.filter (fun y => R x y)
  let defic : Finset α → ℕ := fun S => S.card - (S.biUnion nbr).card
  set d0 := (Finset.univ : Finset (Finset α)).sup defic
  have hdef_le : ∀ S : Finset α, S.card ≤ (S.biUnion nbr).card + d0 := by
    intro S
    have hle : defic S ≤ d0 := Finset.le_sup (f := defic) (Finset.mem_univ S)
    dsimp only [defic] at hle
    omega

  let t : α → Finset (Sum α (Fin d0)) :=
    fun x => (nbr x).image Sum.inl ∪ (Finset.univ : Finset (Fin d0)).image Sum.inr
  have hhall : ∀ S : Finset α, S.card ≤ (S.biUnion t).card := by
    intro S
    by_cases hSne : S.Nonempty
    · have hEq : S.biUnion t =
          (S.biUnion nbr).image Sum.inl ∪ (Finset.univ : Finset (Fin d0)).image Sum.inr := by
        ext z
        simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_image, t, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, hxS, (⟨y, hy, rfl⟩ | ⟨j, rfl⟩)⟩
          · left; exact ⟨y, ⟨x, hxS, hy⟩, rfl⟩
          · right; exact ⟨j, rfl⟩
        · rintro (⟨y, ⟨x, hxS, hy⟩, rfl⟩ | ⟨j, rfl⟩)
          · exact ⟨x, hxS, Or.inl ⟨y, hy, rfl⟩⟩
          · obtain ⟨x0, hx0⟩ := hSne
            exact ⟨x0, hx0, Or.inr ⟨j, rfl⟩⟩
      have hdisj : Disjoint ((S.biUnion nbr).image Sum.inl) ((Finset.univ : Finset (Fin d0)).image Sum.inr) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hz1
        obtain ⟨_, _, h⟩ := Finset.mem_image.mp hz2
        cases h
      rw [hEq, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective,
          Finset.card_univ, Fintype.card_fin]
      exact hdef_le S
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]; simp
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall

  set Lreal := Finset.univ.filter (fun x : α => ∃ y : α, f x = Sum.inl y)
  set Ldum := Finset.univ.filter (fun x : α => ∃ j : Fin d0, f x = Sum.inr j)
  have hLdum_le : Ldum.card ≤ d0 := by
    have hsub : Ldum.image f ⊆ (Finset.univ : Finset (Fin d0)).image Sum.inr := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hx).2
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj.symm⟩
    calc Ldum.card = (Ldum.image f).card := (Finset.card_image_of_injective _ hfinj).symm
      _ ≤ ((Finset.univ : Finset (Fin d0)).image Sum.inr).card := Finset.card_le_card hsub
      _ = d0 := by rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  have hLreal_ge : Fintype.card α - d0 ≤ Lreal.card := by
    have hcov : (Finset.univ : Finset α) ⊆ Lreal ∪ Ldum := by
      intro x _
      simp only [Lreal, Ldum, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases hfx : f x with
      | inl y => left; exact ⟨y, rfl⟩
      | inr j => right; exact ⟨j, rfl⟩
    have hle := le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
    rw [Finset.card_univ] at hle
    omega

  let valR : {x : α // x ∈ Lreal} → α := fun x => Classical.choose (Finset.mem_filter.mp x.2).2
  have hvalR : ∀ x : {x : α // x ∈ Lreal}, f x.1 = Sum.inl (valR x) :=
    fun x => Classical.choose_spec (Finset.mem_filter.mp x.2).2
  let M : Finset (α × α) := Lreal.attach.image (fun x => (x.1, valR x))
  have hM_valid : (∀ e ∈ M, R e.1 e.2) ∧
      ∀ e ∈ M, ∀ e' ∈ M, (e.1 = e'.1 ∨ e.2 = e'.2) → e = e' := by
    constructor
    · intro e he
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
      have hfx := hft x.1
      rw [hvalR x] at hfx
      rcases Finset.mem_union.mp hfx with h1 | h2
      · obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp h1
        have hy_eq : y = valR x := Sum.inl_injective heq
        exact hy_eq ▸ (Finset.mem_filter.mp hy).2
      · obtain ⟨j, _, heq⟩ := Finset.mem_image.mp h2
        cases heq
    · intro e he e' he' hor
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨x', _, rfl⟩ := Finset.mem_image.mp he'
      rcases hor with h1 | h2
      · have hx : x = x' := Subtype.ext h1
        subst hx; rfl
      · dsimp only at h2
        have hfx : f x.1 = f x'.1 := by rw [hvalR x, hvalR x', h2]
        have hx : x = x' := Subtype.ext (hfinj hfx)
        subst hx; rfl
  have hM_card : M.card = Lreal.card := by
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro x1 x2 hEq
    exact Subtype.ext (congrArg Prod.fst hEq)
  have hq_ge : Fintype.card α - d0 ≤ q := by
    have hM_le_q : M.card ≤ q :=
      Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ M, hM_valid⟩)
    omega
  by_cases hd0_zero : d0 = 0
  · refine ⟨Finset.univ, ∅, fun x _ _ => Or.inl (Finset.mem_univ x), ?_⟩
    simp only [Finset.card_univ, Finset.card_empty, Nat.add_zero]
    rw [hd0_zero, Nat.sub_zero] at hq_ge
    exact hq_ge
  · obtain ⟨S0, _, hS0⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Finset α))
      ⟨∅, Finset.mem_univ ∅⟩ defic
    refine ⟨Finset.univ \ S0, S0.biUnion nbr, ?_, ?_⟩
    · intro x y hxy
      by_cases hx : x ∈ S0
      · right
        exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy⟩⟩
      · left
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
    · have h1 : (Finset.univ \ S0).card = Fintype.card α - S0.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      have h2 : S0.card ≤ Fintype.card α := by
        calc S0.card ≤ (Finset.univ : Finset α).card := Finset.card_le_card (Finset.subset_univ _)
          _ = Fintype.card α := Finset.card_univ
      have h3 : d0 = S0.card - (S0.biUnion nbr).card := hS0
      rw [h1]
      omega

open Classical in
private lemma necessity_proof {a h : ℕ} (hh : 0 < h)
    {rank : Fin d → ℕ} {F : Finset (Finset (Fin n))}
    (hF : ∀ S ∈ F, ∀ i : Fin d, (S ∩ shore part i).card = rank i ∧ (shore part i).card < S.card)
    (hline2 : ∀ C : Finset (Finset (Fin n)), C ⊆ F → line part C → C.card ≤ 2)
    {B : ℕ}
    (hsucc : ∃ k : ℕ, 0 < k ∧ ∃ menus : Fin k → Finset (Orient part), (∀ i, (menus i).card ≤ B) ∧
      ∀ A : Finset (Edge part), promised part F A →
        a * k ≤ h * ((Finset.univ : Finset (Fin k)).filter (fun i => win part (menus i) A)).card) :
    a * (2 * F.card - maxDM part F) ≤ 2 * h * B := by
  classical
  obtain ⟨k, hk, menus, hB, hwin⟩ := hsucc
  set X := {S : Finset (Fin n) // S ∈ F}

  let menuH : Fin k × Fin h → Finset (Orient part) := fun p => menus p.1
  let W0 : Fin k × Fin h → Finset X :=
    fun p => Finset.univ.filter (fun x : X => win part (menuH p) (avoidEdges part x.val))
  have hP0 : ∀ p : Fin k × Fin h,
      ∃ P : Finset (Finset X),
        (∀ e ∈ P, ∃ x y, x ≠ y ∧ adj part F x y ∧ e = {x, y} ∧ x ∈ W0 p ∧ y ∈ W0 p) ∧
        (∀ e1 ∈ P, ∀ e2 ∈ P, e1 ≠ e2 → Disjoint e1 e2) ∧
        (W0 p).card ≤ B + P.card := by
    intro p
    obtain ⟨P, hPe, hPd, hPc⟩ := menu_extract_matching part hF hline2 (menuH p)
    exact ⟨P, hPe, hPd, le_trans hPc (Nat.add_le_add_right (hB p.1) _)⟩
  choose P0 hP0e hP0d hP0c using hP0

  set t := a * k
  have hcov0 : ∀ x : X, t ≤ (Finset.univ.filter (fun p : Fin k × Fin h => x ∈ W0 p)).card := by
    intro x
    have hprom := promised_avoidEdges part x.2 (fun i => (hF x.val x.2 i).2)
    have hwx := hwin (avoidEdges part x.val) hprom
    have hprod_eq : (Finset.univ.filter (fun p : Fin k × Fin h => x ∈ W0 p)) =
        (Finset.univ.filter (fun i : Fin k => win part (menus i) (avoidEdges part x.val))) ×ˢ
        (Finset.univ : Finset (Fin h)) := by
      ext p
      simp only [W0, menuH, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true]
    rw [hprod_eq, Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
    exact hwx

  have hex_S : ∀ x : X, ∃ Sx : Finset (Fin k × Fin h),
      Sx ⊆ Finset.univ.filter (fun p => x ∈ W0 p) ∧ Sx.card = t :=
    fun x => Finset.exists_subset_card_eq (hcov0 x)
  choose Sx hSx_sub hSx_card using hex_S
  let W1 : Fin k × Fin h → Finset X := fun p => Finset.univ.filter (fun x : X => p ∈ Sx x)
  let P1 : Fin k × Fin h → Finset (Finset X) := fun p => (P0 p).filter (fun e => e ⊆ W1 p)
  have hW1_sub : ∀ p, W1 p ⊆ W0 p := by
    intro p x hx
    exact (Finset.mem_filter.mp (hSx_sub x (Finset.mem_filter.mp hx).2)).2
  have hW1_le : ∀ p : Fin k × Fin h, (W1 p).card ≤ B + (P1 p).card := by
    intro p
    set Dp := P0 p \ P1 p
    have hDp_le : Dp.card ≤ (W0 p \ W1 p).card := by
      have hex_drop : ∀ e ∈ Dp, ∃ x ∈ e, x ∈ W0 p \ W1 p := by
        intro e he
        have he0 := (Finset.mem_sdiff.mp he).1
        have he1 := (Finset.mem_sdiff.mp he).2
        have hnot_sub : ¬ e ⊆ W1 p := fun hs => he1 (Finset.mem_filter.mpr ⟨he0, hs⟩)
        obtain ⟨x, hxe, hxn1⟩ := Finset.not_subset.mp hnot_sub
        obtain ⟨u, v, _, _, heq, hu0, hv0⟩ := hP0e p e he0
        have hx0 : x ∈ W0 p := by rw [heq] at hxe; simp at hxe; rcases hxe with rfl | rfl <;> assumption
        exact ⟨x, hxe, Finset.mem_sdiff.mpr ⟨hx0, hxn1⟩⟩
      let pick : {e : Finset X // e ∈ Dp} → X := fun e => Classical.choose (hex_drop e.1 e.2)
      have hpick : ∀ e : {e : Finset X // e ∈ Dp}, pick e ∈ e.1 ∧ pick e ∈ W0 p \ W1 p :=
        fun e => Classical.choose_spec (hex_drop e.1 e.2)
      calc Dp.card = Dp.attach.card := Finset.card_attach.symm
        _ ≤ (W0 p \ W1 p).card := by
            refine Finset.card_le_card_of_injOn pick (fun e _ => (hpick e).2) ?_
            intro e1 _ e2 _ hEq
            by_contra hne
            have hne1 : e1.1 ≠ e2.1 := fun h => hne (Subtype.ext h)
            have hdisj := hP0d p e1.1 (Finset.mem_sdiff.mp e1.2).1 e2.1 (Finset.mem_sdiff.mp e2.2).1 hne1
            exact Finset.disjoint_left.mp hdisj (hpick e1).1 (hEq ▸ (hpick e2).1)
    have hP0_eq : (P0 p).card = (P1 p).card + Dp.card := by
      have hsub : P1 p ⊆ P0 p := Finset.filter_subset _ _
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hsub]
    have hW0_eq : (W0 p).card = (W1 p).card + (W0 p \ W1 p).card := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (hW1_sub p)]
    have hc := hP0c p
    omega
  have hsum_W1 : ∑ p : Fin k × Fin h, (W1 p).card = t * F.card := by
    have hswap : ∑ p : Fin k × Fin h, (W1 p).card = ∑ x : X, (Sx x).card := by
      simp_rw [W1, Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      simp
    rw [hswap]
    simp_rw [hSx_card]
    simp [Finset.sum_const, X, Nat.mul_comm]
  obtain ⟨UL, UR, hcov_adj, hU_le⟩ := konig_vertex_cover (adj part F)
  have hU_le_q : UL.card + UR.card ≤ maxDM part F := by
    unfold maxDM doubleMatching
    convert hU_le
  have hpair_bound : ∀ p : Fin k × Fin h,
      2 * (P1 p).card ≤ (W1 p ∩ UL).card + (W1 p ∩ UR).card := by
    intro p
    have hstep : ∀ e ∈ P1 p, 2 ≤ (e ∩ UL).card + (e ∩ UR).card := by
      intro e he
      have he0 : e ∈ P0 p := (Finset.mem_filter.mp he).1
      obtain ⟨x, y, hxy, hadj, rfl, _, _⟩ := hP0e p e he0
      have h1 := hcov_adj x y hadj
      have h2 := hcov_adj y x (adj_symm part hadj)
      have hcard_pair : ∀ (U : Finset X), ({x, y} ∩ U).card = (if x ∈ U then 1 else 0) + (if y ∈ U then 1 else 0) := by
        intro U
        by_cases hxU : x ∈ U <;> by_cases hyU : y ∈ U
        · have hEq : ({x, y} ∩ U : Finset X) = {x, y} := by ext z; simp [hxU, hyU]
          rw [hEq, Finset.card_pair hxy]; simp [hxU, hyU]
        · have hEq : ({x, y} ∩ U : Finset X) = {x} := by ext z; simp [hxU, hyU]
          rw [hEq, Finset.card_singleton]; simp [hxU, hyU]
        · have hEq : ({x, y} ∩ U : Finset X) = {y} := by ext z; simp [hxU, hyU]
          rw [hEq, Finset.card_singleton]; simp [hxU, hyU]
        · have hEq : ({x, y} ∩ U : Finset X) = ∅ := by ext z; simp [hxU, hyU]
          rw [hEq, Finset.card_empty]; simp [hxU, hyU]
      rw [hcard_pair UL, hcard_pair UR]
      rcases h1 with hxL | hyR <;> rcases h2 with hyL | hxR <;> simp [*] <;> omega
    have hdisjP1 : Set.PairwiseDisjoint (P1 p : Set (Finset X)) id := by
      intro e1 he1 e2 he2 hne
      exact hP0d p e1 (Finset.mem_filter.mp he1).1 e2 (Finset.mem_filter.mp he2).1 hne
    have hsum_inter : ∀ U : Finset X, (∑ e ∈ P1 p, (e ∩ U).card) ≤ (W1 p ∩ U).card := by
      intro U
      have hdisjU : Set.PairwiseDisjoint (P1 p : Set (Finset X)) (fun e => e ∩ U) := by
        intro e1 he1 e2 he2 hne
        exact (hdisjP1 he1 he2 hne).mono Finset.inter_subset_left Finset.inter_subset_left
      rw [← Finset.card_biUnion hdisjU]
      apply Finset.card_le_card
      intro x hx
      obtain ⟨e, heP1, hxeU⟩ := Finset.mem_biUnion.mp hx
      have hesub : e ⊆ W1 p := (Finset.mem_filter.mp heP1).2
      exact Finset.mem_inter.mpr ⟨hesub (Finset.mem_inter.mp hxeU).1, (Finset.mem_inter.mp hxeU).2⟩
    calc 2 * (P1 p).card
        = ∑ _e ∈ P1 p, 2 := by simp [Finset.sum_const, Nat.mul_comm]
      _ ≤ ∑ e ∈ P1 p, ((e ∩ UL).card + (e ∩ UR).card) := Finset.sum_le_sum hstep
      _ = (∑ e ∈ P1 p, (e ∩ UL).card) + (∑ e ∈ P1 p, (e ∩ UR).card) := Finset.sum_add_distrib
      _ ≤ (W1 p ∩ UL).card + (W1 p ∩ UR).card := Nat.add_le_add (hsum_inter UL) (hsum_inter UR)
  have hsum_inter_U : ∀ U : Finset X, ∑ p : Fin k × Fin h, (W1 p ∩ U).card = t * U.card := by
    intro U
    have hswap : ∑ p : Fin k × Fin h, (W1 p ∩ U).card = ∑ x ∈ U, (Sx x).card := by
      have h1 : ∀ p : Fin k × Fin h, (W1 p ∩ U).card = ∑ x ∈ U, (if p ∈ Sx x then 1 else 0) := by
        intro p
        rw [Finset.sum_boole]
        congr 1
        ext x
        simp only [W1, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
        exact and_comm
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      simp [Finset.sum_boole]
    rw [hswap]
    simp_rw [hSx_card]
    simp [Finset.sum_const, Nat.mul_comm]
  have h2sumP : 2 * ∑ p : Fin k × Fin h, (P1 p).card ≤ t * maxDM part F := by
    calc 2 * ∑ p : Fin k × Fin h, (P1 p).card
        = ∑ p : Fin k × Fin h, 2 * (P1 p).card := Finset.mul_sum _ _ _
      _ ≤ ∑ p : Fin k × Fin h, ((W1 p ∩ UL).card + (W1 p ∩ UR).card) :=
          Finset.sum_le_sum (fun p _ => hpair_bound p)
      _ = (∑ p : Fin k × Fin h, (W1 p ∩ UL).card) + (∑ p : Fin k × Fin h, (W1 p ∩ UR).card) :=
          Finset.sum_add_distrib
      _ = t * UL.card + t * UR.card := by rw [hsum_inter_U UL, hsum_inter_U UR]
      _ = t * (UL.card + UR.card) := (Nat.mul_add t _ _).symm
      _ ≤ t * maxDM part F := Nat.mul_le_mul_left t hU_le_q
  have hsum_le : t * F.card ≤ k * h * B + ∑ p : Fin k × Fin h, (P1 p).card := by
    calc t * F.card
        = ∑ p : Fin k × Fin h, (W1 p).card := hsum_W1.symm
      _ ≤ ∑ p : Fin k × Fin h, (B + (P1 p).card) := Finset.sum_le_sum (fun p _ => hW1_le p)
      _ = (∑ _p : Fin k × Fin h, B) + ∑ p : Fin k × Fin h, (P1 p).card := Finset.sum_add_distrib
      _ = k * h * B + ∑ p : Fin k × Fin h, (P1 p).card := by
          simp [Finset.sum_const, Fintype.card_prod]
  have hq_le_2F : maxDM part F ≤ 2 * F.card := by
    unfold maxDM
    apply Finset.sup_le
    intro M hM
    have hdm := (Finset.mem_filter.mp hM).2
    have hle : M.card ≤ (Finset.univ : Finset X).card := by
      refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _) ?_
      intro e1 he1 e2 he2 hEq
      exact hdm.2 e1 he1 e2 he2 (Or.inl hEq)
    simp only [Finset.card_univ, Fintype.card_coe, X] at hle
    omega
  have hineq : t * (2 * F.card - maxDM part F) ≤ 2 * (k * h * B) := by
    have hmul : 2 * (t * F.card) ≤ 2 * (k * h * B) + t * maxDM part F := by omega
    have h1 : t * (2 * F.card - maxDM part F) + t * maxDM part F = 2 * (t * F.card) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hq_le_2F]; ring
    omega
  have hcancel : k * (a * (2 * F.card - maxDM part F)) ≤ k * (2 * h * B) := by
    dsimp only [t] at hineq
    linarith
  exact Nat.le_of_mul_le_mul_left hcancel hk

private lemma exists_pos_iter_eq {α : Type*} [Fintype α] (f : α → α) (hf : Function.Injective f) (x : α) :
    ∃ L : ℕ, 0 < L ∧ (f^[L]) x = x := by
  have hnotinj : ¬ Function.Injective (fun m : ℕ => (f^[m]) x) := by
    intro hinj
    have hinf := Infinite.of_injective _ hinj
    exact not_finite α
  obtain ⟨m1, m2, heq, hne⟩ : ∃ m1 m2 : ℕ, (f^[m1]) x = (f^[m2]) x ∧ m1 ≠ m2 := by
    by_contra hall
    push Not at hall
    exact hnotinj (fun a b hab => hall a b hab)
  have hcancel : ∀ d a : ℕ, (f^[a + d]) x = (f^[a]) x → (f^[d]) x = x := by
    intro d a h
    induction a with
    | zero => simpa using h
    | succ a ih =>
      apply ih
      rw [Nat.succ_add, Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
      exact hf h
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨m2 - m1, by omega, hcancel (m2 - m1) m1 ?_⟩
    rw [Nat.add_sub_cancel' (le_of_lt hlt)]
    exact heq.symm
  · refine ⟨m1 - m2, by omega, hcancel (m1 - m2) m2 ?_⟩
    rw [Nat.add_sub_cancel' (le_of_lt hgt)]
    exact heq

open Classical in
private lemma optimal_doubleMatching_perm {F : Finset (Finset (Fin n))}
    (hline2 : ∀ C : Finset (Finset (Fin n)), C ⊆ F → line part C → C.card ≤ 2) :
    ∃ (f : {S // S ∈ F} → {S // S ∈ F}) (hf : Function.Injective f),
      (∀ x, f x ≠ x → adj part F x (f x)) ∧
      (Finset.univ.filter (fun x => f x ≠ x)).card = maxDM part F ∧
      ∀ x, let L := Nat.find (exists_pos_iter_eq f hf x)
           L = 1 ∨ L = 2 ∨ (L % 2 = 1 ∧ 7 ≤ L) := by
  set X := {S : Finset (Fin n) // S ∈ F}
  let valid := (Finset.univ : Finset (Finset (X × X))).filter (doubleMatching part F)
  have hvalid_ne : valid.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, by simp [doubleMatching]⟩⟩
  let maxSet := valid.filter (fun M => M.card = maxDM part F)
  have hmaxSet_ne : maxSet.Nonempty := by
    obtain ⟨M0, hM0v, hM0eq⟩ := Finset.exists_mem_eq_sup valid hvalid_ne Finset.card
    exact ⟨M0, Finset.mem_filter.mpr ⟨hM0v, hM0eq.symm⟩⟩
  let symCount : Finset (X × X) → ℕ := fun M => (M.filter (fun e => (e.2, e.1) ∈ M)).card
  obtain ⟨M, hMmax, hMsym⟩ := Finset.exists_mem_eq_sup maxSet hmaxSet_ne symCount
  have hMvalid : doubleMatching part F M := (Finset.mem_filter.mp (Finset.mem_filter.mp hMmax).1).2
  have hMcard : M.card = maxDM part F := (Finset.mem_filter.mp hMmax).2
  have hMle_card : ∀ M', doubleMatching part F M' → M'.card ≤ M.card := by
    intro M' hdm'
    rw [hMcard]
    exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ M', hdm'⟩)
  have hMle_sym : ∀ M', doubleMatching part F M' → M'.card = M.card → symCount M' ≤ symCount M := by
    intro M' hdm' hcard'
    rw [← hMsym]
    exact Finset.le_sup (f := symCount)
      (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ M', hdm'⟩, hcard'.trans hMcard⟩)

  have hfst_sub_snd : M.image Prod.fst ⊆ M.image Prod.snd := by
    intro x hx
    obtain ⟨e, heM, rfl⟩ := Finset.mem_image.mp hx
    by_contra hno_in
    have hno_in' : ∀ w, (w, e.1) ∉ M := fun w hw => hno_in (Finset.mem_image.mpr ⟨(w, e.1), hw, rfl⟩)
    by_cases hout2 : ∃ z, (e.2, z) ∈ M
    · obtain ⟨z, hzM⟩ := hout2
      have hne_zx : z ≠ e.1 := fun h => hno_in' e.2 (h ▸ hzM)
      have hyx_notM : (e.2, e.1) ∉ M := hno_in' e.2
      let M' : Finset (X × X) := insert (e.2, e.1) (M.erase (e.2, z))
      have hM'dm : doubleMatching part F M' := by
        constructor
        · intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hp'
          · exact adj_symm part (hMvalid.1 e heM)
          · exact hMvalid.1 p (Finset.mem_erase.mp hp').2
        · intro p hp q hq hor
          rcases Finset.mem_insert.mp hp with rfl | hp' <;> rcases Finset.mem_insert.mp hq with rfl | hq'
          · rfl
          · have hqM := (Finset.mem_erase.mp hq').2
            have hqne := (Finset.mem_erase.mp hq').1
            rcases hor with h1 | h2
            · have heq := hMvalid.2 (e.2, z) hzM q hqM (Or.inl h1)
              exact False.elim (hqne heq.symm)
            · exact False.elim (hno_in' q.1 ((Prod.ext rfl h2 : (q.1, e.1) = q).symm ▸ hqM))
          · have hpM := (Finset.mem_erase.mp hp').2
            have hpne := (Finset.mem_erase.mp hp').1
            rcases hor with h1 | h2
            · have heq := hMvalid.2 (e.2, z) hzM p hpM (Or.inl h1.symm)
              exact False.elim (hpne heq.symm)
            · exact False.elim (hno_in' p.1 ((Prod.ext rfl h2.symm : (p.1, e.1) = p).symm ▸ hpM))
          · exact hMvalid.2 p (Finset.mem_erase.mp hp').2 q (Finset.mem_erase.mp hq').2 hor
      have hM'card : M'.card = M.card := by
        have hnot : (e.2, e.1) ∉ M.erase (e.2, z) := fun h => hyx_notM (Finset.mem_erase.mp h).2
        rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hzM]
        have : 0 < M.card := Finset.card_pos.mpr ⟨e, heM⟩
        omega

      have hzy_notM : (z, e.2) ∉ M := by
        intro hzy
        have heq := hMvalid.2 (z, e.2) hzy e heM (Or.inr rfl)
        exact hne_zx (congrArg Prod.fst heq)
      have he_not_sym : e ∉ M.filter (fun p => (p.2, p.1) ∈ M) := by
        intro h; exact hyx_notM (Finset.mem_filter.mp h).2
      have hsub_sym : M.filter (fun p => (p.2, p.1) ∈ M) ⊆ M'.filter (fun p => (p.2, p.1) ∈ M') := by
        intro p hp
        have hpM := (Finset.mem_filter.mp hp).1
        have hpR := (Finset.mem_filter.mp hp).2
        have hp_ne : p ≠ (e.2, z) := fun h => by subst h; exact hzy_notM hpR
        have hpR_ne : (p.2, p.1) ≠ (e.2, z) := fun h => by
          have : p = (z, e.2) := Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
          exact hzy_notM (this ▸ hpM)
        refine Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hp_ne, hpM⟩),
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hpR_ne, hpR⟩)⟩
      have he_in_sym' : e ∈ M'.filter (fun p => (p.2, p.1) ∈ M') := by
        have he_ne_yz : e ≠ (e.2, z) := by
          intro h
          have : e.1 = e.2 := congrArg Prod.fst h
          exact (hMvalid.1 e heM).1 this
        refine Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he_ne_yz, heM⟩),
          Finset.mem_insert_self _ _⟩
      have hlt : symCount M < symCount M' :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_sym, fun h => he_not_sym (h ▸ he_in_sym')⟩)
      have hle := hMle_sym M' hM'dm hM'card
      omega
    ·
      push Not at hout2
      have hyx_notM : (e.2, e.1) ∉ M := hno_in' e.2
      let M' : Finset (X × X) := insert (e.2, e.1) M
      have hM'dm : doubleMatching part F M' := by
        constructor
        · intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hpM
          · exact adj_symm part (hMvalid.1 e heM)
          · exact hMvalid.1 p hpM
        · intro p hp q hq hor
          rcases Finset.mem_insert.mp hp with rfl | hpM <;> rcases Finset.mem_insert.mp hq with rfl | hqM
          · rfl
          · rcases hor with h1 | h2
            · exact False.elim (hout2 q.2 ((Prod.ext h1 rfl : (e.2, q.2) = q).symm ▸ hqM))
            · exact False.elim (hno_in' q.1 ((Prod.ext rfl h2 : (q.1, e.1) = q).symm ▸ hqM))
          · rcases hor with h1 | h2
            · exact False.elim (hout2 p.2 ((Prod.ext h1.symm rfl : (e.2, p.2) = p).symm ▸ hpM))
            · exact False.elim (hno_in' p.1 ((Prod.ext rfl h2.symm : (p.1, e.1) = p).symm ▸ hpM))
          · exact hMvalid.2 p hpM q hqM hor
      have hle := hMle_card M' hM'dm
      rw [Finset.card_insert_of_notMem hyx_notM] at hle
      omega
  have hfst_eq_snd : M.image Prod.fst = M.image Prod.snd := by
    have hc1 : (M.image Prod.fst).card = M.card :=
      Finset.card_image_of_injOn (fun e1 he1 e2 he2 h => hMvalid.2 e1 he1 e2 he2 (Or.inl h))
    have hc2 : (M.image Prod.snd).card = M.card :=
      Finset.card_image_of_injOn (fun e1 he1 e2 he2 h => hMvalid.2 e1 he1 e2 he2 (Or.inr h))
    exact Finset.eq_of_subset_of_card_le hfst_sub_snd (by omega)

  let f : X → X := fun x => if h : ∃ y, (x, y) ∈ M then Classical.choose h else x
  have hf_mem : ∀ x, (∃ y, (x, y) ∈ M) → (x, f x) ∈ M := by
    intro x hex
    dsimp only [f]
    simp only [hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  have hf_fix : ∀ x, ¬ (∃ y, (x, y) ∈ M) → f x = x := by
    intro x hno
    dsimp only [f]
    simp only [hno, ↓reduceDIte]
  have hf_ne_iff : ∀ x, f x ≠ x ↔ (x, f x) ∈ M := by
    intro x
    constructor
    · intro hne
      by_cases hex : ∃ y, (x, y) ∈ M
      · exact hf_mem x hex
      · exact False.elim (hne (hf_fix x hex))
    · intro hm
      exact (hMvalid.1 (x, f x) hm).1.symm
  have hf_inj : Function.Injective f := by
    intro x1 x2 hEq
    by_cases h1 : ∃ y, (x1, y) ∈ M <;> by_cases h2 : ∃ y, (x2, y) ∈ M
    · have hm1 := hf_mem x1 h1
      have hm2 := hf_mem x2 h2
      exact congrArg Prod.fst (hMvalid.2 (x1, f x1) hm1 (x2, f x2) hm2 (Or.inr hEq))
    · have hm1 := hf_mem x1 h1
      rw [hf_fix x2 h2] at hEq
      have hx2_snd : x2 ∈ M.image Prod.snd := Finset.mem_image.mpr ⟨(x1, f x1), hm1, hEq⟩
      rw [← hfst_eq_snd] at hx2_snd
      obtain ⟨e, heM, he1⟩ := Finset.mem_image.mp hx2_snd
      exact False.elim (h2 ⟨e.2, he1 ▸ heM⟩)
    · have hm2 := hf_mem x2 h2
      rw [hf_fix x1 h1] at hEq
      have hx1_snd : x1 ∈ M.image Prod.snd := Finset.mem_image.mpr ⟨(x2, f x2), hm2, hEq.symm⟩
      rw [← hfst_eq_snd] at hx1_snd
      obtain ⟨e, heM, he1⟩ := Finset.mem_image.mp hx1_snd
      exact False.elim (h1 ⟨e.2, he1 ▸ heM⟩)
    · rw [hf_fix x1 h1, hf_fix x2 h2] at hEq
      exact hEq
  have hf_card : (Finset.univ.filter (fun x : X => f x ≠ x)).card = maxDM part F := by
    rw [← hMcard]
    refine Finset.card_bij (fun x _ => (x, f x)) ?_ ?_ ?_
    · intro x hx
      exact (hf_ne_iff x).mp (Finset.mem_filter.mp hx).2
    · intro x1 _ x2 _ hEq
      exact congrArg Prod.fst hEq
    · intro e heM
      have hex : ∃ y, (e.1, y) ∈ M := ⟨e.2, heM⟩
      have hfe : f e.1 = e.2 := congrArg Prod.snd (hMvalid.2 (e.1, f e.1) (hf_mem e.1 hex) e heM (Or.inl rfl))
      have hne : f e.1 ≠ e.1 := (hf_ne_iff e.1).mpr (hf_mem e.1 hex)
      refine ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, Prod.ext rfl hfe⟩

  have horb_inj : ∀ (x : X) (t1 t2 : ℕ),
      let L := Nat.find (exists_pos_iter_eq f hf_inj x)
      t1 < L → t2 < L → (f^[t1]) x = (f^[t2]) x → t1 = t2 := by
    intro x t1 t2 L ht1 ht2 hEq
    by_contra hne
    have hcancel : ∀ d a : ℕ, (f^[a + d]) x = (f^[a]) x → (f^[d]) x = x := by
      intro d a h
      induction a with
      | zero => simpa using h
      | succ a ih =>
        apply ih
        rw [Nat.succ_add, Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
        exact hf_inj h
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hd : (f^[t2 - t1]) x = x := hcancel (t2 - t1) t1 (by rw [Nat.add_sub_cancel' (le_of_lt hlt)]; exact hEq.symm)
      have hmin := Nat.find_min (exists_pos_iter_eq f hf_inj x) (show t2 - t1 < L by omega)
      exact hmin ⟨by omega, hd⟩
    · have hd : (f^[t1 - t2]) x = x := hcancel (t1 - t2) t2 (by rw [Nat.add_sub_cancel' (le_of_lt hgt)]; exact hEq)
      have hmin := Nat.find_min (exists_pos_iter_eq f hf_inj x) (show t1 - t2 < L by omega)
      exact hmin ⟨by omega, hd⟩
  have hiter_mod : ∀ (x : X) (m : ℕ),
      let L := Nat.find (exists_pos_iter_eq f hf_inj x)
      (f^[m]) x = (f^[m % L]) x := by
    intro x m L
    have hLpos : 0 < L := (Nat.find_spec (exists_pos_iter_eq f hf_inj x)).1
    have hLfix : (f^[L]) x = x := (Nat.find_spec (exists_pos_iter_eq f hf_inj x)).2
    have hmul : ∀ q : ℕ, (f^[q * L]) x = x := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.succ_mul, Function.iterate_add_apply, hLfix, ih]
    have hdiv := Nat.div_add_mod m L
    conv_lhs => rw [← hdiv, Nat.add_comm (L * (m / L)) (m % L), Nat.mul_comm L (m / L), Function.iterate_add_apply, hmul (m / L)]

  refine ⟨f, hf_inj, fun x hne => hMvalid.1 (x, f x) ((hf_ne_iff x).mp hne), hf_card, ?_⟩
  intro x
  set L := Nat.find (exists_pos_iter_eq f hf_inj x)
  have hLpos : 0 < L := (Nat.find_spec (exists_pos_iter_eq f hf_inj x)).1
  have hLfix : (f^[L]) x = x := (Nat.find_spec (exists_pos_iter_eq f hf_inj x)).2
  by_cases hL1 : L = 1
  · exact Or.inl hL1
  by_cases hL2 : L = 2
  · exact Or.inr (Or.inl hL2)
  have hL3 : 3 ≤ L := by omega

  have hcyc_mem : ∀ t : ℕ, ((f^[t]) x, (f^[t + 1]) x) ∈ M := by
    intro t
    rw [Function.iterate_succ_apply']
    apply (hf_ne_iff _).mp
    intro heq
    have h1 : (f^[(t + 1) % L]) x = (f^[t % L]) x := by
      rw [← hiter_mod x (t + 1), ← hiter_mod x t, Function.iterate_succ_apply', heq]
    have h2 := horb_inj x ((t + 1) % L) (t % L) (Nat.mod_lt _ hLpos) (Nat.mod_lt _ hLpos) h1
    have h3 : (t + 1) % L ≠ t % L := by
      have : t % L < L := Nat.mod_lt _ hLpos
      by_cases hlast : t % L + 1 < L
      · rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt hlast]; omega
      · have hlast' : t % L + 1 = L := by omega
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L), hlast', Nat.mod_self]; omega
    exact h3 h2

  have hL_odd : L % 2 = 1 := by
    by_contra hnot_odd
    have hLeven : L % 2 = 0 := by omega
    set m := L / 2
    have hL2m : L = 2 * m := by omega
    have hm2 : 2 ≤ m := by omega
    let cycE : Finset (X × X) := (Finset.range L).image (fun t => ((f^[t]) x, (f^[t + 1]) x))
    let repE : Finset (X × X) :=
      (Finset.range m).image (fun j => ((f^[2 * j]) x, (f^[2 * j + 1]) x)) ∪
      (Finset.range m).image (fun j => ((f^[2 * j + 1]) x, (f^[2 * j]) x))
    have hcycE_sub : cycE ⊆ M := by
      intro e he
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he
      exact hcyc_mem t
    have hcycV_eq : ∀ e ∈ M \ cycE, ∀ t < L, e.1 ≠ (f^[t]) x ∧ e.2 ≠ (f^[t]) x := by
      intro e he t ht
      have heM := (Finset.mem_sdiff.mp he).1
      have heC := (Finset.mem_sdiff.mp he).2
      constructor
      · intro h1
        have heq := hMvalid.2 e heM ((f^[t]) x, (f^[t + 1]) x) (hcyc_mem t) (Or.inl h1)
        exact heC (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, heq.symm⟩)
      · intro h2
        set t' := if t = 0 then L - 1 else t - 1
        have ht' : t' < L := by dsimp only [t']; split_ifs <;> omega
        have ht'_succ : (f^[t' + 1]) x = (f^[t]) x := by
          dsimp only [t']; split_ifs with ht0
          · subst ht0; rw [show L - 1 + 1 = L by omega, hLfix]; rfl
          · rw [show t - 1 + 1 = t by omega]
        have heq := hMvalid.2 e heM ((f^[t']) x, (f^[t' + 1]) x) (hcyc_mem t') (Or.inr (h2.trans ht'_succ.symm))
        exact heC (Finset.mem_image.mpr ⟨t', Finset.mem_range.mpr ht', heq.symm⟩)
    let M' : Finset (X × X) := (M \ cycE) ∪ repE
    have hM'dm : doubleMatching part F M' := by
      constructor
      · intro e he
        rcases Finset.mem_union.mp he with h1 | h2
        · exact hMvalid.1 e (Finset.mem_sdiff.mp h1).1
        · rcases Finset.mem_union.mp h2 with ha | hb
          · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
            exact hMvalid.1 _ (hcyc_mem (2 * j))
          · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
            exact adj_symm part (hMvalid.1 _ (hcyc_mem (2 * j)))
      · intro e he e' he' hor
        rcases Finset.mem_union.mp he with h1 | h2 <;> rcases Finset.mem_union.mp he' with h1' | h2'
        · exact hMvalid.2 e (Finset.mem_sdiff.mp h1).1 e' (Finset.mem_sdiff.mp h1').1 hor
        · exfalso
          rcases Finset.mem_union.mp h2' with ha | hb
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
            have hj' := Finset.mem_range.mp hj
            rcases hor with hfst | hsnd
            · exact (hcycV_eq e h1 (2 * j) (by omega)).1 hfst
            · exact (hcycV_eq e h1 (2 * j + 1) (by omega)).2 hsnd
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
            have hj' := Finset.mem_range.mp hj
            rcases hor with hfst | hsnd
            · exact (hcycV_eq e h1 (2 * j + 1) (by omega)).1 hfst
            · exact (hcycV_eq e h1 (2 * j) (by omega)).2 hsnd
        · exfalso
          rcases Finset.mem_union.mp h2 with ha | hb
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
            have hj' := Finset.mem_range.mp hj
            rcases hor with hfst | hsnd
            · exact (hcycV_eq e' h1' (2 * j) (by omega)).1 hfst.symm
            · exact (hcycV_eq e' h1' (2 * j + 1) (by omega)).2 hsnd.symm
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
            have hj' := Finset.mem_range.mp hj
            rcases hor with hfst | hsnd
            · exact (hcycV_eq e' h1' (2 * j + 1) (by omega)).1 hfst.symm
            · exact (hcycV_eq e' h1' (2 * j) (by omega)).2 hsnd.symm
        · rcases Finset.mem_union.mp h2 with ha | hb <;> rcases Finset.mem_union.mp h2' with ha' | hb'
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
            obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp ha'
            have hj1 := Finset.mem_range.mp hj; have hj2 := Finset.mem_range.mp hj'
            rcases hor with hfst | hsnd
            · have := horb_inj x (2 * j) (2 * j') (by omega) (by omega) hfst
              have : j = j' := by omega
              subst this; rfl
            · have := horb_inj x (2 * j + 1) (2 * j' + 1) (by omega) (by omega) hsnd
              have : j = j' := by omega
              subst this; rfl
          · exfalso
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
            obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hb'
            have hj1 := Finset.mem_range.mp hj; have hj2 := Finset.mem_range.mp hj'
            rcases hor with hfst | hsnd
            · have := horb_inj x (2 * j) (2 * j' + 1) (by omega) (by omega) hfst; omega
            · have := horb_inj x (2 * j + 1) (2 * j') (by omega) (by omega) hsnd; omega
          · exfalso
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
            obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp ha'
            have hj1 := Finset.mem_range.mp hj; have hj2 := Finset.mem_range.mp hj'
            rcases hor with hfst | hsnd
            · have := horb_inj x (2 * j + 1) (2 * j') (by omega) (by omega) hfst; omega
            · have := horb_inj x (2 * j) (2 * j' + 1) (by omega) (by omega) hsnd; omega
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
            obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hb'
            have hj1 := Finset.mem_range.mp hj; have hj2 := Finset.mem_range.mp hj'
            rcases hor with hfst | hsnd
            · have := horb_inj x (2 * j + 1) (2 * j' + 1) (by omega) (by omega) hfst
              have : j = j' := by omega
              subst this; rfl
            · have := horb_inj x (2 * j) (2 * j') (by omega) (by omega) hsnd
              have : j = j' := by omega
              subst this; rfl
    have hcycE_card : cycE.card = L := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro t1 ht1 t2 ht2 hEq
      exact horb_inj x t1 t2 (Finset.mem_range.mp ht1) (Finset.mem_range.mp ht2) (congrArg Prod.fst hEq)
    have hrep_disj : Disjoint
        ((Finset.range m).image (fun j => ((f^[2 * j]) x, (f^[2 * j + 1]) x)))
        ((Finset.range m).image (fun j => ((f^[2 * j + 1]) x, (f^[2 * j]) x))) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨j1, hj1, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨j2, hj2, hEq⟩ := Finset.mem_image.mp he2
      have := horb_inj x (2 * j2 + 1) (2 * j1) (by have := Finset.mem_range.mp hj2; omega)
        (by have := Finset.mem_range.mp hj1; omega) (congrArg Prod.fst hEq)
      omega
    have hrepE_card : repE.card = L := by
      rw [Finset.card_union_of_disjoint hrep_disj, Finset.card_image_of_injOn, Finset.card_image_of_injOn,
          Finset.card_range]
      · omega
      · intro j1 hj1 j2 hj2 hEq
        have := horb_inj x (2 * j1 + 1) (2 * j2 + 1) (by have := Finset.mem_range.mp hj1; omega)
          (by have := Finset.mem_range.mp hj2; omega) (congrArg Prod.fst hEq)
        omega
      · intro j1 hj1 j2 hj2 hEq
        have := horb_inj x (2 * j1) (2 * j2) (by have := Finset.mem_range.mp hj1; omega)
          (by have := Finset.mem_range.mp hj2; omega) (congrArg Prod.fst hEq)
        omega
    have hdisj_M' : Disjoint (M \ cycE) repE := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_union.mp he2 with ha | hb
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
        exact (hcycV_eq _ he1 (2 * j) (by have := Finset.mem_range.mp hj; omega)).1 rfl
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
        exact (hcycV_eq _ he1 (2 * j + 1) (by have := Finset.mem_range.mp hj; omega)).1 rfl
    have hM'card : M'.card = M.card := by
      rw [Finset.card_union_of_disjoint hdisj_M', Finset.card_sdiff, Finset.inter_eq_left.mpr hcycE_sub,
          hcycE_card, hrepE_card]
      have hle : L ≤ M.card := hcycE_card ▸ Finset.card_le_card hcycE_sub
      omega

    have hcyc_not_sym : ∀ e ∈ cycE, (e.2, e.1) ∉ M := by
      intro e he hrev
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
      have htL := Finset.mem_range.mp ht
      have hnext := hcyc_mem (t + 1)
      have heq := hMvalid.2 ((f^[t + 1]) x, (f^[t]) x) hrev ((f^[t + 1]) x, (f^[t + 1 + 1]) x) hnext (Or.inl rfl)
      have hsnd : (f^[t]) x = (f^[t + 2]) x := congrArg Prod.snd heq
      have hmod_eq : (f^[t % L]) x = (f^[(t + 2) % L]) x := by
        rw [← hiter_mod x t, ← hiter_mod x (t + 2), hsnd]
      have hidx := horb_inj x (t % L) ((t + 2) % L) (Nat.mod_lt _ hLpos) (Nat.mod_lt _ hLpos) hmod_eq
      have : t % L = t := Nat.mod_eq_of_lt htL
      rw [this] at hidx
      by_cases h2 : t + 2 < L
      · rw [Nat.mod_eq_of_lt h2] at hidx; omega
      · have hsub : (t + 2) % L = t + 2 - L := by
          conv_lhs => rw [show t + 2 = (t + 2 - L) + L by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : t + 2 - L < L)]
        rw [hsub] at hidx; omega
    have hsub_sym : M.filter (fun p => (p.2, p.1) ∈ M) ⊆ M'.filter (fun p => (p.2, p.1) ∈ M') := by
      intro p hp
      have hpM := (Finset.mem_filter.mp hp).1
      have hpR := (Finset.mem_filter.mp hp).2
      have hp_notC : p ∉ cycE := fun h => hcyc_not_sym p h hpR
      have hpR_notC : (p.2, p.1) ∉ cycE := fun h => hcyc_not_sym (p.2, p.1) h hpM
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hpM, hp_notC⟩),
        Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hpR, hpR_notC⟩)⟩
    have hnew_sym : ((f^[0]) x, (f^[1]) x) ∈ M'.filter (fun p => (p.2, p.1) ∈ M') := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩)),
        Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩))⟩
    have hnew_not_old : ((f^[0]) x, (f^[1]) x) ∉ M.filter (fun p => (p.2, p.1) ∈ M) := by
      intro h
      exact hcyc_not_sym ((f^[0]) x, (f^[1]) x) (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩)
        (Finset.mem_filter.mp h).2
    have hlt : symCount M < symCount M' :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_sym, fun h => hnew_not_old (h ▸ hnew_sym)⟩)
    have hle := hMle_sym M' hM'dm hM'card
    omega

  have hge7 : 7 ≤ L := by
    by_contra hlt7
    have hL35 : L = 3 ∨ L = 5 := by omega

    have hax_ex : ∀ t : Fin L, ∃ i : Fin d, ∀ v : Fin n, part v ≠ i →
        (v ∈ ((f^[t.val]) x).val ↔ v ∈ ((f^[t.val + 1]) x).val) := fun t => by
      obtain ⟨i, hi, _⟩ := exists_unique_shore_of_adj part (hMvalid.1 _ (hcyc_mem t.val))
      exact ⟨i, hi⟩
    choose ax hax using hax_ex

    have hconsec : ∀ t : Fin L, ax t ≠ ax ⟨(t.val + 1) % L, Nat.mod_lt _ hLpos⟩ := by
      intro t heq
      set t1 : Fin L := ⟨(t.val + 1) % L, Nat.mod_lt _ hLpos⟩
      set v0 := (f^[t.val]) x
      set v1 := (f^[t.val + 1]) x
      set v2 := (f^[t.val + 2]) x
      have hv1_eq : v1 = (f^[t1.val]) x := hiter_mod x (t.val + 1)
      have hv2_eq : v2 = (f^[t1.val + 1]) x := by
        show (f^[t.val + 2]) x = (f^[t1.val + 1]) x
        rw [show t.val + 2 = (t.val + 1) + 1 by omega,
            Function.iterate_succ_apply' f (t.val + 1) x,
            Function.iterate_succ_apply' f t1.val x]
        exact congrArg f hv1_eq
      have hne01 : v0 ≠ v1 := by
        intro h
        have h1 : (f^[t.val]) x = (f^[t1.val]) x := h.trans hv1_eq
        have h2 := horb_inj x t.val t1.val t.isLt t1.isLt h1
        dsimp only [t1] at h2
        by_cases hlast : t.val + 1 < L
        · rw [Nat.mod_eq_of_lt hlast] at h2; omega
        · have : t.val + 1 = L := by omega
          rw [this, Nat.mod_self] at h2; omega
      have hne12 : v1 ≠ v2 := by
        intro h
        have h1 : v0 = v1 := hf_inj (by
          show f ((f^[t.val]) x) = f ((f^[t.val + 1]) x)
          rw [← Function.iterate_succ_apply' f t.val x, ← Function.iterate_succ_apply' f (t.val + 1) x]
          exact h)
        exact hne01 h1
      have hne02 : v0 ≠ v2 := by
        intro h
        have h1 : (f^[t.val]) x = (f^[(t.val + 2) % L]) x := h.trans (hiter_mod x (t.val + 2))
        have h2 := horb_inj x t.val ((t.val + 2) % L) t.isLt (Nat.mod_lt _ hLpos) h1
        by_cases hlast : t.val + 2 < L
        · rw [Nat.mod_eq_of_lt hlast] at h2; omega
        · have hsub : (t.val + 2) % L = t.val + 2 - L := by
            conv_lhs => rw [show t.val + 2 = (t.val + 2 - L) + L by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : t.val + 2 - L < L)]
          rw [hsub] at h2; omega
      set C3 : Finset (Finset (Fin n)) := {v0.val, v1.val, v2.val}
      have hC3sub : C3 ⊆ F := by
        intro S hS; simp only [C3, Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl | rfl; exact v0.2; exact v1.2; exact v2.2
      have hC3line : line part C3 := by
        refine ⟨ax t, fun S hS T hT w hw => ?_⟩
        have h1 : w ∈ v0.val ↔ w ∈ v1.val := hax t w hw
        have h2 : w ∈ v1.val ↔ w ∈ v2.val := by
          rw [hv1_eq, hv2_eq]; exact hax t1 w (by rw [← heq]; exact hw)
        simp only [C3, Finset.mem_insert, Finset.mem_singleton] at hS hT
        rcases hS with rfl | rfl | rfl <;> rcases hT with rfl | rfl | rfl
        · exact Iff.rfl
        · exact h1
        · exact h1.trans h2
        · exact h1.symm
        · exact Iff.rfl
        · exact h2
        · exact (h1.trans h2).symm
        · exact h2.symm
        · exact Iff.rfl
      have hC3card : C3.card = 3 := by
        have h01' : v0.val ≠ v1.val := fun h => hne01 (Subtype.ext h)
        have h02' : v0.val ≠ v2.val := fun h => hne02 (Subtype.ext h)
        have h12' : v1.val ≠ v2.val := fun h => hne12 (Subtype.ext h)
        simp only [C3]
        rw [Finset.card_insert_of_notMem (by
              intro hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h | h; exact h01' h; exact h02' h),
            Finset.card_insert_of_notMem (by intro hm; exact h12' (Finset.mem_singleton.mp hm)),
            Finset.card_singleton]
      have hle2 := hline2 C3 hC3sub hC3line
      omega

    have htwice : ∀ t : Fin L, ∃ s : Fin L, s ≠ t ∧ ax s = ax t := by
      intro t
      by_contra hno
      push Not at hno

      have hwalk : ∀ r : ℕ, r < L → ∀ w : Fin n, part w = ax t →
          (w ∈ ((f^[t.val + 1]) x).val ↔ w ∈ ((f^[t.val + 1 + r]) x).val) := by
        intro r
        induction r with
        | zero => intro _ _ _; exact Iff.rfl
        | succ r ih =>
          intro hr w hw
          have hprev := ih (by omega) w hw
          set s : Fin L := ⟨(t.val + 1 + r) % L, Nat.mod_lt _ hLpos⟩
          have hs_ne : s ≠ t := by
            intro hEq
            have hv : (t.val + 1 + r) % L = t.val := congrArg Fin.val hEq
            by_cases hlt : t.val + 1 + r < L
            · rw [Nat.mod_eq_of_lt hlt] at hv; omega
            · have hsub : (t.val + 1 + r) % L = t.val + 1 + r - L := by
                conv_lhs => rw [show t.val + 1 + r = (t.val + 1 + r - L) + L by omega]
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : t.val + 1 + r - L < L)]
              rw [hsub] at hv; omega
          have hax_ne : part w ≠ ax s := by rw [hw]; exact fun h => hno s hs_ne h.symm
          have hstep : w ∈ ((f^[s.val]) x).val ↔ w ∈ ((f^[s.val + 1]) x).val := hax s w hax_ne
          have heq1 : (f^[t.val + 1 + r]) x = (f^[s.val]) x := hiter_mod x (t.val + 1 + r)
          have heq2 : (f^[t.val + 1 + (r + 1)]) x = (f^[s.val + 1]) x := by
            rw [show t.val + 1 + (r + 1) = (t.val + 1 + r) + 1 by omega,
                Function.iterate_succ_apply', Function.iterate_succ_apply', heq1]
          rw [heq2, ← hstep, ← heq1]
          exact hprev

      have hsame_all : ((f^[t.val]) x).val = ((f^[t.val + 1]) x).val := by
        ext w
        by_cases hw : part w = ax t
        · have h1 := hwalk (L - 1) (by omega) w hw
          have h2 : (f^[t.val + 1 + (L - 1)]) x = (f^[t.val]) x := by
            rw [show t.val + 1 + (L - 1) = t.val + L by omega,
                hiter_mod x (t.val + L), Nat.add_mod_right, ← hiter_mod x t.val]
          rw [h2] at h1
          exact h1.symm
        · exact hax t w hw
      exact (hMvalid.1 _ (hcyc_mem t.val)).1 (Subtype.ext hsame_all)

    have hno35 : ∀ (L0 : ℕ) (hL0pos : 0 < L0) (hL0 : L0 = 3 ∨ L0 = 5) (ax0 : Fin L0 → Fin d),
        (∀ t : Fin L0, ax0 t ≠ ax0 ⟨(t.val + 1) % L0, Nat.mod_lt _ hL0pos⟩) →
        (∀ t : Fin L0, ∃ s : Fin L0, s ≠ t ∧ ax0 s = ax0 t) → False := by
      intro L0 hL0pos hL0 ax0 hconsec0 htwice0
      rcases hL0 with rfl | rfl
      · obtain ⟨s, hsne, hsax⟩ := htwice0 (0 : Fin 3)
        have h01 : ax0 0 ≠ ax0 1 := hconsec0 0
        have h20 : ax0 2 ≠ ax0 0 := hconsec0 2
        fin_cases s
        · exact hsne rfl
        · exact h01 hsax.symm
        · exact h20 hsax
      · have hfiber2 : ∀ i ∈ Finset.univ.image ax0, (Finset.univ.filter (fun t : Fin 5 => ax0 t = i)).card = 2 := by
          intro i hi
          obtain ⟨t0, _, rfl⟩ := Finset.mem_image.mp hi
          obtain ⟨t1, ht1ne, ht1ax⟩ := htwice0 t0
          set S_i := Finset.univ.filter (fun t : Fin 5 => ax0 t = ax0 t0)
          have hge2 : 2 ≤ S_i.card := by
            have hsub : ({t0, t1} : Finset (Fin 5)) ⊆ S_i := by
              intro s hs
              simp only [Finset.mem_insert, Finset.mem_singleton] at hs
              rcases hs with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht1ax⟩
            have := Finset.card_le_card hsub
            rw [Finset.card_pair ht1ne.symm] at this
            exact this
          have hle2 : S_i.card ≤ 2 := by
            have hno_adj : ∀ t : Fin 5, t ∈ S_i → ⟨(t.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ ∉ S_i := by
              intro t ht hnext
              have h1 := (Finset.mem_filter.mp ht).2
              have h2 := (Finset.mem_filter.mp hnext).2
              exact hconsec0 t (h1.trans h2.symm)
            have h0 : (0 : Fin 5) ∈ S_i → (1 : Fin 5) ∉ S_i := hno_adj 0
            have h1 : (1 : Fin 5) ∈ S_i → (2 : Fin 5) ∉ S_i := hno_adj 1
            have h2 : (2 : Fin 5) ∈ S_i → (3 : Fin 5) ∉ S_i := hno_adj 2
            have h3 : (3 : Fin 5) ∈ S_i → (4 : Fin 5) ∉ S_i := hno_adj 3
            have h4 : (4 : Fin 5) ∈ S_i → (0 : Fin 5) ∉ S_i := hno_adj 4
            have hsum5 : S_i.card = ∑ t : Fin 5, if t ∈ S_i then 1 else 0 := by
              rw [Finset.sum_boole]; simp
            rw [hsum5, Fin.sum_univ_five]
            by_cases c0 : (0 : Fin 5) ∈ S_i <;> by_cases c1 : (1 : Fin 5) ∈ S_i <;>
              by_cases c2 : (2 : Fin 5) ∈ S_i <;> by_cases c3 : (3 : Fin 5) ∈ S_i <;>
              by_cases c4 : (4 : Fin 5) ∈ S_i
            all_goals simp only [c0, c1, c2, c3, c4, ↓reduceIte]
            all_goals first
              | omega
              | exact False.elim (h0 c0 c1)
              | exact False.elim (h1 c1 c2)
              | exact False.elim (h2 c2 c3)
              | exact False.elim (h3 c3 c4)
              | exact False.elim (h4 c4 c0)
          omega
        have h5eq : 5 = ∑ i ∈ Finset.univ.image ax0, (Finset.univ.filter (fun t : Fin 5 => ax0 t = i)).card := by
          rw [← Finset.card_biUnion]
          · have huniv : (Finset.univ.image ax0).biUnion (fun i => Finset.univ.filter (fun t : Fin 5 => ax0 t = i)) =
                Finset.univ := by
              ext t; simp
            rw [huniv]; simp
          · intro i1 _ i2 _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro t h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have h5even : 5 = 2 * (Finset.univ.image ax0).card := by
          calc 5 = ∑ i ∈ Finset.univ.image ax0, (Finset.univ.filter (fun t : Fin 5 => ax0 t = i)).card := h5eq
            _ = ∑ _i ∈ Finset.univ.image ax0, 2 := Finset.sum_congr rfl hfiber2
            _ = 2 * (Finset.univ.image ax0).card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        omega
    exact hno35 L hLpos hL35 ax hconsec htwice
  exact Or.inr (Or.inr ⟨hL_odd, hge7⟩)

private lemma bip_connected_edges_ge {α : Type*} [DecidableEq α]
    (CR CB : Finset α) (conf : α → α → Prop) [DecidableRel conf]
    (r0 : α) (hr0 : r0 ∈ CR)
    (hreach : let step : Sum α α → Sum α α → Prop := fun u v =>
                ∃ r ∈ CR, ∃ b ∈ CB, conf r b ∧
                  ((u = Sum.inl r ∧ v = Sum.inr b) ∨ (u = Sum.inr b ∧ v = Sum.inl r))
              (∀ r ∈ CR, Relation.ReflTransGen step (Sum.inl r0) (Sum.inl r)) ∧
              (∀ b ∈ CB, Relation.ReflTransGen step (Sum.inl r0) (Sum.inr b))) :
    CR.card + CB.card - 1 ≤ ((CR ×ˢ CB).filter (fun p => conf p.1 p.2)).card := by
  classical
  let step : Sum α α → Sum α α → Prop := fun u v =>
    ∃ r ∈ CR, ∃ b ∈ CB, conf r b ∧
      ((u = Sum.inl r ∧ v = Sum.inr b) ∨ (u = Sum.inr b ∧ v = Sum.inl r))

  have hmain : ∀ (m : ℕ) (VR VB : Finset α),
      VR ⊆ CR → VB ⊆ CB → r0 ∈ VR → (CR \ VR).card + (CB \ VB).card = m →
      m ≤ ((CR ×ˢ CB).filter (fun p => conf p.1 p.2 ∧ (p.1 ∉ VR ∨ p.2 ∉ VB))).card := by
    intro m
    induction m with
    | zero => intro _ _ _ _ _ _; exact Nat.zero_le _
    | succ m ih =>
      intro VR VB hVR hVB hr0V hm

      let vis : Sum α α → Prop := fun u => match u with | Sum.inl r => r ∈ VR | Sum.inr b => b ∈ VB
      have hcross_of_reach : ∀ u, Relation.ReflTransGen step (Sum.inl r0) u → ¬ vis u →
          ∃ r ∈ CR, ∃ b ∈ CB, conf r b ∧ ((r ∈ VR ∧ b ∉ VB) ∨ (r ∉ VR ∧ b ∈ VB)) := by
        intro u hru
        induction hru with
        | refl => intro hnv; exact False.elim (hnv hr0V)
        | @tail w v _ hstep ih_r =>
          intro hnv
          by_cases hvw : vis w
          · obtain ⟨r, hr, b, hb, hcb, hcases⟩ := hstep
            rcases hcases with ⟨hw, hv⟩ | ⟨hw, hv⟩
            · subst hw; subst hv; exact ⟨r, hr, b, hb, hcb, Or.inl ⟨hvw, hnv⟩⟩
            · subst hw; subst hv; exact ⟨r, hr, b, hb, hcb, Or.inr ⟨hnv, hvw⟩⟩
          · exact ih_r hvw
      have hcross : ∃ r ∈ CR, ∃ b ∈ CB, conf r b ∧ ((r ∈ VR ∧ b ∉ VB) ∨ (r ∉ VR ∧ b ∈ VB)) := by
        by_cases hR : (CR \ VR).Nonempty
        · obtain ⟨r, hr⟩ := hR
          exact hcross_of_reach (Sum.inl r) (hreach.1 r (Finset.mem_sdiff.mp hr).1) (Finset.mem_sdiff.mp hr).2
        · have hR0 : (CR \ VR).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hR)
          obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (CB \ VB).card)
          exact hcross_of_reach (Sum.inr b) (hreach.2 b (Finset.mem_sdiff.mp hb).1) (Finset.mem_sdiff.mp hb).2
      obtain ⟨r, hrC, b, hbC, hconf, hcase⟩ := hcross
      set E0 := (CR ×ˢ CB).filter (fun p => conf p.1 p.2 ∧ (p.1 ∉ VR ∨ p.2 ∉ VB))
      rcases hcase with ⟨hrV, hbNV⟩ | ⟨hrNV, hbV⟩
      · set VB' := insert b VB
        have hVB'sub : VB' ⊆ CB := Finset.insert_subset hbC hVB
        have hm' : (CR \ VR).card + (CB \ VB').card = m := by
          have h1 : CB \ VB' = (CB \ VB).erase b := by
            ext z; simp only [VB', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
          rw [h1, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hbC, hbNV⟩)]
          have : 0 < (CB \ VB).card := Finset.card_pos.mpr ⟨b, Finset.mem_sdiff.mpr ⟨hbC, hbNV⟩⟩
          omega
        set E1 := (CR ×ˢ CB).filter (fun p => conf p.1 p.2 ∧ (p.1 ∉ VR ∨ p.2 ∉ VB'))
        have hsub : E1 ⊆ E0 := by
          intro p hp
          have h := Finset.mem_filter.mp hp
          refine Finset.mem_filter.mpr ⟨h.1, h.2.1, ?_⟩
          rcases h.2.2 with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (fun hb => h2 (Finset.mem_insert_of_mem hb))
        have hrb0 : (r, b) ∈ E0 :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hrC, hbC⟩, hconf, Or.inr hbNV⟩
        have hrb1 : (r, b) ∉ E1 := by
          intro h
          rcases (Finset.mem_filter.mp h).2.2 with h1 | h2
          · exact h1 hrV
          · exact h2 (Finset.mem_insert_self b VB)
        have hlt : E1.card < E0.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hrb1 (h ▸ hrb0)⟩)
        have hih : m ≤ E1.card := ih VR VB' hVR hVB'sub hr0V hm'
        omega
      · set VR' := insert r VR
        have hVR'sub : VR' ⊆ CR := Finset.insert_subset hrC hVR
        have hm' : (CR \ VR').card + (CB \ VB).card = m := by
          have h1 : CR \ VR' = (CR \ VR).erase r := by
            ext z; simp only [VR', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
          rw [h1, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hrC, hrNV⟩)]
          have : 0 < (CR \ VR).card := Finset.card_pos.mpr ⟨r, Finset.mem_sdiff.mpr ⟨hrC, hrNV⟩⟩
          omega
        set E1 := (CR ×ˢ CB).filter (fun p => conf p.1 p.2 ∧ (p.1 ∉ VR' ∨ p.2 ∉ VB))
        have hsub : E1 ⊆ E0 := by
          intro p hp
          have h := Finset.mem_filter.mp hp
          refine Finset.mem_filter.mpr ⟨h.1, h.2.1, ?_⟩
          rcases h.2.2 with h1 | h2
          · exact Or.inl (fun hr => h1 (Finset.mem_insert_of_mem hr))
          · exact Or.inr h2
        have hrb0 : (r, b) ∈ E0 :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hrC, hbC⟩, hconf, Or.inl hrNV⟩
        have hrb1 : (r, b) ∉ E1 := by
          intro h
          rcases (Finset.mem_filter.mp h).2.2 with h1 | h2
          · exact h1 (Finset.mem_insert_self r VR)
          · exact h2 hbV
        have hlt : E1.card < E0.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hrb1 (h ▸ hrb0)⟩)
        have hih : m ≤ E1.card := ih VR' VB hVR'sub hVB (Finset.mem_insert_of_mem hr0V) hm'
        omega
  have h0 := hmain ((CR \ {r0}).card + (CB \ ∅).card) {r0} ∅
    (Finset.singleton_subset_iff.mpr hr0) (Finset.empty_subset CB) (Finset.mem_singleton_self r0) rfl
  have hsubE : (CR ×ˢ CB).filter (fun p => conf p.1 p.2 ∧ (p.1 ∉ ({r0} : Finset α) ∨ p.2 ∉ (∅ : Finset α))) ⊆
      (CR ×ˢ CB).filter (fun p => conf p.1 p.2) := by
    intro p hp; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
  have hcard1 : (CR \ {r0}).card = CR.card - 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hr0), Finset.card_singleton]
  have hcard2 : (CB \ ∅).card = CB.card := by simp
  have hle := le_trans h0 (Finset.card_le_card hsubE)
  rw [hcard1, hcard2] at hle
  have hrpos : 1 ≤ CR.card := Finset.card_pos.mpr ⟨r0, hr0⟩
  omega

private lemma exists_swap_component {α : Type*} [DecidableEq α]
    (conf : α → α → Prop) [DecidableRel conf] (hsymm : ∀ x y, conf x y → conf y x) :
    ∀ (m : ℕ) (R B : Finset α), R.card = m → B.card < R.card →
      (∀ r ∈ R, (B.filter (fun b => conf r b)).card ≤ 2) →
      (∀ b ∈ B, (R.filter (fun r => conf r b)).card ≤ 2) →
      ∃ R0 B0 : Finset α, R0 ⊆ R ∧ B0 ⊆ B ∧ R0.card = B0.card + 1 ∧
        (∀ r ∈ R0, ∀ b ∈ B \ B0, ¬ conf r b) ∧
        (∀ b ∈ B0, ∀ r ∈ R \ R0, ¬ conf r b) := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro R B hRm hBR hdegR hdegB
    obtain ⟨r0, hr0⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
    let step : Sum α α → Sum α α → Prop := fun u v =>
      ∃ r ∈ R, ∃ b ∈ B, conf r b ∧
        ((u = Sum.inl r ∧ v = Sum.inr b) ∨ (u = Sum.inr b ∧ v = Sum.inl r))
    set CR := R.filter (fun r => Relation.ReflTransGen step (Sum.inl r0) (Sum.inl r))
    set CB := B.filter (fun b => Relation.ReflTransGen step (Sum.inl r0) (Sum.inr b))
    have hCRsub : CR ⊆ R := Finset.filter_subset _ _
    have hCBsub : CB ⊆ B := Finset.filter_subset _ _
    have hr0CR : r0 ∈ CR := Finset.mem_filter.mpr ⟨hr0, Relation.ReflTransGen.refl⟩
    have hisolR : ∀ r ∈ CR, ∀ b ∈ B \ CB, ¬ conf r b := by
      intro r hr b hb hconf
      have hbB := (Finset.mem_sdiff.mp hb).1
      have hreach_b : Relation.ReflTransGen step (Sum.inl r0) (Sum.inr b) :=
        Relation.ReflTransGen.tail (Finset.mem_filter.mp hr).2 ⟨r, hCRsub hr, b, hbB, hconf, Or.inl ⟨rfl, rfl⟩⟩
      exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨hbB, hreach_b⟩)
    have hisolB : ∀ b ∈ CB, ∀ r ∈ R \ CR, ¬ conf r b := by
      intro b hb r hr hconf
      have hrR := (Finset.mem_sdiff.mp hr).1
      have hreach_r : Relation.ReflTransGen step (Sum.inl r0) (Sum.inl r) :=
        Relation.ReflTransGen.tail (Finset.mem_filter.mp hb).2 ⟨r, hrR, b, hCBsub hb, hconf, Or.inr ⟨rfl, rfl⟩⟩
      exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨hrR, hreach_r⟩)

    let stepC : Sum α α → Sum α α → Prop := fun u v =>
      ∃ r ∈ CR, ∃ b ∈ CB, conf r b ∧
        ((u = Sum.inl r ∧ v = Sum.inr b) ∨ (u = Sum.inr b ∧ v = Sum.inl r))
    have hreach_C : ∀ u, Relation.ReflTransGen step (Sum.inl r0) u → Relation.ReflTransGen stepC (Sum.inl r0) u := by
      intro u hu
      induction hu with
      | refl => exact Relation.ReflTransGen.refl
      | tail hpre hst ih_u =>
        refine Relation.ReflTransGen.tail ih_u ?_
        obtain ⟨r, hrR, b, hbB, hconf, hcases⟩ := hst
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hrCR : r ∈ CR := Finset.mem_filter.mpr ⟨hrR, hpre⟩
          have hbCB : b ∈ CB := Finset.mem_filter.mpr ⟨hbB, Relation.ReflTransGen.tail hpre
            ⟨r, hrR, b, hbB, hconf, Or.inl ⟨rfl, rfl⟩⟩⟩
          exact ⟨r, hrCR, b, hbCB, hconf, Or.inl ⟨rfl, rfl⟩⟩
        · have hbCB : b ∈ CB := Finset.mem_filter.mpr ⟨hbB, hpre⟩
          have hrCR : r ∈ CR := Finset.mem_filter.mpr ⟨hrR, Relation.ReflTransGen.tail hpre
            ⟨r, hrR, b, hbB, hconf, Or.inr ⟨rfl, rfl⟩⟩⟩
          exact ⟨r, hrCR, b, hbCB, hconf, Or.inr ⟨rfl, rfl⟩⟩
    have hedge_ge : CR.card + CB.card - 1 ≤ ((CR ×ˢ CB).filter (fun p => conf p.1 p.2)).card :=
      bip_connected_edges_ge CR CB conf r0 hr0CR
        ⟨fun r hr => hreach_C (Sum.inl r) (Finset.mem_filter.mp hr).2,
         fun b hb => hreach_C (Sum.inr b) (Finset.mem_filter.mp hb).2⟩
    have hedge_le : ((CR ×ˢ CB).filter (fun p => conf p.1 p.2)).card ≤ 2 * CB.card := by
      have hcard_eq : ((CR ×ˢ CB).filter (fun p => conf p.1 p.2)).card =
          ∑ b ∈ CB, (CR.filter (fun r => conf r b)).card := by
        rw [Finset.card_filter, Finset.sum_product_right]
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.card_filter]
      rw [hcard_eq]
      calc ∑ b ∈ CB, (CR.filter (fun r => conf r b)).card
          ≤ ∑ b ∈ CB, (R.filter (fun r => conf r b)).card :=
            Finset.sum_le_sum (fun b _ => Finset.card_le_card (Finset.filter_subset_filter _ hCRsub))
        _ ≤ ∑ _b ∈ CB, 2 := Finset.sum_le_sum (fun b hb => hdegB b (hCBsub hb))
        _ = 2 * CB.card := by simp [Finset.sum_const, Nat.mul_comm]
    have hCR_le : CR.card ≤ CB.card + 1 := by
      have : 1 ≤ CR.card := Finset.card_pos.mpr ⟨r0, hr0CR⟩
      omega
    by_cases hEq : CR.card = CB.card + 1
    · exact ⟨CR, CB, hCRsub, hCBsub, hEq, hisolR, hisolB⟩
    ·
      have hle : CR.card ≤ CB.card := by omega
      set R' := R \ CR
      set B' := B \ CB
      have hR'lt : R'.card < m := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hCRsub, hRm]
        have : 0 < CR.card := Finset.card_pos.mpr ⟨r0, hr0CR⟩
        omega
      have hB'ltR' : B'.card < R'.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hCBsub,
            Finset.card_sdiff, Finset.inter_eq_left.mpr hCRsub]
        have h1 : CR.card ≤ R.card := Finset.card_le_card hCRsub
        have h2 : CB.card ≤ B.card := Finset.card_le_card hCBsub
        omega
      have hdegR' : ∀ r ∈ R', (B'.filter (fun b => conf r b)).card ≤ 2 := fun r hr =>
        le_trans (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset))
          (hdegR r (Finset.mem_sdiff.mp hr).1)
      have hdegB' : ∀ b ∈ B', (R'.filter (fun r => conf r b)).card ≤ 2 := fun b hb =>
        le_trans (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset))
          (hdegB b (Finset.mem_sdiff.mp hb).1)
      obtain ⟨R0, B0, hR0sub, hB0sub, hcard0, hR0is, hB0is⟩ :=
        ih R'.card hR'lt R' B' rfl hB'ltR' hdegR' hdegB'
      refine ⟨R0, B0, hR0sub.trans Finset.sdiff_subset, hB0sub.trans Finset.sdiff_subset, hcard0, ?_, ?_⟩
      · intro r hr b hb
        by_cases hbC : b ∈ CB
        · exact hisolB b hbC r (hR0sub hr)
        · exact hR0is r hr b (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hb).1, hbC⟩,
            (Finset.mem_sdiff.mp hb).2⟩)
      · intro b hb r hr
        by_cases hrC : r ∈ CR
        · exact hisolR r hrC b (hB0sub hb)
        · exact hB0is b hb r (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hr).1, hrC⟩,
            (Finset.mem_sdiff.mp hr).2⟩)

private lemma balance_schedule {α : Type*} [Fintype α] [DecidableEq α]
    {K B t0 : ℕ} (hK : 0 < K) (validBlock : Finset α → Prop)
    (hvb_card : ∀ e, validBlock e → e.card = 1 ∨ e.card = 2)
    (sched0 : Fin K → Finset (Finset α))
    (hvalid0 : ∀ i : Fin K, ∀ e ∈ sched0 i, validBlock e)
    (hdisj0 : ∀ i : Fin K, ∀ e1 ∈ sched0 i, ∀ e2 ∈ sched0 i, e1 ≠ e2 → Disjoint e1 e2)
    (hcov0 : ∀ x : α, (Finset.univ.filter (fun i : Fin K => ∃ e ∈ sched0 i, x ∈ e)).card = t0)
    (hsum0 : (∑ i : Fin K, (sched0 i).card) ≤ K * B) :
    ∃ sched : Fin K → Finset (Finset α),
      (∀ i : Fin K, ∀ e ∈ sched i, validBlock e) ∧
      (∀ i : Fin K, (sched i).card ≤ B) ∧
      (∀ x : α, (Finset.univ.filter (fun i : Fin K => ∃ e ∈ sched i, x ∈ e)).card = t0) := by
  classical
  have hstrong : ∀ (E : ℕ) (sched : Fin K → Finset (Finset α)),
      (∑ i : Fin K, (sched i).card * (sched i).card) = E →
      (∀ i : Fin K, ∀ e ∈ sched i, validBlock e) →
      (∀ i : Fin K, ∀ e1 ∈ sched i, ∀ e2 ∈ sched i, e1 ≠ e2 → Disjoint e1 e2) →
      (∀ x : α, (Finset.univ.filter (fun i : Fin K => ∃ e ∈ sched i, x ∈ e)).card = t0) →
      (∑ i : Fin K, (sched i).card) ≤ K * B →
      ∃ sched' : Fin K → Finset (Finset α),
        (∀ i : Fin K, ∀ e ∈ sched' i, validBlock e) ∧
        (∀ i : Fin K, (sched' i).card ≤ B) ∧
        (∀ x : α, (Finset.univ.filter (fun i : Fin K => ∃ e ∈ sched' i, x ∈ e)).card = t0) := by
    intro E
    induction E using Nat.strong_induction_on with
    | ind E ih =>
      intro sched hE hvalid hdisj hcov hsum
      by_cases hunbal : ∃ i j : Fin K, (sched j).card + 2 ≤ (sched i).card
      · obtain ⟨i, j, hij_card⟩ := hunbal
        have hij : i ≠ j := by intro h; subst h; omega
        set R := sched i \ sched j
        set S := sched j \ sched i
        have hSR : S.card < R.card := by
          have h1 : (sched i).card = R.card + (sched i ∩ sched j).card := by
            rw [← Finset.card_union_of_disjoint (disjoint_sdiff_self_left.mono_right Finset.inter_subset_right), Finset.sdiff_union_inter]
          have h2 : (sched j).card = S.card + (sched i ∩ sched j).card := by
            rw [Finset.inter_comm, ← Finset.card_union_of_disjoint (disjoint_sdiff_self_left.mono_right Finset.inter_subset_right), Finset.sdiff_union_inter]
          omega
        let conf : Finset α → Finset α → Prop := fun e1 e2 => ¬ Disjoint e1 e2
        have hconf_symm : ∀ e1 e2, conf e1 e2 → conf e2 e1 := fun _ _ h h' => h h'.symm
        have hdeg_aux : ∀ (A B' : Finset (Finset α)),
            (∀ e1 ∈ B', ∀ e2 ∈ B', e1 ≠ e2 → Disjoint e1 e2) →
            ∀ e ∈ A, (e.card ≤ 2) → (B'.filter (fun b => conf e b)).card ≤ 2 := by
          intro A B' hB'd e _ hec
          set Nb := B'.filter (fun b => conf e b)
          have hex : ∀ b ∈ Nb, ∃ x ∈ e, x ∈ b := by
            intro b hb
            have hnd : ¬ Disjoint e b := (Finset.mem_filter.mp hb).2
            rw [Finset.not_disjoint_iff] at hnd
            exact hnd
          let pick : {b // b ∈ Nb} → α := fun b => Classical.choose (hex b.1 b.2)
          have hpick : ∀ b : {b // b ∈ Nb}, pick b ∈ e ∧ pick b ∈ b.1 :=
            fun b => Classical.choose_spec (hex b.1 b.2)
          calc Nb.card = Nb.attach.card := Finset.card_attach.symm
            _ ≤ e.card := by
                refine Finset.card_le_card_of_injOn pick (fun b _ => (hpick b).1) ?_
                intro b1 _ b2 _ hEq
                by_contra hne
                have hd := hB'd b1.1 (Finset.mem_filter.mp b1.2).1 b2.1 (Finset.mem_filter.mp b2.2).1
                  (fun h => hne (Subtype.ext h))
                exact Finset.disjoint_left.mp hd (hpick b1).2 (hEq ▸ (hpick b2).2)
            _ ≤ 2 := hec
        have hdegR : ∀ r ∈ R, (S.filter (fun b => conf r b)).card ≤ 2 := fun r hr =>
          hdeg_aux R S (fun e1 h1 e2 h2 => hdisj j e1 (Finset.mem_sdiff.mp h1).1 e2 (Finset.mem_sdiff.mp h2).1)
            r hr (by rcases hvb_card r (hvalid i r (Finset.mem_sdiff.mp hr).1) with h1 | h2 <;> omega)
        have hdegS : ∀ b ∈ S, (R.filter (fun r => conf r b)).card ≤ 2 := fun b hb => by
          have h1 := hdeg_aux S R (fun e1 h1 e2 h2 => hdisj i e1 (Finset.mem_sdiff.mp h1).1 e2 (Finset.mem_sdiff.mp h2).1)
            b hb (by rcases hvb_card b (hvalid j b (Finset.mem_sdiff.mp hb).1) with h1 | h2 <;> omega)
          have hEq : R.filter (fun r => conf r b) = R.filter (fun r => conf b r) := by
            ext r; simp only [Finset.mem_filter]; exact ⟨fun ⟨h, c⟩ => ⟨h, hconf_symm _ _ c⟩, fun ⟨h, c⟩ => ⟨h, hconf_symm _ _ c⟩⟩
          rw [hEq]; exact h1
        obtain ⟨R0, S0, hR0sub, hS0sub, hRS0card, hisolR, hisolS⟩ :=
          exists_swap_component conf hconf_symm R.card R S rfl hSR hdegR hdegS

        set Mi' := (sched i \ R0) ∪ S0
        set Mj' := (sched j \ S0) ∪ R0
        let sched' : Fin K → Finset (Finset α) := Function.update (Function.update sched i Mi') j Mj'
        have hs'i : sched' i = Mi' := by dsimp only [sched']; rw [Function.update_of_ne hij, Function.update_self]
        have hs'j : sched' j = Mj' := by dsimp only [sched']; rw [Function.update_self]
        have hs'o : ∀ l, l ≠ i → l ≠ j → sched' l = sched l := fun l h1 h2 => by
          dsimp only [sched']; rw [Function.update_of_ne h2, Function.update_of_ne h1]
        have hR0_sub_i : R0 ⊆ sched i := hR0sub.trans Finset.sdiff_subset
        have hS0_sub_j : S0 ⊆ sched j := hS0sub.trans Finset.sdiff_subset
        have hR0_disj_j : Disjoint R0 (sched j) :=
          Finset.disjoint_left.mpr (fun e he => (Finset.mem_sdiff.mp (hR0sub he)).2)
        have hS0_disj_i : Disjoint S0 (sched i) :=
          Finset.disjoint_left.mpr (fun e he => (Finset.mem_sdiff.mp (hS0sub he)).2)
        have hMi'_card : Mi'.card = (sched i).card - 1 := by
          have hdisj_u : Disjoint (sched i \ R0) S0 :=
            Finset.disjoint_left.mpr (fun e h1 h2 => Finset.disjoint_left.mp hS0_disj_i h2 (Finset.mem_sdiff.mp h1).1)
          rw [Finset.card_union_of_disjoint hdisj_u, Finset.card_sdiff, Finset.inter_eq_left.mpr hR0_sub_i]
          have hle : R0.card ≤ (sched i).card := Finset.card_le_card hR0_sub_i
          omega
        have hMj'_card : Mj'.card = (sched j).card + 1 := by
          have hdisj_u : Disjoint (sched j \ S0) R0 :=
            Finset.disjoint_left.mpr (fun e h1 h2 => Finset.disjoint_left.mp hR0_disj_j h2 (Finset.mem_sdiff.mp h1).1)
          rw [Finset.card_union_of_disjoint hdisj_u, Finset.card_sdiff, Finset.inter_eq_left.mpr hS0_sub_j]
          have hle : S0.card ≤ (sched j).card := Finset.card_le_card hS0_sub_j
          omega

        have hvalid' : ∀ l : Fin K, ∀ e ∈ sched' l, validBlock e := by
          intro l e he
          by_cases hlj : l = j
          · rw [hlj, hs'j] at he
            rcases Finset.mem_union.mp he with h1 | h2
            · exact hvalid j e (Finset.mem_sdiff.mp h1).1
            · exact hvalid i e (hR0_sub_i h2)
          · by_cases hli : l = i
            · rw [hli, hs'i] at he
              rcases Finset.mem_union.mp he with h1 | h2
              · exact hvalid i e (Finset.mem_sdiff.mp h1).1
              · exact hvalid j e (hS0_sub_j h2)
            · rw [hs'o l hli hlj] at he; exact hvalid l e he

        have hdisj_Mi' : ∀ e1 ∈ Mi', ∀ e2 ∈ Mi', e1 ≠ e2 → Disjoint e1 e2 := by
          intro e1 h1 e2 h2 hne
          rcases Finset.mem_union.mp h1 with ha | hb <;> rcases Finset.mem_union.mp h2 with ha' | hb'
          · exact hdisj i e1 (Finset.mem_sdiff.mp ha).1 e2 (Finset.mem_sdiff.mp ha').1 hne
          · have h1i := (Finset.mem_sdiff.mp ha).1
            have h1nR0 := (Finset.mem_sdiff.mp ha).2
            by_cases h1j : e1 ∈ sched j
            · exact hdisj j e1 h1j e2 (hS0_sub_j hb') hne
            · have h1R : e1 ∈ R \ R0 := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨h1i, h1j⟩, h1nR0⟩
              have := hisolS e2 hb' e1 h1R
              dsimp only [conf] at this; push Not at this; exact this
          · have h2i := (Finset.mem_sdiff.mp ha').1
            have h2nR0 := (Finset.mem_sdiff.mp ha').2
            by_cases h2j : e2 ∈ sched j
            · exact hdisj j e1 (hS0_sub_j hb) e2 h2j hne
            · have h2R : e2 ∈ R \ R0 := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨h2i, h2j⟩, h2nR0⟩
              have := hisolS e1 hb e2 h2R
              dsimp only [conf] at this; push Not at this; exact this.symm
          · exact hdisj j e1 (hS0_sub_j hb) e2 (hS0_sub_j hb') hne
        have hdisj_Mj' : ∀ e1 ∈ Mj', ∀ e2 ∈ Mj', e1 ≠ e2 → Disjoint e1 e2 := by
          intro e1 h1 e2 h2 hne
          rcases Finset.mem_union.mp h1 with ha | hb <;> rcases Finset.mem_union.mp h2 with ha' | hb'
          · exact hdisj j e1 (Finset.mem_sdiff.mp ha).1 e2 (Finset.mem_sdiff.mp ha').1 hne
          · have h1j := (Finset.mem_sdiff.mp ha).1
            have h1nS0 := (Finset.mem_sdiff.mp ha).2
            by_cases h1i : e1 ∈ sched i
            · exact hdisj i e1 h1i e2 (hR0_sub_i hb') hne
            · have h1S : e1 ∈ S \ S0 := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨h1j, h1i⟩, h1nS0⟩
              have := hisolR e2 hb' e1 h1S
              dsimp only [conf] at this; push Not at this; exact this.symm
          · have h2j := (Finset.mem_sdiff.mp ha').1
            have h2nS0 := (Finset.mem_sdiff.mp ha').2
            by_cases h2i : e2 ∈ sched i
            · exact hdisj i e1 (hR0_sub_i hb) e2 h2i hne
            · have h2S : e2 ∈ S \ S0 := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨h2j, h2i⟩, h2nS0⟩
              have := hisolR e1 hb e2 h2S
              dsimp only [conf] at this; push Not at this; exact this
          · exact hdisj i e1 (hR0_sub_i hb) e2 (hR0_sub_i hb') hne
        have hdisj' : ∀ l : Fin K, ∀ e1 ∈ sched' l, ∀ e2 ∈ sched' l, e1 ≠ e2 → Disjoint e1 e2 := by
          intro l
          by_cases hlj : l = j
          · subst hlj; rw [hs'j]; exact hdisj_Mj'
          · by_cases hli : l = i
            · subst hli; rw [hs'i]; exact hdisj_Mi'
            · rw [hs'o l hli hlj]; exact hdisj l

        have hcov_pair : ∀ x : α,
            (if ∃ e ∈ Mi', x ∈ e then 1 else 0) + (if ∃ e ∈ Mj', x ∈ e then 1 else 0) =
            (if ∃ e ∈ sched i, x ∈ e then 1 else 0) + (if ∃ e ∈ sched j, x ∈ e then 1 else 0) := by
          intro x

          have hcount : ∀ (M : Finset (Finset α)),
              (∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → Disjoint e1 e2) →
              (if ∃ e ∈ M, x ∈ e then 1 else 0) = (M.filter (fun e => x ∈ e)).card := by
            intro M hMd
            by_cases hex : ∃ e ∈ M, x ∈ e
            · obtain ⟨e0, he0M, hxe0⟩ := hex
              have hEq : M.filter (fun e => x ∈ e) = {e0} := by
                ext e
                simp only [Finset.mem_filter, Finset.mem_singleton]
                constructor
                · rintro ⟨heM, hxe⟩
                  by_contra hne
                  exact Finset.disjoint_left.mp (hMd e heM e0 he0M hne) hxe hxe0
                · rintro rfl; exact ⟨he0M, hxe0⟩
              rw [if_pos ⟨e0, he0M, hxe0⟩, hEq, Finset.card_singleton]
            · have hEq : M.filter (fun e => x ∈ e) = ∅ := by
                ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
                rintro ⟨heM, hxe⟩; exact hex ⟨e, heM, hxe⟩
              rw [if_neg hex, hEq, Finset.card_empty]
          rw [hcount Mi' hdisj_Mi', hcount Mj' hdisj_Mj', hcount (sched i) (hdisj i), hcount (sched j) (hdisj j)]
          have hfi : (Mi'.filter (fun e => x ∈ e)).card + (R0.filter (fun e => x ∈ e)).card =
              ((sched i).filter (fun e => x ∈ e)).card + (S0.filter (fun e => x ∈ e)).card := by
            have hd1 : Disjoint (sched i \ R0) S0 :=
              Finset.disjoint_left.mpr (fun e h1 h2 => Finset.disjoint_left.mp hS0_disj_i h2 (Finset.mem_sdiff.mp h1).1)
            have h1 : Mi'.filter (fun e => x ∈ e) = (sched i \ R0).filter (fun e => x ∈ e) ∪ S0.filter (fun e => x ∈ e) := by
              ext e; simp only [Mi', Finset.mem_filter, Finset.mem_union]; tauto
            have h2 : (sched i).filter (fun e => x ∈ e) = (sched i \ R0).filter (fun e => x ∈ e) ∪ R0.filter (fun e => x ∈ e) := by
              ext e; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
              exact ⟨fun ⟨hi, hx⟩ => by by_cases hr : e ∈ R0; exact Or.inr ⟨hr, hx⟩; exact Or.inl ⟨⟨hi, hr⟩, hx⟩,
                fun h => by rcases h with ⟨⟨hi, _⟩, hx⟩ | ⟨hr, hx⟩; exact ⟨hi, hx⟩; exact ⟨hR0_sub_i hr, hx⟩⟩
            have hd1f : Disjoint ((sched i \ R0).filter (fun e => x ∈ e)) (S0.filter (fun e => x ∈ e)) :=
              hd1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            have hd2f : Disjoint ((sched i \ R0).filter (fun e => x ∈ e)) (R0.filter (fun e => x ∈ e)) :=
              disjoint_sdiff_self_left.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            rw [h1, h2, Finset.card_union_of_disjoint hd1f, Finset.card_union_of_disjoint hd2f]
            omega
          have hfj : (Mj'.filter (fun e => x ∈ e)).card + (S0.filter (fun e => x ∈ e)).card =
              ((sched j).filter (fun e => x ∈ e)).card + (R0.filter (fun e => x ∈ e)).card := by
            have hd1 : Disjoint (sched j \ S0) R0 :=
              Finset.disjoint_left.mpr (fun e h1 h2 => Finset.disjoint_left.mp hR0_disj_j h2 (Finset.mem_sdiff.mp h1).1)
            have h1 : Mj'.filter (fun e => x ∈ e) = (sched j \ S0).filter (fun e => x ∈ e) ∪ R0.filter (fun e => x ∈ e) := by
              ext e; simp only [Mj', Finset.mem_filter, Finset.mem_union]; tauto
            have h2 : (sched j).filter (fun e => x ∈ e) = (sched j \ S0).filter (fun e => x ∈ e) ∪ S0.filter (fun e => x ∈ e) := by
              ext e; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
              exact ⟨fun ⟨hj, hx⟩ => by by_cases hs : e ∈ S0; exact Or.inr ⟨hs, hx⟩; exact Or.inl ⟨⟨hj, hs⟩, hx⟩,
                fun h => by rcases h with ⟨⟨hj, _⟩, hx⟩ | ⟨hs, hx⟩; exact ⟨hj, hx⟩; exact ⟨hS0_sub_j hs, hx⟩⟩
            have hd1f : Disjoint ((sched j \ S0).filter (fun e => x ∈ e)) (R0.filter (fun e => x ∈ e)) :=
              hd1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            have hd2f : Disjoint ((sched j \ S0).filter (fun e => x ∈ e)) (S0.filter (fun e => x ∈ e)) :=
              disjoint_sdiff_self_left.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            rw [h1, h2, Finset.card_union_of_disjoint hd1f, Finset.card_union_of_disjoint hd2f]
            omega
          omega

        set rest : Finset (Fin K) := (Finset.univ.erase j).erase i
        have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
        have hsplit : ∀ g : Fin K → ℕ, ∑ l : Fin K, g l = g i + g j + ∑ l ∈ rest, g l := by
          intro g
          rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ j),
              ← Finset.add_sum_erase (Finset.univ.erase j) g hi_mem]
          ring
        have hcov' : ∀ x : α, (Finset.univ.filter (fun l : Fin K => ∃ e ∈ sched' l, x ∈ e)).card = t0 := by
          intro x
          rw [← hcov x, Finset.card_filter, Finset.card_filter,
              hsplit (fun l => if ∃ e ∈ sched' l, x ∈ e then 1 else 0),
              hsplit (fun l => if ∃ e ∈ sched l, x ∈ e then 1 else 0),
              hs'i, hs'j, hcov_pair x]
          congr 1
          apply Finset.sum_congr rfl
          intro l hl
          have hli := (Finset.mem_erase.mp hl).1
          have hlj := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          rw [hs'o l hli hlj]
        have hsum' : (∑ l : Fin K, (sched' l).card) ≤ K * B := by
          rw [hsplit (fun l => (sched' l).card), hs'i, hs'j, hMi'_card, hMj'_card]
          have hrest : ∑ l ∈ rest, (sched' l).card = ∑ l ∈ rest, (sched l).card := by
            apply Finset.sum_congr rfl; intro l hl
            rw [hs'o l (Finset.mem_erase.mp hl).1 (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1]
          rw [hrest]
          have hs := hsplit (fun l => (sched l).card)
          omega
        have hElt : (∑ l : Fin K, (sched' l).card * (sched' l).card) < E := by
          rw [← hE, hsplit (fun l => (sched' l).card * (sched' l).card),
              hsplit (fun l => (sched l).card * (sched l).card),
              hs'i, hs'j, hMi'_card, hMj'_card]
          have hrest : ∑ l ∈ rest, (sched' l).card * (sched' l).card = ∑ l ∈ rest, (sched l).card * (sched l).card := by
            apply Finset.sum_congr rfl; intro l hl
            rw [hs'o l (Finset.mem_erase.mp hl).1 (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1]
          rw [hrest]
          set b := (sched i).card - 1
          have hb : (sched i).card = b + 1 := by omega
          have hjb : (sched j).card + 1 ≤ b := by omega
          have hsq : b * b + ((sched j).card + 1) * ((sched j).card + 1) <
              (b + 1) * (b + 1) + (sched j).card * (sched j).card := by nlinarith
          rw [hb]
          omega
        exact ih _ hElt sched' rfl hvalid' hdisj' hcov' hsum'
      ·
        push Not at hunbal
        refine ⟨sched, hvalid, ?_, hcov⟩
        intro i
        by_contra hgt
        have hiB : B + 1 ≤ (sched i).card := by omega
        have hallB : ∀ j : Fin K, B ≤ (sched j).card := fun j => by
          have := hunbal i j; omega
        have hsum_gt : K * B + 1 ≤ ∑ j : Fin K, (sched j).card := by
          rw [← Finset.add_sum_erase Finset.univ (fun j => (sched j).card) (Finset.mem_univ i)]
          have hrest : (K - 1) * B ≤ ∑ j ∈ Finset.univ.erase i, (sched j).card := by
            calc (K - 1) * B = ∑ _j ∈ Finset.univ.erase i, B := by
                  simp [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i)]
              _ ≤ ∑ j ∈ Finset.univ.erase i, (sched j).card := Finset.sum_le_sum (fun j _ => hallB j)
          have hKB : B + (K - 1) * B = K * B := by
            cases K with
            | zero => omega
            | succ K' => simp [Nat.add_mul]; ring
          omega
        omega
  exact hstrong (∑ i : Fin K, (sched0 i).card * (sched0 i).card) sched0 rfl hvalid0 hdisj0 hcov0 hsum0

open Classical in
private lemma sufficiency_proof {a h : ℕ} (hh : 0 < h) (ha7 : 7 * a ≤ 6 * h)
    {F : Finset (Finset (Fin n))}
    (hline2 : ∀ C : Finset (Finset (Fin n)), C ⊆ F → line part C → C.card ≤ 2)
    {B : ℕ} (hpass : a * (2 * F.card - maxDM part F) ≤ 2 * h * B) :
    ∃ k : ℕ, 0 < k ∧ ∃ menus : Fin k → Finset (Orient part), (∀ i, (menus i).card ≤ B) ∧
      ∀ A : Finset (Edge part), promised part F A →
        a * k ≤ h * ((Finset.univ : Finset (Fin k)).filter (fun i => win part (menus i) A)).card := by
  by_cases ha0 : a = 0
  · subst ha0
    refine ⟨1, by omega, fun _ => ∅, fun _ => by simp, fun _ _ => by simp⟩
  set X := {S : Finset (Fin n) // S ∈ F}
  obtain ⟨f, hf_inj, hf_adj, hf_card, hf_ord⟩ := optimal_doubleMatching_perm part hline2
  let ord : X → ℕ := fun x => Nat.find (exists_pos_iter_eq f hf_inj x)
  have hord_pos : ∀ x : X, 0 < ord x := fun x => (Nat.find_spec (exists_pos_iter_eq f hf_inj x)).1
  have hord_fix : ∀ x : X, (f^[ord x]) x = x := fun x => (Nat.find_spec (exists_pos_iter_eq f hf_inj x)).2
  have horb_inj : ∀ (x : X) (t1 t2 : ℕ), t1 < ord x → t2 < ord x → (f^[t1]) x = (f^[t2]) x → t1 = t2 := by
    intro x t1 t2 ht1 ht2 hEq
    by_contra hne
    have hcancel : ∀ d a : ℕ, (f^[a + d]) x = (f^[a]) x → (f^[d]) x = x := by
      intro d a h; induction a with
      | zero => simpa using h
      | succ a ih => apply ih; rw [Nat.succ_add, Function.iterate_succ_apply', Function.iterate_succ_apply'] at h; exact hf_inj h
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Nat.find_min (exists_pos_iter_eq f hf_inj x) (show t2 - t1 < ord x by omega)
        ⟨by omega, hcancel (t2 - t1) t1 (by rw [Nat.add_sub_cancel' (le_of_lt hlt)]; exact hEq.symm)⟩
    · exact Nat.find_min (exists_pos_iter_eq f hf_inj x) (show t1 - t2 < ord x by omega)
        ⟨by omega, hcancel (t1 - t2) t2 (by rw [Nat.add_sub_cancel' (le_of_lt hgt)]; exact hEq)⟩
  have hiter_mod : ∀ (x : X) (m : ℕ), (f^[m]) x = (f^[m % ord x]) x := by
    intro x m
    have hmul : ∀ q : ℕ, (f^[q * ord x]) x = x := by
      intro q; induction q with
      | zero => simp
      | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hord_fix x, ih]
    have hdiv := Nat.div_add_mod m (ord x)
    conv_lhs => rw [← hdiv, Nat.add_comm (ord x * (m / ord x)) (m % ord x), Nat.mul_comm (ord x) (m / ord x), Function.iterate_add_apply, hmul (m / ord x)]

  let orb : X → Finset X := fun x => (Finset.range (ord x)).image (fun t => (f^[t]) x)
  have horb_card : ∀ x : X, (orb x).card = ord x := fun x => by
    rw [Finset.card_image_of_injOn (fun t1 ht1 t2 ht2 h =>
      horb_inj x t1 t2 (Finset.mem_range.mp ht1) (Finset.mem_range.mp ht2) h), Finset.card_range]
  have horb_mem_self : ∀ x : X, x ∈ orb x := fun x =>
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (hord_pos x), rfl⟩
  have horb_eq_of_mem : ∀ x y : X, y ∈ orb x → orb y = orb x := by
    intro x y hy
    obtain ⟨t0, ht0, rfl⟩ := Finset.mem_image.mp hy
    have hcancel_iter : ∀ k (y z : X), (f^[k]) y = (f^[k]) z → y = z := by
      intro k
      induction k with
      | zero => intro y z h; simpa using h
      | succ k ih =>
        intro y z h
        apply ih
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
        exact hf_inj h
    have hord_eq : ord ((f^[t0]) x) = ord x := by
      have h1 : ∀ L : ℕ, (f^[L]) ((f^[t0]) x) = (f^[t0]) x ↔ (f^[L]) x = x := by
        intro L
        rw [← Function.iterate_add_apply, Nat.add_comm L t0, Function.iterate_add_apply]
        exact ⟨fun h => hcancel_iter t0 ((f^[L]) x) x h, fun h => by rw [h]⟩
      apply le_antisymm
      · exact Nat.find_min' _ ⟨hord_pos x, (h1 (ord x)).mpr (hord_fix x)⟩
      · exact Nat.find_min' _ ⟨hord_pos ((f^[t0]) x), (h1 (ord ((f^[t0]) x))).mp (hord_fix _)⟩
    ext z
    simp only [orb, hord_eq, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨(t + t0) % ord x, Nat.mod_lt _ (hord_pos x), ?_⟩
      rw [← hiter_mod x (t + t0), Function.iterate_add_apply]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨(t + ord x - t0) % ord x, Nat.mod_lt _ (hord_pos x), ?_⟩
      rw [← Function.iterate_add_apply, hiter_mod x, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have ht0' : t0 < ord x := Finset.mem_range.mp ht0
      rw [show t + ord x - t0 + t0 = t + ord x by omega, Nat.add_mod_right, ← hiter_mod x t]
  set Orbs : Finset (Finset X) := Finset.univ.image orb
  have hOrbs_disj : Set.PairwiseDisjoint (Orbs : Set (Finset X)) id := by
    intro C1 hC1 C2 hC2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨x1, _, rfl⟩ := Finset.mem_image.mp hC1
    obtain ⟨x2, _, rfl⟩ := Finset.mem_image.mp hC2
    exact hne ((horb_eq_of_mem x1 z hz1).symm.trans (horb_eq_of_mem x2 z hz2))
  have hOrbs_cover : Orbs.biUnion id = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact ⟨orb x, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩, horb_mem_self x⟩
  have hOrbs_rep : ∀ C ∈ Orbs, ∃ x : X, C = orb x := fun C hC => by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hC; exact ⟨x, rfl⟩
  let rep : {C : Finset X // C ∈ Orbs} → X := fun C => Classical.choose (hOrbs_rep C.1 C.2)
  have hrep : ∀ C : {C : Finset X // C ∈ Orbs}, C.1 = orb (rep C) :=
    fun C => Classical.choose_spec (hOrbs_rep C.1 C.2)

  set mult : ℕ := ∏ C ∈ Orbs, (if 3 ≤ C.card then C.card - 1 else 1)
  have hmult_pos : 0 < mult := by
    apply Finset.prod_pos
    intro C _
    split_ifs <;> omega
  set K : ℕ := 2 * h * mult
  have hK_pos : 0 < K := by positivity
  set t0 : ℕ := 2 * a * mult
  have ht0_le_K : t0 ≤ K := by
    have : a ≤ h := by omega
    dsimp only [t0, K]
    nlinarith

  let validBlock : Finset X → Prop := fun e =>
    (∃ x : X, e = {x}) ∨ (∃ x y : X, x ≠ y ∧ adj part F x y ∧ e = {x, y})
  have hvb_card : ∀ e, validBlock e → e.card = 1 ∨ e.card = 2 := by
    intro e he
    rcases he with ⟨x, rfl⟩ | ⟨x, y, hxy, _, rfl⟩
    · exact Or.inl (Finset.card_singleton x)
    · exact Or.inr (Finset.card_pair hxy)

  have hcard_lt : ∀ m : ℕ, m ≤ K → (Finset.univ.filter (fun i : Fin K => i.val < m)).card = m := by
    intro m hm
    trans (Finset.range m).card
    · refine Finset.card_bij (fun (i : Fin K) _ => i.val) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i1 _ i2 _ h; exact Fin.ext h
      · intro r hr; exact ⟨⟨r, by have := Finset.mem_range.mp hr; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩
    · exact Finset.card_range m

  have horb_sched : ∀ C : {C : Finset X // C ∈ Orbs},
      ∃ sc : Fin K → Finset (Finset X),
        (∀ i : Fin K, ∀ e ∈ sc i, validBlock e ∧ e ⊆ C.1) ∧
        (∀ i : Fin K, ∀ e1 ∈ sc i, ∀ e2 ∈ sc i, e1 ≠ e2 → Disjoint e1 e2) ∧
        (∀ x ∈ C.1, (Finset.univ.filter (fun i : Fin K => ∃ e ∈ sc i, x ∈ e)).card = t0) ∧
        2 * (∑ i : Fin K, (sc i).card) = t0 * (if C.1.card = 1 then 2 else C.1.card) := by
    intro C
    set x := rep C
    have hCx : C.1 = orb x := hrep C
    have hCc : C.1.card = ord x := by rw [hCx, horb_card]
    rcases hf_ord x with hL1 | hL2 | ⟨hLodd, hL7⟩
    ·
      change ord x = 1 at hL1
      have hCeq : C.1 = {x} := by
        rw [hCx]; ext z; simp [orb, hL1]
      let sc : Fin K → Finset (Finset X) := fun i => if i.val < t0 then {{x}} else ∅
      refine ⟨sc, ?_, ?_, ?_, ?_⟩
      · intro i e he
        dsimp only [sc] at he
        split_ifs at he with hi
        · rw [Finset.mem_singleton.mp he]
          exact ⟨Or.inl ⟨x, rfl⟩, by rw [hCeq]⟩
        · simp at he
      · intro i e1 h1 e2 h2 hne
        dsimp only [sc] at h1 h2
        split_ifs at h1 h2
        · exact False.elim (hne ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm))
        · simp at h1
      · intro z hz
        rw [hCeq] at hz; rw [Finset.mem_singleton.mp hz]
        have hEq : Finset.univ.filter (fun i : Fin K => ∃ e ∈ sc i, x ∈ e) =
            Finset.univ.filter (fun i : Fin K => i.val < t0) := by
          ext i; simp only [sc, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with hi <;> simp [hi]
        rw [hEq]
        exact hcard_lt t0 ht0_le_K
      · have hsum : ∑ i : Fin K, (sc i).card = t0 := by
          have h1 : ∀ i : Fin K, (sc i).card = if i.val < t0 then 1 else 0 := fun i => by
            dsimp only [sc]; split_ifs <;> simp
          simp_rw [h1, Finset.sum_boole, Nat.cast_id]
          exact hcard_lt t0 ht0_le_K
        rw [hsum, hCc, hL1]; simp; ring
    ·
      change ord x = 2 at hL2
      have hne : f x ≠ x := by
        intro h
        exact Nat.find_min (exists_pos_iter_eq f hf_inj x) (show 1 < ord x by omega) ⟨by omega, by simpa using h⟩
      have hadj : adj part F x (f x) := hf_adj x hne
      have hCeq : C.1 = {x, f x} := by
        rw [hCx]; ext z
        simp only [orb, hL2, Finset.mem_image, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨t, ht, rfl⟩
          have : t = 0 ∨ t = 1 := by omega
          rcases this with rfl | rfl <;> simp
        · rintro (rfl | rfl)
          · exact ⟨0, by omega, rfl⟩
          · exact ⟨1, by omega, rfl⟩
      let sc : Fin K → Finset (Finset X) := fun i => if i.val < t0 then {{x, f x}} else ∅
      refine ⟨sc, ?_, ?_, ?_, ?_⟩
      · intro i e he
        dsimp only [sc] at he
        split_ifs at he with hi
        · rw [Finset.mem_singleton.mp he]
          exact ⟨Or.inr ⟨x, f x, hne.symm, hadj, rfl⟩, by rw [hCeq]⟩
        · simp at he
      · intro i e1 h1 e2 h2 hne'
        dsimp only [sc] at h1 h2
        split_ifs at h1 h2
        · exact False.elim (hne' ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm))
        · simp at h1
      · intro z hz
        have hEq : Finset.univ.filter (fun i : Fin K => ∃ e ∈ sc i, z ∈ e) =
            Finset.univ.filter (fun i : Fin K => i.val < t0) := by
          ext i; simp only [sc, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hCeq] at hz
          split_ifs with hi <;> simp [hi, hz]
        rw [hEq]
        exact hcard_lt t0 ht0_le_K
      · have hsum : ∑ i : Fin K, (sc i).card = t0 := by
          have h1 : ∀ i : Fin K, (sc i).card = if i.val < t0 then 1 else 0 := fun i => by
            dsimp only [sc]; split_ifs <;> simp
          simp_rw [h1, Finset.sum_boole, Nat.cast_id]
          exact hcard_lt t0 ht0_le_K
        rw [hsum, hCc, hL2]; simp; ring
    ·
      set L := ord x
      change L % 2 = 1 at hLodd
      change 7 ≤ L at hL7
      set s := (L - 1) / 2
      have hL2s : L = 2 * s + 1 := by omega
      have hdiv_mult : (L - 1) ∣ mult := by
        have hmem := C.2
        have h1 : (if 3 ≤ C.1.card then C.1.card - 1 else 1) ∣ mult :=
          Finset.dvd_prod_of_mem _ hmem
        rw [hCc] at h1
        have h3 : 3 ≤ L := by omega
        simpa [h3] using h1
      obtain ⟨qM, hqM⟩ := hdiv_mult
      set cC := 2 * a * qM
      have hcC_mul : cC * (L - 1) = t0 := by
        dsimp only [cC, t0]; rw [hqM]; ring
      have hcCL_le_K : cC * L ≤ K := by
        have h1 : 7 * a * L ≤ 6 * h * L := Nat.mul_le_mul_right L ha7
        have h2 : 6 * h * L ≤ 7 * h * (L - 1) := by
          have h7L : 7 * h ≤ h * L := by rw [Nat.mul_comm 7 h]; exact Nat.mul_le_mul_left h hL7
          have hadd : 7 * h * (L - 1) + 7 * h = 7 * h * L := by
            rw [show 7 * h * (L - 1) + 7 * h = 7 * h * (L - 1) + 7 * h * 1 by ring,
                ← Nat.mul_add, Nat.sub_add_cancel (by omega : 1 ≤ L)]
          linarith
        have h3 : a * L ≤ h * (L - 1) := by
          have h7 : 7 * (a * L) ≤ 7 * (h * (L - 1)) := by linarith
          exact Nat.le_of_mul_le_mul_left h7 (by omega)
        have h4 : (2 * a * qM) * L ≤ (2 * h * qM) * (L - 1) := by
          have := Nat.mul_le_mul_left (2 * qM) h3
          linarith
        have h5 : (2 * h * qM) * (L - 1) = K := by dsimp only [K]; rw [hqM]; ring
        dsimp only [cC]
        linarith

      let Mj : ℕ → Finset (Finset X) := fun j =>
        (Finset.range s).image (fun r => {(f^[j + 1 + 2 * r]) x, (f^[j + 2 + 2 * r]) x})
      have hMj_valid : ∀ j : ℕ, ∀ e ∈ Mj j, validBlock e ∧ e ⊆ C.1 := by
        intro j e he
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp he
        set u := (f^[j + 1 + 2 * r]) x
        set v := (f^[j + 2 + 2 * r]) x
        have hv : v = f u := by
          dsimp only [u, v]
          rw [show j + 2 + 2 * r = (j + 1 + 2 * r) + 1 by omega, Function.iterate_succ_apply']
        have hne : f u ≠ u := by
          intro h
          have h1 : (f^[(j + 1 + 2 * r + 1) % L]) x = (f^[(j + 1 + 2 * r) % L]) x := by
            rw [← hiter_mod x, ← hiter_mod x, Function.iterate_succ_apply', h]
          have h2 : (j + 1 + 2 * r + 1) % L = (j + 1 + 2 * r) % L :=
            horb_inj x _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h1
          have hlt := Nat.mod_lt (j + 1 + 2 * r) (by omega : 0 < L)
          by_cases hlast : (j + 1 + 2 * r) % L + 1 < L
          · rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt hlast] at h2; omega
          · have hlast' : (j + 1 + 2 * r) % L + 1 = L := by omega
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L), hlast', Nat.mod_self] at h2; omega
        refine ⟨Or.inr ⟨u, v, hv ▸ hne.symm, hv ▸ hf_adj u hne, rfl⟩, ?_⟩
        intro z hz
        rw [hCx]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · dsimp only [u]; rw [hiter_mod x]; exact Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), rfl⟩
        · dsimp only [v]; rw [hiter_mod x]; exact Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), rfl⟩
      have hMj_disj : ∀ j : ℕ, ∀ e1 ∈ Mj j, ∀ e2 ∈ Mj j, e1 ≠ e2 → Disjoint e1 e2 := by
        intro j e1 h1 e2 h2 hne
        obtain ⟨r1, hr1, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨r2, hr2, rfl⟩ := Finset.mem_image.mp h2
        have hr1' := Finset.mem_range.mp hr1
        have hr2' := Finset.mem_range.mp hr2
        have hr_ne : r1 ≠ r2 := fun h => hne (by subst h; rfl)
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        have hstep_ne : ∀ a1 a2 : ℕ, 1 ≤ a1 → a1 < L → 1 ≤ a2 → a2 < L → a1 ≠ a2 →
            (f^[j + a1]) x ≠ (f^[j + a2]) x := by
          intro a1 a2 ha1l ha1u ha2l ha2u hane heq
          have h1 : (f^[a1]) x = (f^[a2]) x := by
            have : ∀ k, (f^[k + a1]) x = (f^[k + a2]) x → (f^[a1]) x = (f^[a2]) x := by
              intro k; induction k with
              | zero => intro h; simpa using h
              | succ k ih =>
                intro h; apply ih
                rw [Nat.succ_add, Nat.succ_add, Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
                exact hf_inj h
            exact this j heq
          exact hane (horb_inj x a1 a2 ha1u ha2u h1)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
        rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
        · exact hstep_ne (1 + 2 * r1) (1 + 2 * r2) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by simpa [Nat.add_assoc] using h)
        · exact hstep_ne (1 + 2 * r1) (2 + 2 * r2) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by simpa [Nat.add_assoc] using h)
        · exact hstep_ne (2 + 2 * r1) (1 + 2 * r2) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by simpa [Nat.add_assoc] using h)
        · exact hstep_ne (2 + 2 * r1) (2 + 2 * r2) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by simpa [Nat.add_assoc] using h)
      have hMj_card : ∀ j : ℕ, (Mj j).card = s := by
        intro j
        rw [Finset.card_image_of_injOn, Finset.card_range]
        intro r1 hr1 r2 hr2 hEq
        dsimp only at hEq
        by_contra hne
        have hmem : (f^[j + 1 + 2 * r1]) x ∈ ({(f^[j + 1 + 2 * r2]) x, (f^[j + 2 + 2 * r2]) x} : Finset X) := by
          have hself : (f^[j + 1 + 2 * r1]) x ∈ ({(f^[j + 1 + 2 * r1]) x, (f^[j + 2 + 2 * r1]) x} : Finset X) := by simp
          exact hEq ▸ hself
        have hstep_ne : ∀ a1 a2 : ℕ, 1 ≤ a1 → a1 < L → 1 ≤ a2 → a2 < L → a1 ≠ a2 →
            (f^[j + a1]) x ≠ (f^[j + a2]) x := by
          intro a1 a2 _ ha1u _ ha2u hane heq
          have : ∀ k, (f^[k + a1]) x = (f^[k + a2]) x → (f^[a1]) x = (f^[a2]) x := by
            intro k; induction k with
            | zero => intro h; simpa using h
            | succ k ih =>
              intro h; apply ih
              rw [Nat.succ_add, Nat.succ_add, Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
              exact hf_inj h
          exact hane (horb_inj x a1 a2 ha1u ha2u (this j heq))
        have hr1' := Finset.mem_range.mp hr1; have hr2' := Finset.mem_range.mp hr2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · exact hstep_ne (1 + 2 * r1) (1 + 2 * r2) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by simpa [Nat.add_assoc] using h)
        · exact hstep_ne (1 + 2 * r1) (2 + 2 * r2) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by simpa [Nat.add_assoc] using h)
      have hMj_cov : ∀ j < L, ∀ t < L, (∃ e ∈ Mj j, (f^[t]) x ∈ e) ↔ t ≠ j := by
        intro j hj t ht
        constructor
        · rintro ⟨e, he, hmem⟩ heq
          rw [heq] at hmem
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp he
          have hr' := Finset.mem_range.mp hr
          have hstep_ne : ∀ a1 : ℕ, 1 ≤ a1 → a1 < L → (f^[j]) x ≠ (f^[j + a1]) x := by
            intro a1 ha1l ha1u heq'
            have : ∀ k, (f^[k]) x = (f^[k + a1]) x → x = (f^[a1]) x := by
              intro k; induction k with
              | zero => intro h; simpa using h
              | succ k ih =>
                intro h; apply ih
                rw [Nat.succ_add, Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
                exact hf_inj h
            have := horb_inj x 0 a1 (by omega) ha1u (this j heq')
            omega
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h
          · exact hstep_ne (1 + 2 * r) (by omega) (by omega) (by simpa [Nat.add_assoc] using h)
          · exact hstep_ne (2 + 2 * r) (by omega) (by omega) (by simpa [Nat.add_assoc] using h)
        · intro hne

          set off := if j < t then t - j else t + L - j
          have hoff_bounds : 1 ≤ off ∧ off < L := by dsimp only [off]; split_ifs <;> omega
          have hoff_eq : (f^[j + off]) x = (f^[t]) x := by
            dsimp only [off]; split_ifs with hlt
            · rw [Nat.add_sub_cancel' (le_of_lt hlt)]
            · rw [show j + (t + L - j) = t + L by omega, hiter_mod x (t + L),
                  Nat.add_mod_right, ← hiter_mod x t]
          set r := (off - 1) / 2
          have hr : r < s := by omega
          refine ⟨{(f^[j + 1 + 2 * r]) x, (f^[j + 2 + 2 * r]) x},
            Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, rfl⟩, ?_⟩
          rw [← hoff_eq]
          by_cases hodd : off % 2 = 1
          · have : j + off = j + 1 + 2 * r := by omega
            rw [this]; simp
          · have : j + off = j + 2 + 2 * r := by omega
            rw [this]; simp

      have hcC_pos : 0 < cC := by
        have hqM_pos : 0 < qM := by
          by_contra h0; have : qM = 0 := by omega
          rw [this, mul_zero] at hqM; omega
        dsimp only [cC]; positivity
      let sc : Fin K → Finset (Finset X) := fun i =>
        if i.val < cC * L then Mj (i.val / cC) else ∅
      refine ⟨sc, ?_, ?_, ?_, ?_⟩
      · intro i e he
        dsimp only [sc] at he
        split_ifs at he with hi
        · exact hMj_valid _ e he
        · simp at he
      · intro i e1 h1 e2 h2 hne
        dsimp only [sc] at h1 h2
        split_ifs at h1 h2
        · exact hMj_disj _ e1 h1 e2 h2 hne
        · simp at h1
      · intro z hz
        rw [hCx] at hz
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
        have htL := Finset.mem_range.mp ht
        have hEq : Finset.univ.filter (fun i : Fin K => ∃ e ∈ sc i, (f^[t]) x ∈ e) =
            Finset.univ.filter (fun i : Fin K => i.val < cC * L ∧ i.val / cC ≠ t) := by
          ext i
          simp only [sc, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi : i.val < cC * L
          · have hdiv : i.val / cC < L := Nat.div_lt_of_lt_mul hi
            simp only [hi, ↓reduceIte, true_and]
            exact (hMj_cov (i.val / cC) hdiv t htL).trans ne_comm
          · simp [hi]
        rw [hEq]

        have hcard_prod : ((Finset.range L).erase t ×ˢ Finset.range cC).card = t0 := by
          rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_range.mpr htL),
              Finset.card_range, Finset.card_range, Nat.mul_comm, hcC_mul]
        rw [← hcard_prod]
        refine Finset.card_bij (fun (i : Fin K) _ => (i.val / cC, i.val % cC)) ?_ ?_ ?_
        · intro i hi
          have h := (Finset.mem_filter.mp hi).2
          have hdiv : i.val / cC < L := Nat.div_lt_of_lt_mul h.1
          exact Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨h.2, Finset.mem_range.mpr hdiv⟩,
            Finset.mem_range.mpr (Nat.mod_lt _ hcC_pos)⟩
        · intro i1 _ i2 _ hEq'
          apply Fin.ext
          have h1 := Nat.div_add_mod i1.val cC
          have h2 := Nat.div_add_mod i2.val cC
          have hd : i1.val / cC = i2.val / cC := congrArg Prod.fst hEq'
          have hm : i1.val % cC = i2.val % cC := congrArg Prod.snd hEq'
          rw [hd, hm] at h1; omega
        · intro p hp
          have hp1 := Finset.mem_erase.mp (Finset.mem_product.mp hp).1
          have hp2 := Finset.mem_range.mp (Finset.mem_product.mp hp).2
          have hjL := Finset.mem_range.mp hp1.2
          have hval_lt : cC * p.1 + p.2 < cC * L := by
            have : cC * (p.1 + 1) ≤ cC * L := Nat.mul_le_mul_left cC (by omega)
            have : cC * (p.1 + 1) = cC * p.1 + cC := by ring
            omega
          refine ⟨⟨cC * p.1 + p.2, by omega⟩, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval_lt, ?_⟩
            show (cC * p.1 + p.2) / cC ≠ t
            rw [Nat.mul_add_div hcC_pos, Nat.div_eq_of_lt hp2, Nat.add_zero]
            exact hp1.1
          · apply Prod.ext
            · show (cC * p.1 + p.2) / cC = p.1
              rw [Nat.mul_add_div hcC_pos, Nat.div_eq_of_lt hp2, Nat.add_zero]
            · show (cC * p.1 + p.2) % cC = p.2
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp2]
      · have hsum : ∑ i : Fin K, (sc i).card = cC * L * s := by
          have h1 : ∀ i : Fin K, (sc i).card = if i.val < cC * L then s else 0 := fun i => by
            dsimp only [sc]; split_ifs with hi
            · exact hMj_card _
            · simp
          simp_rw [h1]
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hcard_lt (cC * L) hcCL_le_K]
        rw [hsum, hCc]
        have hnot1 : L ≠ 1 := by omega
        simp only [hnot1, ↓reduceIte]
        have h2s : 2 * s = L - 1 := by omega
        calc 2 * (cC * L * s) = (cC * (2 * s)) * L := by ring
          _ = (cC * (L - 1)) * L := by rw [h2s]
          _ = t0 * L := by rw [hcC_mul]
  choose sc hsc_v hsc_d hsc_c hsc_s using horb_sched

  let sched0 : Fin K → Finset (Finset X) := fun i => Orbs.attach.biUnion (fun C => sc C i)
  have hvalid0 : ∀ i : Fin K, ∀ e ∈ sched0 i, validBlock e := by
    intro i e he
    obtain ⟨C, _, heC⟩ := Finset.mem_biUnion.mp he
    exact (hsc_v C i e heC).1
  have hdisj0 : ∀ i : Fin K, ∀ e1 ∈ sched0 i, ∀ e2 ∈ sched0 i, e1 ≠ e2 → Disjoint e1 e2 := by
    intro i e1 h1 e2 h2 hne
    obtain ⟨C1, _, he1⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨C2, _, he2⟩ := Finset.mem_biUnion.mp h2
    by_cases hC : C1 = C2
    · subst hC; exact hsc_d C1 i e1 he1 e2 he2 hne
    · have hCd := hOrbs_disj C1.2 C2.2 (fun h => hC (Subtype.ext h))
      exact hCd.mono (hsc_v C1 i e1 he1).2 (hsc_v C2 i e2 he2).2
  have hcov0 : ∀ x : X, (Finset.univ.filter (fun i : Fin K => ∃ e ∈ sched0 i, x ∈ e)).card = t0 := by
    intro x
    let Cx : {C : Finset X // C ∈ Orbs} := ⟨orb x, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩
    have hxC : x ∈ Cx.1 := horb_mem_self x
    have hEq : Finset.univ.filter (fun i : Fin K => ∃ e ∈ sched0 i, x ∈ e) =
        Finset.univ.filter (fun i : Fin K => ∃ e ∈ sc Cx i, x ∈ e) := by
      ext i
      constructor
      · intro hi
        obtain ⟨e, he, hxe⟩ := (Finset.mem_filter.mp hi).2
        obtain ⟨C, _, heC⟩ := Finset.mem_biUnion.mp he
        have hxC' : x ∈ C.1 := (hsc_v C i e heC).2 hxe
        have hCeq : C = Cx := Subtype.ext (by
          by_contra hne
          exact Finset.disjoint_left.mp (hOrbs_disj C.2 Cx.2 hne) hxC' hxC)
        subst hCeq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, e, heC, hxe⟩
      · intro hi
        obtain ⟨e, heC, hxe⟩ := (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, e, Finset.mem_biUnion.mpr ⟨Cx, Finset.mem_attach _ _, heC⟩, hxe⟩
    rw [hEq]
    exact hsc_c Cx x hxC
  have hsum0 : (∑ i : Fin K, (sched0 i).card) ≤ K * B := by
    have hcard_i : ∀ i : Fin K, (sched0 i).card = ∑ C ∈ Orbs.attach, (sc C i).card := by
      intro i
      apply Finset.card_biUnion
      intro C1 _ C2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e he1 he2
      have hne_e : e.Nonempty := by
        rcases hvb_card e (hsc_v C1 i e he1).1 with h1 | h2 <;> exact Finset.card_pos.mp (by omega)
      obtain ⟨z, hz⟩ := hne_e
      exact Finset.disjoint_left.mp (hOrbs_disj C1.2 C2.2 (fun h => hne (Subtype.ext h)))
        ((hsc_v C1 i e he1).2 hz) ((hsc_v C2 i e he2).2 hz)
    have h2sum : 2 * ∑ i : Fin K, (sched0 i).card =
        t0 * ∑ C ∈ Orbs, (if C.card = 1 then 2 else C.card) := by
      simp_rw [hcard_i]
      rw [Finset.sum_comm, Finset.mul_sum]
      have h1 : ∀ C ∈ Orbs.attach, 2 * ∑ i : Fin K, (sc C i).card =
          t0 * (if C.1.card = 1 then 2 else C.1.card) := fun C _ => hsc_s C
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
      congr 1
      exact Finset.sum_attach Orbs (fun C => if C.card = 1 then 2 else C.card)

    have hN_eq : ∑ C ∈ Orbs, C.card = F.card := by
      have hid : ∑ C ∈ Orbs, C.card = ∑ C ∈ Orbs, (id C).card := rfl
      rw [hid, ← Finset.card_biUnion hOrbs_disj, hOrbs_cover, Finset.card_univ]
      exact Fintype.card_coe F
    have hq_eq : ∑ C ∈ Orbs, (if C.card = 1 then 0 else C.card) = maxDM part F := by
      rw [← hf_card]
      have hpart : Finset.univ.filter (fun x : X => f x ≠ x) =
          (Orbs.filter (fun C => C.card ≠ 1)).biUnion id := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, id_eq]
        constructor
        · intro hne
          refine ⟨orb x, ⟨Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩, ?_⟩, horb_mem_self x⟩
          rw [horb_card]
          intro h1
          have := hord_fix x; rw [h1] at this; exact hne this
        · rintro ⟨C, ⟨hCO, hCne1⟩, hxC⟩
          obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hCO
          have horb_eq := horb_eq_of_mem y x hxC
          rw [← horb_eq, horb_card] at hCne1
          intro hfix
          have hle1 : ord x ≤ 1 := Nat.find_min' _ ⟨by omega, by simpa using hfix⟩
          have := hord_pos x
          omega
      rw [hpart, Finset.card_biUnion (hOrbs_disj.subset (Finset.filter_subset _ _))]
      rw [← Finset.sum_filter_add_sum_filter_not Orbs (fun C => C.card = 1)]
      have h0 : ∑ C ∈ Orbs.filter (fun C => C.card = 1), (if C.card = 1 then 0 else C.card) = 0 :=
        Finset.sum_eq_zero (fun C hC => by simp [(Finset.mem_filter.mp hC).2])
      rw [h0, zero_add]
      apply Finset.sum_congr rfl
      intro C hC
      simp [(Finset.mem_filter.mp hC).2]
    have hsum_orbs : ∑ C ∈ Orbs, (if C.card = 1 then 2 else C.card) = 2 * F.card - maxDM part F := by
      have hadd : (∑ C ∈ Orbs, (if C.card = 1 then 2 else C.card)) +
          (∑ C ∈ Orbs, (if C.card = 1 then 0 else C.card)) = 2 * ∑ C ∈ Orbs, C.card := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro C _
        split_ifs with h1 <;> omega
      rw [hN_eq, hq_eq] at hadd
      omega
    rw [hsum_orbs] at h2sum
    have hpass_m : t0 * (2 * F.card - maxDM part F) ≤ 2 * (K * B) := by
      dsimp only [t0, K]
      have := Nat.mul_le_mul_left (2 * mult) hpass
      linarith
    omega

  obtain ⟨sched, hvalid, hcardB, hcov⟩ :=
    balance_schedule hK_pos validBlock hvb_card sched0 hvalid0 hdisj0 hcov0 hsum0

  have horient_ex : ∀ e : {e : Finset X // validBlock e},
      ∃ o : Orient part, ∀ x ∈ e.1, ∀ A : Finset (Edge part),
        ind part A x.val → x.val.card = alpha part A → src part o A = alpha part A := by
    intro e
    rcases e.2 with ⟨x, hx⟩ | ⟨x, y, _, hadj, hxy⟩
    · obtain ⟨o, ho⟩ := exists_orient_singleton part x.val
      refine ⟨o, fun z hz => ?_⟩
      rw [hx] at hz; rw [Finset.mem_singleton.mp hz]; exact ho
    · obtain ⟨o, hox, hoy⟩ := exists_orient_pair part hadj
      refine ⟨o, fun z hz => ?_⟩
      rw [hxy] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl; exact hox; exact hoy
  choose toOrient htoOrient using horient_ex
  let menus : Fin K → Finset (Orient part) := fun i =>
    (sched i).attach.image (fun e => toOrient ⟨e.1, hvalid i e.1 e.2⟩)
  refine ⟨K, hK_pos, menus, ?_, ?_⟩
  · intro i
    calc (menus i).card ≤ (sched i).attach.card := Finset.card_image_le
      _ = (sched i).card := Finset.card_attach
      _ ≤ B := hcardB i
  · intro A hprom
    obtain ⟨S, hSF, hind, hcard⟩ := hprom
    let x : X := ⟨S, hSF⟩
    have hsub : Finset.univ.filter (fun i : Fin K => ∃ e ∈ sched i, x ∈ e) ⊆
        Finset.univ.filter (fun i : Fin K => win part (menus i) A) := by
      intro i hi
      obtain ⟨e, he, hxe⟩ := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, toOrient ⟨e, hvalid i e he⟩, ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨⟨e, he⟩, Finset.mem_attach _ _, rfl⟩
      · exact htoOrient ⟨e, hvalid i e he⟩ x hxe A hind hcard
    have hle := Finset.card_le_card hsub
    rw [hcov x] at hle
    have hmul : a * K = h * t0 := by dsimp only [K, t0]; ring
    rw [hmul]
    exact Nat.mul_le_mul_left h hle

end Core

private lemma lt_two_pow : ∀ m : ℕ, m < 2 ^ m
  | 0 => by decide
  | m + 1 => by
    have ih := lt_two_pow m
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [Nat.pow_succ]
    omega

private lemma eq_of_bits_eq : ∀ (L x y : ℕ), x < 2 ^ L → y < 2 ^ L →
    (∀ b < L, (x / 2 ^ b) % 2 = (y / 2 ^ b) % 2) → x = y
  | 0, x, y, hx, hy, _ => by simp at hx hy; omega
  | L + 1, x, y, hx, hy, hbits => by
    have h0 : x % 2 = y % 2 := by simpa using hbits 0 (by omega)
    have hdiv : x / 2 = y / 2 := by
      apply eq_of_bits_eq L (x / 2) (y / 2)
      · rw [Nat.pow_succ, Nat.mul_comm] at hx; exact Nat.div_lt_of_lt_mul hx
      · rw [Nat.pow_succ, Nat.mul_comm] at hy; exact Nat.div_lt_of_lt_mul hy
      · intro b hb
        have hb' := hbits (b + 1) (by omega)
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ b) 2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hb'
        exact hb'
    omega

private def c7_0 (j : Fin 7) : ℕ :=
  if j.val = 1 ∨ j.val = 2 ∨ j.val = 3 then 1 else 0

private def c7_1 (j : Fin 7) : ℕ :=
  if j.val = 0 ∨ j.val = 1 then 0 else if j.val = 2 ∨ j.val = 3 ∨ j.val = 4 then 1 else 2

private def c7_2 (j : Fin 7) : ℕ :=
  if j.val = 3 ∨ j.val = 4 ∨ j.val = 5 then 1 else 0

private lemma c7_0_lt : ∀ j : Fin 7, c7_0 j < 2 := by decide
private lemma c7_1_lt : ∀ j : Fin 7, c7_1 j < 3 := by decide
private lemma c7_2_lt : ∀ j : Fin 7, c7_2 j < 2 := by decide

private def nextJ (j : Fin 7) : Fin 7 := ⟨(j.val + 1) % 7, Nat.mod_lt _ (by omega)⟩

private lemma nextJ_inj : Function.Injective nextJ := by decide

private lemma nextJ_ne : ∀ j : Fin 7, j ≠ nextJ j := by decide

private lemma c7_inj : ∀ j1 j2 : Fin 7,
    c7_0 j1 = c7_0 j2 → c7_1 j1 = c7_1 j2 → c7_2 j1 = c7_2 j2 → j1 = j2 := by
  decide

private lemma c7_step_diff_one : ∀ j : Fin 7,
    ∃ k : Fin 3,
      (k.val ≠ 0 → c7_0 j = c7_0 (nextJ j)) ∧
      (k.val ≠ 1 → c7_1 j = c7_1 (nextJ j)) ∧
      (k.val ≠ 2 → c7_2 j = c7_2 (nextJ j)) := by
  decide

private lemma c7_no_triple_on_line : ∀ (k : Fin 3) (j1 j2 j3 : Fin 7),
    j1 ≠ j2 → j1 ≠ j3 → j2 ≠ j3 →
    ((k.val ≠ 0 → c7_0 j1 = c7_0 j2 ∧ c7_0 j1 = c7_0 j3) ∧
     (k.val ≠ 1 → c7_1 j1 = c7_1 j2 ∧ c7_1 j1 = c7_1 j3) ∧
     (k.val ≠ 2 → c7_2 j1 = c7_2 j2 ∧ c7_2 j1 = c7_2 j3)) → False := by
  decide

open Classical in
private lemma counterexample_when_gt {a h : ℕ} (hh : 0 < h) (hgt : 6 * h < 7 * a) :
    ∃ (n d : ℕ) (_ : 0 < d) (part : Fin n → Fin d) (rank : Fin d → ℕ)
      (F : Finset (Finset (Fin n))),
      (∀ S ∈ F, ∀ i : Fin d, (S ∩ shore part i).card = rank i ∧ (shore part i).card < S.card) ∧
      F.Nonempty ∧
      (∀ C : Finset (Finset (Fin n)), C ⊆ F → line part C → C.card ≤ 2) ∧
      ∃ B : ℕ,
        a * (2 * F.card - maxDM part F) ≤ 2 * h * B ∧
        ¬ (∃ k : ℕ, 0 < k ∧ ∃ menus : Fin k → Finset (Orient part),
            (∀ i, (menus i).card ≤ B) ∧
            ∀ A : Finset (Edge part), promised part F A →
              a * k ≤ h * ((Finset.univ : Finset (Fin k)).filter (fun i => win part (menus i) A)).card) := by
  set L : ℕ := 2 * h
  have hL2 : 2 ≤ L := by omega
  set t : ℕ := 2 ^ L
  have ht_pos : 0 < t := Nat.two_pow_pos L
  set d : ℕ := 3 + 2 * L
  have hd_pos : 0 < d := by omega
  set n : ℕ := 7 + 4 * L
  let part : Fin n → Fin d := fun v =>
    if v.val < 2 then ⟨0, by omega⟩
    else if v.val < 5 then ⟨1, by omega⟩
    else if v.val < 7 then ⟨2, by omega⟩
    else ⟨3 + (v.val - 7) / 2, by omega⟩
  let rank : Fin d → ℕ := fun _ => 1

  let pickV : Fin t → Fin 7 → Fin d → Fin n := fun r j i =>
    if i.val = 0 then ⟨c7_0 j, by have := c7_0_lt j; omega⟩
    else if i.val = 1 then ⟨2 + c7_1 j, by have := c7_1_lt j; omega⟩
    else if i.val = 2 then ⟨5 + c7_2 j, by have := c7_2_lt j; omega⟩
    else
      let u := i.val - 3
      let b := u / 2
      let bit := (r.val / 2 ^ b) % 2
      ⟨7 + 2 * u + bit, by omega⟩
  have hpart_pickV : ∀ r j i, part (pickV r j i) = i := by
    intro r j i
    by_cases h0 : i.val = 0
    · have hv : pickV r j i = ⟨c7_0 j, by have := c7_0_lt j; omega⟩ := by
        dsimp only [pickV]; rw [if_pos h0]
      rw [hv]; apply Fin.ext; dsimp only [part]
      have hc0 : c7_0 j < 2 := c7_0_lt j
      rw [if_pos hc0]; dsimp only; omega
    · by_cases h1 : i.val = 1
      · have hv : pickV r j i = ⟨2 + c7_1 j, by have := c7_1_lt j; omega⟩ := by
          dsimp only [pickV]; rw [if_neg h0, if_pos h1]
        rw [hv]; apply Fin.ext; dsimp only [part]
        have hc1 : c7_1 j < 3 := c7_1_lt j
        rw [if_neg (by omega), if_pos (by omega)]; dsimp only; omega
      · by_cases h2 : i.val = 2
        · have hv : pickV r j i = ⟨5 + c7_2 j, by have := c7_2_lt j; omega⟩ := by
            dsimp only [pickV]; rw [if_neg h0, if_neg h1, if_pos h2]
          rw [hv]; apply Fin.ext; dsimp only [part]
          have hc2 : c7_2 j < 2 := c7_2_lt j
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; dsimp only; omega
        · set u := i.val - 3
          set b := u / 2
          set bit := (r.val / 2 ^ b) % 2
          have hv : pickV r j i = ⟨7 + 2 * u + bit, by omega⟩ := by
            dsimp only [pickV]; rw [if_neg h0, if_neg h1, if_neg h2]
          rw [hv]; apply Fin.ext; dsimp only [part]
          have hbit : bit < 2 := Nat.mod_lt _ (by omega)
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; dsimp only; omega
  have hpickV_inj_i : ∀ r j, Function.Injective (pickV r j) := by
    intro r j i1 i2 hEq
    have := congrArg part hEq
    rw [hpart_pickV, hpart_pickV] at this
    exact this
  let mkSet : Fin t → Fin 7 → Finset (Fin n) := fun r j => Finset.univ.image (pickV r j)
  have hmkSet_card : ∀ r j, (mkSet r j).card = d := fun r j => by
    rw [Finset.card_image_of_injective _ (hpickV_inj_i r j), Finset.card_univ, Fintype.card_fin]
  have hmkSet_inter_shore : ∀ r j i, mkSet r j ∩ shore part i = {pickV r j i} := by
    intro r j i
    ext v
    simp only [mkSet, shore, Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨i', rfl⟩, hpi⟩
      rw [hpart_pickV] at hpi
      rw [hpi]
    · rintro rfl
      exact ⟨⟨i, rfl⟩, hpart_pickV r j i⟩
  have hshore_card_le3 : ∀ i : Fin d, (shore part i).card ≤ 3 := by
    intro i
    by_cases h0 : i.val = 0
    · have hsub : shore part i ⊆ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)) := by
        intro v hv
        have hp : (part v).val = 0 := by rw [(Finset.mem_filter.mp hv).2, h0]
        dsimp only [part] at hp
        by_cases c1 : v.val < 2
        · have : v.val = 0 ∨ v.val = 1 := by omega
          rcases this with h | h <;> simp [Fin.ext_iff, h]
        · by_cases c2 : v.val < 5
          · simp only [c1, c2, ↓reduceIte] at hp; omega
          · by_cases c3 : v.val < 7
            · simp only [c1, c2, c3, ↓reduceIte] at hp; omega
            · simp only [c1, c2, c3, ↓reduceIte] at hp; omega
      exact (Finset.card_le_card hsub).trans (le_trans (Finset.card_insert_le _ _) (by simp))
    · by_cases h1 : i.val = 1
      · have hsub : shore part i ⊆ ({⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩} : Finset (Fin n)) := by
          intro v hv
          have hp : (part v).val = 1 := by rw [(Finset.mem_filter.mp hv).2, h1]
          dsimp only [part] at hp
          by_cases c1 : v.val < 2
          · simp only [c1, ↓reduceIte] at hp; omega
          · by_cases c2 : v.val < 5
            · have : v.val = 2 ∨ v.val = 3 ∨ v.val = 4 := by omega
              rcases this with h | h | h <;> simp [Fin.ext_iff, h]
            · by_cases c3 : v.val < 7
              · simp only [c1, c2, c3, ↓reduceIte] at hp; omega
              · simp only [c1, c2, c3, ↓reduceIte] at hp; omega
        exact (Finset.card_le_card hsub).trans
          (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp))))
      · by_cases h2 : i.val = 2
        · have hsub : shore part i ⊆ ({⟨5, by omega⟩, ⟨6, by omega⟩} : Finset (Fin n)) := by
            intro v hv
            have hp : (part v).val = 2 := by rw [(Finset.mem_filter.mp hv).2, h2]
            dsimp only [part] at hp
            by_cases c1 : v.val < 2
            · simp only [c1, ↓reduceIte] at hp; omega
            · by_cases c2 : v.val < 5
              · simp only [c1, c2, ↓reduceIte] at hp; omega
              · by_cases c3 : v.val < 7
                · have : v.val = 5 ∨ v.val = 6 := by omega
                  rcases this with h | h <;> simp [Fin.ext_iff, h]
                · simp only [c1, c2, c3, ↓reduceIte] at hp; omega
          exact (Finset.card_le_card hsub).trans (le_trans (Finset.card_insert_le _ _) (by simp))
        · set u := i.val - 3
          have hsub : shore part i ⊆ ({⟨7 + 2 * u, by omega⟩, ⟨7 + 2 * u + 1, by omega⟩} : Finset (Fin n)) := by
            intro v hv
            have hp : (part v).val = i.val := congrArg Fin.val (Finset.mem_filter.mp hv).2
            dsimp only [part] at hp
            by_cases c1 : v.val < 2
            · simp only [c1, ↓reduceIte] at hp; omega
            · by_cases c2 : v.val < 5
              · simp only [c1, c2, ↓reduceIte] at hp; omega
              · by_cases c3 : v.val < 7
                · simp only [c1, c2, c3, ↓reduceIte] at hp; omega
                · simp only [c1, c2, c3, ↓reduceIte] at hp
                  have : v.val = 7 + 2 * u ∨ v.val = 7 + 2 * u + 1 := by omega
                  rcases this with h | h <;> simp [Fin.ext_iff, h]
          exact (Finset.card_le_card hsub).trans (le_trans (Finset.card_insert_le _ _) (by simp))

  have hagree_iff : ∀ r1 j1 r2 j2 i,
      (∀ v : Fin n, part v = i → (v ∈ mkSet r1 j1 ↔ v ∈ mkSet r2 j2)) ↔ pickV r1 j1 i = pickV r2 j2 i := by
    intro r1 j1 r2 j2 i
    constructor
    · intro h
      have h1 : pickV r1 j1 i ∈ mkSet r1 j1 := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      have h2 : pickV r1 j1 i ∈ mkSet r2 j2 := (h _ (hpart_pickV r1 j1 i)).mp h1
      have h3 : pickV r1 j1 i ∈ mkSet r2 j2 ∩ shore part i :=
        Finset.mem_inter.mpr ⟨h2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpart_pickV r1 j1 i⟩⟩
      rw [hmkSet_inter_shore] at h3
      exact Finset.mem_singleton.mp h3
    · intro hEq v hp
      have hm1 : v ∈ mkSet r1 j1 ↔ v ∈ mkSet r1 j1 ∩ shore part i := by
        simp [shore, hp]
      have hm2 : v ∈ mkSet r2 j2 ↔ v ∈ mkSet r2 j2 ∩ shore part i := by
        simp [shore, hp]
      rw [hm1, hm2, hmkSet_inter_shore, hmkSet_inter_shore, hEq]

  have hsame_copy_of_line : ∀ r1 j1 r2 j2 i0,
      (∀ v : Fin n, part v ≠ i0 → (v ∈ mkSet r1 j1 ↔ v ∈ mkSet r2 j2)) → r1 = r2 := by
    intro r1 j1 r2 j2 i0 hline
    apply Fin.ext
    apply eq_of_bits_eq L r1.val r2.val r1.isLt r2.isLt
    intro b hb

    let ia : Fin d := ⟨3 + 2 * b, by omega⟩
    let ib : Fin d := ⟨3 + 2 * b + 1, by omega⟩
    have hne_ab : ia ≠ ib := by intro h; have := congrArg Fin.val h; dsimp only [ia, ib] at this; omega
    have hpick : ∀ i : Fin d, i ≠ i0 → pickV r1 j1 i = pickV r2 j2 i := fun i hi =>
      (hagree_iff r1 j1 r2 j2 i).mp (fun v hp => hline v (hp.symm ▸ hi))
    by_cases hia : ia ≠ i0
    · have hEq := congrArg Fin.val (hpick ia hia)
      dsimp only [pickV, ia] at hEq
      have h0 : ¬ (3 + 2 * b = 0) := by omega
      have h1 : ¬ (3 + 2 * b = 1) := by omega
      have h2 : ¬ (3 + 2 * b = 2) := by omega
      simp only [h0, h1, h2, ↓reduceIte] at hEq
      have hu : (3 + 2 * b - 3) / 2 = b := by omega
      rw [hu] at hEq
      omega
    · have hib : ib ≠ i0 := by intro h; apply hne_ab; push Not at hia; exact hia.trans h.symm
      have hEq := congrArg Fin.val (hpick ib hib)
      dsimp only [pickV, ib] at hEq
      have h0 : ¬ (3 + 2 * b + 1 = 0) := by omega
      have h1 : ¬ (3 + 2 * b + 1 = 1) := by omega
      have h2 : ¬ (3 + 2 * b + 1 = 2) := by omega
      simp only [h0, h1, h2, ↓reduceIte] at hEq
      have hu : (3 + 2 * b + 1 - 3) / 2 = b := by omega
      rw [hu] at hEq
      omega

  have hmkSet_inj : Function.Injective (fun p : Fin t × Fin 7 => mkSet p.1 p.2) := by
    intro p1 p2 hEq
    dsimp only at hEq
    have hr : p1.1 = p2.1 := hsame_copy_of_line p1.1 p1.2 p2.1 p2.2 ⟨0, by omega⟩ (fun v _ => by rw [hEq])
    have hp_all : ∀ i : Fin d, pickV p1.1 p1.2 i = pickV p2.1 p2.2 i := fun i =>
      (hagree_iff p1.1 p1.2 p2.1 p2.2 i).mp (fun v _ => by rw [hEq])
    have hc0 : c7_0 p1.2 = c7_0 p2.2 := by
      have := congrArg Fin.val (hp_all ⟨0, by omega⟩); simpa [pickV] using this
    have hc1 : c7_1 p1.2 = c7_1 p2.2 := by
      have := congrArg Fin.val (hp_all ⟨1, by omega⟩); dsimp only [pickV] at this; simp at this; omega
    have hc2 : c7_2 p1.2 = c7_2 p2.2 := by
      have := congrArg Fin.val (hp_all ⟨2, by omega⟩); dsimp only [pickV] at this; simp at this; omega
    exact Prod.ext hr (c7_inj p1.2 p2.2 hc0 hc1 hc2)
  set F : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin t × Fin 7)).image (fun p => mkSet p.1 p.2)
  have hF_card : F.card = 7 * t := by
    rw [Finset.card_image_of_injective _ hmkSet_inj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
  have hF_ne : F.Nonempty := Finset.card_pos.mp (by rw [hF_card]; positivity)
  have hF_prop : ∀ S ∈ F, ∀ i : Fin d, (S ∩ shore part i).card = rank i ∧ (shore part i).card < S.card := by
    intro S hSF i
    obtain ⟨⟨r, j⟩, _, rfl⟩ := Finset.mem_image.mp hSF
    refine ⟨?_, ?_⟩
    · rw [hmkSet_inter_shore, Finset.card_singleton]
    · rw [hmkSet_card]
      have := hshore_card_le3 i
      omega
  have hF_line2 : ∀ C : Finset (Finset (Fin n)), C ⊆ F → line part C → C.card ≤ 2 := by
    intro C hCF ⟨i0, hi0⟩
    by_contra hgt2
    have hge3 : 3 ≤ C.card := by omega
    obtain ⟨S1, hS1⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
    have hC1_pos : 0 < (C.erase S1).card := by rw [Finset.card_erase_of_mem hS1]; omega
    obtain ⟨S2, hS2e⟩ := Finset.card_pos.mp hC1_pos
    have hS2 : S2 ∈ C := (Finset.mem_erase.mp hS2e).2
    have hne12 : S1 ≠ S2 := (Finset.mem_erase.mp hS2e).1.symm
    have hC2_pos : 0 < ((C.erase S1).erase S2).card := by
      rw [Finset.card_erase_of_mem hS2e, Finset.card_erase_of_mem hS1]; omega
    obtain ⟨S3, hS3e⟩ := Finset.card_pos.mp hC2_pos
    have hS3 : S3 ∈ C := (Finset.mem_erase.mp (Finset.mem_erase.mp hS3e).2).2
    have hne23 : S2 ≠ S3 := (Finset.mem_erase.mp hS3e).1.symm
    have hne13 : S1 ≠ S3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hS3e).2).1.symm
    obtain ⟨⟨r1, j1⟩, _, rfl⟩ := Finset.mem_image.mp (hCF hS1)
    obtain ⟨⟨r2, j2⟩, _, rfl⟩ := Finset.mem_image.mp (hCF hS2)
    obtain ⟨⟨r3, j3⟩, _, rfl⟩ := Finset.mem_image.mp (hCF hS3)
    have hr12 : r1 = r2 := hsame_copy_of_line r1 j1 r2 j2 i0 (hi0 _ hS1 _ hS2)
    have hr13 : r1 = r3 := hsame_copy_of_line r1 j1 r3 j3 i0 (hi0 _ hS1 _ hS3)
    subst hr12; subst hr13
    have hj12 : j1 ≠ j2 := fun h => hne12 (by subst h; rfl)
    have hj13 : j1 ≠ j3 := fun h => hne13 (by subst h; rfl)
    have hj23 : j2 ≠ j3 := fun h => hne23 (by subst h; rfl)
    have hpick12 : ∀ i : Fin d, i ≠ i0 → pickV r1 j1 i = pickV r1 j2 i := fun i hi =>
      (hagree_iff r1 j1 r1 j2 i).mp (fun v hp => hi0 _ hS1 _ hS2 v (hp.symm ▸ hi))
    have hpick13 : ∀ i : Fin d, i ≠ i0 → pickV r1 j1 i = pickV r1 j3 i := fun i hi =>
      (hagree_iff r1 j1 r1 j3 i).mp (fun v hp => hi0 _ hS1 _ hS3 v (hp.symm ▸ hi))
    by_cases hi0lt : i0.val < 3
    · refine c7_no_triple_on_line ⟨i0.val, hi0lt⟩ j1 j2 j3 hj12 hj13 hj23 ⟨?_, ?_, ?_⟩
      · intro hne
        have hi : (⟨0, by omega⟩ : Fin d) ≠ i0 := fun h => hne (congrArg Fin.val h).symm
        have e1 := congrArg Fin.val (hpick12 ⟨0, by omega⟩ hi)
        have e2 := congrArg Fin.val (hpick13 ⟨0, by omega⟩ hi)
        exact ⟨by simpa [pickV] using e1, by simpa [pickV] using e2⟩
      · intro hne
        have hi : (⟨1, by omega⟩ : Fin d) ≠ i0 := fun h => hne (congrArg Fin.val h).symm
        have e1 := congrArg Fin.val (hpick12 ⟨1, by omega⟩ hi)
        have e2 := congrArg Fin.val (hpick13 ⟨1, by omega⟩ hi)
        dsimp only [pickV] at e1 e2; simp at e1 e2
        exact ⟨by omega, by omega⟩
      · intro hne
        have hi : (⟨2, by omega⟩ : Fin d) ≠ i0 := fun h => hne (congrArg Fin.val h).symm
        have e1 := congrArg Fin.val (hpick12 ⟨2, by omega⟩ hi)
        have e2 := congrArg Fin.val (hpick13 ⟨2, by omega⟩ hi)
        dsimp only [pickV] at e1 e2; simp at e1 e2
        exact ⟨by omega, by omega⟩
    ·
      have hc0 : c7_0 j1 = c7_0 j2 := by
        have := congrArg Fin.val (hpick12 ⟨0, by omega⟩ (fun h => hi0lt (by have := congrArg Fin.val h; dsimp only at this; omega)))
        simpa [pickV] using this
      have hc1 : c7_1 j1 = c7_1 j2 := by
        have := congrArg Fin.val (hpick12 ⟨1, by omega⟩ (fun h => hi0lt (by have := congrArg Fin.val h; dsimp only at this; omega)))
        dsimp only [pickV] at this; simp at this; omega
      have hc2 : c7_2 j1 = c7_2 j2 := by
        have := congrArg Fin.val (hpick12 ⟨2, by omega⟩ (fun h => hi0lt (by have := congrArg Fin.val h; dsimp only at this; omega)))
        dsimp only [pickV] at this; simp at this; omega
      exact hj12 (c7_inj j1 j2 hc0 hc1 hc2)

  set X := {S : Finset (Fin n) // S ∈ F}
  let mkX : Fin t → Fin 7 → X := fun r j => ⟨mkSet r j, Finset.mem_image.mpr ⟨(r, j), Finset.mem_univ _, rfl⟩⟩
  have hmkX_inj : Function.Injective (fun p : Fin t × Fin 7 => mkX p.1 p.2) :=
    fun _ _ h => hmkSet_inj (congrArg Subtype.val h)
  have hmkX_inj2 : ∀ r1 j1 r2 j2, mkX r1 j1 = mkX r2 j2 → r1 = r2 ∧ j1 = j2 :=
    fun r1 j1 r2 j2 h => Prod.ext_iff.mp (hmkX_inj (a₁ := (r1, j1)) (a₂ := (r2, j2)) h)
  have hmaxDM_eq : maxDM part F = 7 * t := by
    apply le_antisymm
    ·
      apply Finset.sup_le
      intro M hM
      have hdm := (Finset.mem_filter.mp hM).2
      have hinj : Set.InjOn Prod.fst (M : Set (X × X)) := fun e1 he1 e2 he2 h => hdm.2 e1 he1 e2 he2 (Or.inl h)
      calc M.card = (M.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset X).card := Finset.card_le_card (Finset.subset_univ _)
        _ = F.card := by rw [Finset.card_univ, Fintype.card_coe]
        _ = 7 * t := hF_card
    ·
      let M0 : Finset (X × X) := (Finset.univ : Finset (Fin t × Fin 7)).image (fun p => (mkX p.1 p.2, mkX p.1 (nextJ p.2)))
      have hM0_dm : doubleMatching part F M0 := by
        constructor
        · intro e he
          obtain ⟨⟨r, j⟩, _, rfl⟩ := Finset.mem_image.mp he
          refine ⟨fun h => nextJ_ne j (hmkX_inj2 r j r (nextJ j) h).2, ?_⟩
          obtain ⟨k, hk0, hk1, hk2⟩ := c7_step_diff_one j
          refine ⟨⟨k.val, by omega⟩, fun S hS T hT v hv => ?_⟩
          have hpick_eq : pickV r j (part v) = pickV r (nextJ j) (part v) := by
            have hkv : (part v).val ≠ k.val := fun heq => hv (Fin.ext heq)
            by_cases hp0 : (part v).val = 0
            · apply Fin.ext
              dsimp only [pickV]
              rw [if_pos hp0, if_pos hp0]
              exact hk0 (by omega)
            · by_cases hp1 : (part v).val = 1
              · apply Fin.ext
                dsimp only [pickV]
                rw [if_neg hp0, if_pos hp1, if_neg hp0, if_pos hp1]
                dsimp only
                have := hk1 (by omega); omega
              · by_cases hp2 : (part v).val = 2
                · apply Fin.ext
                  dsimp only [pickV]
                  rw [if_neg hp0, if_neg hp1, if_pos hp2, if_neg hp0, if_neg hp1, if_pos hp2]
                  dsimp only
                  have := hk2 (by omega); omega
                · dsimp only [pickV]
                  rw [if_neg hp0, if_neg hp1, if_neg hp2, if_neg hp0, if_neg hp1, if_neg hp2]
          have hpair_agree : v ∈ mkSet r j ↔ v ∈ mkSet r (nextJ j) :=
            (hagree_iff r j r (nextJ j) (part v)).mpr hpick_eq v rfl
          simp only [Finset.mem_insert, Finset.mem_singleton] at hS hT
          rcases hS with rfl | rfl <;> rcases hT with rfl | rfl
          · exact Iff.rfl
          · exact hpair_agree
          · exact hpair_agree.symm
          · exact Iff.rfl
        · intro e1 he1 e2 he2 hor
          obtain ⟨⟨r1, j1⟩, _, rfl⟩ := Finset.mem_image.mp he1
          obtain ⟨⟨r2, j2⟩, _, rfl⟩ := Finset.mem_image.mp he2
          rcases hor with h1 | h2
          · obtain ⟨hr, hj⟩ := hmkX_inj2 r1 j1 r2 j2 h1
            subst hr; subst hj; rfl
          · obtain ⟨hr, hj⟩ := hmkX_inj2 r1 (nextJ j1) r2 (nextJ j2) h2
            have hj' : j1 = j2 := nextJ_inj hj
            subst hr; subst hj'; rfl
      have hM0_card : M0.card = 7 * t := by
        rw [Finset.card_image_of_injective _ (fun p1 p2 h => Prod.ext (hmkX_inj2 p1.1 p1.2 p2.1 p2.2 (congrArg Prod.fst h)).1 (hmkX_inj2 p1.1 p1.2 p2.1 p2.2 (congrArg Prod.fst h)).2),
            Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
      rw [← hM0_card]
      exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ M0, hM0_dm⟩)

  have hmatch_le : ∀ P : Finset (Finset X),
      (∀ e ∈ P, e.card = 2 ∧ ∃ x y : X, e = {x, y} ∧ adj part F x y) →
      (∀ e1 ∈ P, ∀ e2 ∈ P, e1 ≠ e2 → Disjoint e1 e2) →
      P.card ≤ 3 * t := by
    intro P hP hPdisj
    let copy : Fin t → Finset X := fun r => (Finset.univ : Finset (Fin 7)).image (mkX r)
    have hcopy_card : ∀ r : Fin t, (copy r).card = 7 := fun r => by
      rw [Finset.card_image_of_injective _ (fun j1 j2 h => (hmkX_inj2 r j1 r j2 h).2),
          Finset.card_univ, Fintype.card_fin]
    have hcopy_disj : ∀ r1 r2 : Fin t, r1 ≠ r2 → Disjoint (copy r1) (copy r2) := by
      intro r1 r2 hne
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨j2, _, hEq⟩ := Finset.mem_image.mp hz2
      exact hne (hmkX_inj2 r2 j2 r1 j1 hEq).1.symm
    let Pr : Fin t → Finset (Finset X) := fun r => P.filter (fun e => e ⊆ copy r)
    have hP_part : P = Finset.univ.biUnion Pr := by
      ext e
      simp only [Pr, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · intro he
        obtain ⟨_, x, y, rfl, hadj⟩ := hP e he
        obtain ⟨⟨rx, jx⟩, _, hxEq⟩ := Finset.mem_image.mp x.2
        obtain ⟨⟨ry, jy⟩, _, hyEq⟩ := Finset.mem_image.mp y.2
        obtain ⟨i0, hi0⟩ := hadj.2
        have hxy_r : rx = ry := hsame_copy_of_line rx jx ry jy i0 (fun v hv => by
          have := hi0 x.val (by simp) y.val (by simp) v hv
          rwa [← hxEq, ← hyEq] at this)
        subst hxy_r
        refine ⟨rx, he, ?_⟩
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_image.mpr ⟨jx, Finset.mem_univ _, Subtype.ext hxEq⟩
        · exact Finset.mem_image.mpr ⟨jy, Finset.mem_univ _, Subtype.ext hyEq⟩
      · rintro ⟨_, he, _⟩; exact he
    have hPr_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin t)) : Set (Fin t)) Pr := by
      intro r1 _ r2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e he1 he2
      have hsub1 := (Finset.mem_filter.mp he1).2
      have hsub2 := (Finset.mem_filter.mp he2).2
      have hne_e : e.Nonempty := Finset.card_pos.mp (by have := (hP e (Finset.mem_filter.mp he1).1).1; omega)
      obtain ⟨z, hz⟩ := hne_e
      exact Finset.disjoint_left.mp (hcopy_disj r1 r2 hne) (hsub1 hz) (hsub2 hz)
    have hPr_le3 : ∀ r : Fin t, (Pr r).card ≤ 3 := by
      intro r
      have h2le : 2 * (Pr r).card ≤ 7 := by
        have hbi_sub : (Pr r).biUnion id ⊆ copy r := by
          intro z hz
          obtain ⟨e, he, hze⟩ := Finset.mem_biUnion.mp hz
          exact (Finset.mem_filter.mp he).2 hze
        have hbi_disj : Set.PairwiseDisjoint (Pr r : Set (Finset X)) id := fun e1 h1 e2 h2 hne =>
          hPdisj e1 (Finset.mem_filter.mp h1).1 e2 (Finset.mem_filter.mp h2).1 hne
        have hbi_card : ((Pr r).biUnion id).card = 2 * (Pr r).card := by
          rw [Finset.card_biUnion hbi_disj]
          have h1 : ∀ e ∈ Pr r, (id e).card = 2 := fun e he => (hP e (Finset.mem_filter.mp he).1).1
          rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        have hle := Finset.card_le_card hbi_sub
        rw [hbi_card, hcopy_card r] at hle
        exact hle
      omega
    calc P.card = (Finset.univ.biUnion Pr).card := by rw [← hP_part]
      _ = ∑ r : Fin t, (Pr r).card := Finset.card_biUnion hPr_disj
      _ ≤ ∑ _r : Fin t, 3 := Finset.sum_le_sum (fun r _ => hPr_le3 r)
      _ = 3 * t := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]

  set B : ℕ := (7 * a * t + 2 * h - 1) / (2 * h)
  refine ⟨n, d, hd_pos, part, rank, F, hF_prop, hF_ne, hF_line2, B, ?_, ?_⟩
  ·
    rw [hF_card, hmaxDM_eq]
    have hsub : 2 * (7 * t) - 7 * t = 7 * t := by omega
    rw [hsub]
    have hdiv : 2 * h * B + (7 * a * t + 2 * h - 1) % (2 * h) = 7 * a * t + 2 * h - 1 :=
      Nat.div_add_mod (7 * a * t + 2 * h - 1) (2 * h)
    have hmod_le : (7 * a * t + 2 * h - 1) % (2 * h) + 1 ≤ 2 * h :=
      Nat.mod_lt (7 * a * t + 2 * h - 1) (by omega : 0 < 2 * h)
    have hsub1 : (7 * a * t + 2 * h - 1) + 1 = 7 * a * t + 2 * h := by omega
    have hmul : a * (7 * t) = 7 * a * t := by ring
    rw [hmul]
    change 7 * a * t ≤ 2 * h * B
    linarith
  ·
    rintro ⟨k, hk, menus, hcardB, hwin⟩

    have hmenu_bound : ∀ i : Fin k,
        (Finset.univ.filter (fun x : X => win part (menus i) (avoidEdges part x.val))).card ≤ B + 3 * t := by
      intro i
      obtain ⟨P, hP, hPdisj, hWle⟩ := menu_extract_matching part hF_prop hF_line2 (menus i)
      have hP' : ∀ e ∈ P, e.card = 2 ∧ ∃ x y : X, e = {x, y} ∧ adj part F x y := by
        intro e he
        obtain ⟨x, y, hxy, hadj, rfl, _, _⟩ := hP e he
        exact ⟨Finset.card_pair hxy, x, y, rfl, hadj⟩
      have hPle := hmatch_le P hP' hPdisj
      have hBi := hcardB i
      have hWle' : (Finset.univ.filter (fun x : X => win part (menus i) (avoidEdges part x.val))).card ≤
          (menus i).card + P.card := by
        convert hWle using 1
      omega

    have hprom_x : ∀ x : X, promised part F (avoidEdges part x.val) := fun x =>
      ⟨x.val, x.2, ind_avoidEdges part x.val, (alpha_avoidEdges part (fun i => (hF_prop x.val x.2 i).2)).symm⟩

    have hsum_ge : 7 * t * (a * k) ≤
        h * ∑ i : Fin k, (Finset.univ.filter (fun x : X => win part (menus i) (avoidEdges part x.val))).card := by
      have hswap : ∑ x : X, (Finset.univ.filter (fun i : Fin k => win part (menus i) (avoidEdges part x.val))).card =
          ∑ i : Fin k, (Finset.univ.filter (fun x : X => win part (menus i) (avoidEdges part x.val))).card := by
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
      rw [← hswap, Finset.mul_sum]
      calc 7 * t * (a * k) = ∑ _x : X, (a * k) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hF_card, smul_eq_mul]
        _ ≤ ∑ x : X, h * (Finset.univ.filter (fun i : Fin k => win part (menus i) (avoidEdges part x.val))).card :=
            Finset.sum_le_sum (fun x _ => hwin (avoidEdges part x.val) (hprom_x x))
    have hsum_le : ∑ i : Fin k, (Finset.univ.filter (fun x : X => win part (menus i) (avoidEdges part x.val))).card ≤
        k * (B + 3 * t) := by
      calc ∑ i : Fin k, (Finset.univ.filter (fun x : X => win part (menus i) (avoidEdges part x.val))).card
          ≤ ∑ _i : Fin k, (B + 3 * t) := Finset.sum_le_sum (fun i _ => hmenu_bound i)
        _ = k * (B + 3 * t) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have h1 : 7 * a * t * k ≤ h * (B + 3 * t) * k := by
      have h2 := le_trans hsum_ge (Nat.mul_le_mul_left h hsum_le)
      linarith
    have h2 : 7 * a * t ≤ h * B + 3 * h * t := by
      have h3 : 7 * a * t ≤ h * (B + 3 * t) := Nat.le_of_mul_le_mul_right h1 hk
      linarith
    have hB_le : 2 * h * B ≤ 7 * a * t + 2 * h - 1 := Nat.mul_div_le (7 * a * t + 2 * h - 1) (2 * h)
    have h4 : (7 * a - 6 * h) * t ≤ 2 * h - 1 := by
      have h5 : 14 * a * t ≤ 2 * h * B + 6 * h * t := by linarith
      have hsub1 : (7 * a * t + 2 * h - 1) + 1 = 7 * a * t + 2 * h := by omega
      have hsub2 : (2 * h - 1) + 1 = 2 * h := by omega
      have h6 : 7 * a * t ≤ 6 * h * t + (2 * h - 1) := by linarith
      have h7 : (7 * a - 6 * h) * t + 6 * h * t = 7 * a * t := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 6 * h ≤ 7 * a)]
      linarith
    have ht_gt : 2 * h < t := lt_two_pow (2 * h)
    have h1le : 1 ≤ 7 * a - 6 * h := by omega
    have htle : t ≤ (7 * a - 6 * h) * t := Nat.le_mul_of_pos_left t h1le
    omega

open Classical in
private lemma main_core :
    ∀ a h : Nat, 0 < h → a ≤ h → ∀ necessity : Bool,
      ((∀ n d : Nat, 0 < d →
          ∀ (part : Fin n → Fin d) (rank : Fin d → Nat) (F : Finset (Finset (Fin n))),
          (∀ S ∈ F, ∀ i : Fin d, (S ∩ shore part i).card = rank i ∧ (shore part i).card < S.card) →
          F.Nonempty → (∀ C : Finset (Finset (Fin n)), C ⊆ F → line part C → C.card ≤ 2) →
          ∀ B : Nat,
            let success : Prop := ∃ k : Nat, 0 < k ∧ ∃ menus : Fin k → Finset (Orient part),
              (∀ i, (menus i).card ≤ B) ∧
              ∀ A : Finset (Edge part), promised part F A →
                a * k ≤ h * ((Finset.univ : Finset (Fin k)).filter (fun i => win part (menus i) A)).card
            let passes : Prop := a * (2 * F.card - maxDM part F) ≤ 2 * h * B
            if necessity then (success → passes) else (passes → success)) ↔
        (necessity = true ∨ 7 * a ≤ 6 * h)) := by
  intro a h hh ha_le_h necessity
  cases necessity with
  | true =>
    simp only [↓reduceIte, true_or, iff_true]
    intro n d _ part rank F hF _ hline2 B hsucc
    exact necessity_proof part hh hF hline2 hsucc
  | false =>
    simp only [Bool.false_eq_true, false_or, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro hall
      by_contra hlt
      have hgt : 6 * h < 7 * a := by omega
      obtain ⟨n, d, hd, part, rank, F, hF, hFne, hline2, B, hpass, hnsucc⟩ :=
        counterexample_when_gt hh hgt
      exact hnsucc (hall n d hd part rank F hF hFne hline2 B hpass)
    · intro ha7 n d _ part rank F _ _ hline2 B hpass
      exact sufficiency_proof part hh ha7 hline2 hpass

private lemma main_wrapped :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ a h : Nat, 0 < h → a ≤ h → ∀ necessity : Bool,
      ((∀ n d : Nat, 0 < d →
          ∀ (part : Fin n → Fin d) (rank : Fin d → Nat) (F : Finset (Finset (Fin n))),
          let V := Fin n
          let Edge := {v : V × V // part v.1 < part v.2}
          let O := Edge → Bool
          let shore := fun i => (Finset.univ : Finset V).filter (fun v => part v = i)
          let ind := fun (A : Finset Edge) (S : Finset V) =>
            ∀ e ∈ A, e.val.1 ∉ S ∨ e.val.2 ∉ S
          let alpha := fun (A : Finset Edge) =>
            ((Finset.univ : Finset (Finset V)).filter (ind A)).sup Finset.card
          let src := fun (o : O) (A : Finset Edge) =>
            n - (A.image (fun e => if o e then e.val.1 else e.val.2)).card
          let line := fun (C : Finset (Finset V)) =>
            ∃ i : Fin d, ∀ S ∈ C, ∀ T ∈ C, ∀ v, part v ≠ i → (v ∈ S ↔ v ∈ T)
          let promised := fun (A : Finset Edge) => ∃ S ∈ F, ind A S ∧ S.card = alpha A
          (∀ S ∈ F, ∀ i : Fin d, (S ∩ shore i).card = rank i ∧ (shore i).card < S.card) →
          F.Nonempty → (∀ C : Finset (Finset V), C ⊆ F → line C → C.card ≤ 2) →
          let X := {S : Finset V // S ∈ F}
          let adj := fun (x y : X) => x ≠ y ∧ line {x.val, y.val}
          let win := fun (M : Finset O) (A : Finset Edge) => ∃ o ∈ M, src o A = alpha A
          let doubleMatching := fun (M : Finset (X × X)) =>
            (∀ e ∈ M, adj e.1 e.2) ∧ ∀ e ∈ M, ∀ f ∈ M, (e.1 = f.1 ∨ e.2 = f.2) → e = f
          let q := ((Finset.univ : Finset (Finset (X × X))).filter doubleMatching).sup Finset.card
          ∀ B : Nat,
            let success : Prop := ∃ k : Nat, 0 < k ∧ ∃ menus : Fin k → Finset O, (∀ i, (menus i).card ≤ B) ∧
              ∀ A : Finset Edge, promised A → a*k ≤ h*((Finset.univ : Finset (Fin k)).filter (fun i => win (menus i) A)).card
            let passes : Prop := a*(2*F.card-q) ≤ 2*h*B
            if necessity then (success → passes) else (passes → success)) ↔
        (necessity = true ∨ 7*a ≤ 6*h))) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro a h hh ha_le_h necessity
  have hcore := main_core a h hh ha_le_h necessity
  refine Iff.trans ?_ hcore
  apply forall_congr'; intro n
  apply forall_congr'; intro d
  apply imp_congr_right; intro _
  apply forall_congr'; intro part
  apply forall_congr'; intro rank
  apply forall_congr'; intro F
  dsimp only
  have hshore : ∀ i : Fin d,
      (Finset.univ : Finset (Fin n)).filter (fun v => part v = i) = shore part i := by
    intro i; ext v; simp [shore]
  have halpha : ∀ A : Finset (Edge part),
      ((Finset.univ : Finset (Finset (Fin n))).filter (fun S => ∀ e ∈ A, e.val.1 ∉ S ∨ e.val.2 ∉ S)).sup Finset.card =
      alpha part A := by
    intro A; unfold alpha; congr 1; try (ext S; simp [ind])
  have hsrc : ∀ (o : Orient part) (A : Finset (Edge part)),
      n - (A.image (fun e => if o e then e.val.1 else e.val.2)).card =
      src part o A := by
    intro o A; unfold src; congr 2; try (ext v; simp)
  have hq :
      ((Finset.univ : Finset (Finset ({S : Finset (Fin n) // S ∈ F} × {S : Finset (Fin n) // S ∈ F}))).filter
        (fun M => (∀ e ∈ M, (e.1 ≠ e.2 ∧ ∃ i : Fin d, ∀ S ∈ ({e.1.val, e.2.val} : Finset (Finset (Fin n))),
          ∀ T ∈ ({e.1.val, e.2.val} : Finset (Finset (Fin n))), ∀ v, part v ≠ i → (v ∈ S ↔ v ∈ T))) ∧
          ∀ e ∈ M, ∀ f ∈ M, (e.1 = f.1 ∨ e.2 = f.2) → e = f)).sup Finset.card =
      maxDM part F := by
    unfold maxDM; congr 1; try (ext M; simp [doubleMatching, adj, line])
  apply imp_congr
  · apply forall_congr'; intro S
    apply imp_congr_right; intro _
    apply forall_congr'; intro i
    rw [hshore i]
    apply and_congr_left; intro _
    apply Iff.of_eq
    congr 2
    ext v; simp
  apply imp_congr_right; intro _
  apply imp_congr_right; intro _
  apply forall_congr'; intro B
  have hpass_iff :
      (a * (2 * F.card -
        ((Finset.univ : Finset (Finset ({S : Finset (Fin n) // S ∈ F} × {S : Finset (Fin n) // S ∈ F}))).filter
          (fun M => (∀ e ∈ M, (e.1 ≠ e.2 ∧ ∃ i : Fin d, ∀ S ∈ ({e.1.val, e.2.val} : Finset (Finset (Fin n))),
            ∀ T ∈ ({e.1.val, e.2.val} : Finset (Finset (Fin n))), ∀ v, part v ≠ i → (v ∈ S ↔ v ∈ T))) ∧
            ∀ e ∈ M, ∀ f ∈ M, (e.1 = f.1 ∨ e.2 = f.2) → e = f)).sup Finset.card) ≤ 2 * h * B) ↔
      (a * (2 * F.card - maxDM part F) ≤ 2 * h * B) := by
    rw [hq]
  have hsucc_iff :
      (∃ k : Nat, 0 < k ∧ ∃ menus : Fin k → Finset (Orient part), (∀ i, (menus i).card ≤ B) ∧
        ∀ A : Finset (Edge part),
          (∃ S ∈ F, (∀ e ∈ A, e.val.1 ∉ S ∨ e.val.2 ∉ S) ∧
            S.card = ((Finset.univ : Finset (Finset (Fin n))).filter (fun S => ∀ e ∈ A, e.val.1 ∉ S ∨ e.val.2 ∉ S)).sup Finset.card) →
          a * k ≤ h * ((Finset.univ : Finset (Fin k)).filter (fun i =>
            ∃ o ∈ menus i,
              n - (A.image (fun e => if o e then e.val.1 else e.val.2)).card =
              ((Finset.univ : Finset (Finset (Fin n))).filter (fun S => ∀ e ∈ A, e.val.1 ∉ S ∨ e.val.2 ∉ S)).sup Finset.card)).card) ↔
      (∃ k : Nat, 0 < k ∧ ∃ menus : Fin k → Finset (Orient part), (∀ i, (menus i).card ≤ B) ∧
        ∀ A : Finset (Edge part), promised part F A →
          a * k ≤ h * ((Finset.univ : Finset (Fin k)).filter (fun i => win part (menus i) A)).card) := by
    apply exists_congr; intro k
    apply and_congr_right; intro _
    apply exists_congr; intro menus
    apply and_congr_right; intro _
    apply forall_congr'; intro A
    simp_rw [halpha, hsrc]
    have hprom : (∃ S ∈ F, (∀ e ∈ A, e.val.1 ∉ S ∨ e.val.2 ∉ S) ∧ S.card = alpha part A) ↔
        promised part F A := Iff.rfl
    have hfc : ((Finset.univ : Finset (Fin k)).filter (fun i => ∃ o ∈ menus i, src part o A = alpha part A)).card =
        ((Finset.univ : Finset (Fin k)).filter (fun i => win part (menus i) A)).card := by
      congr 1; try (ext i; simp [win])
    rw [hprom, hfc]
  cases necessity <;> simp only [Bool.false_eq_true, ↓reduceIte, hsucc_iff, hpass_iff]

end PEqualNP.Outside.L_lib_3020

theorem PEqualNP.Outside.L_lib_3020 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ a h : Nat, 0 < h → a ≤ h → ∀ necessity : Bool,
  ((∀ n d : Nat, 0 < d →
      ∀ (part : Fin n → Fin d) (rank : Fin d → Nat) (F : Finset (Finset (Fin n))),
      let V := Fin n
      let Edge := {v : V × V // part v.1 < part v.2}
      let O := Edge → Bool
      let shore := fun i => (Finset.univ : Finset V).filter (fun v => part v = i)
      let ind := fun (A : Finset Edge) (S : Finset V) =>
        ∀ e ∈ A, e.val.1 ∉ S ∨ e.val.2 ∉ S
      let alpha := fun (A : Finset Edge) =>
        ((Finset.univ : Finset (Finset V)).filter (ind A)).sup Finset.card
      let src := fun (o : O) (A : Finset Edge) =>
        n - (A.image (fun e => if o e then e.val.1 else e.val.2)).card
      let line := fun (C : Finset (Finset V)) =>
        ∃ i : Fin d, ∀ S ∈ C, ∀ T ∈ C, ∀ v, part v ≠ i → (v ∈ S ↔ v ∈ T)
      let promised := fun (A : Finset Edge) => ∃ S ∈ F, ind A S ∧ S.card = alpha A
      (∀ S ∈ F, ∀ i : Fin d, (S ∩ shore i).card = rank i ∧ (shore i).card < S.card) →
      F.Nonempty → (∀ C : Finset (Finset V), C ⊆ F → line C → C.card ≤ 2) →
      let X := {S : Finset V // S ∈ F}
      let adj := fun (x y : X) => x ≠ y ∧ line {x.val, y.val}
      let win := fun (M : Finset O) (A : Finset Edge) => ∃ o ∈ M, src o A = alpha A
      let doubleMatching := fun (M : Finset (X × X)) =>
        (∀ e ∈ M, adj e.1 e.2) ∧ ∀ e ∈ M, ∀ f ∈ M, (e.1 = f.1 ∨ e.2 = f.2) → e = f
      let q := ((Finset.univ : Finset (Finset (X × X))).filter doubleMatching).sup Finset.card
      ∀ B : Nat,
        let success : Prop := ∃ k : Nat, 0 < k ∧ ∃ menus : Fin k → Finset O, (∀ i, (menus i).card ≤ B) ∧
          ∀ A : Finset Edge, promised A → a*k ≤ h*((Finset.univ : Finset (Fin k)).filter (fun i => win (menus i) A)).card
        let passes : Prop := a*(2*F.card-q) ≤ 2*h*B
        if necessity then (success → passes) else (passes → success)) ↔
    (necessity = true ∨ 7*a ≤ 6*h))) :=
  PEqualNP.Outside.L_lib_3020.main_wrapped
