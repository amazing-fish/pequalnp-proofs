import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

namespace PEqualNP.Outside.L_lib_3048

def fits {k q a m : ℕ} (N : Fin m → Fin a → Finset (Fin k))
    (D : Finset (Fin k)) (c : Fin k → Fin q) (h : Fin m) (U : Finset (Fin a)) : Prop :=
  ∃ g : Fin a → Fin q, Set.InjOn g (U : Set (Fin a)) ∧
    ∀ i ∈ U, ∀ v ∈ N h i, v ∉ D → g i ≠ c v

def blocks {k q a m : ℕ} (N : Fin m → Fin a → Finset (Fin k))
    (h : Fin m) (P : Finset (Fin k × Fin q)) : Prop :=
  P.card ≤ a * (q - a + 1) ∧
  ∃ S : Finset (Fin q), S.card = q - a + 1 ∧
    ∀ γ ∈ S, ∀ i : Fin a, ∃ v ∈ N h i, (v, γ) ∈ P

private lemma not_fits_full_of_blocks_match {k q a m : ℕ} (haq : a ≤ q)
    (N : Fin m → Fin a → Finset (Fin k))
    (D : Finset (Fin k)) (c : Fin k → Fin q)
    (h : Fin m) (P : Finset (Fin k × Fin q))
    (hblk : blocks N h P) (hmatch : ∀ z ∈ P, z.1 ∉ D ∧ c z.1 = z.2) :
    ¬ fits N D c h Finset.univ := by
  classical
  rintro ⟨g, hg_inj, hg_col⟩
  obtain ⟨_, S, hScard, hS⟩ := hblk
  have hdisj : Disjoint (Finset.univ.image g) S := by
    rw [Finset.disjoint_left]
    intro γ hγ1 hγ2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hγ1
    obtain ⟨v, hvN, hvP⟩ := hS (g i) hγ2 i
    have hm := hmatch (v, g i) hvP
    exact hg_col i (Finset.mem_univ i) v hvN hm.1 hm.2.symm
  have himg_card : (Finset.univ.image g).card = a := by
    rw [Finset.card_image_of_injOn (by simpa using hg_inj), Finset.card_univ, Fintype.card_fin]
  have hle : (Finset.univ.image g ∪ S).card ≤ q := by
    calc (Finset.univ.image g ∪ S).card
        ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = q := by simp
  rw [Finset.card_union_of_disjoint hdisj, himg_card, hScard] at hle
  omega

private lemma exists_blocking_match_of_not_fits_full {k q a m : ℕ} (haq : a ≤ q)
    (N : Fin m → Fin a → Finset (Fin k))
    (D : Finset (Fin k)) (c : Fin k → Fin q)
    (h : Fin m)
    (hproper : ∀ U : Finset (Fin a), U ≠ Finset.univ → fits N D c h U)
    (hfail : ¬ fits N D c h Finset.univ) :
    ∃ P : Finset (Fin k × Fin q), blocks N h P ∧ ∀ z ∈ P, z.1 ∉ D ∧ c z.1 = z.2 := by
  classical
  let avail : Fin a → Finset (Fin q) :=
    fun i => Finset.univ.filter (fun γ : Fin q => ∀ v ∈ N h i, v ∉ D → γ ≠ c v)
  have hnot_hall : ¬ (∀ U : Finset (Fin a), U.card ≤ (U.biUnion avail).card) := by
    intro hhall
    obtain ⟨g, hginj, hgav⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective avail).mp hhall
    apply hfail
    refine ⟨g, fun x _ y _ hxy => hginj hxy, ?_⟩
    intro i _ v hvN hvD
    exact (Finset.mem_filter.mp (hgav i)).2 v hvN hvD
  have hlt_a : ((Finset.univ : Finset (Fin a)).biUnion avail).card < a := by
    by_contra hge
    apply hnot_hall
    intro U
    by_cases hU : U = Finset.univ
    · subst hU
      have hcard : (Finset.univ : Finset (Fin a)).card = a := by simp
      omega
    · obtain ⟨g, hginj, hgcol⟩ := hproper U hU
      have hsub : U.image g ⊆ U.biUnion avail := by
        intro γ hγ
        obtain ⟨i, hiU, rfl⟩ := Finset.mem_image.mp hγ
        refine Finset.mem_biUnion.mpr ⟨i, hiU, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        exact hgcol i hiU
      calc U.card = (U.image g).card := (Finset.card_image_of_injOn (by simpa using hginj)).symm
        _ ≤ (U.biUnion avail).card := Finset.card_le_card hsub
  set compl := Finset.univ \ (Finset.univ : Finset (Fin a)).biUnion avail
  have hcompl_ge : q - a + 1 ≤ compl.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcompl_ge
  have hex_v : ∀ i : Fin a, ∀ γ : Fin q, γ ∈ S → ∃ v ∈ N h i, v ∉ D ∧ c v = γ := by
    intro i γ hγS
    have hnot_u : γ ∉ (Finset.univ : Finset (Fin a)).biUnion avail := (Finset.mem_sdiff.mp (hSsub hγS)).2
    have hnot_av : γ ∉ avail i := fun hmem =>
      hnot_u (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hmem⟩)
    simp only [avail, Finset.mem_filter, Finset.mem_univ, true_and] at hnot_av
    push Not at hnot_av
    obtain ⟨v, hvN, hvD, hceq⟩ := hnot_av
    exact ⟨v, hvN, hvD, hceq.symm⟩
  let wit : Fin a → {γ : Fin q // γ ∈ S} → Fin k :=
    fun i γ => Classical.choose (hex_v i γ.1 γ.2)
  have hwit_spec : ∀ (i : Fin a) (γ : {γ : Fin q // γ ∈ S}),
      wit i γ ∈ N h i ∧ wit i γ ∉ D ∧ c (wit i γ) = γ.1 :=
    fun i γ => Classical.choose_spec (hex_v i γ.1 γ.2)
  let P : Finset (Fin k × Fin q) :=
    ((Finset.univ : Finset (Fin a)) ×ˢ S.attach).image (fun p => (wit p.1 p.2, p.2.1))
  refine ⟨P, ⟨?_, S, hScard, ?_⟩, ?_⟩
  · calc P.card
        ≤ ((Finset.univ : Finset (Fin a)) ×ˢ S.attach).card := Finset.card_image_le
      _ = a * (q - a + 1) := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_attach, hScard]
  · intro γ hγS i
    refine ⟨wit i ⟨γ, hγS⟩, (hwit_spec i ⟨γ, hγS⟩).1, ?_⟩
    exact Finset.mem_image.mpr ⟨(i, ⟨γ, hγS⟩),
      Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_attach S ⟨γ, hγS⟩⟩, rfl⟩
  · intro z hzP
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hzP
    exact ⟨(hwit_spec p.1 p.2).2.1, (hwit_spec p.1 p.2).2.2⟩

lemma main_proof (k q a m : ℕ) (_ha3 : 3 ≤ a) (haq : a ≤ q)
    (N : Fin m → Fin a → Finset (Fin k)) :
    let d := a * (q - a + 1)
    let full := (Finset.univ : Finset (Fin a))
    ∃ B : Finset (Finset (Fin k × Fin q)), ∃ J : Finset (Fin m),
      (∀ P ∈ B, P.card ≤ d) ∧ J.card ≤ B.card ∧
      B.card ≤ (∑ j ∈ Finset.range (d + 1), Nat.choose (k * q) j) ∧
      ∀ (D : Finset (Fin k)) (c : Fin k → Fin q),
        (∀ h, ∀ U : Finset (Fin a), U ≠ full → fits N D c h U) →
        ((∀ h, fits N D c h full) ↔
          ∀ P ∈ B, ¬ (∀ z ∈ P, z.1 ∉ D ∧ c z.1 = z.2)) ∧
        ((∀ h, fits N D c h full) ↔ ∀ h ∈ J, fits N D c h full) := by
  classical
  dsimp only
  set d := a * (q - a + 1)
  set B : Finset (Finset (Fin k × Fin q)) :=
    Finset.univ.filter (fun P => ∃ h : Fin m, blocks N h P)
  let parent : {P : Finset (Fin k × Fin q) // P ∈ B} → Fin m :=
    fun P => Classical.choose (Finset.mem_filter.mp P.2).2
  have hparent_spec : ∀ P : {P : Finset (Fin k × Fin q) // P ∈ B}, blocks N (parent P) P.1 :=
    fun P => Classical.choose_spec (Finset.mem_filter.mp P.2).2
  set J : Finset (Fin m) := B.attach.image parent
  refine ⟨B, J, ?_, ?_, ?_, ?_⟩
  · intro P hP
    obtain ⟨h, hblk⟩ := (Finset.mem_filter.mp hP).2
    exact hblk.1
  · calc J.card ≤ B.attach.card := Finset.card_image_le
      _ = B.card := Finset.card_attach
  · have hBsub : B ⊆ (Finset.range (d + 1)).biUnion
        (fun j => (Finset.univ : Finset (Fin k × Fin q)).powersetCard j) := by
      intro P hP
      obtain ⟨h, hblk⟩ := (Finset.mem_filter.mp hP).2
      refine Finset.mem_biUnion.mpr ⟨P.card, Finset.mem_range.mpr (Nat.lt_succ_of_le hblk.1), ?_⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ P, rfl⟩
    calc B.card
        ≤ ((Finset.range (d + 1)).biUnion
            (fun j => (Finset.univ : Finset (Fin k × Fin q)).powersetCard j)).card :=
          Finset.card_le_card hBsub
      _ ≤ ∑ j ∈ Finset.range (d + 1),
            ((Finset.univ : Finset (Fin k × Fin q)).powersetCard j).card := Finset.card_biUnion_le
      _ = ∑ j ∈ Finset.range (d + 1), Nat.choose (k * q) j := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod,
              Fintype.card_fin, Fintype.card_fin]
  · intro D c hproper
    have hno_match_of_J : (∀ h ∈ J, fits N D c h Finset.univ) →
        ∀ P ∈ B, ¬ (∀ z ∈ P, z.1 ∉ D ∧ c z.1 = z.2) := by
      intro hJ P hPB hmatch
      have hpJ : parent ⟨P, hPB⟩ ∈ J :=
        Finset.mem_image.mpr ⟨⟨P, hPB⟩, Finset.mem_attach B ⟨P, hPB⟩, rfl⟩
      exact not_fits_full_of_blocks_match haq N D c (parent ⟨P, hPB⟩) P
        (hparent_spec ⟨P, hPB⟩) hmatch (hJ _ hpJ)
    have hall_of_no_match : (∀ P ∈ B, ¬ (∀ z ∈ P, z.1 ∉ D ∧ c z.1 = z.2)) →
        ∀ h, fits N D c h Finset.univ := by
      intro hno h
      by_contra hfail
      obtain ⟨P, hblk, hmatch⟩ :=
        exists_blocking_match_of_not_fits_full haq N D c h (hproper h) hfail
      have hPB : P ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ P, h, hblk⟩
      exact hno P hPB hmatch
    refine ⟨⟨fun hall => hno_match_of_J (fun h _ => hall h), hall_of_no_match⟩,
            ⟨fun hall h _ => hall h, fun hJ => hall_of_no_match (hno_match_of_J hJ)⟩⟩

end PEqualNP.Outside.L_lib_3048

theorem PEqualNP.Outside.L_lib_3048 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k q a m : Nat, 3 ≤ a → a ≤ q →
  ∀ N : Fin m → Fin a → Finset (Fin k),
  let d := a * (q-a+1)
  let fits := fun (D : Finset (Fin k)) (c : Fin k → Fin q)
      (h : Fin m) (U : Finset (Fin a)) =>
    ∃ g : Fin a → Fin q, Set.InjOn g (U : Set (Fin a)) ∧
      ∀ i ∈ U, ∀ v ∈ N h i, v ∉ D → g i ≠ c v
  let full := (Finset.univ : Finset (Fin a))
  ∃ B : Finset (Finset (Fin k × Fin q)), ∃ J : Finset (Fin m),
    (∀ P ∈ B, P.card ≤ d) ∧ J.card ≤ B.card ∧
    B.card ≤ (∑ j ∈ Finset.range (d+1), Nat.choose (k*q) j) ∧
    ∀ (D : Finset (Fin k)) (c : Fin k → Fin q),
      (∀ h, ∀ U : Finset (Fin a), U ≠ full → fits D c h U) →
      ((∀ h, fits D c h full) ↔
        ∀ P ∈ B, ¬ (∀ z ∈ P, z.1 ∉ D ∧ c z.1 = z.2)) ∧
      ((∀ h, fits D c h full) ↔ ∀ h ∈ J, fits D c h full)) := by
  intro k q a m ha3 haq N
  exact PEqualNP.Outside.L_lib_3048.main_proof k q a m ha3 haq N
