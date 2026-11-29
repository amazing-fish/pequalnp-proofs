import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_60343

private abbrev F2 := ZMod 2
private abbrev M4 := Fin 4 → F2

private def evalS (a : M4) : F2 :=
  a 0 + a 3 + a 0 * a 3 + a 1 * a 2

private def G0 : Finset M4 := Finset.univ.filter (fun a => evalS a = 1)

private lemma G0_card : G0.card = 10 := by decide
private lemma evalS_zero : evalS 0 = 0 := by decide

private lemma f2_eq_zero_or_one (x : F2) : x = 0 ∨ x = 1 := by
  revert x; decide

private lemma f2_add_self (x : F2) : x + x = 0 := by
  revert x; decide

private lemma f2_mul_self (x : F2) : x * x = x := by
  revert x; decide

private lemma f2_sub_eq_add (x y : F2) : x - y = x + y := by
  revert x y; decide

private lemma f2_neg_eq (x : F2) : -x = x := by
  revert x; decide

private lemma evalS_eq_one_iff_ne_zero (a : M4) : evalS a = 1 ↔ evalS a ≠ 0 := by
  rcases f2_eq_zero_or_one (evalS a) with h | h <;> simp [h]

private lemma mem_G0_ne_zero {a : M4} (ha : a ∈ G0) : a ≠ 0 := by
  intro h; subst h; simp [G0, evalS_zero] at ha

private lemma pair_sum_hits_G0 :
    ∀ x y : M4, x ≠ 0 → y ≠ 0 → x ≠ y → evalS x = 0 → evalS y = 0 → evalS (x + y) = 1 := by
  decide

private lemma hyperplane_inter_G0_le_six :
    ∀ n : M4, n ≠ 0 → (G0.filter (fun a => ∑ i : Fin 4, n i * a i = 0)).card ≤ 6 := by
  decide

private lemma cosets_hit_G0_card :
    ∀ x : M4, x ≠ 0 → evalS x = 0 →
      (Finset.univ.filter (fun a : M4 => a ∈ G0 ∨ a + x ∈ G0)).card = 14 := by
  decide

private lemma evalS_polar_add :
    ∀ a b c : M4,
      evalS (a + b + c) + evalS (a + b) + evalS (a + c) + evalS (b + c) +
        evalS a + evalS b + evalS c = 0 := by
  decide

private lemma split_quad_card (α β γ δ : F2) (h : α * β = γ * δ) :
    (Finset.univ.filter (fun x : M4 =>
      α * x 0 + β * x 1 + x 0 * x 1 + γ * x 2 + δ * x 3 + x 2 * x 3 = 1)).card = 6 := by
  revert α β γ δ h; decide

private lemma split_quad_polar (α β γ δ : F2) (x y : M4) :
    (α * (x + y) 0 + β * (x + y) 1 + (x + y) 0 * (x + y) 1 +
      γ * (x + y) 2 + δ * (x + y) 3 + (x + y) 2 * (x + y) 3) +
    (α * x 0 + β * x 1 + x 0 * x 1 + γ * x 2 + δ * x 3 + x 2 * x 3) +
    (α * y 0 + β * y 1 + y 0 * y 1 + γ * y 2 + δ * y 3 + y 2 * y 3) =
    x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2 := by
  simp only [Pi.add_apply]
  have h2 : (2 : F2) = 0 := by decide
  ring_nf
  simp [h2]

private lemma linear_pres_G0_bijective (T : M4 →ₗ[F2] M4)
    (hT : ∀ a ∈ G0, T a ∈ G0) :
    Function.Bijective T ∧ ∀ a : M4, evalS (T a) = evalS a := by
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    have hxS0 : evalS x = 0 := by
      by_contra h1
      have hxG : x ∈ G0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (evalS_eq_one_iff_ne_zero x).mpr h1⟩
      have hTxG : T x ∈ G0 := hT x hxG
      rw [hx] at hTxG
      exact mem_G0_ne_zero hTxG rfl
    have hker_eq : ∀ y : M4, T y = 0 → y = 0 ∨ y = x := by
      intro y hy
      by_contra hne
      push Not at hne
      have hyS0 : evalS y = 0 := by
        by_contra h1
        have hyG : y ∈ G0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (evalS_eq_one_iff_ne_zero y).mpr h1⟩
        have hTyG : T y ∈ G0 := hT y hyG
        rw [hy] at hTyG
        exact mem_G0_ne_zero hTyG rfl
      have hxyG : x + y ∈ G0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, pair_sum_hits_G0 x y hx0 hne.1 (Ne.symm hne.2) hxS0 hyS0⟩
      have hTxy : T (x + y) = 0 := by rw [map_add, hx, hy, add_zero]
      have hTxyG : T (x + y) ∈ G0 := hT _ hxyG
      rw [hTxy] at hTxyG
      exact mem_G0_ne_zero hTxyG rfl
    let S := Finset.univ.filter (fun a : M4 => a ∈ G0 ∨ a + x ∈ G0)
    have hScard : S.card = 14 := cosets_hit_G0_card x hx0 hxS0
    have hTS_eq : S.image T = G0.image T := by
      ext b
      simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, ha | hax, rfl⟩
        · exact ⟨a, ha, rfl⟩
        · refine ⟨a + x, hax, ?_⟩
          rw [map_add, hx, add_zero]
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a, Or.inl ha, rfl⟩
    have hfib : ∀ b ∈ S.image T, (S.filter (fun a => T a = b)).card ≤ 2 := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨a0, _, rfl⟩
      have hsub : S.filter (fun a => T a = T a0) ⊆ {a0, a0 + x} := by
        intro a ha
        have hTa : T a = T a0 := (Finset.mem_filter.mp ha).2
        have hdiff : T (a - a0) = 0 := by rw [map_sub, hTa, sub_self]
        rcases hker_eq (a - a0) hdiff with h0 | hx'
        · have ha_eq : a = a0 := sub_eq_zero.mp h0
          simp [ha_eq]
        · have ha_eq : a = a0 + x := by
            have := eq_add_of_sub_eq hx'
            rw [add_comm] at this
            exact this
          simp [ha_eq]
      exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
    have hcard_img : 7 ≤ (G0.image T).card := by
      have hsum : S.card = ∑ b ∈ S.image T, (S.filter (fun a => T a = b)).card :=
        Finset.card_eq_sum_card_image T S
      have hle : ∑ b ∈ S.image T, (S.filter (fun a => T a = b)).card ≤ ∑ _b ∈ S.image T, 2 :=
        Finset.sum_le_sum hfib
      rw [Finset.sum_const, smul_eq_mul] at hle
      rw [hTS_eq] at hle hsum
      omega
    have hnot_surj : ¬ Function.Surjective T := by
      intro hsurj
      have hbij : Function.Bijective T := ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
      exact hx0 (hbij.1 (hx.trans (map_zero T).symm))
    have hrange_ne : LinearMap.range T ≠ ⊤ := by
      intro htop
      apply hnot_surj
      intro y
      have hy : y ∈ LinearMap.range T := by rw [htop]; trivial
      exact hy
    have hex_n : ∃ n : M4, n ≠ 0 ∧ ∀ a : M4, ∑ i : Fin 4, n i * T a i = 0 := by
      have hlt_dim : Module.finrank F2 (LinearMap.range T) < Module.finrank F2 M4 :=
        Submodule.finrank_lt hrange_ne
      let L : M4 →ₗ[F2] (M4 →ₗ[F2] F2) :=
        { toFun := fun n =>
            { toFun := fun v => ∑ i : Fin 4, n i * v i
              map_add' := fun u v => by simp [mul_add, Finset.sum_add_distrib]
              map_smul' := fun c u => by simp [Finset.mul_sum, mul_left_comm] }
          map_add' := fun n1 n2 => by ext v; simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun c n => by ext v; simp [Finset.mul_sum, mul_assoc] }
      let R : M4 →ₗ[F2] (LinearMap.range T →ₗ[F2] F2) :=
        { toFun := fun n => (L n).comp (LinearMap.range T).subtype
          map_add' := fun n1 n2 => by ext ⟨v, hv⟩; simp [L, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c n => by ext ⟨v, hv⟩; simp [L, Finset.mul_sum, mul_assoc] }
      have hdim_cod : Module.finrank F2 (LinearMap.range T →ₗ[F2] F2) < Module.finrank F2 M4 := by
        rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
        exact hlt_dim
      have hnot_inj : ¬ Function.Injective R := fun hi =>
        not_le_of_gt hdim_cod (LinearMap.finrank_le_finrank_of_injective hi)
      rw [injective_iff_map_eq_zero] at hnot_inj
      push Not at hnot_inj
      rcases hnot_inj with ⟨n, hRn, hn0⟩
      refine ⟨n, hn0, fun a => ?_⟩
      have := LinearMap.congr_fun hRn ⟨T a, ⟨a, rfl⟩⟩
      simpa [R, L] using this
    rcases hex_n with ⟨n, hn0, hnT⟩
    have hsub : G0.image T ⊆ G0.filter (fun a => ∑ i : Fin 4, n i * a i = 0) := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
      exact Finset.mem_filter.mpr ⟨hT a ha, hnT a⟩
    have hle6 : (G0.image T).card ≤ 6 :=
      le_trans (Finset.card_le_card hsub) (hyperplane_inter_G0_le_six n hn0)
    omega
  have hbij : Function.Bijective T := ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  refine ⟨hbij, ?_⟩
  have hTG0_eq : G0.image T = G0 := by
    apply Finset.eq_of_subset_of_card_le
    · intro b hb
      rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
      exact hT a ha
    · rw [Finset.card_image_of_injective G0 hinj]
  intro a
  by_cases ha : evalS a = 1
  · have haG : a ∈ G0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
    have hTaG : T a ∈ G0 := hT a haG
    exact (Finset.mem_filter.mp hTaG).2.trans ha.symm
  · have ha0 : evalS a = 0 := by
      rcases f2_eq_zero_or_one (evalS a) with h | h
      · exact h
      · exact absurd h ha
    have hTa_not : T a ∉ G0 := by
      intro hmem
      rw [← hTG0_eq] at hmem
      rcases Finset.mem_image.mp hmem with ⟨a', ha', heq⟩
      have haa' : a' = a := hinj heq
      subst haa'
      exact ha (Finset.mem_filter.mp ha').2
    have hTa0 : evalS (T a) = 0 := by
      rcases f2_eq_zero_or_one (evalS (T a)) with h | h
      · exact h
      · exfalso; exact hTa_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact hTa0.trans ha0.symm

private lemma det_sum_s1_iff (H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) F2) :
    (∃ U : Finset (Fin 1), U.Nonempty ∧
      (∑ J ∈ ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
        (fun J => J.image Prod.fst = U)),
        Matrix.det (Matrix.submatrix H (fun i : ↥J => i.val) (fun j : ↥J => j.val))) ≠ 0) ↔
    evalS ![H (0, 0) (0, 0), H (0, 0) (0, 1), H (0, 1) (0, 0), H (0, 1) (0, 1)] = 1 := by
  have hU_only : ∀ U : Finset (Fin 1), U.Nonempty ↔ U = {0} := by
    intro U
    constructor
    · rintro ⟨x, hx⟩
      ext y
      have hx0 : x = 0 := Subsingleton.elim x 0
      have hy0 : y = 0 := Subsingleton.elim y 0
      subst hx0; subst hy0; simp [hx]
    · rintro rfl; exact ⟨0, Finset.mem_singleton_self 0⟩
  have hfilt : ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
      (fun J => J.image Prod.fst = ({0} : Finset (Fin 1)))) =
      {{((0 : Fin 1), (0 : Fin 2))}, {((0 : Fin 1), (1 : Fin 2))},
       {((0 : Fin 1), (0 : Fin 2)), ((0 : Fin 1), (1 : Fin 2))}} := by
    decide
  let J0 : Finset (Fin 1 × Fin 2) := {((0 : Fin 1), (0 : Fin 2))}
  let J1 : Finset (Fin 1 × Fin 2) := {((0 : Fin 1), (1 : Fin 2))}
  let J01 : Finset (Fin 1 × Fin 2) := {((0 : Fin 1), (0 : Fin 2)), ((0 : Fin 1), (1 : Fin 2))}
  have hdet0 : Matrix.det (Matrix.submatrix H (fun i : ↥J0 => i.val) (fun j : ↥J0 => j.val)) =
      H (0, 0) (0, 0) := by
    let e : ↥J0 ≃ Fin 1 :=
      { toFun := fun _ => 0
        invFun := fun _ => ⟨(0, 0), by simp [J0]⟩
        left_inv := fun ⟨x, hx⟩ => Subtype.ext (by simp [J0] at hx; exact hx.symm)
        right_inv := fun i => Subsingleton.elim _ _ }
    rw [← Matrix.det_reindex_self e]
    simp [e]
  have hdet1 : Matrix.det (Matrix.submatrix H (fun i : ↥J1 => i.val) (fun j : ↥J1 => j.val)) =
      H (0, 1) (0, 1) := by
    let e : ↥J1 ≃ Fin 1 :=
      { toFun := fun _ => 0
        invFun := fun _ => ⟨(0, 1), by simp [J1]⟩
        left_inv := fun ⟨x, hx⟩ => Subtype.ext (by simp [J1] at hx; exact hx.symm)
        right_inv := fun i => Subsingleton.elim _ _ }
    rw [← Matrix.det_reindex_self e]
    simp [e]
  have hdet01 : Matrix.det (Matrix.submatrix H (fun i : ↥J01 => i.val) (fun j : ↥J01 => j.val)) =
      H (0, 0) (0, 0) * H (0, 1) (0, 1) + H (0, 0) (0, 1) * H (0, 1) (0, 0) := by
    let e : ↥J01 ≃ Fin 2 :=
      { toFun := fun x => x.val.2
        invFun := fun i => ⟨(0, i), by fin_cases i <;> simp [J01]⟩
        left_inv := fun ⟨⟨a, b⟩, hx⟩ => Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl)
        right_inv := fun i => rfl }
    rw [← Matrix.det_reindex_self e]
    rw [Matrix.det_fin_two]
    simpa [e] using f2_sub_eq_add (H (0, 0) (0, 0) * H (0, 1) (0, 1)) (H (0, 0) (0, 1) * H (0, 1) (0, 0))
  constructor
  · rintro ⟨U, hUne, hsum⟩
    have hU : U = {0} := (hU_only U).mp hUne
    subst hU
    rw [hfilt] at hsum
    have hdisj1 : J0 ∉ ({J1, J01} : Finset (Finset (Fin 1 × Fin 2))) := by decide
    have hdisj2 : J1 ≠ J01 := by decide
    rw [Finset.sum_insert hdisj1, Finset.sum_pair hdisj2] at hsum
    rw [hdet0, hdet1, hdet01] at hsum
    have hsum' : evalS ![H (0, 0) (0, 0), H (0, 0) (0, 1), H (0, 1) (0, 0), H (0, 1) (0, 1)] ≠ 0 := by
      simpa [evalS, add_assoc] using hsum
    exact (evalS_eq_one_iff_ne_zero _).mpr hsum'
  · intro hev
    refine ⟨{0}, ⟨0, Finset.mem_singleton_self 0⟩, ?_⟩
    rw [hfilt]
    have hdisj1 : J0 ∉ ({J1, J01} : Finset (Finset (Fin 1 × Fin 2))) := by decide
    have hdisj2 : J1 ≠ J01 := by decide
    rw [Finset.sum_insert hdisj1, Finset.sum_pair hdisj2, hdet0, hdet1, hdet01]
    have hne : evalS ![H (0, 0) (0, 0), H (0, 0) (0, 1), H (0, 1) (0, 0), H (0, 1) (0, 1)] ≠ 0 :=
      (evalS_eq_one_iff_ne_zero _).mp hev
    simpa [evalS, add_assoc] using hne

private lemma evalS_zero_subspace_finrank_le_one (L : Submodule F2 M4)
    (hL : ∀ a ∈ L, evalS a = 0) : Module.finrank F2 L ≤ 1 := by
  by_contra hgt
  have h2 : 2 ≤ Module.finrank F2 L := by omega
  let b := Module.finBasis F2 L
  let x : M4 := (b ⟨0, by omega⟩).1
  let y : M4 := (b ⟨1, by omega⟩).1
  have hxL : x ∈ L := (b ⟨0, by omega⟩).2
  have hyL : y ∈ L := (b ⟨1, by omega⟩).2
  have hx0 : x ≠ 0 := fun h => b.ne_zero ⟨0, by omega⟩ (Subtype.ext h)
  have hy0 : y ≠ 0 := fun h => b.ne_zero ⟨1, by omega⟩ (Subtype.ext h)
  have hxy : x ≠ y := by
    intro h
    have hsub : b ⟨0, by omega⟩ = b ⟨1, by omega⟩ := Subtype.ext h
    have hidx := b.injective hsub
    have hval : (0 : ℕ) = 1 := congrArg Fin.val hidx
    omega
  have h1 : evalS (x + y) = 1 := pair_sum_hits_G0 x y hx0 hy0 hxy (hL x hxL) (hL y hyL)
  have h0 : evalS (x + y) = 0 := hL (x + y) (L.add_mem hxL hyL)
  rw [h0] at h1
  exact absurd h1 (by decide)

private lemma surj_evalS_card {V : Type*} [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V]
    (H : V →ₗ[F2] M4) (hsurj : Function.Surjective H) :
    (Finset.univ.filter (fun v : V => evalS (H v) = 1)).card * 16 = 10 * Fintype.card V := by
  classical
  have hfib_card : ∀ a : M4, (Finset.univ.filter (fun v : V => H v = a)).card =
      Fintype.card (LinearMap.ker H) := by
    intro a
    rcases hsurj a with ⟨v0, rfl⟩
    rw [← Finset.card_univ]
    symm
    apply Finset.card_bij (fun (x : LinearMap.ker H) _ => v0 + x.1)
    · intro x _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_add, LinearMap.mem_ker.mp x.2, add_zero]⟩
    · intro x1 _ x2 _ heq
      exact Subtype.ext (add_left_cancel heq)
    · intro v hv
      have hHv : H v = H v0 := (Finset.mem_filter.mp hv).2
      have hmem : v - v0 ∈ LinearMap.ker H := by
        rw [LinearMap.mem_ker, map_sub, hHv, sub_self]
      refine ⟨⟨v - v0, hmem⟩, Finset.mem_univ _, ?_⟩
      exact add_sub_cancel v0 v
  have htot : Fintype.card V = 16 * Fintype.card (LinearMap.ker H) := by
    have hpart : (Finset.univ : Finset V).card =
        ∑ a : M4, (Finset.univ.filter (fun v : V => H v = a)).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := H) (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl; intro a _; simp
    rw [Finset.card_univ] at hpart
    rw [hpart, Finset.sum_congr rfl (fun a _ => hfib_card a), Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hM4 : Fintype.card M4 = 16 := by decide
    rw [hM4]
  have hone : (Finset.univ.filter (fun v : V => evalS (H v) = 1)).card =
      10 * Fintype.card (LinearMap.ker H) := by
    have hpart : (Finset.univ.filter (fun v : V => evalS (H v) = 1)).card =
        ∑ a ∈ G0, ((Finset.univ.filter (fun v : V => evalS (H v) = 1)).filter (fun v => H v = a)).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := H)]
      · apply Finset.sum_congr rfl; intro a _; simp
      · intro v hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
    rw [hpart]
    have hterm : ∀ a ∈ G0,
        ((Finset.univ.filter (fun v : V => evalS (H v) = 1)).filter (fun v => H v = a)).card =
        Fintype.card (LinearMap.ker H) := by
      intro a ha
      rw [← hfib_card a]
      congr 1; ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact And.right
      · intro hv; exact ⟨by rw [hv]; exact (Finset.mem_filter.mp ha).2, hv⟩
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, G0_card, smul_eq_mul]
  rw [hone, htot]; ring

private lemma surj_H_dom_eq {V : Type*} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    [Fintype V] [DecidableEq V]
    (H H' : V →ₗ[F2] M4) (hsurj : Function.Surjective H)
    (hdom : ∀ v : V, evalS (H v) = 1 → evalS (H' v) = 1) :
    ∀ v : V, evalS (H' v) = 1 → evalS (H v) = 1 := by
  have hker_zero : ∀ v ∈ LinearMap.ker H', evalS (H v) = 0 := by
    intro v hv
    rcases f2_eq_zero_or_one (evalS (H v)) with h | h
    · exact h
    · exfalso
      have h1 := hdom v h
      rw [LinearMap.mem_ker.mp hv, evalS_zero] at h1
      exact absurd h1 (by decide)
  have hmap_le : Module.finrank F2 (Submodule.map H (LinearMap.ker H')) ≤ 1 := by
    apply evalS_zero_subspace_finrank_le_one
    rintro a ⟨v, hv, rfl⟩
    exact hker_zero v hv
  have hdimM4 : Module.finrank F2 M4 = 4 := by simp [M4]
  have hdim_kerH : Module.finrank F2 (LinearMap.ker H) + 4 = Module.finrank F2 V := by
    have hrn := LinearMap.finrank_range_add_finrank_ker H
    have hrg : LinearMap.range H = ⊤ := LinearMap.range_eq_top.mpr hsurj
    rw [hrg, finrank_top, hdimM4] at hrn
    omega
  by_cases hsurj' : Function.Surjective H'
  · let S1 := Finset.univ.filter (fun v : V => evalS (H v) = 1)
    let S2 := Finset.univ.filter (fun v : V => evalS (H' v) = 1)
    have hsub : S1 ⊆ S2 := fun v hv =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, hdom v (Finset.mem_filter.mp hv).2⟩
    have hc1 : S1.card * 16 = 10 * Fintype.card V := surj_evalS_card H hsurj
    have hc2 : S2.card * 16 = 10 * Fintype.card V := surj_evalS_card H' hsurj'
    have hcard_eq : S1.card = S2.card := by omega
    have heq : S1 = S2 := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
    intro v hv
    have hv2 : v ∈ S2 := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
    rw [← heq] at hv2
    exact (Finset.mem_filter.mp hv2).2
  · exfalso
    have hrg_ne : LinearMap.range H' ≠ ⊤ := fun h => hsurj' (LinearMap.range_eq_top.mp h)
    have hrg_lt : Module.finrank F2 (LinearMap.range H') < 4 := by
      have := Submodule.finrank_lt hrg_ne
      omega
    have hker'_ge : Module.finrank F2 V ≤ Module.finrank F2 (LinearMap.ker H') + 3 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker H'
      omega
    let Hres : LinearMap.ker H' →ₗ[F2] M4 := H.comp (LinearMap.ker H').subtype
    have hrn_res := LinearMap.finrank_range_add_finrank_ker Hres
    have hrg_res : LinearMap.range Hres = Submodule.map H (LinearMap.ker H') := by
      ext a
      simp only [LinearMap.mem_range, Submodule.mem_map, Hres, LinearMap.comp_apply,
        Submodule.coe_subtype, Subtype.exists]
      constructor <;> rintro ⟨y, hy, rfl⟩ <;> exact ⟨y, hy, rfl⟩
    have hker_res_le : Module.finrank F2 (LinearMap.ker Hres) ≤
        Module.finrank F2 ((LinearMap.ker H ⊓ LinearMap.ker H' : Submodule F2 V)) := by
      let emb : LinearMap.ker Hres →ₗ[F2] (LinearMap.ker H ⊓ LinearMap.ker H' : Submodule F2 V) :=
        { toFun := fun x => ⟨x.1.1, LinearMap.mem_ker.mp x.2, x.1.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hinj : Function.Injective emb := fun x y h =>
        Subtype.ext (Subtype.ext (congrArg (Subtype.val : (LinearMap.ker H ⊓ LinearMap.ker H' : Submodule F2 V) → V) h))
      exact LinearMap.finrank_le_finrank_of_injective hinj
    rw [hrg_res] at hrn_res
    have hinf_ge : Module.finrank F2 (LinearMap.ker H) ≤
        Module.finrank F2 ((LinearMap.ker H ⊓ LinearMap.ker H' : Submodule F2 V)) := by
      omega
    have hker_sub : LinearMap.ker H ≤ LinearMap.ker H' := by
      have heq_inf : (LinearMap.ker H ⊓ LinearMap.ker H' : Submodule F2 V) = LinearMap.ker H :=
        Submodule.eq_of_le_of_finrank_le inf_le_left hinf_ge
      intro v hv
      have : v ∈ (LinearMap.ker H ⊓ LinearMap.ker H' : Submodule F2 V) := heq_inf.symm ▸ hv
      exact this.2
    let T : M4 →ₗ[F2] M4 :=
      { toFun := fun a => H' (Classical.choose (hsurj a))
        map_add' := fun a b => by
          have ha := Classical.choose_spec (hsurj a)
          have hb := Classical.choose_spec (hsurj b)
          have hab := Classical.choose_spec (hsurj (a + b))
          have hdiff : Classical.choose (hsurj (a + b)) -
              (Classical.choose (hsurj a) + Classical.choose (hsurj b)) ∈ LinearMap.ker H := by
            rw [LinearMap.mem_ker, map_sub, map_add, ha, hb, hab, sub_self]
          have h0 := LinearMap.mem_ker.mp (hker_sub hdiff)
          rw [map_sub, map_add, sub_eq_zero] at h0
          exact h0
        map_smul' := fun r a => by
          rcases f2_eq_zero_or_one r with rfl | rfl
          · simp only [zero_smul, RingHom.id_apply]
            have h0 := Classical.choose_spec (hsurj 0)
            exact LinearMap.mem_ker.mp (hker_sub (LinearMap.mem_ker.mpr h0))
          · simp }
    have hTH : ∀ v : V, T (H v) = H' v := by
      intro v
      dsimp only [T]
      have hspec := Classical.choose_spec (hsurj (H v))
      have hdiff : Classical.choose (hsurj (H v)) - v ∈ LinearMap.ker H := by
        rw [LinearMap.mem_ker, map_sub, hspec, sub_self]
      have h0 := LinearMap.mem_ker.mp (hker_sub hdiff)
      rw [map_sub, sub_eq_zero] at h0
      exact h0
    have hT_G0 : ∀ a ∈ G0, T a ∈ G0 := by
      intro a ha
      rcases hsurj a with ⟨v, rfl⟩
      rw [hTH v]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdom v (Finset.mem_filter.mp ha).2⟩
    have hTbij := (linear_pres_G0_bijective T hT_G0).1
    apply hsurj'
    intro y
    rcases hTbij.2 y with ⟨a, rfl⟩
    rcases hsurj a with ⟨v, rfl⟩
    exact ⟨v, (hTH v).symm⟩

private def mkH_linear {K : Type*} [Field K] [Algebra F2 K]
    (u : Fin 2 → K) (f : Fin 2 → K →ₗ[F2] F2) :
    K →ₗ[F2] M4 :=
  { toFun := fun w => ![f 0 (w * u 0), f 0 (w * u 1), f 1 (w * u 0), f 1 (w * u 1)]
    map_add' := fun x y => by
      ext i; fin_cases i <;> simp [add_mul, map_add]
    map_smul' := fun r x => by
      rcases f2_eq_zero_or_one r with rfl | rfl <;> ext i <;> fin_cases i <;> simp }

private lemma exists_disjoint_mul {K : Type*} [Field K] [DecidableEq K] [Algebra F2 K]
    [FiniteDimensional F2 K] (V : Submodule F2 K)
    (hdim : 2 * Module.finrank F2 V + 4 ≤ Module.finrank F2 K) :
    ∃ u : K, u ≠ 0 ∧ u ≠ 1 ∧ Disjoint V (Submodule.map (LinearMap.mulLeft F2 u) V) := by
  classical
  haveI : Finite K := Module.finite_of_finite F2
  haveI : Fintype K := Fintype.ofFinite K
  let Vfin : Finset K := Finset.univ.filter (fun x => x ∈ V)
  have hVcard : Vfin.card = 2 ^ Module.finrank F2 V := by
    have hbij : Vfin.card = Fintype.card V := by
      rw [← Finset.card_univ]
      symm
      apply Finset.card_bij (fun (x : V) _ => x.1)
      · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩
      · intro x1 _ x2 _ h; exact Subtype.ext h
      · intro x hx; exact ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩
    rw [hbij, Module.card_eq_pow_finrank (K := F2) (V := V)]
    have hF2 : Fintype.card F2 = 2 := by decide
    rw [hF2]
  have hKcard : Fintype.card K = 2 ^ Module.finrank F2 K := by
    rw [Module.card_eq_pow_finrank (K := F2) (V := K)]
    have hF2 : Fintype.card F2 = 2 := by decide
    rw [hF2]
  let B : Finset K := ({0, 1} : Finset K) ∪ (Vfin ×ˢ Vfin).image (fun p => p.1 * p.2⁻¹)
  have hBcard : B.card < Fintype.card K := by
    have h1 : B.card ≤ 2 + Vfin.card * Vfin.card :=
      le_trans (Finset.card_union_le _ _)
        (Nat.add_le_add Finset.card_le_two
          (le_trans Finset.card_image_le (by simp)))
    rw [hVcard, ← pow_add, show Module.finrank F2 V + Module.finrank F2 V = 2 * Module.finrank F2 V by omega] at h1
    have hpow : 2 ^ (2 * Module.finrank F2 V + 4) = 16 * 2 ^ (2 * Module.finrank F2 V) := by
      rw [pow_add]; norm_num; ring
    have hle_k : 2 ^ (2 * Module.finrank F2 V + 4) ≤ 2 ^ Module.finrank F2 K :=
      Nat.pow_le_pow_right (by omega) hdim
    have hpos : 1 ≤ 2 ^ (2 * Module.finrank F2 V) := Nat.one_le_two_pow
    rw [hKcard]
    omega
  have hne : B ≠ Finset.univ := fun h => by rw [h, Finset.card_univ] at hBcard; exact lt_irrefl _ hBcard
  have hex : ∃ u : K, u ∉ B := by
    by_contra hall
    push Not at hall
    apply hne
    ext u; simp [hall u]
  rcases hex with ⟨u, huB⟩
  have hu0 : u ≠ 0 := fun h => huB (Finset.mem_union_left _ (by simp [h]))
  have hu1 : u ≠ 1 := fun h => huB (Finset.mem_union_left _ (by simp [h]))
  refine ⟨u, hu0, hu1, ?_⟩
  rw [Submodule.disjoint_def]
  intro x hxV hxU
  rcases Submodule.mem_map.mp hxU with ⟨y, hyV, hxy⟩
  dsimp only [LinearMap.mulLeft_apply] at hxy
  by_contra hx0
  have hy0 : y ≠ 0 := fun h => by rw [h, mul_zero] at hxy; exact hx0 hxy.symm
  have hu_eq : u = x * y⁻¹ := by
    rw [← hxy, mul_assoc, mul_inv_cancel₀ hy0, mul_one]
  apply huB
  apply Finset.mem_union_right
  exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxV⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyV⟩⟩,
    hu_eq.symm⟩

private lemma linIndep_four_surj {K : Type*} [Field K] [Algebra F2 K] [FiniteDimensional F2 K]
    (α : Fin 4 → (K →ₗ[F2] F2)) (hli : LinearIndependent F2 α) :
    Function.Surjective (LinearMap.pi α : K →ₗ[F2] M4) := by
  by_contra hnsurj
  have hrg_ne : LinearMap.range (LinearMap.pi α) ≠ ⊤ :=
    fun h => hnsurj (LinearMap.range_eq_top.mp h)
  have hlt_dim : Module.finrank F2 (LinearMap.range (LinearMap.pi α)) < Module.finrank F2 M4 :=
    Submodule.finrank_lt hrg_ne
  let L : M4 →ₗ[F2] (M4 →ₗ[F2] F2) :=
    { toFun := fun n =>
        { toFun := fun v => ∑ i : Fin 4, n i * v i
          map_add' := fun u v => by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c u => by simp [Finset.mul_sum, mul_left_comm] }
      map_add' := fun n1 n2 => by ext v; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c n => by ext v; simp [Finset.mul_sum, mul_assoc] }
  let R : M4 →ₗ[F2] (LinearMap.range (LinearMap.pi α) →ₗ[F2] F2) :=
    { toFun := fun n => (L n).comp (LinearMap.range (LinearMap.pi α)).subtype
      map_add' := fun n1 n2 => by ext ⟨v, hv⟩; simp [L, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c n => by ext ⟨v, hv⟩; simp [L, Finset.mul_sum, mul_assoc] }
  have hdim_cod : Module.finrank F2 (LinearMap.range (LinearMap.pi α) →ₗ[F2] F2) < Module.finrank F2 M4 := by
    rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
    exact hlt_dim
  have hnot_inj : ¬ Function.Injective R := fun hi =>
    not_le_of_gt hdim_cod (LinearMap.finrank_le_finrank_of_injective hi)
  rw [injective_iff_map_eq_zero] at hnot_inj
  push Not at hnot_inj
  rcases hnot_inj with ⟨n, hRn, hn0⟩
  have hsum0 : ∑ i : Fin 4, n i • α i = 0 := by
    ext w
    have h := LinearMap.congr_fun hRn ⟨LinearMap.pi α w, ⟨w, rfl⟩⟩
    simpa [R, L, LinearMap.sum_apply] using h
  have hall0 : ∀ i : Fin 4, n i = 0 := fun i =>
    (Fintype.linearIndependent_iff.mp hli) n hsum0 i
  exact hn0 (funext hall0)

private lemma extend_to_surj_mkH {K : Type*} [Field K] [DecidableEq K] [Algebra F2 K]
    [FiniteDimensional F2 K] (V : Submodule F2 K)
    (hdim : 2 * Module.finrank F2 V + 4 ≤ Module.finrank F2 K)
    (HV : V →ₗ[F2] M4) :
    ∃ (u : Fin 2 → K) (f : Fin 2 → K →ₗ[F2] F2),
      Function.Surjective (mkH_linear u f) ∧ ∀ w : V, mkH_linear u f w.1 = HV w := by
  classical
  haveI : Finite K := Module.finite_of_finite F2
  haveI : Fintype K := Fintype.ofFinite K
  have hchar2K : ∀ x : K, -x = x := fun x => by
    have h2 : (2 : K) = 0 := by
      calc (2 : K) = algebraMap F2 K (2 : F2) := (map_ofNat (algebraMap F2 K) 2).symm
        _ = algebraMap F2 K 0 := by rw [(by decide : (2 : F2) = 0)]
        _ = 0 := map_zero _
    have hx2 : x + x = 0 := by
      calc x + x = (2 : K) * x := by ring
        _ = 0 * x := by rw [h2]
        _ = 0 := zero_mul x
    exact (eq_neg_of_add_eq_zero_left hx2).symm
  rcases exists_disjoint_mul V hdim with ⟨u1, hu1_0, hu1_1, hdisj⟩
  let u : Fin 2 → K := ![1, u1]
  let mulU : K →ₗ[F2] K := LinearMap.mulLeft F2 u1
  let V1 : Submodule F2 K := Submodule.map mulU V
  let U : Submodule F2 K := V ⊔ V1
  have hmulU_inj : Function.Injective mulU := fun x y h => mul_left_cancel₀ hu1_0 h
  let φ : (V × V) →ₗ[F2] U :=
    { toFun := fun p => ⟨p.1.1 + u1 * p.2.1,
        Submodule.add_mem _ (Submodule.mem_sup_left p.1.2)
          (Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨p.2.1, p.2.2, rfl⟩))⟩
      map_add' := fun p q => Subtype.ext (by simp [mul_add]; abel)
      map_smul' := fun r p => Subtype.ext (by simp [mul_smul_comm]) }
  have hφ_bij : Function.Bijective φ := by
    constructor
    · rw [injective_iff_map_eq_zero]
      rintro ⟨v0, v1⟩ h0
      have heq : v0.1 + u1 * v1.1 = 0 := congrArg Subtype.val h0
      have hv0_eq : v0.1 = u1 * v1.1 := by
        have h1 : v0.1 = -(u1 * v1.1) := eq_neg_of_add_eq_zero_left heq
        rw [hchar2K] at h1
        exact h1
      have hv0_in : v0.1 ∈ V1 := Submodule.mem_map.mpr ⟨v1.1, v1.2, hv0_eq.symm⟩
      have hv0_0 : v0.1 = 0 := Submodule.disjoint_def.mp hdisj v0.1 v0.2 hv0_in
      have hv1_0 : v1.1 = 0 := by
        rw [hv0_0] at hv0_eq
        exact (mul_eq_zero.mp hv0_eq.symm).resolve_left hu1_0
      exact Prod.ext (Subtype.ext hv0_0) (Subtype.ext hv1_0)
    · rintro ⟨x, hx⟩
      rcases Submodule.mem_sup.mp hx with ⟨v0, hv0, y, hy, rfl⟩
      rcases Submodule.mem_map.mp hy with ⟨v1, hv1, rfl⟩
      exact ⟨(⟨v0, hv0⟩, ⟨v1, hv1⟩), rfl⟩
  let eU : (V × V) ≃ₗ[F2] U := LinearEquiv.ofBijective φ hφ_bij
  rcases Submodule.exists_isCompl U with ⟨C, hUC⟩
  haveI : Finite (C →ₗ[F2] F2) := Module.finite_of_finite F2
  haveI : Fintype (C →ₗ[F2] F2) := Fintype.ofFinite (C →ₗ[F2] F2)
  let projU : K →ₗ[F2] U := Submodule.linearProjOfIsCompl U C hUC
  let projC : K →ₗ[F2] C := Submodule.linearProjOfIsCompl C U hUC.symm
  let f0_U : U →ₗ[F2] F2 :=
    { toFun := fun x => HV (eU.symm x).1 0 + HV (eU.symm x).2 1
      map_add' := fun x y => by simp [map_add]; ring
      map_smul' := fun r x => by rcases f2_eq_zero_or_one r with rfl | rfl <;> simp }
  let f1_U : U →ₗ[F2] F2 :=
    { toFun := fun x => HV (eU.symm x).1 2 + HV (eU.symm x).2 3
      map_add' := fun x y => by simp [map_add]; ring
      map_smul' := fun r x => by rcases f2_eq_zero_or_one r with rfl | rfl <;> simp }
  let f0_init : K →ₗ[F2] F2 := f0_U.comp projU
  let f1_init : K →ₗ[F2] F2 := f1_U.comp projU
  have heU_left : ∀ w : V, eU.symm ⟨w.1, Submodule.mem_sup_left w.2⟩ = (w, 0) := fun w =>
    eU.injective (by simp [eU, φ])
  have heU_right : ∀ w : V, eU.symm ⟨u1 * w.1, Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨w.1, w.2, rfl⟩)⟩ = (0, w) := fun w =>
    eU.injective (by simp [eU, φ])
  have hf_agree : ∀ (g0 g1 : C →ₗ[F2] F2) (w : V),
      mkH_linear u ![f0_init + g0.comp projC, f1_init + g1.comp projC] w.1 = HV w := by
    intro g0 g1 w
    have hwU : w.1 ∈ U := Submodule.mem_sup_left w.2
    have hwuU : w.1 * u1 ∈ U := by
      rw [mul_comm]; exact Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨w.1, w.2, rfl⟩)
    have hpU_w : projU w.1 = ⟨w.1, hwU⟩ := Submodule.linearProjOfIsCompl_apply_left hUC ⟨w.1, hwU⟩
    have hpC_w : projC w.1 = 0 := Submodule.linearProjOfIsCompl_apply_right hUC.symm ⟨w.1, hwU⟩
    have hpU_wu : projU (w.1 * u1) = ⟨w.1 * u1, hwuU⟩ :=
      Submodule.linearProjOfIsCompl_apply_left hUC ⟨w.1 * u1, hwuU⟩
    have hpC_wu : projC (w.1 * u1) = 0 :=
      Submodule.linearProjOfIsCompl_apply_right hUC.symm ⟨w.1 * u1, hwuU⟩
    have hmul_comm : (⟨w.1 * u1, hwuU⟩ : U) = ⟨u1 * w.1, Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨w.1, w.2, rfl⟩)⟩ :=
      Subtype.ext (mul_comm w.1 u1)
    ext i
    fin_cases i
    · simp [mkH_linear, u, f0_init, hpU_w, hpC_w, f0_U, heU_left]
    · simp [mkH_linear, u, f0_init, hpU_wu, hpC_wu, f0_U, hmul_comm, heU_right]
    · simp [mkH_linear, u, f1_init, hpU_w, hpC_w, f1_U, heU_left]
    · simp [mkH_linear, u, f1_init, hpU_wu, hpC_wu, f1_U, hmul_comm, heU_right]
  have hdimU : Module.finrank F2 U = 2 * Module.finrank F2 V := by
    rw [← eU.finrank_eq, Module.finrank_prod]; omega
  have hdimC : 4 ≤ Module.finrank F2 C := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hUC
    omega
  have hcardC_dual : 16 ≤ Fintype.card (C →ₗ[F2] F2) := by
    rw [Module.card_eq_pow_finrank (K := F2) (V := C →ₗ[F2] F2), Module.finrank_linearMap,
      Module.finrank_self, mul_one]
    have hF2 : Fintype.card F2 = 2 := by decide
    rw [hF2]
    exact le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by omega) hdimC)
  let liftC : (C →ₗ[F2] F2) →ₗ[F2] (K →ₗ[F2] F2) :=
    { toFun := fun g => g.comp projC
      map_add' := fun g1 g2 => by ext x; simp
      map_smul' := fun r g => by ext x; simp }
  have hliftC_inj : Function.Injective liftC := by
    intro g1 g2 heq
    ext ⟨x, hx⟩
    have h := LinearMap.congr_fun heq x
    have hp : projC x = ⟨x, hx⟩ := Submodule.linearProjOfIsCompl_apply_left hUC.symm ⟨x, hx⟩
    simpa [liftC, hp] using h
  let Φ : (K →ₗ[F2] F2) →ₗ[F2] (K →ₗ[F2] F2) :=
    { toFun := fun g =>
        { toFun := fun w => g (w * u1)
          map_add' := fun x y => by simp [add_mul, map_add]
          map_smul' := fun r x => by rcases f2_eq_zero_or_one r with rfl | rfl <;> simp }
      map_add' := fun g1 g2 => by ext w; simp
      map_smul' := fun r g => by ext w; simp }
  let Φinv : (K →ₗ[F2] F2) →ₗ[F2] (K →ₗ[F2] F2) :=
    { toFun := fun g =>
        { toFun := fun w => g (w * u1⁻¹)
          map_add' := fun x y => by simp [add_mul, map_add]
          map_smul' := fun r x => by rcases f2_eq_zero_or_one r with rfl | rfl <;> simp }
      map_add' := fun g1 g2 => by ext w; simp
      map_smul' := fun r g => by ext w; simp }
  have hΦ_inv : ∀ g, Φinv (Φ g) = g := fun g => by
    ext w; simp [Φ, Φinv, mul_assoc, inv_mul_cancel₀ hu1_0]
  have h1u1_ne : (1 : K) + u1 ≠ 0 := by
    intro h0
    have : u1 = 1 := by
      have := eq_neg_of_add_eq_zero_right h0
      rw [hchar2K] at this
      exact this
    exact hu1_1 this
  let idΦinv : (K →ₗ[F2] F2) →ₗ[F2] (K →ₗ[F2] F2) :=
    { toFun := fun g =>
        { toFun := fun w => g (w * (1 + u1)⁻¹)
          map_add' := fun x y => by simp [add_mul, map_add]
          map_smul' := fun r x => by rcases f2_eq_zero_or_one r with rfl | rfl <;> simp }
      map_add' := fun g1 g2 => by ext w; simp
      map_smul' := fun r g => by ext w; simp }
  have hidΦ_inv : ∀ g, idΦinv (g + Φ g) = g := fun g => by
    ext w
    simp only [idΦinv, Φ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [← map_add]
    congr 1
    calc w * (1 + u1)⁻¹ + w * (1 + u1)⁻¹ * u1
        = w * ((1 + u1)⁻¹ * (1 + u1)) := by ring
      _ = w * 1 := by rw [inv_mul_cancel₀ h1u1_ne]
      _ = w := mul_one w
  have hex_g0 : ∃ g0 : C →ₗ[F2] F2, f0_init + liftC g0 ≠ 0 := by
    let img0 := (Finset.univ : Finset (C →ₗ[F2] F2)).image (fun g => f0_init + liftC g)
    have hcard0 : img0.card = Fintype.card (C →ₗ[F2] F2) := by
      rw [Finset.card_image_of_injective _ (fun a b h => hliftC_inj (add_left_cancel h)), Finset.card_univ]
    have hgt1 : 1 < img0.card := by omega
    rcases Finset.exists_mem_ne hgt1 (0 : K →ₗ[F2] F2) with ⟨y, hy, hy0⟩
    rcases Finset.mem_image.mp hy with ⟨g0, _, rfl⟩
    exact ⟨g0, hy0⟩
  rcases hex_g0 with ⟨g0, hx0_ne⟩
  let x0 : K →ₗ[F2] F2 := f0_init + liftC g0
  have hx0_ne' : x0 ≠ 0 := hx0_ne
  let S0 : Finset (K →ₗ[F2] F2) := {0, x0, Φ x0, x0 + Φ x0}
  let Bad : Finset (K →ₗ[F2] F2) := S0 ∪ S0.image Φinv ∪ S0.image idΦinv
  have hS0_le : S0.card ≤ 4 := by
    calc S0.card ≤ ({x0, Φ x0, x0 + Φ x0} : Finset _).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({Φ x0, x0 + Φ x0} : Finset _).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ 2 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right Finset.card_le_two 1) 1
      _ = 4 := rfl
  have hBad_le : Bad.card ≤ 12 := by
    calc Bad.card ≤ (S0 ∪ S0.image Φinv).card + (S0.image idΦinv).card := Finset.card_union_le _ _
      _ ≤ (S0.card + (S0.image Φinv).card) + (S0.image idΦinv).card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ (S0.card + S0.card) + S0.card :=
            Nat.add_le_add (Nat.add_le_add_left Finset.card_image_le _) Finset.card_image_le
      _ ≤ 12 := by omega
  let img1 := (Finset.univ : Finset (C →ₗ[F2] F2)).image (fun g => f1_init + liftC g)
  have hcard1 : img1.card = Fintype.card (C →ₗ[F2] F2) := by
    rw [Finset.card_image_of_injective _ (fun a b h => hliftC_inj (add_left_cancel h)), Finset.card_univ]
  have hnot_sub : ¬ img1 ⊆ Bad := fun h => by
    have := Finset.card_le_card h
    omega
  rcases Finset.not_subset.mp hnot_sub with ⟨y1, hy1, hy1_not⟩
  rcases Finset.mem_image.mp hy1 with ⟨g1, _, rfl⟩
  let x1 : K →ₗ[F2] F2 := f1_init + liftC g1
  have hx1_not_Bad : x1 ∉ Bad := hy1_not
  let α : Fin 4 → (K →ₗ[F2] F2) := ![x0, Φ x0, x1, Φ x1]
  have hli : LinearIndependent F2 α := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • x0 + c 1 • Φ x0 + c 2 • x1 + c 3 • Φ x1 = 0 := by
      simpa [Fin.sum_univ_four, α, add_assoc] using hc
    have hmem_S0 : c 0 • x0 + c 1 • Φ x0 ∈ S0 := by
      rcases f2_eq_zero_or_one (c 0) with h0 | h0 <;>
      rcases f2_eq_zero_or_one (c 1) with h1 | h1 <;>
      simp [S0, h0, h1]
    have hneg_lin : ∀ g : K →ₗ[F2] F2, -g = g := fun g => by
      ext w; simp [f2_neg_eq]
    rcases f2_eq_zero_or_one (c 2) with hc2 | hc2 <;>
    rcases f2_eq_zero_or_one (c 3) with hc3 | hc3
    · simp only [hc2, hc3, zero_smul, add_zero] at hsum
      have hc01 : c 0 = 0 ∧ c 1 = 0 := by
        rcases f2_eq_zero_or_one (c 0) with h0 | h0 <;>
        rcases f2_eq_zero_or_one (c 1) with h1 | h1
        · exact ⟨h0, h1⟩
        · simp only [h0, h1, zero_smul, one_smul, zero_add] at hsum
          exfalso; exact hx0_ne' (by rw [← hΦ_inv x0, hsum, map_zero])
        · simp only [h0, h1, zero_smul, one_smul, add_zero] at hsum
          exact absurd hsum hx0_ne'
        · simp only [h0, h1, one_smul] at hsum
          exfalso; exact hx0_ne' (by rw [← hidΦ_inv x0, hsum, map_zero])
      intro i; fin_cases i
      · exact hc01.1
      · exact hc01.2
      · exact hc2
      · exact hc3
    · exfalso
      simp only [hc2, hc3, zero_smul, one_smul, add_zero] at hsum
      have hΦx1 : Φ x1 = c 0 • x0 + c 1 • Φ x0 := by
        have := eq_neg_of_add_eq_zero_right hsum
        rw [hneg_lin] at this; exact this
      apply hx1_not_Bad
      apply Finset.mem_union_left; apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨Φ x1, hΦx1 ▸ hmem_S0, hΦ_inv x1⟩
    · exfalso
      simp only [hc2, hc3, zero_smul, one_smul, add_zero] at hsum
      have hx1_eq : x1 = c 0 • x0 + c 1 • Φ x0 := by
        have := eq_neg_of_add_eq_zero_right hsum
        rw [hneg_lin] at this; exact this
      apply hx1_not_Bad
      apply Finset.mem_union_left; apply Finset.mem_union_left
      exact hx1_eq ▸ hmem_S0
    · exfalso
      simp only [hc2, hc3, one_smul] at hsum
      have hsum' : (c 0 • x0 + c 1 • Φ x0) + (x1 + Φ x1) = 0 := by
        simpa [add_assoc] using hsum
      have hid : x1 + Φ x1 = c 0 • x0 + c 1 • Φ x0 := by
        have := eq_neg_of_add_eq_zero_right hsum'
        rw [hneg_lin] at this; exact this
      apply hx1_not_Bad
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨x1 + Φ x1, hid ▸ hmem_S0, hidΦ_inv x1⟩
  refine ⟨u, ![x0, x1], ?_, ?_⟩
  · have hpi : mkH_linear u ![x0, x1] = LinearMap.pi α := by
      ext w i; fin_cases i <;> simp [mkH_linear, α, u, Φ]
    rw [hpi]
    exact linIndep_four_surj α hli
  · exact hf_agree g0 g1

private def polarS (a b : M4) : F2 :=
  evalS (a + b) + evalS a + evalS b

private lemma polarS_add_left (a b c : M4) : polarS (a + b) c = polarS a c + polarS b c := by
  revert a b c; decide

private lemma polarS_add_right (a b c : M4) : polarS a (b + c) = polarS a b + polarS a c := by
  revert a b c; decide

private lemma polarS_comm (a b : M4) : polarS a b = polarS b a := by
  revert a b; decide

private lemma polarS_self (a : M4) : polarS a a = 0 := by
  revert a; decide

private lemma polarS_zero_left (a : M4) : polarS 0 a = 0 := by
  revert a; decide

private lemma polarS_zero_right (a : M4) : polarS a 0 = 0 := by
  revert a; decide

private lemma evalS_add (a b : M4) : evalS (a + b) = evalS a + evalS b + polarS a b := by
  revert a b; decide

private lemma evalS_period_zero :
    ∀ a : M4, (∀ x : M4, evalS (x + a) = evalS x) → a = 0 := by
  decide

private lemma hyperplane_G0_ne_five :
    ∀ c : M4, c ≠ 0 →
      (Finset.univ.filter (fun a : M4 => (∑ i : Fin 4, c i * a i) = 0 ∧ evalS a = 1)).card ≠ 5 := by
  decide

private lemma singular_perp_props :
    ∀ v0 : M4, v0 ≠ 0 → evalS v0 = 0 →
      (Finset.univ.filter (fun x : M4 => polarS v0 x = 0)).card = 8 ∧
      (Finset.univ.filter (fun x : M4 => polarS v0 x = 0 ∧ evalS x = 1)).card = 6 ∧
      (Finset.univ.filter (fun x : M4 => polarS v0 x = 0 ∧
        ∀ y : M4, polarS v0 y = 0 → polarS x y = 0)).card = 2 := by
  decide

private lemma exists_sing_orth_nonsing :
    ∀ x1 : M4, evalS x1 = 1 →
      ∃ v0 : M4, v0 ≠ 0 ∧ evalS v0 = 0 ∧ polarS v0 x1 = 0 := by
  decide

private lemma exists_sing_orth_aniso_plane :
    ∀ x1 x2 : M4, evalS x1 = 1 → evalS x2 = 1 → evalS (x1 + x2) = 1 →
      ∃ v0 : M4, v0 ≠ 0 ∧ evalS v0 = 0 ∧ polarS v0 x1 = 0 ∧ polarS v0 x2 = 0 := by
  decide

private lemma card_f2_module {V : Type*} [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V] [Fintype V] :
    Fintype.card V = 2 ^ Module.finrank F2 V := by
  have h := Module.card_eq_pow_finrank (K := F2) (V := V)
  simpa [F2] using h

private lemma nat_card_f2_module {V : Type*} [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V] :
    Nat.card V = 2 ^ Module.finrank F2 V := by
  haveI : Finite V := Module.finite_of_finite F2
  haveI : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  exact card_f2_module

private lemma fiber_evalS_card {V : Type*} [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V] [Fintype V] [DecidableEq V]
    (L : V →ₗ[F2] M4) :
    (Finset.univ.filter (fun v : V => evalS (L v) = 1)).card *
        Fintype.card (LinearMap.range L) =
      (Finset.univ.filter (fun a : LinearMap.range L => evalS a.1 = 1)).card *
        Fintype.card V := by
  classical
  let R := LinearMap.range L
  have hfib : ∀ a : R, (Finset.univ.filter (fun v : V => L v = a.1)).card =
      Fintype.card (LinearMap.ker L) := by
    intro a
    rcases a.2 with ⟨v0, hv0⟩
    rw [← Finset.card_univ]
    symm
    apply Finset.card_bij (fun (x : LinearMap.ker L) _ => v0 + x.1)
    · intro x _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_add, hv0, LinearMap.mem_ker.mp x.2, add_zero]⟩
    · intro x1 _ x2 _ heq
      exact Subtype.ext (add_left_cancel heq)
    · intro v hv
      have hLv : L v = a.1 := (Finset.mem_filter.mp hv).2
      have hmem : v - v0 ∈ LinearMap.ker L := by
        rw [LinearMap.mem_ker, map_sub, hLv, hv0, sub_self]
      refine ⟨⟨v - v0, hmem⟩, Finset.mem_univ _, add_sub_cancel v0 v⟩
  have htot : Fintype.card V = Fintype.card R * Fintype.card (LinearMap.ker L) := by
    have hpart : (Finset.univ : Finset V).card =
        ∑ a : R, (Finset.univ.filter (fun v : V => L v = a.1)).card := by
      let g : V → R := fun v => ⟨L v, LinearMap.mem_range_self L v⟩
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := g) (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext v; simp [g, Subtype.ext_iff]
    rw [Finset.card_univ] at hpart
    rw [hpart, Finset.sum_congr rfl (fun a _ => hfib a), Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hone : (Finset.univ.filter (fun v : V => evalS (L v) = 1)).card =
      (Finset.univ.filter (fun a : R => evalS a.1 = 1)).card * Fintype.card (LinearMap.ker L) := by
    let g : V → R := fun v => ⟨L v, LinearMap.mem_range_self L v⟩
    have hpart : (Finset.univ.filter (fun v : V => evalS (L v) = 1)).card =
        ∑ a ∈ Finset.univ.filter (fun a : R => evalS a.1 = 1),
          ((Finset.univ.filter (fun v : V => evalS (L v) = 1)).filter (fun v => g v = a)).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := g)]
      · apply Finset.sum_congr rfl; intro a _; simp
      · intro v hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
    rw [hpart]
    have hterm : ∀ a ∈ Finset.univ.filter (fun a : R => evalS a.1 = 1),
        ((Finset.univ.filter (fun v : V => evalS (L v) = 1)).filter (fun v => g v = a)).card =
        Fintype.card (LinearMap.ker L) := by
      intro a ha
      rw [← hfib a]
      congr 1; ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, Subtype.ext_iff]
      constructor
      · exact And.right
      · intro hv; exact ⟨by rw [hv]; exact (Finset.mem_filter.mp ha).2, hv⟩
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  rw [hone, htot]; ring

private lemma surj_of_evalS_card {V : Type*} [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V] [Fintype V] [DecidableEq V]
    (L : V →ₗ[F2] M4)
    (hcard : 8 * (Finset.univ.filter (fun v : V => evalS (L v) = 1)).card = 5 * Fintype.card V) :
    Function.Surjective L := by
  classical
  let R := LinearMap.range L
  have hfib := fiber_evalS_card L
  have hVpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨0⟩
  have hRcard_eq : 8 * (Finset.univ.filter (fun a : R => evalS a.1 = 1)).card = 5 * Fintype.card R := by
    have h1 : 8 * ((Finset.univ.filter (fun a : R => evalS a.1 = 1)).card * Fintype.card V) =
        5 * Fintype.card R * Fintype.card V := by
      calc 8 * ((Finset.univ.filter (fun a : R => evalS a.1 = 1)).card * Fintype.card V)
          = 8 * ((Finset.univ.filter (fun v : V => evalS (L v) = 1)).card * Fintype.card R) := by
            rw [hfib]
        _ = (8 * (Finset.univ.filter (fun v : V => evalS (L v) = 1)).card) * Fintype.card R := by ring
        _ = (5 * Fintype.card V) * Fintype.card R := by rw [hcard]
        _ = 5 * Fintype.card R * Fintype.card V := by ring
    exact Nat.eq_of_mul_eq_mul_right hVpos (by linarith)
  have hRcard : Fintype.card R = 2 ^ Module.finrank F2 R := card_f2_module
  have hRle : Module.finrank F2 R ≤ 4 := by
    have h1 := Submodule.finrank_le R
    have hM4 : Module.finrank F2 M4 = 4 := by simp [M4]
    omega
  have hReq4 : Module.finrank F2 R = 4 := by
    by_contra hne4
    have hlt : Module.finrank F2 R = 0 ∨ Module.finrank F2 R = 1 ∨
        Module.finrank F2 R = 2 ∨ Module.finrank F2 R = 3 := by omega
    rcases hlt with h0 | h1 | h2 | h3
    · rw [hRcard, h0] at hRcard_eq; omega
    · rw [hRcard, h1] at hRcard_eq; omega
    · rw [hRcard, h2] at hRcard_eq; omega
    · rw [hRcard, h3] at hRcard_eq
      have h5 : (Finset.univ.filter (fun a : R => evalS a.1 = 1)).card = 5 := by omega
      rcases Submodule.exists_isCompl R with ⟨C, hC⟩
      have hCdim : Module.finrank F2 C = 1 := by
        have hs := Submodule.finrank_sup_add_finrank_inf_eq R C
        rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot] at hs
        have hM4 : Module.finrank F2 M4 = 4 := by simp [M4]
        omega
      let bC : Module.Basis (Fin 1) F2 C := Module.finBasisOfFinrankEq F2 C hCdim
      let φC : C →ₗ[F2] F2 := bC.coord 0
      let projC : M4 →ₗ[F2] C := Submodule.projectionOnto C R hC.symm
      let φ : M4 →ₗ[F2] F2 := φC.comp projC
      let c : M4 := fun i => φ (Pi.single i 1)
      have hφ_eq : ∀ a : M4, φ a = ∑ i : Fin 4, c i * a i := by
        intro a
        have ha : a = ∑ i : Fin 4, a i • Pi.single i (1 : F2) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [ha]
        rw [map_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [map_smul, smul_eq_mul, mul_comm]
      have hφ_R : ∀ a ∈ R, φ a = 0 := by
        intro a ha
        dsimp only [φ, projC, LinearMap.comp_apply]
        have h0 : Submodule.projectionOnto C R hC.symm a = 0 :=
          Submodule.projectionOnto_apply_right hC.symm ⟨a, ha⟩
        rw [h0, map_zero]
      have hφ_ne : φ ≠ 0 := by
        intro h0
        have h1 : φ (bC 0).1 = 1 := by
          dsimp only [φ, projC, LinearMap.comp_apply]
          rw [Submodule.projectionOnto_apply_left hC.symm (bC 0)]
          simp [φC]
        rw [h0, LinearMap.zero_apply] at h1
        exact absurd h1 (by decide)
      have hc0 : c ≠ 0 := by
        intro h0
        apply hφ_ne
        exact LinearMap.ext fun a => by rw [hφ_eq a, h0]; simp
      have hker_dim : Module.finrank F2 (LinearMap.ker φ) = 3 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker φ
        have hrg_ne : LinearMap.range φ ≠ ⊥ := by
          intro hbot; apply hφ_ne
          exact LinearMap.ext fun a => by
            have : φ a ∈ (⊥ : Submodule F2 F2) := hbot ▸ LinearMap.mem_range_self φ a
            exact (Submodule.mem_bot F2).mp this
        have hrg_pos : 0 < Module.finrank F2 (LinearMap.range φ) :=
          Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hrg_ne)
        have hrg_le : Module.finrank F2 (LinearMap.range φ) ≤ 1 := by
          have := Submodule.finrank_le (LinearMap.range φ)
          simpa using this
        have hM4 : Module.finrank F2 M4 = 4 := by simp [M4]
        omega
      have hR_eq_ker : R = LinearMap.ker φ :=
        Submodule.eq_of_le_of_finrank_le (fun a ha => LinearMap.mem_ker.mpr (hφ_R a ha))
          (by omega)
      have hbij : (Finset.univ.filter (fun a : M4 => (∑ i : Fin 4, c i * a i) = 0 ∧ evalS a = 1)).card =
          (Finset.univ.filter (fun a : R => evalS a.1 = 1)).card := by
        symm
        apply Finset.card_bij (fun a _ => a.1)
        · intro a ha
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, (Finset.mem_filter.mp ha).2⟩
          rw [← hφ_eq a.1]; exact hφ_R a.1 a.2
        · intro a1 _ a2 _ h; exact Subtype.ext h
        · intro a ha
          have hmem : a ∈ R := by
            rw [hR_eq_ker, LinearMap.mem_ker, hφ_eq a]
            exact (Finset.mem_filter.mp ha).2.1
          exact ⟨⟨a, hmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.2⟩, rfl⟩
      exact hyperplane_G0_ne_five c hc0 (by rw [hbij, h5])
  have hM4 : Module.finrank F2 M4 = 4 := by simp [M4]
  have htop : R = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  exact LinearMap.range_eq_top.mp htop

private lemma period_iff_ker {V : Type*} [AddCommGroup V] [Module F2 V]
    (L : V →ₗ[F2] M4) (hsurj : Function.Surjective L) (u : V) :
    (∀ v : V, evalS (L v) = 1 ↔ evalS (L (v + u)) = 1) ↔ L u = 0 := by
  constructor
  · intro hper
    apply evalS_period_zero (L u)
    intro x
    rcases hsurj x with ⟨v, rfl⟩
    have hiff := hper v
    rw [map_add] at hiff
    rcases f2_eq_zero_or_one (evalS (L v)) with h1 | h1 <;>
    rcases f2_eq_zero_or_one (evalS (L v + L u)) with h2 | h2
    · rw [h1, h2]
    · exfalso; have := hiff.mpr h2; rw [h1] at this; exact absurd this (by decide)
    · exfalso; have := hiff.mp h1; rw [h2] at this; exact absurd this (by decide)
    · rw [h1, h2]
  · intro hu v
    rw [map_add, hu, add_zero]

private def polarLin (R : Submodule F2 M4) : R →ₗ[F2] (R →ₗ[F2] F2) where
  toFun u :=
    { toFun := fun v => polarS u.1 v.1
      map_add' := fun v1 v2 => polarS_add_right u.1 v1.1 v2.1
      map_smul' := fun r v => by
        rcases f2_eq_zero_or_one r with rfl | rfl
        · simp [polarS_zero_right]
        · simp }
  map_add' u1 u2 := by ext v; exact polarS_add_left u1.1 u2.1 v.1
  map_smul' r u := by
    ext v
    rcases f2_eq_zero_or_one r with rfl | rfl
    · simp [polarS_zero_left]
    · simp

private lemma range_profiles_eq {W : Type*} [AddCommGroup W] [Module F2 W]
    [FiniteDimensional F2 W]
    (h : W → F2) (L : W →ₗ[F2] M4) (hL : ∀ w : W, evalS (L w) = h w) :
    Nat.card (Set.range (fun u : W => fun v : W => h (u + v) + h u + h v)) =
      Nat.card (LinearMap.range (polarLin (LinearMap.range L))) := by
  let R := LinearMap.range L
  let q : W → R := fun w => ⟨L w, LinearMap.mem_range_self L w⟩
  have hq_surj : Function.Surjective q := by
    rintro ⟨a, w, rfl⟩; exact ⟨w, rfl⟩
  let Ψ : (LinearMap.range (polarLin R)) → (W → F2) := fun f w => f.1 (q w)
  have hΨ_inj : Function.Injective Ψ := by
    intro f1 f2 heq
    apply Subtype.ext; ext r
    rcases hq_surj r with ⟨w, rfl⟩
    exact congrFun heq w
  have hrange_eq : Set.range (fun u : W => fun v : W => h (u + v) + h u + h v) =
      Set.range Ψ := by
    ext g
    simp only [Set.mem_range]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨⟨polarLin R (q u), LinearMap.mem_range_self _ _⟩, ?_⟩
      funext v
      change evalS (L u + L v) + evalS (L u) + evalS (L v) = h (u + v) + h u + h v
      rw [← map_add L u v, hL (u + v), hL u, hL v]
    · rintro ⟨⟨f, r, rfl⟩, rfl⟩
      rcases hq_surj r with ⟨u, rfl⟩
      refine ⟨u, ?_⟩
      funext v
      change h (u + v) + h u + h v = evalS (L u + L v) + evalS (L u) + evalS (L v)
      rw [← map_add L u v, hL (u + v), hL u, hL v]
  rw [hrange_eq]
  exact Nat.card_range_of_injective hΨ_inj

private lemma profiles_mul_rad (R : Submodule F2 M4) :
    Nat.card (LinearMap.range (polarLin R)) * Nat.card (LinearMap.ker (polarLin R)) =
      Nat.card R := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (polarLin R)
  rw [nat_card_f2_module, nat_card_f2_module, nat_card_f2_module, ← pow_add, hrn]

private def nullSub {W : Type*} [AddCommGroup W] [Module F2 W]
    (h : W → F2) (L0 : W →ₗ[F2] M4) (hL0 : ∀ w : W, evalS (L0 w) = h w) :
    Submodule F2 W :=
  { carrier := {u : W | h u = 0 ∧ ∀ x : W, h (u + x) + h u + h x = 0},
    zero_mem' := ⟨by rw [← hL0 0, map_zero, evalS_zero], fun x => by
      rw [← hL0 (0 + x), ← hL0 0, ← hL0 x, zero_add, map_zero, evalS_zero, add_zero, f2_add_self]⟩, add_mem' := fun {u v} hu hv => by
      refine ⟨?_, fun x => ?_⟩
      · have hp : h (u + v) + h u + h v = 0 := hu.2 v
        rw [hu.1, hv.1, add_zero, add_zero] at hp; exact hp
      · have hpol : ∀ a b : W, h (a + b) + h a + h b = polarS (L0 a) (L0 b) := fun a b => by
          dsimp only [polarS]; rw [← map_add L0 a b, hL0, hL0, hL0]
        rw [hpol (u + v) x, map_add, polarS_add_left, ← hpol u x, ← hpol v x, hu.2 x, hv.2 x, add_zero]
    smul_mem' := fun r {u} hu => by
      rcases f2_eq_zero_or_one r with rfl | rfl
      · simp only [zero_smul]
        exact ⟨by rw [← hL0 0, map_zero, evalS_zero], fun x => by
          rw [← hL0 (0 + x), ← hL0 0, ← hL0 x, zero_add, map_zero, evalS_zero, add_zero, f2_add_self]⟩
      · simpa using hu }

private lemma core_forward {W : Type*} [AddCommGroup W] [Module F2 W]
    [FiniteDimensional F2 W] [Fintype W] [DecidableEq W]
    (h : W → F2) (L0 : W →ₗ[F2] M4) (hL0 : ∀ w : W, evalS (L0 w) = h w)
    (N : Submodule F2 W)
    (L : W →ₗ[F2] M4) (hL : ∀ w : W, evalS (L w) = h w) (hker : LinearMap.ker L = N) :
    (∀ u ∈ N, h u = 0 ∧ ∀ x : W, h (u + x) + h u + h x = 0) ∧
      (Nat.card (nullSub h L0 hL0) = Nat.card N ∨
        ((Nat.card (Set.range (fun u : W => fun v : W => h (u + v) + h u + h v)) = 1 ∨
          (Nat.card (Set.range (fun u : W => fun v : W => h (u + v) + h u + h v)) = 4 ∧
            4 * Nat.card {w : W // h w = 1} = 3 * 2 ^ Module.finrank F2 W)) ∧
         Nat.card (nullSub h L0 hL0) = 2 * Nat.card N)) := by
  classical
  let K0 := nullSub h L0 hL0
  have hNle : N ≤ K0 := by
    intro u hu
    have hLu : L u = 0 := LinearMap.mem_ker.mp (hker ▸ hu)
    refine ⟨by rw [← hL u, hLu, evalS_zero], fun x => ?_⟩
    rw [← hL (u + x), ← hL u, ← hL x, map_add, hLu, zero_add, evalS_zero, add_zero, f2_add_self]
  refine ⟨fun u hu => hNle hu, ?_⟩
  let LK0 : K0 →ₗ[F2] M4 := L.comp K0.subtype
  let U : Submodule F2 M4 := LinearMap.range LK0
  have hU_zero : ∀ a ∈ U, evalS a = 0 := by
    rintro a ⟨u, rfl⟩
    exact (hL u.1).trans u.2.1
  have hU_le1 : Module.finrank F2 U ≤ 1 := evalS_zero_subspace_finrank_le_one U hU_zero
  have hker_LK0_card : Nat.card (LinearMap.ker LK0) = Nat.card N := by
    have hbij : LinearMap.ker LK0 ≃ N :=
      { toFun := fun x => ⟨x.1.1, hker ▸ LinearMap.mem_ker.mp x.2⟩
        invFun := fun x => ⟨⟨x.1, hNle x.2⟩, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp (hker.symm ▸ x.2))⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Nat.card_congr hbij
  have hK0_eq_mul : Nat.card K0 = Nat.card U * Nat.card N := by
    rw [← hker_LK0_card]
    have hrn := LinearMap.finrank_range_add_finrank_ker LK0
    rw [nat_card_f2_module, nat_card_f2_module, nat_card_f2_module, ← pow_add, hrn]
  have hUdim : Module.finrank F2 U = 0 ∨ Module.finrank F2 U = 1 := by omega
  rcases hUdim with hU0 | hU1
  · left
    have hcU : Nat.card U = 1 := by rw [nat_card_f2_module, hU0]; rfl
    rw [hK0_eq_mul, hcU, one_mul]
  · right
    have hcU : Nat.card U = 2 := by rw [nat_card_f2_module, hU1]; rfl
    refine ⟨?_, by rw [hK0_eq_mul, hcU]⟩
    have hU_ne : U ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hU1; omega
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hU_ne with ⟨v0, hv0U, hv0_ne⟩
    rcases hv0U with ⟨u0, hu0_eq⟩
    have hv0_eval : evalS v0 = 0 := by rw [← hu0_eq]; exact (hL u0.1).trans u0.2.1
    let R := LinearMap.range L
    have hv0R : v0 ∈ R := ⟨u0.1, hu0_eq⟩
    let Pv0 : Submodule F2 M4 :=
      { carrier := {x : M4 | polarS v0 x = 0},
        zero_mem' := polarS_zero_right v0, add_mem' := fun {x y} hx hy => by
          show polarS v0 (x + y) = 0
          rw [polarS_add_right, hx, hy, add_zero]
        smul_mem' := fun r {x} hx => by
          rcases f2_eq_zero_or_one r with rfl | rfl
          · show polarS v0 ((0 : F2) • x) = 0; simp [polarS_zero_right]
          · show polarS v0 ((1 : F2) • x) = 0; simpa using hx }
    have hRleP : R ≤ Pv0 := by
      rintro x ⟨w, rfl⟩
      show polarS v0 (L w) = 0
      rw [← hu0_eq]
      dsimp only [LK0, LinearMap.comp_apply, Submodule.coe_subtype, polarS]
      rw [← map_add L u0.1 w, hL, hL, hL]
      exact u0.2.2 w
    have hPprops := singular_perp_props v0 hv0_ne hv0_eval
    have hPcard : Fintype.card Pv0 = 8 := by
      have hbij : Fintype.card Pv0 = (Finset.univ.filter (fun x : M4 => polarS v0 x = 0)).card := by
        rw [← Finset.card_univ]
        apply Finset.card_bij (fun x _ => x.1)
        · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩
        · intro x1 _ x2 _ h; exact Subtype.ext h
        · intro x hx; exact ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩
      rw [hbij, hPprops.1]
    have hPdim : Module.finrank F2 Pv0 = 3 := by
      have hc : Fintype.card Pv0 = 2 ^ Module.finrank F2 Pv0 := card_f2_module
      rw [hPcard] at hc
      have : 2 ^ 3 = 2 ^ Module.finrank F2 Pv0 := by omega
      exact (Nat.pow_right_injective (by omega : 2 ≤ 2) this).symm
    have hRle3 : Module.finrank F2 R ≤ 3 := by
      have := Submodule.finrank_mono hRleP; omega
    have hprof_eq := range_profiles_eq h L hL
    by_cases hR3 : Module.finrank F2 R = 3
    · right
      have hReqP : R = Pv0 := Submodule.eq_of_le_of_finrank_le hRleP (by omega)
      have hker_card : Nat.card (LinearMap.ker (polarLin R)) = 2 := by
        rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
        have hbij : (Finset.univ : Finset (LinearMap.ker (polarLin R))).card =
            (Finset.univ.filter (fun x : M4 => polarS v0 x = 0 ∧
              ∀ y : M4, polarS v0 y = 0 → polarS x y = 0)).card := by
          apply Finset.card_bij (fun x _ => x.1.1)
          · intro x _
            have hxP : x.1.1 ∈ Pv0 := hReqP ▸ x.1.2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxP, fun y hy => ?_⟩
            have hyR : y ∈ R := hReqP.symm ▸ hy
            exact LinearMap.congr_fun (LinearMap.mem_ker.mp x.2) ⟨y, hyR⟩
          · intro x1 _ x2 _ h; exact Subtype.ext (Subtype.ext h)
          · intro x hx
            have hxP : x ∈ Pv0 := (Finset.mem_filter.mp hx).2.1
            have hxR : x ∈ R := hReqP.symm ▸ hxP
            have hxker : (⟨x, hxR⟩ : R) ∈ LinearMap.ker (polarLin R) := by
              rw [LinearMap.mem_ker]; ext y
              exact (Finset.mem_filter.mp hx).2.2 y.1 (hRleP y.2)
            exact ⟨⟨⟨x, hxR⟩, hxker⟩, Finset.mem_univ _, rfl⟩
        rw [hbij, hPprops.2.2]
      have hRcard : Nat.card R = 8 := by rw [nat_card_f2_module, hR3]; norm_num
      have hprof4 : Nat.card (LinearMap.range (polarLin R)) = 4 := by
        have hm := profiles_mul_rad R
        rw [hker_card, hRcard] at hm; omega
      refine ⟨by rw [hprof_eq, hprof4], ?_⟩
      have hR1_card : (Finset.univ.filter (fun a : R => evalS a.1 = 1)).card = 6 := by
        have hbij : (Finset.univ.filter (fun a : R => evalS a.1 = 1)).card =
            (Finset.univ.filter (fun x : M4 => polarS v0 x = 0 ∧ evalS x = 1)).card := by
          apply Finset.card_bij (fun a _ => a.1)
          · intro a ha
            have haP : a.1 ∈ Pv0 := by rw [← hReqP]; exact a.2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, haP, (Finset.mem_filter.mp ha).2⟩
          · intro a1 _ a2 _ h; exact Subtype.ext h
          · intro x hx
            have hxR : x ∈ R := by rw [hReqP]; exact (Finset.mem_filter.mp hx).2.1
            exact ⟨⟨x, hxR⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.2⟩, rfl⟩
        rw [hbij, hPprops.2.1]
      have hfib := fiber_evalS_card L
      have hWcard : Fintype.card W = 2 ^ Module.finrank F2 W := card_f2_module
      have hRcardF : Fintype.card R = 8 := by rw [card_f2_module, hR3]; norm_num
      have hW1 : Nat.card {w : W // h w = 1} = (Finset.univ.filter (fun w : W => evalS (L w) = 1)).card := by
        rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
        apply Finset.card_bij (fun w _ => w.1)
        · intro w _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hL w.1).trans w.2⟩
        · intro w1 _ w2 _ h; exact Subtype.ext h
        · intro w hw; exact ⟨⟨w, (hL w).symm.trans (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩
      rw [hW1]
      rw [hRcardF, hR1_card, hWcard] at hfib
      omega
    · left
      have hRle2 : Module.finrank F2 R ≤ 2 := by omega
      have hker_eq_top : LinearMap.ker (polarLin R) = ⊤ := by
        rw [eq_top_iff]
        intro x _
        rw [LinearMap.mem_ker]; ext y
        change polarS x.1 y.1 = 0
        let S0 : Submodule F2 R := Submodule.span F2 {⟨v0, hv0R⟩}
        have hS0_dim : Module.finrank F2 S0 = 1 := by
          apply finrank_span_singleton
          intro h0; exact hv0_ne (congrArg Subtype.val h0)
        rcases Submodule.exists_isCompl S0 with ⟨C, hC⟩
        have hC_le1 : Module.finrank F2 C ≤ 1 := by
          have hs := Submodule.finrank_sup_add_finrank_inf_eq S0 C
          rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot] at hs
          omega
        have hsplit : ∀ z : R, ∃ (r : F2) (c : C), z = r • ⟨v0, hv0R⟩ + c.1 := by
          intro z
          have hz : z ∈ S0 ⊔ C := by rw [hC.sup_eq_top]; trivial
          rcases Submodule.mem_sup.mp hz with ⟨s, hs, c, hc, rfl⟩
          rcases Submodule.mem_span_singleton.mp hs with ⟨r, rfl⟩
          exact ⟨r, ⟨c, hc⟩, rfl⟩
        rcases hsplit x with ⟨rx, cx, rfl⟩
        rcases hsplit y with ⟨ry, cy, rfl⟩
        have hcv0 : ∀ z : R, polarS v0 z.1 = 0 := fun z => hRleP z.2
        have hCpolar : polarS cx.1.1 cy.1.1 = 0 := by
          by_cases hC0 : Module.finrank F2 C = 0
          · have hbot : C = ⊥ := Submodule.finrank_eq_zero.mp hC0
            have hcx0 : cx.1 = 0 := (Submodule.mem_bot F2).mp (hbot ▸ cx.2)
            rw [hcx0]; exact polarS_zero_left _
          · have hC1 : Module.finrank F2 C = 1 := by omega
            have hCne : C ≠ ⊥ := by intro hbot; rw [hbot, finrank_bot] at hC1; omega
            rcases Submodule.exists_mem_ne_zero_of_ne_bot hCne with ⟨c0, hc0C, hc0_ne⟩
            have hCspan : C = Submodule.span F2 {c0} :=
              (Submodule.eq_of_le_of_finrank_le
                (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hc0C))
                (by rw [finrank_span_singleton hc0_ne]; omega)).symm
            rcases Submodule.mem_span_singleton.mp (by rw [← hCspan]; exact cx.2) with ⟨ax, hax⟩
            rcases Submodule.mem_span_singleton.mp (by rw [← hCspan]; exact cy.2) with ⟨ay, hay⟩
            have hcxv : cx.1.1 = ax • c0.1 := congrArg Subtype.val hax.symm
            have hcyv : cy.1.1 = ay • c0.1 := congrArg Subtype.val hay.symm
            rw [hcxv, hcyv]
            rcases f2_eq_zero_or_one ax with rfl | rfl <;>
            rcases f2_eq_zero_or_one ay with rfl | rfl
            · simp [polarS_zero_left]
            · simp [polarS_zero_left]
            · simp [polarS_zero_right]
            · simp [polarS_self]
        simp only [Submodule.coe_add, Submodule.coe_smul_of_tower]
        rw [polarS_add_left, polarS_add_right, polarS_add_right, hCpolar]
        have hcv0_cx : polarS cx.1.1 v0 = 0 := by rw [polarS_comm]; exact hcv0 cx.1
        have hcv0_cy : polarS v0 cy.1.1 = 0 := hcv0 cy.1
        rcases f2_eq_zero_or_one rx with rfl | rfl <;>
        rcases f2_eq_zero_or_one ry with rfl | rfl
        · simp [polarS_zero_left, polarS_zero_right]
        · simp [polarS_zero_left, polarS_zero_right, hcv0_cx]
        · simp [polarS_zero_left, polarS_zero_right, hcv0_cy]
        · simp [polarS_self, hcv0_cx, hcv0_cy]
      have hker_card : Nat.card (LinearMap.ker (polarLin R)) = Nat.card R := by
        rw [hker_eq_top]
        exact Nat.card_congr Submodule.topEquiv.toEquiv
      have hm := profiles_mul_rad R
      rw [hker_card] at hm
      have hRpos : 0 < Nat.card R := by rw [nat_card_f2_module]; positivity
      have hprof1 : Nat.card (LinearMap.range (polarLin R)) = 1 :=
        Nat.eq_of_mul_eq_mul_right hRpos (by linarith)
      rw [hprof_eq, hprof1]

private lemma flexible_exists_sing_orth (R1 : Submodule F2 M4) [Fintype R1]
    (hR1_no_null : ∀ x ∈ R1, evalS x = 0 → (∀ y ∈ R1, polarS x y = 0) → x = 0)
    (hflex : Nat.card (LinearMap.range (polarLin R1)) = 1 ∨
      (Nat.card (LinearMap.range (polarLin R1)) = 4 ∧
        4 * (Finset.univ.filter (fun a : R1 => evalS a.1 = 1)).card = 3 * Fintype.card R1)) :
    ∃ v0 : M4, v0 ≠ 0 ∧ evalS v0 = 0 ∧ v0 ∉ R1 ∧ ∀ x ∈ R1, polarS v0 x = 0 := by
  classical
  rcases hflex with hprof1 | ⟨hprof4, hR1_34⟩
  · have hm := profiles_mul_rad R1
    rw [hprof1, one_mul] at hm
    have hrad_top : LinearMap.ker (polarLin R1) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [nat_card_f2_module, nat_card_f2_module] at hm
      exact Nat.pow_right_injective (by omega : 2 ≤ 2) hm
    have hR1_polar0 : ∀ x ∈ R1, ∀ y ∈ R1, polarS x y = 0 := by
      intro x hx y hy
      have h0 : (⟨x, hx⟩ : R1) ∈ LinearMap.ker (polarLin R1) := by rw [hrad_top]; trivial
      exact LinearMap.congr_fun (LinearMap.mem_ker.mp h0) ⟨y, hy⟩
    let evLin : R1 →ₗ[F2] F2 :=
      { toFun := fun x => evalS x.1
        map_add' := fun x y => by
          change evalS (x.1 + y.1) = evalS x.1 + evalS y.1
          rw [evalS_add, hR1_polar0 x.1 x.2 y.1 y.2, add_zero]
        map_smul' := fun r x => by
          rcases f2_eq_zero_or_one r with rfl | rfl
          · simp [evalS_zero]
          · simp }
    have hev_inj : Function.Injective evLin := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      apply Subtype.ext
      exact hR1_no_null x.1 x.2 hx (fun y hy => hR1_polar0 x.1 x.2 y hy)
    have hR1_le1 : Module.finrank F2 R1 ≤ 1 := by
      have := LinearMap.finrank_le_finrank_of_injective hev_inj
      simpa using this
    by_cases hR1_0 : Module.finrank F2 R1 = 0
    · have hbot : R1 = ⊥ := Submodule.finrank_eq_zero.mp hR1_0
      refine ⟨![0, 1, 0, 0], by decide, by decide, ?_, ?_⟩
      · intro hm; rw [hbot] at hm
        exact (by decide : (![0, 1, 0, 0] : M4) ≠ 0) ((Submodule.mem_bot F2).mp hm)
      · intro x hx; rw [hbot] at hx
        rw [(Submodule.mem_bot F2).mp hx, polarS_zero_right]
    · have hR1_1 : Module.finrank F2 R1 = 1 := by omega
      have hR1_ne : R1 ≠ ⊥ := by intro hbot; rw [hbot, finrank_bot] at hR1_1; omega
      rcases Submodule.exists_mem_ne_zero_of_ne_bot hR1_ne with ⟨x1, hx1R, hx1_ne⟩
      have hx1_ev : evalS x1 = 1 := by
        rcases f2_eq_zero_or_one (evalS x1) with h0 | h1
        · exact absurd (hR1_no_null x1 hx1R h0 (fun y hy => hR1_polar0 x1 hx1R y hy)) hx1_ne
        · exact h1
      rcases exists_sing_orth_nonsing x1 hx1_ev with ⟨v0, hv0_ne, hv0_ev, hv0_orth⟩
      have hR1_span : R1 = Submodule.span F2 {x1} := by
        have hle : Submodule.span F2 {x1} ≤ R1 :=
          Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx1R)
        have hdim : Module.finrank F2 (Submodule.span F2 {x1}) = 1 := finrank_span_singleton hx1_ne
        exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm
      refine ⟨v0, hv0_ne, hv0_ev, ?_, ?_⟩
      · intro hv0R
        rw [hR1_span] at hv0R
        rcases Submodule.mem_span_singleton.mp hv0R with ⟨r, hr⟩
        rcases f2_eq_zero_or_one r with rfl | rfl
        · simp at hr; exact hv0_ne hr.symm
        · simp at hr; rw [← hr, hx1_ev] at hv0_ev; exact absurd hv0_ev (by decide)
      · intro x hx
        rw [hR1_span] at hx
        rcases Submodule.mem_span_singleton.mp hx with ⟨r, rfl⟩
        rcases f2_eq_zero_or_one r with rfl | rfl
        · simp [polarS_zero_right]
        · simpa using hv0_orth
  · have hrad_bot : LinearMap.ker (polarLin R1) = ⊥ := by
      by_contra hne
      rcases Submodule.exists_mem_ne_zero_of_ne_bot hne with ⟨z, hzker, hz_ne⟩
      have hz_ev : evalS z.1 = 1 := by
        rcases f2_eq_zero_or_one (evalS z.1) with h0 | h1
        · exfalso
          apply hz_ne; apply Subtype.ext
          exact hR1_no_null z.1 z.2 h0 (fun y hy => LinearMap.congr_fun (LinearMap.mem_ker.mp hzker) ⟨y, hy⟩)
        · exact h1
      have hswap : ∀ x : R1, evalS (x + z).1 = evalS x.1 + 1 := by
        intro x
        change evalS (x.1 + z.1) = evalS x.1 + 1
        have hp0 : polarS z.1 x.1 = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hzker) x
        rw [evalS_add, hz_ev, polarS_comm, hp0, add_zero]
      have hhalf : (Finset.univ.filter (fun a : R1 => evalS a.1 = 1)).card =
          (Finset.univ.filter (fun a : R1 => evalS a.1 = 0)).card := by
        apply Finset.card_bij (fun a _ => a + z)
        · intro a ha
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hswap a, (Finset.mem_filter.mp ha).2]; decide
        · intro a1 _ a2 _ h; exact add_right_cancel h
        · intro a ha
          refine ⟨a + z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [hswap a, (Finset.mem_filter.mp ha).2]; decide
          · ext i; simp only [Submodule.coe_add, Pi.add_apply, add_assoc, f2_add_self, add_zero]
      have hsum_card : (Finset.univ.filter (fun a : R1 => evalS a.1 = 1)).card +
          (Finset.univ.filter (fun a : R1 => evalS a.1 = 0)).card = Fintype.card R1 := by
        rw [← Finset.card_union_of_disjoint, ← Finset.card_univ]
        · congr 1; ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact (f2_eq_zero_or_one (evalS a.1)).symm
        · rw [Finset.disjoint_left]; intro a h1 h2
          have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
          rw [e1] at e2; exact absurd e2 (by decide)
      have hR1pos : 0 < Fintype.card R1 := Fintype.card_pos_iff.mpr ⟨0⟩
      omega
    have hR1_cardN : Nat.card R1 = 4 := by
      have hm := profiles_mul_rad R1
      have hk1 : Nat.card (LinearMap.ker (polarLin R1)) = 1 := by
        rw [hrad_bot, nat_card_f2_module, finrank_bot]; rfl
      rw [hprof4, hk1] at hm; omega
    have hR1_card : Fintype.card R1 = 4 := by
      rwa [← Nat.card_eq_fintype_card]
    have hR1_dim : Module.finrank F2 R1 = 2 := by
      have hc := card_f2_module (V := R1)
      rw [hR1_card] at hc
      have : 2 ^ 2 = 2 ^ Module.finrank F2 R1 := by omega
      exact (Nat.pow_right_injective (by omega : 2 ≤ 2) this).symm
    have hR1_ones : (Finset.univ.filter (fun a : R1 => evalS a.1 = 1)).card = 3 := by omega
    have hR1_all_nz : ∀ x : R1, x ≠ 0 → evalS x.1 = 1 := by
      intro x hx
      by_contra hne1
      have hx0 : evalS x.1 = 0 := by
        rcases f2_eq_zero_or_one (evalS x.1) with h0 | h1
        · exact h0
        · exact absurd h1 hne1
      have hsub : Finset.univ.filter (fun a : R1 => evalS a.1 = 1) ⊆
          (Finset.univ.erase (0 : R1)).erase x := by
        intro a ha
        have ha1 := (Finset.mem_filter.mp ha).2
        refine Finset.mem_erase.mpr ⟨fun hax => by rw [hax, hx0] at ha1; exact absurd ha1 (by decide), ?_⟩
        exact Finset.mem_erase.mpr ⟨fun ha0 => by
          rw [ha0] at ha1; exact absurd ha1 (by simp [evalS_zero]), Finset.mem_univ a⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩),
          Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hR1_card, hR1_ones] at hle
      omega
    let bR : Module.Basis (Fin 2) F2 R1 := Module.finBasisOfFinrankEq F2 R1 hR1_dim
    let x1 : R1 := bR 0
    let x2 : R1 := bR 1
    have hx1_ne : x1 ≠ 0 := bR.ne_zero 0
    have hx2_ne : x2 ≠ 0 := bR.ne_zero 1
    have hx12_ne : x1 + x2 ≠ 0 := by
      intro h0
      have := congrArg (fun z => bR.repr z 0) h0
      simp [x1, x2] at this
    have hx1_ev : evalS x1.1 = 1 := hR1_all_nz x1 hx1_ne
    have hx2_ev : evalS x2.1 = 1 := hR1_all_nz x2 hx2_ne
    have hx12_ev : evalS (x1.1 + x2.1) = 1 := hR1_all_nz (x1 + x2) hx12_ne
    rcases exists_sing_orth_aniso_plane x1.1 x2.1 hx1_ev hx2_ev hx12_ev with
      ⟨v0, hv0_ne, hv0_ev, hv0_x1, hv0_x2⟩
    refine ⟨v0, hv0_ne, hv0_ev, ?_, ?_⟩
    · intro hv0R
      have hv0_ne' : (⟨v0, hv0R⟩ : R1) ≠ 0 := fun h0 => hv0_ne (congrArg Subtype.val h0)
      have h1 := hR1_all_nz ⟨v0, hv0R⟩ hv0_ne'
      rw [hv0_ev] at h1; exact absurd h1 (by decide)
    · intro x hx
      have hrep : (⟨x, hx⟩ : R1) = bR.repr ⟨x, hx⟩ 0 • x1 + bR.repr ⟨x, hx⟩ 1 • x2 := by
        conv_lhs => rw [← bR.sum_repr ⟨x, hx⟩]
        rw [Fin.sum_univ_two]
      have hx_val : x = bR.repr ⟨x, hx⟩ 0 • x1.1 + bR.repr ⟨x, hx⟩ 1 • x2.1 :=
        congrArg Subtype.val hrep
      rw [hx_val, polarS_add_right]
      rcases f2_eq_zero_or_one (bR.repr ⟨x, hx⟩ 0) with h0 | h0 <;>
      rcases f2_eq_zero_or_one (bR.repr ⟨x, hx⟩ 1) with h1 | h1 <;>
        simp [h0, h1, polarS_zero_right, hv0_x1, hv0_x2]

private lemma core_backward {W : Type*} [AddCommGroup W] [Module F2 W]
    [FiniteDimensional F2 W] [Fintype W] [DecidableEq W]
    (h : W → F2) (L0 : W →ₗ[F2] M4) (hL0 : ∀ w : W, evalS (L0 w) = h w)
    (N : Submodule F2 W)
    (hNnull : ∀ u ∈ N, h u = 0 ∧ ∀ x : W, h (u + x) + h u + h x = 0)
    (hcase : Nat.card (nullSub h L0 hL0) = Nat.card N ∨
      ((Nat.card (Set.range (fun u : W => fun v : W => h (u + v) + h u + h v)) = 1 ∨
        (Nat.card (Set.range (fun u : W => fun v : W => h (u + v) + h u + h v)) = 4 ∧
          4 * Nat.card {w : W // h w = 1} = 3 * 2 ^ Module.finrank F2 W)) ∧
       Nat.card (nullSub h L0 hL0) = 2 * Nat.card N)) :
    ∃ L : W →ₗ[F2] M4, (∀ w : W, evalS (L w) = h w) ∧ LinearMap.ker L = N := by
  classical
  let K0 := nullSub h L0 hL0
  have hNle : N ≤ K0 := fun u hu => hNnull u hu
  rcases Submodule.exists_isCompl K0 with ⟨C, hC⟩
  let projC : W →ₗ[F2] C := Submodule.projectionOnto C K0 hC.symm
  let L1 : W →ₗ[F2] M4 := (L0.comp C.subtype).comp projC
  have hL1_eval : ∀ w : W, evalS (L1 w) = h w := by
    intro w
    have hw : w ∈ K0 ⊔ C := by rw [hC.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hw with ⟨k, hk, c, hc, rfl⟩
    have hp : projC (k + c) = ⟨c, hc⟩ := by
      dsimp only [projC]
      rw [map_add, Submodule.projectionOnto_apply_right hC.symm ⟨k, hk⟩,
          Submodule.projectionOnto_apply_left hC.symm ⟨c, hc⟩, zero_add]
    have h1 : evalS (L1 (k + c)) = h c := by
      simp only [L1, LinearMap.comp_apply, hp, Submodule.coe_subtype]
      exact hL0 c
    have h2 : h (k + c) = h c := by
      have hp0 : h (k + c) + h k + h c = 0 := hk.2 c
      rw [hk.1, add_zero] at hp0
      have := congrArg (· + h c) hp0
      simp only [add_assoc, f2_add_self, add_zero, zero_add] at this
      exact this
    rw [h1, h2]
  have hL1_ker : LinearMap.ker L1 = K0 := by
    apply le_antisymm
    · intro w hw
      have hLw : L1 w = 0 := LinearMap.mem_ker.mp hw
      refine ⟨by rw [← hL1_eval w, hLw, evalS_zero], fun x => ?_⟩
      rw [← hL1_eval (w + x), ← hL1_eval w, ← hL1_eval x, map_add, hLw, zero_add, evalS_zero, add_zero, f2_add_self]
    · intro k hk
      rw [LinearMap.mem_ker]
      dsimp only [L1, projC, LinearMap.comp_apply]
      have h0 : Submodule.projectionOnto C K0 hC.symm k = 0 :=
        Submodule.projectionOnto_apply_right hC.symm ⟨k, hk⟩
      rw [h0, map_zero, map_zero]
  rcases hcase with hab | ⟨hflex, ha2b⟩
  · refine ⟨L1, hL1_eval, ?_⟩
    rw [hL1_ker]
    have hfin : Module.finrank F2 N = Module.finrank F2 K0 := by
      rw [nat_card_f2_module, nat_card_f2_module] at hab
      exact (Nat.pow_right_injective (by omega : 2 ≤ 2) hab).symm
    exact (Submodule.eq_of_le_of_finrank_le hNle (le_of_eq hfin.symm)).symm
  · have hdimK0 : Module.finrank F2 K0 = Module.finrank F2 N + 1 := by
      rw [nat_card_f2_module, nat_card_f2_module] at ha2b
      have hpow : 2 ^ Module.finrank F2 K0 = 2 ^ (Module.finrank F2 N + 1) := by
        rw [pow_succ, mul_comm]; exact ha2b
      exact Nat.pow_right_injective (by omega : 2 ≤ 2) hpow
    let Nsub : Submodule F2 K0 := Submodule.comap K0.subtype N
    have hNsub_dim : Module.finrank F2 Nsub = Module.finrank F2 N := by
      let e : Nsub ≃ₗ[F2] N :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, hNle x.2⟩, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact e.finrank_eq
    rcases Submodule.exists_isCompl Nsub with ⟨D, hD⟩
    have hD_dim : Module.finrank F2 D = 1 := by
      have hs := Submodule.finrank_sup_add_finrank_inf_eq Nsub D
      rw [hD.sup_eq_top, hD.inf_eq_bot, finrank_top, finrank_bot, hNsub_dim] at hs
      omega
    let bD : Module.Basis (Fin 1) F2 D := Module.finBasisOfFinrankEq F2 D hD_dim
    let projD : K0 →ₗ[F2] D := Submodule.projectionOnto D Nsub hD.symm
    let projK0 : W →ₗ[F2] K0 := Submodule.projectionOnto K0 C hC
    let α : W →ₗ[F2] F2 := (bD.coord 0).comp (projD.comp projK0)
    have hα_K0 : ∀ k : K0, α k.1 = 0 ↔ k.1 ∈ N := by
      intro k
      have hpK : projK0 k.1 = k := Submodule.projectionOnto_apply_left hC k
      have hαk : α k.1 = bD.coord 0 (projD k) := by
        dsimp only [α, LinearMap.comp_apply]; rw [hpK]
      rw [hαk]
      constructor
      · intro h0
        have hd0 : projD k = 0 := by
          apply bD.repr.injective
          exact Finsupp.ext fun i => by fin_cases i; simpa using h0
        have hk_mem : k ∈ Nsub ⊔ D := by rw [hD.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hk_mem with ⟨a, ha, d, hd, hkd⟩
        have hd_eq : projD k = ⟨d, hd⟩ := by
          rw [← hkd]
          dsimp only [projD]
          rw [map_add, Submodule.projectionOnto_apply_right hD.symm ⟨a, ha⟩,
              Submodule.projectionOnto_apply_left hD.symm ⟨d, hd⟩, zero_add]
        rw [hd_eq] at hd0
        have hd_val : d = 0 := congrArg Subtype.val hd0
        rw [← hkd, hd_val, add_zero]; exact ha
      · intro hkN
        have hkN' : k ∈ Nsub := hkN
        have hd0 : projD k = 0 := Submodule.projectionOnto_apply_right hD.symm ⟨k, hkN'⟩
        rw [hd0, map_zero]
    let R1 := LinearMap.range L1
    have hR1_no_null : ∀ x ∈ R1, evalS x = 0 → (∀ y ∈ R1, polarS x y = 0) → x = 0 := by
      rintro x ⟨w, rfl⟩ hx0 hxp
      have hwK0 : w ∈ K0 := by
        refine ⟨(hL1_eval w).symm.trans hx0, fun u => ?_⟩
        rw [← hL1_eval (w + u), ← hL1_eval w, ← hL1_eval u, map_add]
        exact hxp (L1 u) (LinearMap.mem_range_self L1 u)
      rw [← hL1_ker] at hwK0
      exact LinearMap.mem_ker.mp hwK0
    have hprof_eq := range_profiles_eq h L1 hL1_eval
    have hflexR1 : Nat.card (LinearMap.range (polarLin R1)) = 1 ∨
        (Nat.card (LinearMap.range (polarLin R1)) = 4 ∧
          4 * (Finset.univ.filter (fun a : R1 => evalS a.1 = 1)).card = 3 * Fintype.card R1) := by
      rcases hflex with h1 | ⟨h4, h34⟩
      · left; rwa [← hprof_eq]
      · right
        refine ⟨by rwa [← hprof_eq], ?_⟩
        have hfib := fiber_evalS_card L1
        have hWcard : Fintype.card W = 2 ^ Module.finrank F2 W := card_f2_module
        have hW1 : Nat.card {w : W // h w = 1} = (Finset.univ.filter (fun w : W => evalS (L1 w) = 1)).card := by
          rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
          apply Finset.card_bij (fun w _ => w.1)
          · intro w _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hL1_eval w.1).trans w.2⟩
          · intro w1 _ w2 _ h; exact Subtype.ext h
          · intro w hw; exact ⟨⟨w, (hL1_eval w).symm.trans (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩
        have hWpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨0⟩
        rw [hW1] at h34
        have h1 : 4 * ((Finset.univ.filter (fun a : R1 => evalS a.1 = 1)).card * Fintype.card W) =
            3 * Fintype.card R1 * Fintype.card W := by
          calc 4 * ((Finset.univ.filter (fun a : R1 => evalS a.1 = 1)).card * Fintype.card W)
              = 4 * ((Finset.univ.filter (fun w : W => evalS (L1 w) = 1)).card * Fintype.card R1) := by
                rw [hfib]
            _ = (4 * (Finset.univ.filter (fun w : W => evalS (L1 w) = 1)).card) * Fintype.card R1 := by ring
            _ = (3 * 2 ^ Module.finrank F2 W) * Fintype.card R1 := by rw [h34]
            _ = 3 * Fintype.card R1 * Fintype.card W := by rw [hWcard]; ring
        exact Nat.eq_of_mul_eq_mul_right hWpos (by linarith)
    rcases flexible_exists_sing_orth R1 hR1_no_null hflexR1 with
      ⟨v0, _hv0_ne, hv0_ev, hv0_notR1, hv0_orth⟩
    let L : W →ₗ[F2] M4 := L1 + α.smulRight v0
    refine ⟨L, ?_, ?_⟩
    · intro w
      change evalS (L1 w + α w • v0) = h w
      rcases f2_eq_zero_or_one (α w) with h0 | h1
      · rw [h0, zero_smul, add_zero]; exact hL1_eval w
      · rw [h1, one_smul, evalS_add, hv0_ev, polarS_comm,
            hv0_orth (L1 w) (LinearMap.mem_range_self L1 w), add_zero, add_zero]
        exact hL1_eval w
    · apply le_antisymm
      · intro w hw
        have hLw : L1 w + α w • v0 = 0 := LinearMap.mem_ker.mp hw
        have hα0 : α w = 0 := by
          rcases f2_eq_zero_or_one (α w) with h0 | h1
          · exact h0
          · exfalso
            rw [h1, one_smul] at hLw
            have hv0_eq : v0 = L1 w := by
              have := eq_neg_of_add_eq_zero_right hLw
              ext i; have hi := congrFun this i; simp only [Pi.neg_apply] at hi
              rw [hi, f2_neg_eq]
            exact hv0_notR1 (hv0_eq ▸ LinearMap.mem_range_self L1 w)
        rw [hα0, zero_smul, add_zero] at hLw
        have hwK0 : w ∈ K0 := hL1_ker ▸ LinearMap.mem_ker.mpr hLw
        exact (hα_K0 ⟨w, hwK0⟩).mp hα0
      · intro w hwN
        rw [LinearMap.mem_ker]
        change L1 w + α w • v0 = 0
        have hwK0 : w ∈ K0 := hNle hwN
        have hL1w : L1 w = 0 := LinearMap.mem_ker.mp (hL1_ker.symm ▸ hwK0)
        have hαw : α w = 0 := (hα_K0 ⟨w, hwK0⟩).mpr hwN
        rw [hL1w, hαw, zero_smul, add_zero]

private lemma core_iff {W : Type*} [AddCommGroup W] [Module F2 W]
    [FiniteDimensional F2 W] [Fintype W] [DecidableEq W]
    (h : W → F2) (L0 : W →ₗ[F2] M4) (hL0 : ∀ w : W, evalS (L0 w) = h w)
    (N : Submodule F2 W) :
    (∃ L : W →ₗ[F2] M4, (∀ w : W, evalS (L w) = h w) ∧ LinearMap.ker L = N) ↔
    (∀ u ∈ N, h u = 0 ∧ ∀ x : W, h (u + x) + h u + h x = 0) ∧
      (Nat.card {u : W // h u = 0 ∧ ∀ x : W, h (u + x) + h u + h x = 0} = Nat.card N ∨
        ((Nat.card (Set.range (fun u : W => fun v : W => h (u + v) + h u + h v)) = 1 ∨
          (Nat.card (Set.range (fun u : W => fun v : W => h (u + v) + h u + h v)) = 4 ∧
            4 * Nat.card {w : W // h w = 1} = 3 * 2 ^ Module.finrank F2 W)) ∧
         Nat.card {u : W // h u = 0 ∧ ∀ x : W, h (u + x) + h u + h x = 0} = 2 * Nat.card N)) :=
  ⟨fun ⟨L, hL, hker⟩ => core_forward h L0 hL0 N L hL hker,
   fun ⟨hNnull, hcase⟩ => core_backward h L0 hL0 N hNnull hcase⟩

end PEqualNP.Outside.L_meta_60343

theorem PEqualNP.Outside.L_meta_60343 : (
let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
  (g.inputs.length == 2) &&
  xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
      (xor (g.op.eval [true, false]) (g.op.eval [true, true]))
let depths := fun (width : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.foldl (fun (ds : List ℕ) g =>
    ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
    (List.replicate width 0)
let fits := fun (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (t : ℕ) =>
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin q → ℕ),
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C ∧
    (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nonlinear ≤ t ∧
    ∀ j : Fin q, (depths (n+m) C).getD (tap j) 0 ≤ 1 ∧
      PEqualNP.Represents.Represents (G j) ⟨C.gates, tap j⟩

let F := ZMod 2
∀ (K : Type) [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K],
  let k := Module.finrank F K
  let serves := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Y : Finset K) =>
    let n := k+1
    let point : Fin n → K := Fin.cases 0 basis
    let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
    let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
        (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
    ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
      fits n n p T 1 ∧ ∀ z ∈ Y, ∃ S : Finset (Fin p),
        fits n n 1 (fun _ => residual T S z) (k/2)
  let maximal := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Z : Finset K) =>
    (0 : K) ∉ Z ∧ serves basis bit Z ∧
      ∀ z : K, z ≠ 0 → z ∉ Z → ¬ serves basis bit (insert z Z)
  k % 2 = 1 →
    ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
    let labels := fun (W : Submodule F K) (h : K → F) (S : Finset K) =>
      ∀ w ∈ W, h w = 1 ↔ w⁻¹ ∈ S
    let seen := fun (W : Submodule F K) (h : K → F) =>
      ∃ S : Finset K, maximal basis bit S ∧ labels W h S
    let polar := fun (h : K → F) (u v : K) => h (u+v) + h u + h v
    let nullDir := fun (W : Submodule F K) (h : K → F) (u : K) =>
      h u = 0 ∧ ∀ x ∈ W, polar h u x = 0
    let flexible := fun (W : Submodule F K) (h : K → F) =>
      let profiles := Nat.card (Set.range (fun u : W => fun v : W => polar h u.val v.val))
      profiles = 1 ∨ (profiles = 4 ∧
        4 * Nat.card {w : W // h w.val = 1} = 3 * 2^(Module.finrank F W))
    ∀ (W N : Submodule F K) (h : K → F),
      2 * Module.finrank F W + 4 ≤ k → N ≤ W → seen W h →
      let a := Nat.card {u : W // nullDir W h u.val}
      let b := Nat.card N
      (∃ S : Finset K, maximal basis bit S ∧ 8*S.card = 5*2^k ∧ labels W h S ∧
        ∀ u ∈ W, u ∈ N ↔ ∀ v : K, v⁻¹ ∈ S ↔ (v+u)⁻¹ ∈ S) ↔
      (∀ u ∈ N, nullDir W h u) ∧ (a = b ∨ (flexible W h ∧ a = 2*b))) := by
  dsimp only
  intro K _ _ _ _ hodd basis bit hbit W N h hdim hNW hseen
  let k := Module.finrank (ZMod 2) K
  let serves := fun (Y : Finset K) =>
    let n := k + 1
    let point : Fin n → K := Fin.cases 0 basis
    let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
    let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
        (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
    let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
      (g.inputs.length == 2) &&
      xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
          (xor (g.op.eval [true, false]) (g.op.eval [true, true]))
    let depths := fun (width : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
      C.gates.foldl (fun (ds : List ℕ) g =>
        ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
        (List.replicate width 0)
    let fits := fun (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (t : ℕ) =>
      ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin q → ℕ),
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (n + m) C ∧
        (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nonlinear ≤ t ∧
        ∀ j : Fin q, (depths (n + m) C).getD (tap j) 0 ≤ 1 ∧
          PEqualNP.Represents.Represents (G j) ⟨C.gates, tap j⟩
    ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
      fits n n p T 1 ∧ ∀ z ∈ Y, ∃ S : Finset (Fin p),
        fits n n 1 (fun _ => residual T S z) (k / 2)
  have hserves_iff : ∀ Y : Finset K, (0 : K) ∉ Y →
      (serves Y ↔ ∃ (u : Fin 2 → K) (f : Fin 2 → K →ₗ[ZMod 2] ZMod 2),
        ∀ z ∈ Y, PEqualNP.Outside.L_meta_60343.evalS
          (PEqualNP.Outside.L_meta_60343.mkH_linear u f z⁻¹) = 1) := by
    intro Y h0Y
    have h29 := PEqualNP.Outside.L_meta_29768 K k basis bit hbit hodd 1 Y h0Y
    refine h29.trans ⟨?_, ?_⟩
    · rintro ⟨a, b, hab⟩
      refine ⟨fun j => a (0, j), fun i => b (0, i), fun z hz => ?_⟩
      exact (PEqualNP.Outside.L_meta_60343.det_sum_s1_iff
        (fun i j : Fin 1 × Fin 2 => b i (z⁻¹ * a j))).mp (hab z hz)
    · rintro ⟨u, f, huf⟩
      refine ⟨fun p => u p.2, fun p => f p.2, fun z hz => ?_⟩
      exact (PEqualNP.Outside.L_meta_60343.det_sum_s1_iff
        (fun i j : Fin 1 × Fin 2 => f i.2 (z⁻¹ * u j.2))).mpr (huf z hz)
  classical
  haveI : Finite K := Module.finite_of_finite (ZMod 2)
  haveI : Fintype K := Fintype.ofFinite K
  have hKcard : Fintype.card K = 2 ^ k := PEqualNP.Outside.L_meta_60343.card_f2_module
  have hL0_ex : ∃ L0 : W →ₗ[ZMod 2] PEqualNP.Outside.L_meta_60343.M4,
      ∀ w : W, PEqualNP.Outside.L_meta_60343.evalS (L0 w) = h w.1 := by
    rcases hseen with ⟨S0, ⟨h0S0, hsrv0, hmax0⟩, hlab0⟩
    rcases (hserves_iff S0 h0S0).mp hsrv0 with ⟨u, f, huf⟩
    let L := PEqualNP.Outside.L_meta_60343.mkH_linear u f
    have hS0_iff : ∀ v : K, v⁻¹ ∈ S0 ↔ PEqualNP.Outside.L_meta_60343.evalS (L v) = 1 := by
      intro v
      by_cases hv : v = 0
      · subst hv; simp [h0S0, PEqualNP.Outside.L_meta_60343.evalS_zero]
      · constructor
        · intro hm
          have h1 := huf v⁻¹ hm
          rwa [inv_inv] at h1
        · intro hev
          by_contra hnm
          have hne : v⁻¹ ≠ 0 := inv_ne_zero hv
          apply hmax0 v⁻¹ hne hnm
          exact (hserves_iff (insert v⁻¹ S0) (by simp [hne.symm, h0S0])).mpr ⟨u, f, fun z hz => by
            rcases Finset.mem_insert.mp hz with rfl | hzS
            · rwa [inv_inv]
            · exact huf z hzS⟩
    refine ⟨L.comp W.subtype, fun w => ?_⟩
    have hiff : h w.1 = 1 ↔ PEqualNP.Outside.L_meta_60343.evalS (L w.1) = 1 :=
      (hlab0 w.1 w.2).trans (hS0_iff w.1)
    dsimp only [LinearMap.comp_apply, Submodule.coe_subtype]
    rcases PEqualNP.Outside.L_meta_60343.f2_eq_zero_or_one (h w.1) with h1 | h1 <;>
    rcases PEqualNP.Outside.L_meta_60343.f2_eq_zero_or_one (PEqualNP.Outside.L_meta_60343.evalS (L w.1)) with h2 | h2
    · rw [h1, h2]
    · exfalso; have := hiff.mpr h2; rw [h1] at this; exact absurd this (by decide)
    · exfalso; have := hiff.mp h1; rw [h2] at this; exact absurd this (by decide)
    · rw [h1, h2]
  rcases hL0_ex with ⟨L0, hL0⟩
  let Nsub : Submodule (ZMod 2) W := Submodule.comap W.subtype N
  have hNsub_card : Nat.card Nsub = Nat.card N := by
    let e : Nsub ≃ N :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, hNW x.2⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Nat.card_congr e
  have hcore := PEqualNP.Outside.L_meta_60343.core_iff (fun w : W => h w.1) L0 hL0 Nsub
  have hLHS_iff :
      (∃ S : Finset K, ((0 : K) ∉ S ∧ serves S ∧
          ∀ z : K, z ≠ 0 → z ∉ S → ¬ serves (insert z S)) ∧
        8 * S.card = 5 * 2 ^ k ∧ (∀ w ∈ W, h w = 1 ↔ w⁻¹ ∈ S) ∧
        ∀ u ∈ W, u ∈ N ↔ ∀ v : K, v⁻¹ ∈ S ↔ (v + u)⁻¹ ∈ S) ↔
      (∃ L : W →ₗ[ZMod 2] PEqualNP.Outside.L_meta_60343.M4,
        (∀ w : W, PEqualNP.Outside.L_meta_60343.evalS (L w) = h w.1) ∧
        LinearMap.ker L = Nsub) := by
    constructor
    · rintro ⟨S, ⟨h0S, hsrvS, hmaxS⟩, hScard, hlabS, hperS⟩
      rcases (hserves_iff S h0S).mp hsrvS with ⟨u, f, huf⟩
      let L := PEqualNP.Outside.L_meta_60343.mkH_linear u f
      have hS_iff : ∀ v : K, v⁻¹ ∈ S ↔ PEqualNP.Outside.L_meta_60343.evalS (L v) = 1 := by
        intro v
        by_cases hv : v = 0
        · subst hv; simp [h0S, PEqualNP.Outside.L_meta_60343.evalS_zero]
        · constructor
          · intro hm; have := huf v⁻¹ hm; rwa [inv_inv] at this
          · intro hev
            by_contra hnm
            have hne : v⁻¹ ≠ 0 := inv_ne_zero hv
            apply hmaxS v⁻¹ hne hnm
            exact (hserves_iff (insert v⁻¹ S) (by simp [hne.symm, h0S])).mpr ⟨u, f, fun z hz => by
              rcases Finset.mem_insert.mp hz with rfl | hzS
              · rwa [inv_inv]
              · exact huf z hzS⟩
      have hS_eq_filt : S.card = (Finset.univ.filter (fun v : K =>
          PEqualNP.Outside.L_meta_60343.evalS (L v) = 1)).card := by
        apply Finset.card_bij (fun z _ => z⁻¹)
        · intro z hz
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS_iff z⁻¹).mp (by rwa [inv_inv])⟩
        · intro z1 _ z2 _ heq; exact inv_injective heq
        · intro v hv
          exact ⟨v⁻¹, (hS_iff v).mpr (Finset.mem_filter.mp hv).2, inv_inv v⟩
      have hLsurj : Function.Surjective L :=
        PEqualNP.Outside.L_meta_60343.surj_of_evalS_card L (by rw [← hS_eq_filt, hKcard]; exact hScard)
      refine ⟨L.comp W.subtype, fun w => ?_, ?_⟩
      · have hiff : h w.1 = 1 ↔ PEqualNP.Outside.L_meta_60343.evalS (L w.1) = 1 :=
          (hlabS w.1 w.2).trans (hS_iff w.1)
        dsimp only [LinearMap.comp_apply, Submodule.coe_subtype]
        rcases PEqualNP.Outside.L_meta_60343.f2_eq_zero_or_one (h w.1) with h1 | h1 <;>
        rcases PEqualNP.Outside.L_meta_60343.f2_eq_zero_or_one (PEqualNP.Outside.L_meta_60343.evalS (L w.1)) with h2 | h2
        · rw [h1, h2]
        · exfalso; have := hiff.mpr h2; rw [h1] at this; exact absurd this (by decide)
        · exfalso; have := hiff.mp h1; rw [h2] at this; exact absurd this (by decide)
        · rw [h1, h2]
      · ext w
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype, Nsub,
          Submodule.mem_comap]
        rw [hperS w.1 w.2, ← PEqualNP.Outside.L_meta_60343.period_iff_ker L hLsurj w.1]
        constructor
        · intro hp v; rw [hS_iff v, hS_iff (v + w.1)]; exact hp v
        · intro hp v; rw [← hS_iff v, ← hS_iff (v + w.1)]; exact hp v
    · rintro ⟨LW, hLW_ev, hLW_ker⟩
      rcases PEqualNP.Outside.L_meta_60343.extend_to_surj_mkH W hdim LW with ⟨u, f, hsurj, hagree⟩
      let L := PEqualNP.Outside.L_meta_60343.mkH_linear u f
      let S : Finset K := Finset.univ.filter (fun z : K =>
        PEqualNP.Outside.L_meta_60343.evalS (L z⁻¹) = 1)
      have h0S : (0 : K) ∉ S := by
        simp [S, PEqualNP.Outside.L_meta_60343.evalS_zero]
      have hS_iff : ∀ v : K, v⁻¹ ∈ S ↔ PEqualNP.Outside.L_meta_60343.evalS (L v) = 1 := by
        intro v; simp [S]
      have hsrvS : serves S := by
        rw [hserves_iff S h0S]
        exact ⟨u, f, fun z hz => (Finset.mem_filter.mp hz).2⟩
      have hmaxS : ∀ z : K, z ≠ 0 → z ∉ S → ¬ serves (insert z S) := by
        intro z hz0 hzS hsrv'
        rcases (hserves_iff (insert z S) (by simp [hz0.symm, h0S])).mp hsrv' with ⟨u', f', huf'⟩
        let L' := PEqualNP.Outside.L_meta_60343.mkH_linear u' f'
        have hdom : ∀ v : K, PEqualNP.Outside.L_meta_60343.evalS (L v) = 1 →
            PEqualNP.Outside.L_meta_60343.evalS (L' v) = 1 := by
          intro v hv
          have hvS : v⁻¹ ∈ insert z S := Finset.mem_insert_of_mem ((hS_iff v).mpr hv)
          have h1 := huf' v⁻¹ hvS
          rwa [inv_inv] at h1
        have heq := PEqualNP.Outside.L_meta_60343.surj_H_dom_eq L L' hsurj hdom
        have hz' : PEqualNP.Outside.L_meta_60343.evalS (L' z⁻¹) = 1 :=
          huf' z (Finset.mem_insert_self z S)
        have hz1 : PEqualNP.Outside.L_meta_60343.evalS (L z⁻¹) = 1 := heq z⁻¹ hz'
        exact hzS (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz1⟩)
      have hS_eq_filt : S.card = (Finset.univ.filter (fun v : K =>
          PEqualNP.Outside.L_meta_60343.evalS (L v) = 1)).card := by
        apply Finset.card_bij (fun z _ => z⁻¹)
        · intro z hz; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
        · intro z1 _ z2 _ heq; exact inv_injective heq
        · intro v hv; exact ⟨v⁻¹, (hS_iff v).mpr (Finset.mem_filter.mp hv).2, inv_inv v⟩
      have hScard : 8 * S.card = 5 * 2 ^ k := by
        have h16 := PEqualNP.Outside.L_meta_60343.surj_evalS_card L hsurj
        rw [← hS_eq_filt, hKcard] at h16
        omega
      refine ⟨S, ⟨h0S, hsrvS, hmaxS⟩, hScard, ?_, ?_⟩
      · intro w hw
        rw [hS_iff w, hagree ⟨w, hw⟩, hLW_ev ⟨w, hw⟩]
      · intro u hu
        have hu_mem : u ∈ N ↔ (⟨u, hu⟩ : W) ∈ LinearMap.ker LW := by
          rw [hLW_ker]; rfl
        rw [hu_mem, LinearMap.mem_ker, ← hagree ⟨u, hu⟩,
            ← PEqualNP.Outside.L_meta_60343.period_iff_ker L hsurj u]
        constructor
        · intro hp v; rw [hS_iff v, hS_iff (v + u)]; exact hp v
        · intro hp v; rw [← hS_iff v, ← hS_iff (v + u)]; exact hp v
  rw [hLHS_iff, hcore, hNsub_card]
  simp only [Submodule.coe_add]
  have hnull_iff : (∀ u : W, u ∈ Nsub → h u.1 = 0 ∧ ∀ x : W, h (u.1 + x.1) + h u.1 + h x.1 = 0) ↔
      (∀ u ∈ N, h u = 0 ∧ ∀ x ∈ W, h (u + x) + h u + h x = 0) := by
    constructor
    · intro h1 u huN
      rcases h1 ⟨u, hNW huN⟩ huN with ⟨h0, hp⟩
      exact ⟨h0, fun x hx => hp ⟨x, hx⟩⟩
    · intro h1 u huN
      rcases h1 u.1 huN with ⟨h0, hp⟩
      exact ⟨h0, fun x => hp x.1 x.2⟩
  have hcard_null_eq :
      Nat.card {u : W // h u.1 = 0 ∧ ∀ x : W, h (u.1 + x.1) + h u.1 + h x.1 = 0} =
      Nat.card {u : W // h u.1 = 0 ∧ ∀ x ∈ W, h (u.1 + x) + h u.1 + h x = 0} := by
    refine Nat.card_congr
      { toFun := fun ⟨u, h0, hp⟩ => ⟨u, h0, fun x hx => hp ⟨x, hx⟩⟩
        invFun := fun ⟨u, h0, hp⟩ => ⟨u, h0, fun x => hp x.1 x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hnull_iff, hcard_null_eq]
