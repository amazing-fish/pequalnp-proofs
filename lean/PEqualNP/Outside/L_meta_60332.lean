import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_60332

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

private def Good {V : Type*} [AddCommGroup V] [Module F2 V] (h : V → F2) : Prop :=
  ∃ H : V →ₗ[F2] M4, ∀ v : V, h v = evalS (H v)

private lemma split_quad_not_good (α β γ δ : F2) (h : α * β = γ * δ) :
    ¬ Good (fun x : M4 => α * x 0 + β * x 1 + x 0 * x 1 + γ * x 2 + δ * x 3 + x 2 * x 3) := by
  rintro ⟨L, hL⟩
  let q : M4 → F2 := fun x => α * x 0 + β * x 1 + x 0 * x 1 + γ * x 2 + δ * x 3 + x 2 * x 3
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hpol : ∀ y : M4, v 0 * y 1 + v 1 * y 0 + v 2 * y 3 + v 3 * y 2 = 0 := by
      intro y
      rw [← split_quad_polar α β γ δ v y]
      have h1 := hL (v + y)
      have h2 := hL v
      have h3 := hL y
      dsimp only at h1 h2 h3
      rw [h1, h2, h3, map_add, hv, zero_add, evalS_zero, add_zero, f2_add_self]
    funext i
    fin_cases i
    · have := hpol ![0, 1, 0, 0]; simpa using this
    · have := hpol ![1, 0, 0, 0]; simpa using this
    · have := hpol ![0, 0, 0, 1]; simpa using this
    · have := hpol ![0, 0, 1, 0]; simpa using this
  have hbij : Function.Bijective L := ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  have hcard10 : (Finset.univ.filter (fun x : M4 => q x = 1)).card = 10 := by
    rw [← G0_card]
    apply Finset.card_bij (fun x _ => L x)
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hL x).symm.trans (Finset.mem_filter.mp hx).2⟩
    · intro x1 _ x2 _ heq; exact hinj heq
    · intro a ha
      rcases hbij.2 a with ⟨x, rfl⟩
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hL x).trans (Finset.mem_filter.mp ha).2⟩, rfl⟩
  have hcard6 := split_quad_card α β γ δ h
  change (Finset.univ.filter (fun x : M4 => q x = 1)).card = 6 at hcard6
  omega

private lemma exists_symplectic_decomp :
    ∀ (n : ℕ) (V : Type*) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V],
      Module.finrank F2 V ≤ n →
      ∀ (B : V →ₗ[F2] V →ₗ[F2] F2), (∀ x : V, B x x = 0) →
      ∃ (m : ℕ) (R : Submodule F2 V) (e f : Fin m → V)
        (pR : V →ₗ[F2] R) (ce cf : Fin m → V →ₗ[F2] F2),
        (∀ r ∈ R, ∀ v : V, B r v = 0) ∧
        (∀ i j, B (e i) (e j) = 0) ∧
        (∀ i j, B (f i) (f j) = 0) ∧
        (∀ i j, B (e i) (f j) = if i = j then 1 else 0) ∧
        (∀ v : V, v = (pR v).1 + ∑ i : Fin m, (ce i v • e i + cf i v • f i)) := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ hdim B _
    have hsub : ∀ x : V, x = 0 := by
      have h0 : Module.finrank F2 V = 0 := by omega
      have := Module.finrank_zero_iff.mp h0
      intro x; exact Subsingleton.elim x 0
    refine ⟨0, ⊤, Fin.elim0, Fin.elim0,
      { toFun := fun v => ⟨v, trivial⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
      Fin.elim0, Fin.elim0, ?_, ?_, ?_, ?_, ?_⟩
    · intro r _ v; rw [hsub r, map_zero, LinearMap.zero_apply]
    · intro i; exact i.elim0
    · intro i; exact i.elim0
    · intro i; exact i.elim0
    · intro v; simp
  | succ n ih =>
    intro V _ _ _ hdim B halt
    have hsymm : ∀ x y : V, B x y = B y x := by
      intro x y
      have h0 := halt (x + y)
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, halt x, halt y, zero_add, add_zero] at h0
      have := eq_neg_of_add_eq_zero_left h0
      rw [f2_neg_eq] at this
      exact this.symm
    by_cases hall0 : ∀ x y : V, B x y = 0
    · refine ⟨0, ⊤, Fin.elim0, Fin.elim0,
        { toFun := fun v => ⟨v, trivial⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
        Fin.elim0, Fin.elim0, ?_, ?_, ?_, ?_, ?_⟩
      · intro r _ v; exact hall0 r v
      · intro i; exact i.elim0
      · intro i; exact i.elim0
      · intro i; exact i.elim0
      · intro v; simp
    · push Not at hall0
      rcases hall0 with ⟨x0, y0, hne0⟩
      have hBxy : B x0 y0 = 1 := by
        rcases f2_eq_zero_or_one (B x0 y0) with h | h
        · exact absurd h hne0
        · exact h
      have hByx : B y0 x0 = 1 := (hsymm y0 x0).trans hBxy
      let V' : Submodule F2 V :=
        { carrier := {v : V | B x0 v = 0 ∧ B y0 v = 0},
          zero_mem' := ⟨map_zero _, map_zero _⟩, add_mem' := fun ha hb => ⟨by rw [map_add, ha.1, hb.1, add_zero], by rw [map_add, ha.2, hb.2, add_zero]⟩,
          smul_mem' := fun r v hv => ⟨by rw [map_smul, hv.1, smul_zero], by rw [map_smul, hv.2, smul_zero]⟩ }
      have hV'_lt : Module.finrank F2 V' < Module.finrank F2 V := by
        apply Submodule.finrank_lt
        intro htop
        have hx0 : x0 ∈ V' := by rw [htop]; trivial
        have h1 : B y0 x0 = 0 := hx0.2
        rw [hByx] at h1
        exact absurd h1 (by decide)
      let π : V →ₗ[F2] V' :=
        { toFun := fun v => ⟨v + B y0 v • x0 + B x0 v • y0, by
            constructor
            · simp only [map_add, map_smul, halt x0, hBxy, smul_eq_mul, mul_zero, add_zero, mul_one, f2_add_self]
            · simp only [map_add, map_smul, hByx, halt y0, smul_eq_mul, mul_one, mul_zero, add_zero, f2_add_self]⟩
          map_add' := fun u v => Subtype.ext (by
            simp only [Submodule.coe_add, map_add, add_smul]; abel)
          map_smul' := fun r v => Subtype.ext (by
            rcases f2_eq_zero_or_one r with rfl | rfl <;> simp) }
      have hdecomp_v : ∀ v : V, v = (π v).1 + (B y0 v • x0 + B x0 v • y0) := by
        intro v
        have hself : ∀ w : V, w + w = 0 := fun w => by
          have : (2 : F2) = 0 := by decide
          calc w + w = (1 : F2) • w + (1 : F2) • w := by simp
            _ = (1 + 1 : F2) • w := (add_smul 1 1 w).symm
            _ = (2 : F2) • w := rfl
            _ = 0 := by rw [this, zero_smul]
        change v = (v + B y0 v • x0 + B x0 v • y0) + (B y0 v • x0 + B x0 v • y0)
        calc v = v + ((B y0 v • x0 + B y0 v • x0) + (B x0 v • y0 + B x0 v • y0)) := by
              rw [hself, hself, add_zero, add_zero]
          _ = (v + B y0 v • x0 + B x0 v • y0) + (B y0 v • x0 + B x0 v • y0) := by abel
      let B' : V' →ₗ[F2] V' →ₗ[F2] F2 :=
        { toFun := fun u => (B u.1).comp V'.subtype
          map_add' := fun u1 u2 => by ext v; simp
          map_smul' := fun r u => by ext v; simp }
      have hB'_alt : ∀ u : V', B' u u = 0 := fun u => halt u.1
      rcases ih V' (by omega) B' hB'_alt with
        ⟨m', R', e', f', pR', ce', cf', hR', hee', hff', hef', hdec'⟩
      let R : Submodule F2 V := R'.map V'.subtype
      let e : Fin (m' + 1) → V := Fin.cons x0 (fun i => (e' i).1)
      let f : Fin (m' + 1) → V := Fin.cons y0 (fun i => (f' i).1)
      let pR : V →ₗ[F2] R :=
        { toFun := fun v => ⟨(pR' (π v)).1.1, Submodule.mem_map.mpr ⟨(pR' (π v)).1, (pR' (π v)).2, rfl⟩⟩
          map_add' := fun u v => Subtype.ext (by simp [map_add])
          map_smul' := fun r v => Subtype.ext (by simp [map_smul]) }
      let ce : Fin (m' + 1) → V →ₗ[F2] F2 := Fin.cons (B y0) (fun i => (ce' i).comp π)
      let cf : Fin (m' + 1) → V →ₗ[F2] F2 := Fin.cons (B x0) (fun i => (cf' i).comp π)
      refine ⟨m' + 1, R, e, f, pR, ce, cf, ?_, ?_, ?_, ?_, ?_⟩
      · intro r hr v
        rcases Submodule.mem_map.mp hr with ⟨r', hr', rfl⟩
        rw [hdecomp_v v]
        simp only [Submodule.coe_subtype, map_add, map_smul, smul_eq_mul]
        have h1 : B r'.1 (π v).1 = 0 := hR' r' hr' (π v)
        have h2 : B r'.1 x0 = 0 := (hsymm r'.1 x0).trans r'.2.1
        have h3 : B r'.1 y0 = 0 := (hsymm r'.1 y0).trans r'.2.2
        rw [h1, h2, h3]; simp
      · intro i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · exact halt x0
        · exact (e' j').2.1
        · exact (hsymm _ _).trans (e' i').2.1
        · exact hee' i' j'
      · intro i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · exact halt y0
        · exact (f' j').2.2
        · exact (hsymm _ _).trans (f' i').2.2
        · exact hff' i' j'
      · intro i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · simp [e, f, hBxy]
        · simp only [e, f, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero j').symm, ↓reduceIte]
          exact (f' j').2.1
        · simp only [e, f, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero i', ↓reduceIte]
          exact (hsymm _ _).trans (e' i').2.2
        · simp only [e, f, Fin.cons_succ, Fin.succ_inj]
          exact hef' i' j'
      · intro v
        rw [Fin.sum_univ_succ]
        have hπ := congrArg (V'.subtype : V' →ₗ[F2] V) (hdec' (π v))
        simp only [map_add, map_sum, map_smul, Submodule.coe_subtype] at hπ
        have hsum_eq : (∑ i : Fin m', (ce i.succ v • e i.succ + cf i.succ v • f i.succ)) =
            ∑ i : Fin m', (ce' i (π v) • (e' i).1 + cf' i (π v) • (f' i).1) := rfl
        rw [hsum_eq]
        change v = (pR' (π v)).1.1 + ((B y0 v • x0 + B x0 v • y0) +
          ∑ i : Fin m', (ce' i (π v) • (e' i).1 + cf' i (π v) • (f' i).1))
        calc v = (π v).1 + (B y0 v • x0 + B x0 v • y0) := hdecomp_v v
          _ = ((pR' (π v)).1.1 + ∑ i : Fin m', (ce' i (π v) • (e' i).1 + cf' i (π v) • (f' i).1)) +
              (B y0 v • x0 + B x0 v • y0) := by rw [← hπ]
          _ = _ := by abel

private lemma quad_eval_pair {V : Type*} [AddCommGroup V] [Module F2 V]
    (h : V → F2) (B : V →ₗ[F2] V →ₗ[F2] F2)
    (h0 : h 0 = 0) (hpol : ∀ x y : V, h (x + y) = h x + h y + B x y)
    (a b : F2) (e f : V) (hBef : B e f = 1) :
    h (a • e + b • f) = h e * a + h f * b + a * b := by
  have hsmul : ∀ (c : F2) (v : V), h (c • v) = h v * c := fun c v => by
    rcases f2_eq_zero_or_one c with rfl | rfl <;> simp [h0]
  rw [hpol, hsmul, hsmul, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hBef]
  ring

private lemma quad_eval_two_pairs {V : Type*} [AddCommGroup V] [Module F2 V]
    (h : V → F2) (B : V →ₗ[F2] V →ₗ[F2] F2)
    (h0 : h 0 = 0) (hpol : ∀ x y : V, h (x + y) = h x + h y + B x y)
    (e1 f1 e2 f2 : V)
    (h11 : B e1 f1 = 1) (h22 : B e2 f2 = 1)
    (he12 : B e1 e2 = 0) (he1f2 : B e1 f2 = 0) (hf1e2 : B f1 e2 = 0) (hf12 : B f1 f2 = 0)
    (x : M4) :
    h (x 0 • e1 + x 1 • f1 + (x 2 • e2 + x 3 • f2)) =
    h e1 * x 0 + h f1 * x 1 + x 0 * x 1 + h e2 * x 2 + h f2 * x 3 + x 2 * x 3 := by
  rw [hpol, quad_eval_pair h B h0 hpol (x 0) (x 1) e1 f1 h11,
    quad_eval_pair h B h0 hpol (x 2) (x 3) e2 f2 h22]
  have hcross : B (x 0 • e1 + x 1 • f1) (x 2 • e2 + x 3 • f2) = 0 := by
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      he12, he1f2, hf1e2, hf12, mul_zero, add_zero]
  rw [hcross, add_zero]
  ring

private lemma good_of_rank_le_two {V : Type*} [AddCommGroup V] [Module F2 V]
    (h : V → F2) (h0 : h 0 = 0) (B : V →ₗ[F2] V →ₗ[F2] F2)
    (hpol : ∀ x y : V, h (x + y) = h x + h y + B x y)
    (R : Submodule F2 V) (hR : ∀ r ∈ R, ∀ v : V, B r v = 0)
    (e f : V) (hBef : B e f = 1)
    (pR : V →ₗ[F2] R) (ce cf : V →ₗ[F2] F2)
    (hdec : ∀ v : V, v = (pR v).1 + (ce v • e + cf v • f)) :
    Good h := by
  let γ : V →ₗ[F2] F2 :=
    { toFun := fun v => h (pR v).1
      map_add' := fun u v => by
        rw [map_add, Submodule.coe_add, hpol, hR _ (pR u).2, add_zero]
      map_smul' := fun r v => by
        rcases f2_eq_zero_or_one r with rfl | rfl <;> simp [h0] }
  have hval : ∀ v : V, h v = γ v + h e * ce v + h f * cf v + ce v * cf v := by
    intro v
    conv_lhs => rw [hdec v]
    rw [hpol, hR _ (pR v).2, add_zero, quad_eval_pair h B h0 hpol (ce v) (cf v) e f hBef]
    change h (pR v).1 + (h e * ce v + h f * cf v + ce v * cf v) =
      h (pR v).1 + h e * ce v + h f * cf v + ce v * cf v
    ring
  rcases f2_eq_zero_or_one (h e) with he | he <;> rcases f2_eq_zero_or_one (h f) with hf | hf
  · refine ⟨LinearMap.pi ![γ, ce, cf, 0], fun v => ?_⟩
    rw [hval v, he, hf]; simp [evalS]
  · refine ⟨LinearMap.pi ![γ, cf, ce + cf, 0], fun v => ?_⟩
    rw [hval v, he, hf]
    simp [evalS]
    have hsq := f2_mul_self (cf v)
    calc γ v + cf v + ce v * cf v = γ v + (cf v * ce v + cf v * cf v) := by rw [hsq]; ring
      _ = γ v + cf v * (ce v + cf v) := by ring
  · refine ⟨LinearMap.pi ![γ, ce, cf + ce, 0], fun v => ?_⟩
    rw [hval v, he, hf]
    simp [evalS]
    have hsq := f2_mul_self (ce v)
    calc γ v + ce v + ce v * cf v = γ v + (ce v * cf v + ce v * ce v) := by rw [hsq]; ring
      _ = γ v + ce v * (cf v + ce v) := by ring
  · refine ⟨LinearMap.pi ![ce, γ, γ, cf], fun v => ?_⟩
    rw [hval v, he, hf]
    simp [evalS]
    rw [f2_mul_self (γ v)]
    ring

private lemma good_iff_dim_le_four {V : Type*} [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V] (h : V → F2) :
    Good h ↔ ∀ W : Submodule F2 V, Module.finrank F2 W ≤ 4 → Good (fun w : W => h w.1) := by
  classical
  constructor
  · rintro ⟨H, hH⟩ W _
    exact ⟨H.comp W.subtype, fun w => hH w.1⟩
  · intro hloc
    have h0 : h 0 = 0 := by
      have hbot : Module.finrank F2 (⊥ : Submodule F2 V) ≤ 4 := by simp
      rcases hloc ⊥ hbot with ⟨H, hH⟩
      have := hH 0
      simpa [evalS_zero] using this
    let Bf : V → V → F2 := fun x y => h (x + y) + h x + h y
    have hBf_add : ∀ x y z : V, Bf (x + y) z = Bf x z + Bf y z := by
      intro x y z
      let W : Submodule F2 V := Submodule.span F2 ({x, y, z} : Set V)
      have hWdim : Module.finrank F2 W ≤ 4 := by
        have h1 : Module.finrank F2 W ≤ ({x, y, z} : Finset V).card := by
          have hsp : W = Submodule.span F2 (({x, y, z} : Finset V) : Set V) := by
            simp [W]
          rw [hsp]
          have hle := finrank_span_le_card (R := F2) (({x, y, z} : Finset V) : Set V)
          have htf : (({x, y, z} : Finset V) : Set V).toFinset = {x, y, z} := by ext w; simp
          rw [htf] at hle
          exact hle
        have h2 : ({x, y, z} : Finset V).card ≤ 3 :=
          le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_le_two 1)
        omega
      rcases hloc W hWdim with ⟨H, hH⟩
      have hxW : x ∈ W := Submodule.subset_span (by simp)
      have hyW : y ∈ W := Submodule.subset_span (by simp)
      have hzW : z ∈ W := Submodule.subset_span (by simp)
      let wx : W := ⟨x, hxW⟩
      let wy : W := ⟨y, hyW⟩
      let wz : W := ⟨z, hzW⟩
      have h1 := evalS_polar_add (H wx) (H wy) (H wz)
      have hxy : h (x + y) = evalS (H wx + H wy) := by
        rw [← map_add]; exact hH (wx + wy)
      have hxz : h (x + z) = evalS (H wx + H wz) := by
        rw [← map_add]; exact hH (wx + wz)
      have hyz : h (y + z) = evalS (H wy + H wz) := by
        rw [← map_add]; exact hH (wy + wz)
      have hxyz : h (x + y + z) = evalS (H wx + H wy + H wz) := by
        rw [← map_add, ← map_add]; exact hH (wx + wy + wz)
      have hx' : h x = evalS (H wx) := hH wx
      have hy' : h y = evalS (H wy) := hH wy
      have hz' : h z = evalS (H wz) := hH wz
      dsimp only [Bf]
      rw [hxyz, hxy, hxz, hyz, hx', hy', hz']
      have hsum : (evalS (H wx + H wy + H wz) + evalS (H wx + H wy) + evalS (H wz)) +
          ((evalS (H wx + H wz) + evalS (H wx) + evalS (H wz)) +
           (evalS (H wy + H wz) + evalS (H wy) + evalS (H wz))) = 0 := by
        have h2z : evalS (H wz) + evalS (H wz) = 0 := f2_add_self _
        calc _ = (evalS (H wx + H wy + H wz) + evalS (H wx + H wy) + evalS (H wx + H wz) +
                  evalS (H wy + H wz) + evalS (H wx) + evalS (H wy) + evalS (H wz)) +
                  (evalS (H wz) + evalS (H wz)) := by ring
          _ = 0 + 0 := by rw [h1, h2z]
          _ = 0 := add_zero 0
      have := eq_neg_of_add_eq_zero_left hsum
      rw [f2_neg_eq] at this
      exact this
    have hBf_symm : ∀ x y : V, Bf x y = Bf y x := fun x y => by
      dsimp only [Bf]; rw [add_comm x y]; ring
    let B : V →ₗ[F2] V →ₗ[F2] F2 :=
      { toFun := fun x =>
          { toFun := fun y => Bf x y
            map_add' := fun y1 y2 => by rw [hBf_symm x (y1 + y2), hBf_add, hBf_symm y1 x, hBf_symm y2 x]
            map_smul' := fun r y => by
              rcases f2_eq_zero_or_one r with rfl | rfl
              · simp [Bf, h0, f2_add_self]
              · simp }
        map_add' := fun x1 x2 => by ext y; exact hBf_add x1 x2 y
        map_smul' := fun r x => by
          ext y
          rcases f2_eq_zero_or_one r with rfl | rfl
          · simp [Bf, h0, f2_add_self]
          · simp }
    have hB_symm : ∀ x y : V, B x y = B y x := hBf_symm
    have hB_alt : ∀ x : V, B x x = 0 := fun x => by
      change h (x + x) + h x + h x = 0
      have hxx : x + x = 0 := by
        have h2 : (2 : F2) = 0 := by decide
        calc x + x = (1 : F2) • x + (1 : F2) • x := by simp
          _ = (2 : F2) • x := (add_smul 1 1 x).symm
          _ = 0 := by rw [h2, zero_smul]
      rw [hxx, h0, zero_add, f2_add_self]
    have hpol : ∀ x y : V, h (x + y) = h x + h y + B x y := fun x y => by
      change h (x + y) = h x + h y + (h (x + y) + h x + h y)
      calc h (x + y) = h (x + y) + (h x + h x) + (h y + h y) := by
            rw [f2_add_self, f2_add_self, add_zero, add_zero]
        _ = h x + h y + (h (x + y) + h x + h y) := by ring
    rcases exists_symplectic_decomp (Module.finrank F2 V) V le_rfl B hB_alt with
      ⟨m, R, e, f, pR, ce, cf, hR, hee, hff, hef, hdec⟩
    have hno_split : ∀ (e1 f1 e2 f2 : V),
        B e1 f1 = 1 → B e2 f2 = 1 →
        B e1 e2 = 0 → B e1 f2 = 0 → B f1 e2 = 0 → B f1 f2 = 0 →
        h e1 * h f1 ≠ h e2 * h f2 := by
      intro e1 f1 e2 f2 h11 h22 he12 he1f2 hf1e2 hf12 harf
      let W : Submodule F2 V := Submodule.span F2 ({e1, f1, e2, f2} : Set V)
      have hWdim : Module.finrank F2 W ≤ 4 := by
        have hsp : W = Submodule.span F2 (({e1, f1, e2, f2} : Finset V) : Set V) := by simp [W]
        rw [hsp]
        have h1 := finrank_span_le_card (R := F2) (({e1, f1, e2, f2} : Finset V) : Set V)
        have htf : (({e1, f1, e2, f2} : Finset V) : Set V).toFinset = {e1, f1, e2, f2} := by ext w; simp
        rw [htf] at h1
        have h2 : ({e1, f1, e2, f2} : Finset V).card ≤ 4 :=
          le_trans (Finset.card_insert_le _ _)
            (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _)
              (Nat.add_le_add_right Finset.card_le_two 1)) 1)
        omega
      rcases hloc W hWdim with ⟨HW, hHW⟩
      let φ : M4 →ₗ[F2] W :=
        { toFun := fun x => ⟨x 0 • e1 + x 1 • f1 + (x 2 • e2 + x 3 • f2), by
            have he1W : e1 ∈ W := Submodule.subset_span (by simp)
            have hf1W : f1 ∈ W := Submodule.subset_span (by simp)
            have he2W : e2 ∈ W := Submodule.subset_span (by simp)
            have hf2W : f2 ∈ W := Submodule.subset_span (by simp)
            exact W.add_mem (W.add_mem (W.smul_mem _ he1W) (W.smul_mem _ hf1W))
              (W.add_mem (W.smul_mem _ he2W) (W.smul_mem _ hf2W))⟩
          map_add' := fun x y => Subtype.ext (by
            simp only [Submodule.coe_add, Pi.add_apply, add_smul]; abel)
          map_smul' := fun r x => Subtype.ext (by rcases f2_eq_zero_or_one r with rfl | rfl <;> simp) }
      apply split_quad_not_good (h e1) (h f1) (h e2) (h f2) harf
      refine ⟨HW.comp φ, fun x => ?_⟩
      dsimp only
      rw [← quad_eval_two_pairs h B h0 hpol e1 f1 e2 f2 h11 h22 he12 he1f2 hf1e2 hf12 x]
      exact hHW (φ x)
    match m with
    | 0 =>
      have hlin : ∀ u v : V, h (u + v) = h u + h v := by
        intro u v
        rw [hpol]
        have hu : u = (pR u).1 := by simpa using hdec u
        rw [hu, hR _ (pR u).2, add_zero]
      let lh : V →ₗ[F2] F2 :=
        { toFun := h
          map_add' := hlin
          map_smul' := fun r v => by rcases f2_eq_zero_or_one r with rfl | rfl <;> simp [h0] }
      refine ⟨LinearMap.pi ![lh, 0, 0, 0], fun v => ?_⟩
      simp [evalS, lh]
    | 1 =>
      have hdec1 : ∀ v : V, v = (pR v).1 + (ce 0 v • e 0 + cf 0 v • f 0) := by
        intro v; simpa using hdec v
      exact good_of_rank_le_two h h0 B hpol R hR (e 0) (f 0) (by simpa using hef 0 0) pR (ce 0) (cf 0) hdec1
    | 2 =>
      have harf_ne : h (e 0) * h (f 0) ≠ h (e 1) * h (f 1) :=
        hno_split (e 0) (f 0) (e 1) (f 1) (by simpa using hef 0 0) (by simpa using hef 1 1)
          (hee 0 1) (by simpa using hef 0 1) (by rw [hB_symm]; simpa using hef 1 0) (hff 0 1)
      have hR_zero : ∀ r ∈ R, h r = 0 := by
        intro r hr
        by_contra hr0
        have hr1 : h r = 1 := by
          rcases f2_eq_zero_or_one (h r) with h1 | h1
          · exact absurd h1 hr0
          · exact h1
        have hB_r : ∀ v : V, B r v = 0 := hR r hr
        have hB_vr : ∀ v : V, B v r = 0 := fun v => (hB_symm v r).trans (hB_r v)
        rcases f2_eq_zero_or_one (h (e 0) * h (f 0)) with ha0 | ha0
        · have ha1 : h (e 1) * h (f 1) = 1 := by
            rcases f2_eq_zero_or_one (h (e 1) * h (f 1)) with h1 | h1
            · exact absurd (ha0.trans h1.symm) harf_ne
            · exact h1
          have he1_1 : h (e 1) = 1 := by
            rcases f2_eq_zero_or_one (h (e 1)) with h1 | h1
            · rw [h1, zero_mul] at ha1; exact absurd ha1 (by decide)
            · exact h1
          have hne := hno_split (e 0) (f 0) (e 1 + r) (f 1)
            (by simpa using hef 0 0)
            (by rw [map_add, LinearMap.add_apply, hB_r, add_zero]; simpa using hef 1 1)
            (by rw [map_add, hB_vr, add_zero]; exact hee 0 1)
            (by simpa using hef 0 1)
            (by rw [map_add, hB_vr, add_zero, hB_symm]; simpa using hef 1 0)
            (hff 0 1)
          have hshift : h (e 1 + r) = 0 := by
            rw [hpol, he1_1, hr1, hB_vr, add_zero, f2_add_self]
          rw [hshift, zero_mul] at hne
          exact hne ha0
        · have ha1 : h (e 1) * h (f 1) = 0 := by
            rcases f2_eq_zero_or_one (h (e 1) * h (f 1)) with h1 | h1
            · exact h1
            · exact absurd (ha0.trans h1.symm) harf_ne
          have he0_1 : h (e 0) = 1 := by
            rcases f2_eq_zero_or_one (h (e 0)) with h1 | h1
            · rw [h1, zero_mul] at ha0; exact absurd ha0 (by decide)
            · exact h1
          have hne := hno_split (e 0 + r) (f 0) (e 1) (f 1)
            (by rw [map_add, LinearMap.add_apply, hB_r, add_zero]; simpa using hef 0 0)
            (by simpa using hef 1 1)
            (by rw [map_add, LinearMap.add_apply, hB_r, add_zero]; exact hee 0 1)
            (by rw [map_add, LinearMap.add_apply, hB_r, add_zero]; simpa using hef 0 1)
            (by rw [hB_symm]; simpa using hef 1 0)
            (hff 0 1)
          have hshift : h (e 0 + r) = 0 := by
            rw [hpol, he0_1, hr1, hB_vr, add_zero, f2_add_self]
          rw [hshift, zero_mul] at hne
          exact hne ha1.symm
      let U : Submodule F2 V := Submodule.span F2 ({e 0, f 0, e 1, f 1} : Set V)
      have hUdim : Module.finrank F2 U ≤ 4 := by
        have hsp : U = Submodule.span F2 (({e 0, f 0, e 1, f 1} : Finset V) : Set V) := by simp [U]
        rw [hsp]
        have h1 := finrank_span_le_card (R := F2) (({e 0, f 0, e 1, f 1} : Finset V) : Set V)
        have htf : (({e 0, f 0, e 1, f 1} : Finset V) : Set V).toFinset = {e 0, f 0, e 1, f 1} := by ext w; simp
        rw [htf] at h1
        have h2 : ({e 0, f 0, e 1, f 1} : Finset V).card ≤ 4 :=
          le_trans (Finset.card_insert_le _ _)
            (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _)
              (Nat.add_le_add_right Finset.card_le_two 1)) 1)
        omega
      rcases hloc U hUdim with ⟨HU, hHU⟩
      let projU : V →ₗ[F2] U :=
        { toFun := fun v => ⟨(ce 0 v • e 0 + cf 0 v • f 0) + (ce 1 v • e 1 + cf 1 v • f 1), by
            have he0 : e 0 ∈ U := Submodule.subset_span (by simp)
            have hf0 : f 0 ∈ U := Submodule.subset_span (by simp)
            have he1 : e 1 ∈ U := Submodule.subset_span (by simp)
            have hf1 : f 1 ∈ U := Submodule.subset_span (by simp)
            exact U.add_mem (U.add_mem (U.smul_mem _ he0) (U.smul_mem _ hf0))
              (U.add_mem (U.smul_mem _ he1) (U.smul_mem _ hf1))⟩
          map_add' := fun u v => Subtype.ext (by
            simp only [Submodule.coe_add, map_add, add_smul]; abel)
          map_smul' := fun r v => Subtype.ext (by rcases f2_eq_zero_or_one r with rfl | rfl <;> simp) }
      refine ⟨HU.comp projU, fun v => ?_⟩
      have hdv : v = (pR v).1 + (projU v).1 := by
        simpa [Fin.sum_univ_two, projU] using hdec v
      conv_lhs => rw [hdv]
      rw [hpol, hR_zero _ (pR v).2, hR _ (pR v).2, zero_add, add_zero]
      exact hHU (projU v)
    | m' + 3 =>
      exfalso
      let i0 : Fin (m' + 3) := ⟨0, by omega⟩
      let i1 : Fin (m' + 3) := ⟨1, by omega⟩
      let i2 : Fin (m' + 3) := ⟨2, by omega⟩
      have h01 : i0 ≠ i1 := fun h => by
        have hv : (0 : ℕ) = 1 := congrArg Fin.val h; omega
      have h02 : i0 ≠ i2 := fun h => by
        have hv : (0 : ℕ) = 2 := congrArg Fin.val h; omega
      have h12 : i1 ≠ i2 := fun h => by
        have hv : (1 : ℕ) = 2 := congrArg Fin.val h; omega
      have hne01 : h (e i0) * h (f i0) ≠ h (e i1) * h (f i1) :=
        hno_split (e i0) (f i0) (e i1) (f i1) (by simp [hef]) (by simp [hef])
          (hee i0 i1) (by simp [hef, h01]) (by rw [hB_symm]; simp [hef, h01.symm]) (hff i0 i1)
      have hne02 : h (e i0) * h (f i0) ≠ h (e i2) * h (f i2) :=
        hno_split (e i0) (f i0) (e i2) (f i2) (by simp [hef]) (by simp [hef])
          (hee i0 i2) (by simp [hef, h02]) (by rw [hB_symm]; simp [hef, h02.symm]) (hff i0 i2)
      have hne12 : h (e i1) * h (f i1) ≠ h (e i2) * h (f i2) :=
        hno_split (e i1) (f i1) (e i2) (f i2) (by simp [hef]) (by simp [hef])
          (hee i1 i2) (by simp [hef, h12]) (by rw [hB_symm]; simp [hef, h12.symm]) (hff i1 i2)
      rcases f2_eq_zero_or_one (h (e i0) * h (f i0)) with a0 | a0 <;>
      rcases f2_eq_zero_or_one (h (e i1) * h (f i1)) with a1 | a1 <;>
      rcases f2_eq_zero_or_one (h (e i2) * h (f i2)) with a2 | a2
      · exact hne01 (a0.trans a1.symm)
      · exact hne01 (a0.trans a1.symm)
      · exact hne02 (a0.trans a2.symm)
      · exact hne12 (a1.trans a2.symm)
      · exact hne12 (a1.trans a2.symm)
      · exact hne02 (a0.trans a2.symm)
      · exact hne01 (a0.trans a1.symm)
      · exact hne01 (a0.trans a1.symm)

private lemma good_of_dim_le_three {W : Type*} [AddCommGroup W] [Module F2 W]
    [FiniteDimensional F2 W] (hWdim : Module.finrank F2 W ≤ 3)
    (h : W → F2) (h0 : h 0 = 0) (B : W →ₗ[F2] W →ₗ[F2] F2)
    (hB_alt : ∀ x : W, B x x = 0)
    (hpol : ∀ x y : W, h (x + y) = h x + h y + B x y) :
    Good h := by
  rcases exists_symplectic_decomp (Module.finrank F2 W) W le_rfl B hB_alt with
    ⟨m, R, e, f, pR, ce, cf, hR, hee, hff, hef, hdec⟩
  have hm_le : 2 * m ≤ Module.finrank F2 W := by
    let ψ : (Fin m × Fin 2 → F2) →ₗ[F2] W :=
      { toFun := fun c => ∑ i : Fin m, (c (i, 0) • e i + c (i, 1) • f i)
        map_add' := fun c1 c2 => by simp [add_smul, Finset.sum_add_distrib, add_assoc, add_left_comm]
        map_smul' := fun r c => by
          rcases f2_eq_zero_or_one r with rfl | rfl <;> simp }
    have hinj : Function.Injective ψ := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      funext ⟨i, b⟩
      fin_cases b
      · have hB := congrArg (fun v => B v (f i)) hc
        simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, map_zero, LinearMap.zero_apply,
          map_sum, LinearMap.sum_apply, map_add, LinearMap.add_apply, map_smul,
          LinearMap.smul_apply, smul_eq_mul, hff, mul_zero, add_zero, hef] at hB
        rw [Finset.sum_eq_single i] at hB
        · simpa using hB
        · intro j _ hji; simp [hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · have hB := congrArg (fun v => B (e i) v) hc
        simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, map_zero, map_sum, map_add, map_smul,
          smul_eq_mul, hee, mul_zero, zero_add, hef] at hB
        rw [Finset.sum_eq_single i] at hB
        · simpa using hB
        · intro j _ hji; simp [hji.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul, mul_one] at hle
    omega
  match m with
  | 0 =>
    have hlin : ∀ u v : W, h (u + v) = h u + h v := by
      intro u v
      rw [hpol]
      have hu : u = (pR u).1 := by simpa using hdec u
      rw [hu, hR _ (pR u).2, add_zero]
    let lh : W →ₗ[F2] F2 :=
      { toFun := h
        map_add' := hlin
        map_smul' := fun r w => by rcases f2_eq_zero_or_one r with rfl | rfl <;> simp [h0] }
    refine ⟨LinearMap.pi ![lh, 0, 0, 0], fun w => ?_⟩
    simp [evalS, lh]
  | 1 =>
    have hdec1 : ∀ v : W, v = (pR v).1 + (ce 0 v • e 0 + cf 0 v • f 0) := by
      intro v; simpa using hdec v
    exact good_of_rank_le_two h h0 B hpol R hR (e 0) (f 0)
      (by simpa using hef 0 0) pR (ce 0) (cf 0) hdec1
  | m' + 2 =>
    omega

private lemma exists_sharp_counterexample {V : Type*} [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V] (hd : 4 ≤ Module.finrank F2 V) :
    ∃ h : V → F2, ¬ Good h ∧
      ∀ W : Submodule F2 V, Module.finrank F2 W ≤ 3 → Good (fun w : W => h w.1) := by
  let b := Module.finBasis F2 V
  let π : V →ₗ[F2] M4 :=
    { toFun := fun v i => b.repr v ⟨i.val, lt_of_lt_of_le i.isLt hd⟩
      map_add' := fun u v => by ext i; simp
      map_smul' := fun r v => by ext i; simp }
  let q : M4 → F2 := fun x => x 0 * x 1 + x 2 * x 3
  let h : V → F2 := fun v => q (π v)
  refine ⟨h, ?_, ?_⟩
  · rintro ⟨H, hH⟩
    let ι : M4 →ₗ[F2] V :=
      { toFun := fun x => ∑ i : Fin 4, x i • b ⟨i.val, lt_of_lt_of_le i.isLt hd⟩
        map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r x => by simp [Finset.smul_sum, mul_smul] }
    have hπι : ∀ x : M4, π (ι x) = x := by
      intro x; ext i
      change π (∑ j : Fin 4, x j • b ⟨j.val, lt_of_lt_of_le j.isLt hd⟩) i = x i
      rw [map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, π, LinearMap.coe_mk,
        AddHom.coe_mk, Module.Basis.repr_self, Finsupp.single_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        have hne : (⟨j.val, lt_of_lt_of_le j.isLt hd⟩ : Fin (Module.finrank F2 V)) ≠
            ⟨i.val, lt_of_lt_of_le i.isLt hd⟩ := fun heq =>
          hji (Fin.ext (congrArg (Fin.val : Fin (Module.finrank F2 V) → ℕ) heq))
        simp [hne]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    apply split_quad_not_good 0 0 0 0 rfl
    refine ⟨H.comp ι, fun x => ?_⟩
    have := hH (ι x)
    simpa [h, q, hπι x] using this
  · intro W hWdim
    have h0 : h 0 = 0 := by simp [h, q]
    let B : W →ₗ[F2] W →ₗ[F2] F2 :=
      { toFun := fun x =>
          { toFun := fun y =>
              π x.1 0 * π y.1 1 + π x.1 1 * π y.1 0 + π x.1 2 * π y.1 3 + π x.1 3 * π y.1 2
            map_add' := fun y1 y2 => by simp [map_add]; ring
            map_smul' := fun r y => by rcases f2_eq_zero_or_one r with rfl | rfl <;> simp }
        map_add' := fun x1 x2 => by ext y; simp [map_add]; ring
        map_smul' := fun r x => by ext y; rcases f2_eq_zero_or_one r with rfl | rfl <;> simp }
    have hB_alt : ∀ x : W, B x x = 0 := fun x => by
      dsimp only [B, LinearMap.coe_mk, AddHom.coe_mk]
      have h1 : π x.1 0 * π x.1 1 + π x.1 1 * π x.1 0 = 0 := by
        rw [mul_comm (π x.1 1)]; exact f2_add_self _
      have h2 : π x.1 2 * π x.1 3 + π x.1 3 * π x.1 2 = 0 := by
        rw [mul_comm (π x.1 3)]; exact f2_add_self _
      calc _ = (π x.1 0 * π x.1 1 + π x.1 1 * π x.1 0) + (π x.1 2 * π x.1 3 + π x.1 3 * π x.1 2) := by ring
        _ = 0 + 0 := by rw [h1, h2]
        _ = 0 := add_zero 0
    have hpol : ∀ x y : W, h (x + y).1 = h x.1 + h y.1 + B x y := fun x y => by
      have hp := split_quad_polar 0 0 0 0 (π x.1) (π y.1)
      simp only [zero_mul, zero_add] at hp
      have hsum : h (x + y).1 + h x.1 + h y.1 = B x y := by
        simpa [h, q, B, map_add] using hp
      rw [← hsum]
      calc h (x + y).1 = h (x + y).1 + (h x.1 + h x.1) + (h y.1 + h y.1) := by
            rw [f2_add_self, f2_add_self, add_zero, add_zero]
        _ = h x.1 + h y.1 + (h (x + y).1 + h x.1 + h y.1) := by ring
    exact good_of_dim_le_three hWdim (fun w : W => h w.1) h0 B hB_alt hpol

end PEqualNP.Outside.L_meta_60332

theorem PEqualNP.Outside.L_meta_60332 : (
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
    ∀ V : Submodule F K,
    let d := Module.finrank F V
    2*d+4 ≤ k →
    let realizes := fun (W : Submodule F K) (h : K → F) =>
      ∃ S : Finset K, maximal basis bit S ∧
        ∀ w ∈ W, h w = 1 ↔ w⁻¹ ∈ S
    (∀ h : K → F, realizes V h ↔
      ∀ W : Submodule F K, W ≤ V → Module.finrank F W ≤ 4 → realizes W h) ∧
    (4 ≤ d → ∃ h : K → F, ¬ realizes V h ∧
      ∀ W : Submodule F K, W ≤ V → Module.finrank F W ≤ 3 → realizes W h)) := by
  dsimp only
  intro K _ _ _ _ hodd basis bit hbit V hdim
  let k := Module.finrank (ZMod 2) K
  let serves := fun (basis : Module.Basis (Fin k) (ZMod 2) K) (bit : K →ₗ[ZMod 2] ZMod 2) (Y : Finset K) =>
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
  let maximal := fun (Z : Finset K) =>
    (0 : K) ∉ Z ∧ serves basis bit Z ∧
      ∀ z : K, z ≠ 0 → z ∉ Z → ¬ serves basis bit (insert z Z)
  have hserves_iff : ∀ Y : Finset K, (0 : K) ∉ Y →
      (serves basis bit Y ↔ ∃ (u : Fin 2 → K) (f : Fin 2 → K →ₗ[ZMod 2] ZMod 2),
        ∀ z ∈ Y, PEqualNP.Outside.L_meta_60332.evalS
          (PEqualNP.Outside.L_meta_60332.mkH_linear u f z⁻¹) = 1) := by
    intro Y h0Y
    have h29 := PEqualNP.Outside.L_meta_29768 K k basis bit hbit hodd 1 Y h0Y
    refine h29.trans ⟨?_, ?_⟩
    · rintro ⟨a, b, hab⟩
      refine ⟨fun j => a (0, j), fun i => b (0, i), fun z hz => ?_⟩
      exact (PEqualNP.Outside.L_meta_60332.det_sum_s1_iff
        (fun i j : Fin 1 × Fin 2 => b i (z⁻¹ * a j))).mp (hab z hz)
    · rintro ⟨u, f, huf⟩
      refine ⟨fun p => u p.2, fun p => f p.2, fun z hz => ?_⟩
      exact (PEqualNP.Outside.L_meta_60332.det_sum_s1_iff
        (fun i j : Fin 1 × Fin 2 => f i.2 (z⁻¹ * u j.2))).mpr (huf z hz)
  classical
  have : Finite K := Module.finite_of_finite (ZMod 2)
  haveI : Fintype K := Fintype.ofFinite K
  have hreal_iff : ∀ (W : Submodule (ZMod 2) K), W ≤ V → ∀ (h : K → ZMod 2),
      (∃ S : Finset K, maximal S ∧ ∀ w ∈ W, h w = 1 ↔ w⁻¹ ∈ S) ↔
      PEqualNP.Outside.L_meta_60332.Good (fun w : W => h w.1) := by
    intro W hWV h
    constructor
    · rintro ⟨S, ⟨h0S, hsrvS, hmaxS⟩, hmatch⟩
      rcases (hserves_iff S h0S).mp hsrvS with ⟨u, f, huf⟩
      let H := PEqualNP.Outside.L_meta_60332.mkH_linear u f
      have hS_eq : ∀ z : K, z ≠ 0 → (z ∈ S ↔ PEqualNP.Outside.L_meta_60332.evalS (H z⁻¹) = 1) := by
        intro z hz0
        constructor
        · exact huf z
        · intro hev
          by_contra hzS
          have h0ins : (0 : K) ∉ insert z S := by simp [Ne.symm hz0, h0S]
          apply hmaxS z hz0 hzS
          rw [hserves_iff (insert z S) h0ins]
          refine ⟨u, f, fun y hy => ?_⟩
          rcases Finset.mem_insert.mp hy with rfl | hyS
          · exact hev
          · exact huf y hyS
      refine ⟨H.comp W.subtype, fun w => ?_⟩
      dsimp only
      by_cases hw0 : w.1 = 0
      · have hw_not : w.1⁻¹ ∉ S := by rw [hw0, inv_zero]; exact h0S
        have hnot1 : h w.1 ≠ 1 := fun h1 => hw_not ((hmatch w.1 w.2).mp h1)
        have hzero : h w.1 = 0 := by
          rcases PEqualNP.Outside.L_meta_60332.f2_eq_zero_or_one (h w.1) with h0 | h1
          · exact h0
          · exact absurd h1 hnot1
        rw [hzero]; simp [hw0, PEqualNP.Outside.L_meta_60332.evalS_zero]
      · have hwinv0 : w.1⁻¹ ≠ 0 := inv_ne_zero hw0
        have hiff : h w.1 = 1 ↔ PEqualNP.Outside.L_meta_60332.evalS (H w.1) = 1 := by
          have h1 := hmatch w.1 w.2
          have h2 := hS_eq w.1⁻¹ hwinv0
          rw [inv_inv] at h2
          exact h1.trans h2
        rcases PEqualNP.Outside.L_meta_60332.f2_eq_zero_or_one (h w.1) with h0 | h1 <;>
        rcases PEqualNP.Outside.L_meta_60332.f2_eq_zero_or_one
          (PEqualNP.Outside.L_meta_60332.evalS (H w.1)) with e0 | e1
        · exact h0.trans e0.symm
        · exfalso; have := hiff.mpr e1; rw [h0] at this; exact absurd this (by decide)
        · exfalso; have := hiff.mp h1; rw [e0] at this; exact absurd this (by decide)
        · exact h1.trans e1.symm
    · rintro ⟨HW, hHW⟩
      have hWdim : 2 * Module.finrank (ZMod 2) W + 4 ≤ Module.finrank (ZMod 2) K := by
        have hle := Submodule.finrank_mono hWV
        omega
      rcases PEqualNP.Outside.L_meta_60332.extend_to_surj_mkH W hWdim HW with ⟨u, f, hsurj, hagree⟩
      let H := PEqualNP.Outside.L_meta_60332.mkH_linear u f
      let S : Finset K := Finset.univ.filter (fun z : K =>
        z ≠ 0 ∧ PEqualNP.Outside.L_meta_60332.evalS (H z⁻¹) = 1)
      have h0S : (0 : K) ∉ S := by simp [S]
      have hsrvS : serves basis bit S := by
        rw [hserves_iff S h0S]
        exact ⟨u, f, fun z hz => (Finset.mem_filter.mp hz).2.2⟩
      have hmaxS : maximal S := by
        refine ⟨h0S, hsrvS, fun z hz0 hzS hsrv' => ?_⟩
        have h0ins : (0 : K) ∉ insert z S := by simp [Ne.symm hz0, h0S]
        rcases (hserves_iff (insert z S) h0ins).mp hsrv' with ⟨u', f', huf'⟩
        let H' := PEqualNP.Outside.L_meta_60332.mkH_linear u' f'
        have hdom : ∀ v : K, PEqualNP.Outside.L_meta_60332.evalS (H v) = 1 →
            PEqualNP.Outside.L_meta_60332.evalS (H' v) = 1 := by
          intro v hv
          have hv0 : v ≠ 0 := by
            intro h0; rw [h0, map_zero, PEqualNP.Outside.L_meta_60332.evalS_zero] at hv
            exact absurd hv (by decide)
          have hmem : v⁻¹ ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, inv_ne_zero hv0, by rw [inv_inv]; exact hv⟩
          have h1 := huf' v⁻¹ (Finset.mem_insert_of_mem hmem)
          rwa [inv_inv] at h1
        have heq := PEqualNP.Outside.L_meta_60332.surj_H_dom_eq H H' hsurj hdom
        have hz_ev' : PEqualNP.Outside.L_meta_60332.evalS (H' z⁻¹) = 1 :=
          huf' z (Finset.mem_insert_self z S)
        have hz_ev : PEqualNP.Outside.L_meta_60332.evalS (H z⁻¹) = 1 := heq z⁻¹ hz_ev'
        exact hzS (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz0, hz_ev⟩)
      refine ⟨S, hmaxS, fun w hwW => ?_⟩
      have hhw : h w = PEqualNP.Outside.L_meta_60332.evalS (H w) := by
        rw [hagree ⟨w, hwW⟩]; exact hHW ⟨w, hwW⟩
      rw [hhw]
      by_cases hw0 : w = 0
      · subst hw0
        simp [S, PEqualNP.Outside.L_meta_60332.evalS_zero]
      · simp [S, inv_ne_zero hw0, inv_inv]
  have hcomap_finrank : ∀ W : Submodule (ZMod 2) K, W ≤ V →
      Module.finrank (ZMod 2) (W.comap V.subtype) = Module.finrank (ZMod 2) W := by
    intro W hWV
    let e : W ≃ₗ[ZMod 2] (W.comap V.subtype) :=
      { toFun := fun w => ⟨⟨w.1, hWV w.2⟩, w.2⟩
        invFun := fun w => ⟨w.1.1, w.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact e.finrank_eq.symm
  constructor
  · intro h
    rw [hreal_iff V le_rfl h, PEqualNP.Outside.L_meta_60332.good_iff_dim_le_four]
    constructor
    · intro hloc W hWV hWdim
      rw [hreal_iff W hWV h]
      let W' : Submodule (ZMod 2) V := W.comap V.subtype
      have hW'dim : Module.finrank (ZMod 2) W' ≤ 4 := by
        rw [hcomap_finrank W hWV]; exact hWdim
      rcases hloc W' hW'dim with ⟨H', hH'⟩
      let ι : W →ₗ[ZMod 2] W' :=
        { toFun := fun w => ⟨⟨w.1, hWV w.2⟩, w.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact ⟨H'.comp ι, fun w => hH' (ι w)⟩
    · intro hloc W' hW'dim
      let W : Submodule (ZMod 2) K := W'.map V.subtype
      have hWV : W ≤ V := by
        rintro x ⟨v, _, rfl⟩; exact v.2
      have hWdim : Module.finrank (ZMod 2) W ≤ 4 := by
        have hfin : Module.finrank (ZMod 2) W ≤ Module.finrank (ZMod 2) W' :=
          Submodule.finrank_map_le V.subtype W'
        exact le_trans hfin hW'dim
      rcases (hreal_iff W hWV h).mp (hloc W hWV hWdim) with ⟨HW, hHW⟩
      let ι : W' →ₗ[ZMod 2] W :=
        { toFun := fun w => ⟨w.1.1, Submodule.mem_map.mpr ⟨w.1, w.2, rfl⟩⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact ⟨HW.comp ι, fun w => hHW (ι w)⟩
  · intro hd4
    rcases PEqualNP.Outside.L_meta_60332.exists_sharp_counterexample (V := V) hd4 with
      ⟨hV, hnot, hgood3⟩
    let h : K → ZMod 2 := fun x => if hx : x ∈ V then hV ⟨x, hx⟩ else 0
    refine ⟨h, ?_, ?_⟩
    · rw [hreal_iff V le_rfl h]
      rintro ⟨H, hH⟩
      apply hnot
      refine ⟨H, fun v => ?_⟩
      simpa [h, v.2] using hH v
    · intro W hWV hWdim
      rw [hreal_iff W hWV h]
      let W' : Submodule (ZMod 2) V := W.comap V.subtype
      have hW'dim : Module.finrank (ZMod 2) W' ≤ 3 := by
        rw [hcomap_finrank W hWV]; exact hWdim
      rcases hgood3 W' hW'dim with ⟨H', hH'⟩
      let ι : W →ₗ[ZMod 2] W' :=
        { toFun := fun w => ⟨⟨w.1, hWV w.2⟩, w.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      refine ⟨H'.comp ι, fun w => ?_⟩
      simpa [h, hWV w.2, ι] using hH' (ι w)
