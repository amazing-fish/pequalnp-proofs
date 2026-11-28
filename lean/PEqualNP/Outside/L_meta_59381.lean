import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_59381

private abbrev F2 := ZMod 2
private abbrev M4 := Fin 4 → F2

private def evalS (a : M4) : F2 :=
  a 0 + a 3 + a 0 * a 3 + a 1 * a 2

private def e01 : M4 := fun i => if i = 1 then 1 else 0
private def e10 : M4 := fun i => if i = 2 then 1 else 0
private def matI : M4 := fun i => if i = 0 ∨ i = 3 then 1 else 0

private def G0 : Finset M4 := Finset.univ.filter (fun a => evalS a = 1)
private def P6_10 : Finset M4 := G0.filter (fun a => a 1 = 0)
private def P6_01 : Finset M4 := G0.filter (fun a => a 2 = 0)

private lemma G0_card : G0.card = 10 := by decide
private lemma P6_10_card : P6_10.card = 6 := by decide
private lemma P6_01_card : P6_01.card = 6 := by decide

private lemma evalS_zero : evalS 0 = 0 := by decide
private lemma evalS_matI : evalS matI = 1 := by decide
private lemma matI_ne_zero : matI ≠ 0 := by decide

private lemma mem_G0_ne_zero {a : M4} (ha : a ∈ G0) : a ≠ 0 := by
  intro h; subst h; simp [G0, evalS_zero] at ha

private lemma evalS_of_tag_data (α β : F2) :
    evalS (α • e10 + β • e01) = α * β := by
  fin_cases α <;> fin_cases β <;> decide

private lemma evalS_of_tag_data_I (α β : F2) :
    evalS (matI + α • e10 + β • e01) = 1 + α * β := by
  fin_cases α <;> fin_cases β <;> decide

private lemma evalS_add_tag_P6_10 {a : M4} (ha : a ∈ P6_10) (α : F2) :
    evalS (a + α • e10) = 1 := by
  have haG : evalS a = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
  have ha1 : a 1 = 0 := (Finset.mem_filter.mp ha).2
  unfold evalS at haG ⊢
  simp [e10, ha1] at haG ⊢
  exact haG

private lemma evalS_add_data_P6_01 {a : M4} (ha : a ∈ P6_01) (β : F2) :
    evalS (a + β • e01) = 1 := by
  have haG : evalS a = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
  have ha2 : a 2 = 0 := (Finset.mem_filter.mp ha).2
  unfold evalS at haG ⊢
  simp [e01, ha2] at haG ⊢
  exact haG

private lemma pin_10 (b : M4) (hb : ∀ a ∈ P6_10, evalS (b + a) = 1) :
    b = 0 ∨ b = e10 := by
  revert b hb
  decide

private lemma pin_01 (b : M4) (hb : ∀ a ∈ P6_01, evalS (b + a) = 1) :
    b = 0 ∨ b = e01 := by
  revert b hb
  decide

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

private lemma f2_eq_zero_or_one (x : F2) : x = 0 ∨ x = 1 := by
  revert x; decide

private lemma evalS_eq_one_iff_ne_zero (a : M4) : evalS a = 1 ↔ evalS a ≠ 0 := by
  rcases f2_eq_zero_or_one (evalS a) with h | h <;> simp [h]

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
      exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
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
      have hbij : Function.Bijective T := (Finite.injective_iff_surjective.mpr hsurj |> fun hi => ⟨hi, hsurj⟩)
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
    have hsub : ∀ x y : F2, x - y = x + y := by decide
    simpa [e] using hsub (H (0, 0) (0, 0) * H (0, 1) (0, 1)) (H (0, 0) (0, 1) * H (0, 1) (0, 0))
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

private inductive Coord (a b c : ℕ) where
  | core : Fin 4 → Coord a b c
  | info : Fin a → Coord a b c
  | route : Fin c → Coord a b c
  | src : Fin b → Coord a b c
  | spare : Coord a b c
  | pay : Fin c → Coord a b c
deriving DecidableEq

private def coordToFin {a b c : ℕ} : Coord a b c → Fin (5 + a + b + 2 * c)
  | .core i => ⟨i.val, by omega⟩
  | .info i => ⟨4 + i.val, by omega⟩
  | .route l => ⟨4 + a + l.val, by omega⟩
  | .src j => ⟨4 + a + c + j.val, by omega⟩
  | .spare => ⟨4 + a + c + b, by omega⟩
  | .pay l => ⟨5 + a + c + b + l.val, by omega⟩

private def finToCoord {a b c : ℕ} (m : Fin (5 + a + b + 2 * c)) : Coord a b c :=
  if h0 : m.val < 4 then .core ⟨m.val, h0⟩
  else if h1 : m.val < 4 + a then .info ⟨m.val - 4, by omega⟩
  else if h2 : m.val < 4 + a + c then .route ⟨m.val - (4 + a), by omega⟩
  else if h3 : m.val < 4 + a + c + b then .src ⟨m.val - (4 + a + c), by omega⟩
  else if h4 : m.val = 4 + a + c + b then .spare
  else .pay ⟨m.val - (5 + a + c + b), by omega⟩

private def coordEquiv (a b c : ℕ) : Coord a b c ≃ Fin (5 + a + b + 2 * c) where
  toFun := coordToFin
  invFun := finToCoord
  left_inv := by
    intro x
    cases x with
    | core i => simp [coordToFin, finToCoord, i.isLt]
    | info i =>
      have h1 : ¬ (4 + i.val < 4) := by omega
      have h2 : 4 + i.val < 4 + a := by omega
      simp [coordToFin, finToCoord, h1, h2]
    | route l =>
      have h1 : ¬ (4 + a + l.val < 4) := by omega
      have h2 : ¬ (4 + a + l.val < 4 + a) := by omega
      have h3 : 4 + a + l.val < 4 + a + c := by omega
      simp [coordToFin, finToCoord, h1, h2, h3]
    | src j =>
      have h1 : ¬ (4 + a + c + j.val < 4) := by omega
      have h2 : ¬ (4 + a + c + j.val < 4 + a) := by omega
      have h3 : ¬ (4 + a + c + j.val < 4 + a + c) := by omega
      have h4 : 4 + a + c + j.val < 4 + a + c + b := by omega
      simp [coordToFin, finToCoord, h1, h2, h3, h4]
    | spare =>
      have h1 : ¬ (4 + a + c + b < 4) := by omega
      have h2 : ¬ (4 + a + c + b < 4 + a) := by omega
      have h3 : ¬ (4 + a + c + b < 4 + a + c) := by omega
      have h4 : ¬ (4 + a + c + b < 4 + a + c + b) := by omega
      simp [coordToFin, finToCoord, h1, h2, h3, h4]
    | pay l =>
      have h1 : ¬ (5 + a + c + b + l.val < 4) := by omega
      have h2 : ¬ (5 + a + c + b + l.val < 4 + a) := by omega
      have h3 : ¬ (5 + a + c + b + l.val < 4 + a + c) := by omega
      have h4 : ¬ (5 + a + c + b + l.val < 4 + a + c + b) := by omega
      have h5 : 5 + a + c + b + l.val ≠ 4 + a + c + b := by omega
      simp [coordToFin, finToCoord, h1, h2, h3, h4, h5]
  right_inv := by
    intro m
    unfold finToCoord
    split_ifs with h0 h1 h2 h3 h4 <;> ext <;> simp [coordToFin] <;> omega

private instance instFintypeCoord (a b c : ℕ) : Fintype (Coord a b c) :=
  Fintype.ofEquiv (Fin (5 + a + b + 2 * c)) (coordEquiv a b c).symm

private abbrev Vec (a b c : ℕ) := Coord a b c → F2

private def single {a b c : ℕ} (x : Coord a b c) : Vec a b c :=
  fun y => if y = x then 1 else 0

private def coreVec {a b c : ℕ} (A : M4) : Vec a b c :=
  fun y => match y with
    | .core i => A i
    | _ => 0

private lemma coreVec_add {a b c : ℕ} (A B : M4) :
    coreVec (a := a) (b := b) (c := c) (A + B) = coreVec A + coreVec B := by
  ext y; cases y <;> simp [coreVec]

private lemma coreVec_smul {a b c : ℕ} (r : F2) (A : M4) :
    coreVec (a := a) (b := b) (c := c) (r • A) = r • coreVec A := by
  ext y; cases y <;> simp [coreVec]

private def coreLin (a b c : ℕ) : M4 →ₗ[F2] Vec a b c where
  toFun := coreVec
  map_add' := coreVec_add
  map_smul' := coreVec_smul

private def zL {a b c : ℕ} (s : Fin a × Fin b) : Vec a b c :=
  single (.info s.1) + single (.src s.2)

private def zR {a b c : ℕ} (t : Fin c) : Vec a b c :=
  single (.route t) + single (.pay t)

private def zInfo {a b c : ℕ} (M : (Fin a × Fin b) → Fin c → Bool) (s : Fin a × Fin b) : Vec a b c :=
  coreVec matI + single (.info s.1) + single (.src s.2) + single .spare +
    ∑ l : Fin c, if M s l = true then single (.pay l) else 0

private def zRouteSp {a b c : ℕ} (l : Fin c) : Vec a b c :=
  coreVec matI + single (.route l) + single .spare

private def zRoutePay {a b c : ℕ} (l l' : Fin c) : Vec a b c :=
  coreVec matI + single (.route l) + single (.pay l')

private inductive NonCore (a b c : ℕ) where
  | info : Fin a → NonCore a b c
  | route : Fin c → NonCore a b c
  | src : Fin b → NonCore a b c
  | spare : NonCore a b c
  | pay : Fin c → NonCore a b c
deriving DecidableEq

private def ncToCoord {a b c : ℕ} : NonCore a b c → Coord a b c
  | .info i => .info i
  | .route l => .route l
  | .src j => .src j
  | .spare => .spare
  | .pay l => .pay l

private lemma ncToCoord_inj {a b c : ℕ} : Function.Injective (@ncToCoord a b c) := by
  intro x y h
  cases x <;> cases y <;> simp [ncToCoord] at h <;> simp [h]

private def ncToFin {a b c : ℕ} : NonCore a b c → Fin (1 + a + b + 2 * c)
  | .info i => ⟨i.val, by omega⟩
  | .route l => ⟨a + l.val, by omega⟩
  | .src j => ⟨a + c + j.val, by omega⟩
  | .spare => ⟨a + c + b, by omega⟩
  | .pay l => ⟨1 + a + c + b + l.val, by omega⟩

private def finToNc {a b c : ℕ} (m : Fin (1 + a + b + 2 * c)) : NonCore a b c :=
  if h1 : m.val < a then .info ⟨m.val, h1⟩
  else if h2 : m.val < a + c then .route ⟨m.val - a, by omega⟩
  else if h3 : m.val < a + c + b then .src ⟨m.val - (a + c), by omega⟩
  else if h4 : m.val = a + c + b then .spare
  else .pay ⟨m.val - (1 + a + c + b), by omega⟩

private def ncEquiv (a b c : ℕ) : NonCore a b c ≃ Fin (1 + a + b + 2 * c) where
  toFun := ncToFin
  invFun := finToNc
  left_inv := by
    intro x
    cases x with
    | info i => simp [ncToFin, finToNc, i.isLt]
    | route l =>
      have h1 : ¬ (a + l.val < a) := by omega
      have h2 : a + l.val < a + c := by omega
      simp [ncToFin, finToNc, h1, h2]
    | src j =>
      have h1 : ¬ (a + c + j.val < a) := by omega
      have h2 : ¬ (a + c + j.val < a + c) := by omega
      have h3 : a + c + j.val < a + c + b := by omega
      simp [ncToFin, finToNc, h1, h2, h3]
    | spare =>
      have h1 : ¬ (a + c + b < a) := by omega
      have h2 : ¬ (a + c + b < a + c) := by omega
      have h3 : ¬ (a + c + b < a + c + b) := by omega
      simp [ncToFin, finToNc, h1, h2, h3]
    | pay l =>
      have h1 : ¬ (1 + a + c + b + l.val < a) := by omega
      have h2 : ¬ (1 + a + c + b + l.val < a + c) := by omega
      have h3 : ¬ (1 + a + c + b + l.val < a + c + b) := by omega
      have h4 : 1 + a + c + b + l.val ≠ a + c + b := by omega
      simp [ncToFin, finToNc, h1, h2, h3, h4]
  right_inv := by
    intro m
    unfold finToNc
    split_ifs with h1 h2 h3 h4 <;> ext <;> simp [ncToFin] <;> omega

private instance instFintypeNonCore (a b c : ℕ) : Fintype (NonCore a b c) :=
  Fintype.ofEquiv (Fin (1 + a + b + 2 * c)) (ncEquiv a b c).symm

private lemma card_NonCore (a b c : ℕ) : Fintype.card (NonCore a b c) = 1 + a + b + 2 * c := by
  rw [Fintype.card_congr (ncEquiv a b c), Fintype.card_fin]

private def isTag {a b c : ℕ} : NonCore a b c → Bool
  | .info _ => true
  | .route _ => true
  | _ => false

private def pinSet {a b c : ℕ} (x : NonCore a b c) : Finset M4 :=
  if isTag x then P6_10 else P6_01

private lemma pinSet_card {a b c : ℕ} (x : NonCore a b c) : (pinSet x).card = 6 := by
  unfold pinSet
  cases h : isTag x <;> simp [P6_10_card, P6_01_card]

private lemma pinSet_sub_G0 {a b c : ℕ} (x : NonCore a b c) : pinSet x ⊆ G0 := by
  unfold pinSet
  cases h : isTag x
  · exact Finset.filter_subset _ _
  · exact Finset.filter_subset _ _

private def ZCore (a b c : ℕ) : Finset (Vec a b c) :=
  G0.image coreVec

private def ZPin (a b c : ℕ) : Finset (Vec a b c) :=
  (Finset.univ : Finset (NonCore a b c)).biUnion fun x =>
    (pinSet x).image fun A => coreVec A + single (ncToCoord x)

private def ZRoute (a b c : ℕ) : Finset (Vec a b c) :=
  ((Finset.univ : Finset (Fin c)).image (zRouteSp (a := a) (b := b) (c := c))) ∪
  (((Finset.univ : Finset (Fin c × Fin c)).filter (fun p => p.1 ≠ p.2)).image
    fun p => zRoutePay (a := a) (b := b) (c := c) p.1 p.2)

private def ZInfo {a b c : ℕ} (M : (Fin a × Fin b) → Fin c → Bool) : Finset (Vec a b c) :=
  (Finset.univ : Finset (Fin a × Fin b)).image (zInfo M)

private def ZVec {a b c : ℕ} (M : (Fin a × Fin b) → Fin c → Bool) : Finset (Vec a b c) :=
  ZCore a b c ∪ ZPin a b c ∪ ZRoute a b c ∪ ZInfo M

private def ncWeight {a b c : ℕ} (v : Vec a b c) : ℕ :=
  ((Finset.univ : Finset (NonCore a b c)).filter (fun x => v (ncToCoord x) ≠ 0)).card

private lemma ncWeight_coreVec {a b c : ℕ} (A : M4) :
    ncWeight (coreVec (a := a) (b := b) (c := c) A) = 0 := by
  unfold ncWeight
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _
  cases x <;> simp [coreVec, ncToCoord]

private lemma ncWeight_pin {a b c : ℕ} (A : M4) (x : NonCore a b c) :
    ncWeight (coreVec A + single (ncToCoord x)) = 1 := by
  unfold ncWeight
  have hfilt : (Finset.univ.filter fun y : NonCore a b c =>
      ((coreVec (a := a) (b := b) (c := c) A : Vec a b c) + single (ncToCoord x)) (ncToCoord y) ≠ 0) = {x} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Pi.add_apply]
    have hc : coreVec (a := a) (b := b) (c := c) A (ncToCoord y) = 0 := by
      cases y <;> rfl
    rw [hc, zero_add]
    unfold single
    by_cases hy : y = x
    · subst hy; simp
    · have hne : ncToCoord y ≠ ncToCoord x := fun h => hy (ncToCoord_inj h)
      simp [hy, hne]
  rw [hfilt, Finset.card_singleton]

private lemma ncWeight_zRouteSp {a b c : ℕ} (l : Fin c) :
    ncWeight (zRouteSp (a := a) (b := b) (c := c) l) = 2 := by
  unfold ncWeight
  have hfilt : (Finset.univ.filter fun y : NonCore a b c =>
      zRouteSp (a := a) (b := b) (c := c) l (ncToCoord y) ≠ 0) = {.route l, .spare} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    dsimp only [zRouteSp, Pi.add_apply]
    have hc : coreVec (a := a) (b := b) (c := c) matI (ncToCoord y) = 0 := by cases y <;> rfl
    rw [hc, zero_add]
    cases y <;> simp [ncToCoord, single]
  rw [hfilt, Finset.card_pair (by intro h; cases h)]

private lemma ncWeight_zRoutePay {a b c : ℕ} (l l' : Fin c) :
    ncWeight (zRoutePay (a := a) (b := b) (c := c) l l') = 2 := by
  unfold ncWeight
  have hfilt : (Finset.univ.filter fun y : NonCore a b c =>
      zRoutePay (a := a) (b := b) (c := c) l l' (ncToCoord y) ≠ 0) = {.route l, .pay l'} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    dsimp only [zRoutePay, Pi.add_apply]
    have hc : coreVec (a := a) (b := b) (c := c) matI (ncToCoord y) = 0 := by cases y <;> rfl
    rw [hc, zero_add]
    cases y <;> simp [ncToCoord, single]
  rw [hfilt, Finset.card_pair (by intro h; cases h)]

private lemma zInfo_pay_sum_zero {a b c : ℕ} (M : (Fin a × Fin b) → Fin c → Bool)
    (s : Fin a × Fin b) (y : Coord a b c) (hy : ∀ l : Fin c, y ≠ .pay l) :
    (∑ l : Fin c, if M s l = true then single (a := a) (b := b) (c := c) (.pay l) else 0) y = 0 := by
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro l _
  split_ifs
  · simp [single, hy l]
  · rfl

private lemma zInfo_eval_info {a b c : ℕ} (M : (Fin a × Fin b) → Fin c → Bool)
    (s : Fin a × Fin b) (i : Fin a) :
    zInfo M s (.info i) = if i = s.1 then 1 else 0 := by
  dsimp only [zInfo, Pi.add_apply]
  rw [zInfo_pay_sum_zero M s (.info i) (fun l h => by cases h)]
  simp [coreVec, single]

private lemma zInfo_eval_src {a b c : ℕ} (M : (Fin a × Fin b) → Fin c → Bool)
    (s : Fin a × Fin b) (j : Fin b) :
    zInfo M s (.src j) = if j = s.2 then 1 else 0 := by
  dsimp only [zInfo, Pi.add_apply]
  rw [zInfo_pay_sum_zero M s (.src j) (fun l h => by cases h)]
  simp [coreVec, single]

private lemma zInfo_eval_spare {a b c : ℕ} (M : (Fin a × Fin b) → Fin c → Bool)
    (s : Fin a × Fin b) :
    zInfo M s .spare = 1 := by
  dsimp only [zInfo, Pi.add_apply]
  rw [zInfo_pay_sum_zero M s .spare (fun l h => by cases h)]
  simp [coreVec, single]

private lemma zInfo_eval_core {a b c : ℕ} (M : (Fin a × Fin b) → Fin c → Bool)
    (s : Fin a × Fin b) (p : Fin 4) :
    zInfo M s (.core p) = matI p := by
  dsimp only [zInfo, Pi.add_apply]
  rw [zInfo_pay_sum_zero M s (.core p) (fun l h => by cases h)]
  simp [coreVec, single]

private lemma ncWeight_zInfo_ge_three {a b c : ℕ} (M : (Fin a × Fin b) → Fin c → Bool)
    (s : Fin a × Fin b) :
    3 ≤ ncWeight (zInfo M s) := by
  unfold ncWeight
  let T : Finset (NonCore a b c) := {.info s.1, .src s.2, .spare}
  have hTcard : T.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h; cases h
    · simp
  have hsub : T ⊆ Finset.univ.filter (fun x : NonCore a b c => zInfo M s (ncToCoord x) ≠ 0) := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl
    · simp [ncToCoord, zInfo_eval_info]
    · simp [ncToCoord, zInfo_eval_src]
    · simp [ncToCoord, zInfo_eval_spare]
  rw [← hTcard]
  exact Finset.card_le_card hsub

private lemma ZVec_core_ne_zero {a b c : ℕ} (M : (Fin a × Fin b) → Fin c → Bool)
    {v : Vec a b c} (hv : v ∈ ZVec M) : ∃ p : Fin 4, v (.core p) ≠ 0 := by
  simp only [ZVec, Finset.mem_union] at hv
  rcases hv with ((hc | hp) | hr) | hi
  · rcases Finset.mem_image.mp hc with ⟨A, hA, rfl⟩
    have hA0 := mem_G0_ne_zero hA
    by_contra hall; push Not at hall
    apply hA0; ext p; exact hall p
  · rcases Finset.mem_biUnion.mp hp with ⟨x, _, hx⟩
    rcases Finset.mem_image.mp hx with ⟨A, hA, rfl⟩
    have hA0 := mem_G0_ne_zero (pinSet_sub_G0 x hA)
    by_contra hall; push Not at hall
    apply hA0; ext p
    have hp0 := hall p
    have hsc : single (a := a) (b := b) (c := c) (ncToCoord x) (.core p) = 0 := by
      cases x <;> simp [ncToCoord, single]
    simpa [coreVec, hsc] using hp0
  · rcases Finset.mem_union.mp hr with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨l, _, rfl⟩
      exact ⟨0, by simp [zRouteSp, coreVec, matI, single]⟩
    · rcases Finset.mem_image.mp h2 with ⟨p, _, rfl⟩
      exact ⟨0, by simp [zRoutePay, coreVec, matI, single]⟩
  · rcases Finset.mem_image.mp hi with ⟨s, _, rfl⟩
    exact ⟨0, by simp [zInfo_eval_core, matI]⟩

private lemma zero_notMem_ZVec {a b c : ℕ} (M : (Fin a × Fin b) → Fin c → Bool) :
    (0 : Vec a b c) ∉ ZVec M := by
  intro h0
  rcases ZVec_core_ne_zero M h0 with ⟨p, hp⟩
  exact hp rfl

private lemma zL_notMem_ZVec {a b c : ℕ} (M : (Fin a × Fin b) → Fin c → Bool) (s : Fin a × Fin b) :
    zL s ∉ ZVec M := by
  intro h
  rcases ZVec_core_ne_zero M h with ⟨p, hp⟩
  simp [zL, single] at hp

private lemma zR_notMem_ZVec {a b c : ℕ} (M : (Fin a × Fin b) → Fin c → Bool) (t : Fin c) :
    zR t ∉ ZVec M := by
  intro h
  rcases ZVec_core_ne_zero M h with ⟨p, hp⟩
  simp [zR, single] at hp

private lemma zL_inj {a b c : ℕ} : Function.Injective (zL (a := a) (b := b) (c := c)) := by
  intro ⟨i1, j1⟩ ⟨i2, j2⟩ h
  have hi : zL (a := a) (b := b) (c := c) (i1, j1) (.info i1) = zL (i2, j2) (.info i1) :=
    congrFun h (.info i1)
  have hj : zL (a := a) (b := b) (c := c) (i1, j1) (.src j1) = zL (i2, j2) (.src j1) :=
    congrFun h (.src j1)
  simp [zL, single] at hi hj
  have hi' : i1 = i2 := by by_contra hne; simp [hne] at hi
  have hj' : j1 = j2 := by by_contra hne; simp [hne] at hj
  exact Prod.ext hi' hj'

private lemma zR_inj {a b c : ℕ} : Function.Injective (zR (a := a) (b := b) (c := c)) := by
  intro t1 t2 h
  have ht : zR (a := a) (b := b) (c := c) t1 (.route t1) = zR t2 (.route t1) :=
    congrFun h (.route t1)
  simp [zR, single] at ht
  by_contra hne; simp [hne] at ht

private lemma zL_ne_zR {a b c : ℕ} (s : Fin a × Fin b) (t : Fin c) :
    zL (a := a) (b := b) (c := c) s ≠ zR t := by
  intro h
  have := congrFun h (.info s.1)
  simp [zL, zR, single] at this

private lemma zL_ne_zero {a b c : ℕ} (s : Fin a × Fin b) :
    zL (a := a) (b := b) (c := c) s ≠ 0 := by
  intro h
  have := congrFun h (.info s.1)
  simp [zL, single] at this

private lemma zR_ne_zero {a b c : ℕ} (t : Fin c) :
    zR (a := a) (b := b) (c := c) t ≠ 0 := by
  intro h
  have := congrFun h (.route t)
  simp [zR, single] at this

private lemma ZCore_card (a b c : ℕ) : (ZCore a b c).card = 10 := by
  unfold ZCore
  rw [Finset.card_image_of_injective, G0_card]
  intro A B h
  ext p
  exact congrFun h (.core p)

private lemma ZPin_card (a b c : ℕ) : (ZPin a b c).card = 6 * (1 + a + b + 2 * c) := by
  unfold ZPin
  rw [Finset.card_biUnion]
  · have hsum : ∑ x : NonCore a b c,
        ((pinSet x).image fun A => coreVec (a := a) (b := b) (c := c) A + single (ncToCoord x)).card =
        ∑ _x : NonCore a b c, 6 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.card_image_of_injective, pinSet_card]
      intro A B h
      ext p
      have hp := congrFun h (.core p)
      have hsc : single (a := a) (b := b) (c := c) (ncToCoord x) (.core p) = 0 := by
        cases x <;> simp [ncToCoord, single]
      simpa [coreVec, hsc] using hp
    rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, card_NonCore, mul_comm]
  · intro x _ y _ hxy
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hvx hvy
    rcases Finset.mem_image.mp hvx with ⟨A, _, rfl⟩
    rcases Finset.mem_image.mp hvy with ⟨B, _, heq⟩
    have hval := congrFun heq (ncToCoord x)
    have hcx : coreVec (a := a) (b := b) (c := c) A (ncToCoord x) = 0 := by cases x <;> rfl
    have hcy : coreVec (a := a) (b := b) (c := c) B (ncToCoord x) = 0 := by cases x <;> rfl
    have hne : ncToCoord x ≠ ncToCoord y := fun h => hxy (ncToCoord_inj h)
    simp [hcx, hcy, single, hne] at hval

private lemma ZRoute_card (a b c : ℕ) : (ZRoute a b c).card = c ^ 2 := by
  unfold ZRoute
  rw [Finset.card_union_of_disjoint]
  · have h1 : ((Finset.univ : Finset (Fin c)).image (zRouteSp (a := a) (b := b) (c := c))).card = c := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro l1 l2 h
        have := congrFun h (.route l1)
        simp [zRouteSp, coreVec, single] at this
        by_contra hne; simp [hne] at this
    have h2 : (((Finset.univ : Finset (Fin c × Fin c)).filter (fun p => p.1 ≠ p.2)).image
        fun p => zRoutePay (a := a) (b := b) (c := c) p.1 p.2).card =
        ((Finset.univ : Finset (Fin c × Fin c)).filter (fun p => p.1 ≠ p.2)).card := by
      apply Finset.card_image_of_injective
      intro ⟨l1, l1'⟩ ⟨l2, l2'⟩ h
      have hrl := congrFun h (.route l1)
      have hpl := congrFun h (.pay l1')
      simp [zRoutePay, coreVec, single] at hrl hpl
      have e1 : l1 = l2 := by by_contra hne; simp [hne] at hrl
      have e2 : l1' = l2' := by by_contra hne; simp [hne] at hpl
      exact Prod.ext e1 e2
    have hdiag : ((Finset.univ : Finset (Fin c × Fin c)).filter (fun p => p.1 = p.2)).card = c := by
      have heq : (Finset.univ.filter fun p : Fin c × Fin c => p.1 = p.2) =
          Finset.univ.image (fun l : Fin c => (l, l)) := by
        ext ⟨x, y⟩; simp [eq_comm]
      rw [heq, Finset.card_image_of_injective]
      · simp
      · intro x y h; exact congrArg Prod.fst h
    have htot : ((Finset.univ : Finset (Fin c × Fin c)).filter (fun p => p.1 ≠ p.2)).card +
        ((Finset.univ : Finset (Fin c × Fin c)).filter (fun p => p.1 = p.2)).card = c * c := by
      have hd : Disjoint
          ((Finset.univ : Finset (Fin c × Fin c)).filter (fun p => p.1 ≠ p.2))
          ((Finset.univ : Finset (Fin c × Fin c)).filter (fun p => p.1 = p.2)) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      rw [← Finset.card_union_of_disjoint hd]
      have hu : ((Finset.univ : Finset (Fin c × Fin c)).filter (fun p => p.1 ≠ p.2)) ∪
          ((Finset.univ : Finset (Fin c × Fin c)).filter (fun p => p.1 = p.2)) = Finset.univ := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [hu]; simp
    rw [h1, h2, sq]
    omega
  · rw [Finset.disjoint_left]
    intro v h1 h2
    rcases Finset.mem_image.mp h1 with ⟨l, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨p, _, heq⟩
    have := congrFun heq .spare
    simp [zRouteSp, zRoutePay, coreVec, single] at this

private lemma ZInfo_card {a b c : ℕ} (M : (Fin a × Fin b) → Fin c → Bool) :
    (ZInfo M).card = a * b := by
  unfold ZInfo
  rw [Finset.card_image_of_injective]
  · simp
  · intro ⟨i1, j1⟩ ⟨i2, j2⟩ h
    have hi := congrFun h (.info i1)
    have hj := congrFun h (.src j1)
    rw [zInfo_eval_info, zInfo_eval_info] at hi
    rw [zInfo_eval_src, zInfo_eval_src] at hj
    simp at hi hj
    have e1 : i1 = i2 := by by_contra hne; simp [hne] at hi
    have e2 : j1 = j2 := by by_contra hne; simp [hne] at hj
    exact Prod.ext e1 e2

private lemma ZVec_card {a b c : ℕ} (M : (Fin a × Fin b) → Fin c → Bool) :
    (ZVec M).card = 10 + 6 * (1 + a + b + 2 * c) + a * b + c ^ 2 := by
  have hd1 : Disjoint (ZCore a b c) (ZPin a b c) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    rcases Finset.mem_image.mp h1 with ⟨A, _, rfl⟩
    rcases Finset.mem_biUnion.mp h2 with ⟨x, _, hx⟩
    rcases Finset.mem_image.mp hx with ⟨B, _, heq⟩
    have w1 := ncWeight_coreVec (a := a) (b := b) (c := c) A
    have w2 := ncWeight_pin (a := a) (b := b) (c := c) B x
    rw [heq] at w2; omega
  have hd2 : Disjoint (ZCore a b c ∪ ZPin a b c) (ZRoute a b c) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    have w2 : ncWeight v = 2 := by
      rcases Finset.mem_union.mp h2 with hr1 | hr2
      · rcases Finset.mem_image.mp hr1 with ⟨l, _, rfl⟩; exact ncWeight_zRouteSp l
      · rcases Finset.mem_image.mp hr2 with ⟨p, _, rfl⟩; exact ncWeight_zRoutePay p.1 p.2
    rcases Finset.mem_union.mp h1 with hc | hp
    · rcases Finset.mem_image.mp hc with ⟨A, _, rfl⟩
      rw [ncWeight_coreVec] at w2; omega
    · rcases Finset.mem_biUnion.mp hp with ⟨x, _, hx⟩
      rcases Finset.mem_image.mp hx with ⟨B, _, rfl⟩
      rw [ncWeight_pin] at w2; omega
  have hd3 : Disjoint (ZCore a b c ∪ ZPin a b c ∪ ZRoute a b c) (ZInfo M) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    rcases Finset.mem_image.mp h2 with ⟨s, _, rfl⟩
    have w3 : 3 ≤ ncWeight (zInfo M s) := ncWeight_zInfo_ge_three M s
    rcases Finset.mem_union.mp h1 with h12 | hr
    · rcases Finset.mem_union.mp h12 with hc | hp
      · rcases Finset.mem_image.mp hc with ⟨A, _, heq⟩
        rw [← heq, ncWeight_coreVec] at w3; omega
      · rcases Finset.mem_biUnion.mp hp with ⟨x, _, hx⟩
        rcases Finset.mem_image.mp hx with ⟨B, _, heq⟩
        rw [← heq, ncWeight_pin] at w3; omega
    · rcases Finset.mem_union.mp hr with hr1 | hr2
      · rcases Finset.mem_image.mp hr1 with ⟨l, _, heq⟩
        rw [← heq, ncWeight_zRouteSp] at w3; omega
      · rcases Finset.mem_image.mp hr2 with ⟨p, _, heq⟩
        rw [← heq, ncWeight_zRoutePay] at w3; omega
  unfold ZVec
  rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd1, ZCore_card, ZPin_card, ZRoute_card, ZInfo_card]
  omega

private lemma exists_power_basis (K : Type) [Field K] [Algebra F2 K] [FiniteDimensional F2 K] :
    ∃ (α : K) (B : Module.Basis (Fin (Module.finrank F2 K)) F2 K),
      ∀ i : Fin (Module.finrank F2 K), B i = α ^ i.val := by
  have : Finite K := Module.finite_of_finite F2
  haveI : Fintype K := Fintype.ofFinite K
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  let α : K := (g : K)
  have htop : IntermediateField.adjoin F2 ({α} : Set K) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_cases hx : x = 0
    · subst hx; exact zero_mem _
    · have hmem : Units.mk0 x hx ∈ Subgroup.zpowers g := hg _
      rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨n, hn⟩
      have hα_mem : α ∈ IntermediateField.adjoin F2 ({α} : Set K) :=
        IntermediateField.subset_adjoin F2 {α} (Set.mem_singleton α)
      have hzpow : α ^ n ∈ IntermediateField.adjoin F2 ({α} : Set K) :=
        zpow_mem hα_mem n
      have heq : α ^ n = x := by
        have := congrArg (fun u : Kˣ => (u : K)) hn
        simpa [α, Units.val_zpow_eq_zpow_val] using this
      rw [← heq]
      exact hzpow
  have hint : IsIntegral F2 α := Algebra.IsIntegral.isIntegral α
  let pb0 := IntermediateField.adjoin.powerBasis hint
  let eqTop : IntermediateField.adjoin F2 ({α} : Set K) ≃ₐ[F2] K :=
    (IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv
  let pb : PowerBasis F2 K := pb0.map eqTop
  have hdim : pb.dim = Module.finrank F2 K := pb.finrank.symm
  let B : Module.Basis (Fin (Module.finrank F2 K)) F2 K :=
    pb.basis.reindex (finCongr hdim)
  refine ⟨α, B, ?_⟩
  intro i
  have hgen : pb.gen = α := by
    change eqTop pb0.gen = α
    simp [eqTop, pb0]
  simp only [B, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, hgen, finCongr_symm,
    finCongr_apply, Fin.val_cast]

private def ServesVec {a b c : ℕ} (Y : Finset (Vec a b c)) : Prop :=
  ∃ H : Vec a b c →ₗ[F2] M4, ∀ v ∈ Y, evalS (H v) = 1

private def mkH {a b c : ℕ}
    (αI : Fin a → F2) (αR : Fin c → F2)
    (βS : Fin b → F2) (βSp : F2) (βP : Fin c → F2) :
    Vec a b c →ₗ[F2] M4 where
  toFun v :=
    (fun p => v (.core p)) +
    (∑ i : Fin a, v (.info i) * αI i + ∑ l : Fin c, v (.route l) * αR l) • e10 +
    (∑ j : Fin b, v (.src j) * βS j + v .spare * βSp + ∑ l : Fin c, v (.pay l) * βP l) • e01
  map_add' u v := by
    ext p
    simp [add_mul, Finset.sum_add_distrib]
    ring
  map_smul' r u := by
    rcases f2_eq_zero_or_one r with rfl | rfl <;> ext p <;> simp

private lemma mkH_coreVec {a b c : ℕ}
    (αI : Fin a → F2) (αR : Fin c → F2) (βS : Fin b → F2) (βSp : F2) (βP : Fin c → F2) (A : M4) :
    mkH αI αR βS βSp βP (coreVec A) = A := by
  ext p
  simp [mkH, coreVec]

private lemma mkH_single_info {a b c : ℕ}
    (αI : Fin a → F2) (αR : Fin c → F2) (βS : Fin b → F2) (βSp : F2) (βP : Fin c → F2) (i : Fin a) :
    mkH αI αR βS βSp βP (single (.info i)) = αI i • e10 := by
  ext p
  simp [mkH, single]

private lemma mkH_single_route {a b c : ℕ}
    (αI : Fin a → F2) (αR : Fin c → F2) (βS : Fin b → F2) (βSp : F2) (βP : Fin c → F2) (l : Fin c) :
    mkH αI αR βS βSp βP (single (.route l)) = αR l • e10 := by
  ext p
  simp [mkH, single]

private lemma mkH_single_src {a b c : ℕ}
    (αI : Fin a → F2) (αR : Fin c → F2) (βS : Fin b → F2) (βSp : F2) (βP : Fin c → F2) (j : Fin b) :
    mkH αI αR βS βSp βP (single (.src j)) = βS j • e01 := by
  ext p
  simp [mkH, single]

private lemma mkH_single_spare {a b c : ℕ}
    (αI : Fin a → F2) (αR : Fin c → F2) (βS : Fin b → F2) (βSp : F2) (βP : Fin c → F2) :
    mkH αI αR βS βSp βP (single .spare) = βSp • e01 := by
  ext p
  simp [mkH, single]

private lemma mkH_single_pay {a b c : ℕ}
    (αI : Fin a → F2) (αR : Fin c → F2) (βS : Fin b → F2) (βSp : F2) (βP : Fin c → F2) (l : Fin c) :
    mkH αI αR βS βSp βP (single (.pay l)) = βP l • e01 := by
  ext p
  simp [mkH, single]

private lemma mkH_serves_ZCore_ZPin {a b c : ℕ}
    (αI : Fin a → F2) (αR : Fin c → F2) (βS : Fin b → F2) (βSp : F2) (βP : Fin c → F2)
    {v : Vec a b c} (hv : v ∈ ZCore a b c ∪ ZPin a b c) :
    evalS (mkH αI αR βS βSp βP v) = 1 := by
  rcases Finset.mem_union.mp hv with hc | hp
  · rcases Finset.mem_image.mp hc with ⟨A, hA, rfl⟩
    rw [mkH_coreVec]
    exact (Finset.mem_filter.mp hA).2
  · rcases Finset.mem_biUnion.mp hp with ⟨x, _, hx⟩
    rcases Finset.mem_image.mp hx with ⟨A, hA, rfl⟩
    rw [map_add, mkH_coreVec]
    cases x with
    | info i =>
      rw [ncToCoord, mkH_single_info]
      exact evalS_add_tag_P6_10 (by simpa [pinSet, isTag] using hA) (αI i)
    | route l =>
      rw [ncToCoord, mkH_single_route]
      exact evalS_add_tag_P6_10 (by simpa [pinSet, isTag] using hA) (αR l)
    | src j =>
      rw [ncToCoord, mkH_single_src]
      exact evalS_add_data_P6_01 (by simpa [pinSet, isTag] using hA) (βS j)
    | spare =>
      rw [ncToCoord, mkH_single_spare]
      exact evalS_add_data_P6_01 (by simpa [pinSet, isTag] using hA) βSp
    | pay l =>
      rw [ncToCoord, mkH_single_pay]
      exact evalS_add_data_P6_01 (by simpa [pinSet, isTag] using hA) (βP l)

private lemma mkH_eval_zL {a b c : ℕ}
    (αI : Fin a → F2) (αR : Fin c → F2) (βS : Fin b → F2) (βSp : F2) (βP : Fin c → F2)
    (s : Fin a × Fin b) :
    evalS (mkH αI αR βS βSp βP (zL s)) = αI s.1 * βS s.2 := by
  rw [zL, map_add, mkH_single_info, mkH_single_src, evalS_of_tag_data]

private lemma mkH_eval_zR {a b c : ℕ}
    (αI : Fin a → F2) (αR : Fin c → F2) (βS : Fin b → F2) (βSp : F2) (βP : Fin c → F2)
    (t : Fin c) :
    evalS (mkH αI αR βS βSp βP (zR t)) = αR t * βP t := by
  rw [zR, map_add, mkH_single_route, mkH_single_pay, evalS_of_tag_data]

private lemma mkH_eval_zRouteSp {a b c : ℕ}
    (αI : Fin a → F2) (αR : Fin c → F2) (βS : Fin b → F2) (βSp : F2) (βP : Fin c → F2)
    (l : Fin c) :
    evalS (mkH αI αR βS βSp βP (zRouteSp l)) = 1 + αR l * βSp := by
  rw [zRouteSp, map_add, map_add, mkH_coreVec, mkH_single_route, mkH_single_spare,
    evalS_of_tag_data_I]

private lemma mkH_eval_zRoutePay {a b c : ℕ}
    (αI : Fin a → F2) (αR : Fin c → F2) (βS : Fin b → F2) (βSp : F2) (βP : Fin c → F2)
    (l l' : Fin c) :
    evalS (mkH αI αR βS βSp βP (zRoutePay l l')) = 1 + αR l * βP l' := by
  rw [zRoutePay, map_add, map_add, mkH_coreVec, mkH_single_route, mkH_single_pay,
    evalS_of_tag_data_I]

private lemma mkH_eval_zInfo {a b c : ℕ}
    (αI : Fin a → F2) (αR : Fin c → F2) (βS : Fin b → F2) (βSp : F2) (βP : Fin c → F2)
    (M : (Fin a × Fin b) → Fin c → Bool) (s : Fin a × Fin b) :
    evalS (mkH αI αR βS βSp βP (zInfo M s)) =
      1 + αI s.1 * (βS s.2 + βSp + ∑ l : Fin c, if M s l = true then βP l else 0) := by
  have hsum : mkH αI αR βS βSp βP (∑ l : Fin c, if M s l = true then single (.pay l) else 0) =
      (∑ l : Fin c, if M s l = true then βP l else 0) • e01 := by
    rw [map_sum, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro l _
    split_ifs
    · exact mkH_single_pay _ _ _ _ _ l
    · simp
  rw [zInfo, map_add, map_add, map_add, map_add, mkH_coreVec, mkH_single_info,
    mkH_single_src, mkH_single_spare, hsum]
  have hcomb : matI + αI s.1 • e10 + βS s.2 • e01 + βSp • e01 +
      (∑ l : Fin c, if M s l = true then βP l else 0) • e01 =
      matI + αI s.1 • e10 +
      (βS s.2 + βSp + ∑ l : Fin c, if M s l = true then βP l else 0) • e01 := by
    simp only [add_smul, add_assoc]
  rw [hcomb, evalS_of_tag_data_I]

private lemma servesVec_Z {a b c : ℕ} (M : (Fin a × Fin b) → Fin c → Bool) :
    ServesVec (ZVec M) := by
  refine ⟨mkH 0 0 0 0 0, fun v hv => ?_⟩
  simp only [ZVec, Finset.mem_union] at hv
  rcases hv with (hcp | hr) | hi
  · exact mkH_serves_ZCore_ZPin 0 0 0 0 0 (Finset.mem_union.mpr hcp)
  · rcases Finset.mem_union.mp hr with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨l, _, rfl⟩
      simp [mkH_eval_zRouteSp]
    · rcases Finset.mem_image.mp h2 with ⟨p, _, rfl⟩
      simp [mkH_eval_zRoutePay]
  · rcases Finset.mem_image.mp hi with ⟨s, _, rfl⟩
    simp [mkH_eval_zInfo]

private lemma servesVec_insert_L {a b c : ℕ} (M : (Fin a × Fin b) → Fin c → Bool)
    (s : Fin a × Fin b) :
    ServesVec (insert (zL s) (ZVec M)) := by
  let αI : Fin a → F2 := fun i => if i = s.1 then 1 else 0
  let βS : Fin b → F2 := fun _ => 1
  refine ⟨mkH αI 0 βS 1 0, fun v hv => ?_⟩
  rcases Finset.mem_insert.mp hv with rfl | hvZ
  · simp [mkH_eval_zL, αI, βS]
  · simp only [ZVec, Finset.mem_union] at hvZ
    rcases hvZ with (hcp | hr) | hi
    · exact mkH_serves_ZCore_ZPin _ _ _ _ _ (Finset.mem_union.mpr hcp)
    · rcases Finset.mem_union.mp hr with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨l, _, rfl⟩
        simp [mkH_eval_zRouteSp]
      · rcases Finset.mem_image.mp h2 with ⟨p, _, rfl⟩
        simp [mkH_eval_zRoutePay]
    · rcases Finset.mem_image.mp hi with ⟨s', _, rfl⟩
      rw [mkH_eval_zInfo]
      have h11 : (1 : F2) + 1 = 0 := by decide
      simp [βS, h11]

private lemma servesVec_insert_R {a b c : ℕ} (M : (Fin a × Fin b) → Fin c → Bool) (t : Fin c) :
    ServesVec (insert (zR t) (ZVec M)) := by
  let αR : Fin c → F2 := fun l => if l = t then 1 else 0
  let βP : Fin c → F2 := fun l => if l = t then 1 else 0
  refine ⟨mkH 0 αR 0 0 βP, fun v hv => ?_⟩
  rcases Finset.mem_insert.mp hv with rfl | hvZ
  · simp [mkH_eval_zR, αR, βP]
  · simp only [ZVec, Finset.mem_union] at hvZ
    rcases hvZ with (hcp | hr) | hi
    · exact mkH_serves_ZCore_ZPin _ _ _ _ _ (Finset.mem_union.mpr hcp)
    · rcases Finset.mem_union.mp hr with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨l, _, rfl⟩
        simp [mkH_eval_zRouteSp]
      · rcases Finset.mem_image.mp h2 with ⟨p, hp, rfl⟩
        have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
        rw [mkH_eval_zRoutePay]
        by_cases h1 : p.1 = t
        · have h2 : p.2 ≠ t := by intro heq; exact hne (h1.trans heq.symm)
          simp [αR, βP, h1, h2]
        · simp [αR, h1]
    · rcases Finset.mem_image.mp hi with ⟨s', _, rfl⟩
      simp [mkH_eval_zInfo]

private lemma servesVec_insert_LR_iff {a b c : ℕ} (M : (Fin a × Fin b) → Fin c → Bool)
    (s : Fin a × Fin b) (t : Fin c) :
    ServesVec (insert (zL s) (insert (zR t) (ZVec M))) ↔ M s t = true := by
  constructor
  · rintro ⟨H, hH⟩
    have hZ : ∀ v ∈ ZVec M, evalS (H v) = 1 := fun v hv =>
      hH v (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv))
    let T : M4 →ₗ[F2] M4 := H.comp (coreLin a b c)
    have hT_G0 : ∀ A ∈ G0, T A ∈ G0 := fun A hA => by
      have hm : coreVec (a := a) (b := b) (c := c) A ∈ ZVec M :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨A, hA, rfl⟩)))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZ _ hm⟩
    rcases linear_pres_G0_bijective T hT_G0 with ⟨hTbij, hTeval⟩
    let eT : M4 ≃ₗ[F2] M4 := LinearEquiv.ofBijective T hTbij
    let H' : Vec a b c →ₗ[F2] M4 := eT.symm.toLinearMap.comp H
    have hH'_eval : ∀ v : Vec a b c, evalS (H' v) = evalS (H v) := by
      intro v
      have := hTeval (H' v)
      have hcomp : T (H' v) = H v := eT.apply_symm_apply (H v)
      rw [hcomp] at this
      exact this.symm
    have hH'_core : ∀ A : M4, H' (coreVec A) = A := fun A => eT.symm_apply_apply A
    have hH'_mem : ∀ v ∈ insert (zL s) (insert (zR t) (ZVec M)), evalS (H' v) = 1 :=
      fun v hv => (hH'_eval v).trans (hH v hv)

    have hpin_tag : ∀ x : NonCore a b c, isTag x = true →
        ∃ α : F2, H' (single (ncToCoord x)) = α • e10 := by
      intro x hx
      have h6 : ∀ A ∈ P6_10, evalS (H' (single (ncToCoord x)) + A) = 1 := by
        intro A hA
        have hmem : coreVec A + single (ncToCoord x) ∈ ZVec M := by
          refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
          refine Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, Finset.mem_image.mpr ⟨A, ?_, rfl⟩⟩
          simpa [pinSet, hx] using hA
        have hev := hH'_mem _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmem))
        rw [map_add, hH'_core, add_comm] at hev
        exact hev
      rcases pin_10 _ h6 with h0 | h1
      · exact ⟨0, by simp [h0]⟩
      · exact ⟨1, by simp [h1]⟩
    have hpin_data : ∀ x : NonCore a b c, isTag x = false →
        ∃ β : F2, H' (single (ncToCoord x)) = β • e01 := by
      intro x hx
      have h6 : ∀ A ∈ P6_01, evalS (H' (single (ncToCoord x)) + A) = 1 := by
        intro A hA
        have hmem : coreVec A + single (ncToCoord x) ∈ ZVec M := by
          refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
          refine Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, Finset.mem_image.mpr ⟨A, ?_, rfl⟩⟩
          simpa [pinSet, hx] using hA
        have hev := hH'_mem _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmem))
        rw [map_add, hH'_core, add_comm] at hev
        exact hev
      rcases pin_01 _ h6 with h0 | h1
      · exact ⟨0, by simp [h0]⟩
      · exact ⟨1, by simp [h1]⟩
    obtain ⟨αi, hαi⟩ := hpin_tag (.info s.1) rfl
    obtain ⟨αr, hαr⟩ := hpin_tag (.route t) rfl
    obtain ⟨βs, hβs⟩ := hpin_data (.src s.2) rfl
    obtain ⟨βsp, hβsp⟩ := hpin_data .spare rfl
    have hβp_ex : ∀ l : Fin c, ∃ β : F2, H' (single (.pay l)) = β • e01 :=
      fun l => hpin_data (.pay l) rfl
    choose βp hβp using hβp_ex
    simp only [ncToCoord] at hαi hαr hβs hβsp

    have hmul1 : ∀ x y : F2, x * y = 1 → x = 1 ∧ y = 1 := by decide
    have hadd1 : ∀ x : F2, 1 + x = 1 → x = 0 := by decide
    have hL1 : αi * βs = 1 := by
      have hev := hH'_mem (zL s) (Finset.mem_insert_self _ _)
      rw [zL, map_add, hαi, hβs, evalS_of_tag_data] at hev
      exact hev
    have hαi1 : αi = 1 := (hmul1 αi βs hL1).1
    have hβs1 : βs = 1 := (hmul1 αi βs hL1).2

    have hR1 : αr * βp t = 1 := by
      have hev := hH'_mem (zR t) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      rw [zR, map_add, hαr, hβp t, evalS_of_tag_data] at hev
      exact hev
    have hαr1 : αr = 1 := (hmul1 αr (βp t) hR1).1
    have hβpt1 : βp t = 1 := (hmul1 αr (βp t) hR1).2

    have hβsp0 : βsp = 0 := by
      have hm : zRouteSp (a := a) (b := b) (c := c) t ∈ ZVec M :=
        Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)))
      have hev := hH'_mem _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
      rw [zRouteSp, map_add, map_add, hH'_core, hαr, hβsp, evalS_of_tag_data_I, hαr1, one_mul] at hev
      exact hadd1 βsp hev

    have hβp0 : ∀ l' : Fin c, l' ≠ t → βp l' = 0 := by
      intro l' hne
      have hm : zRoutePay (a := a) (b := b) (c := c) t l' ∈ ZVec M := by
        refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ ?_))
        exact Finset.mem_image.mpr ⟨(t, l'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm⟩, rfl⟩
      have hev := hH'_mem _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
      rw [zRoutePay, map_add, map_add, hH'_core, hαr, hβp l', evalS_of_tag_data_I, hαr1, one_mul] at hev
      exact hadd1 (βp l') hev

    have hInfo_mem : zInfo M s ∈ ZVec M :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩)
    have hIev := hH'_mem _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hInfo_mem))
    have hsumH' : H' (∑ l : Fin c, if M s l = true then single (.pay l) else 0) =
        (∑ l : Fin c, if M s l = true then βp l else 0) • e01 := by
      rw [map_sum, Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro l _
      split_ifs
      · exact hβp l
      · simp
    rw [zInfo, map_add, map_add, map_add, map_add, hH'_core, hαi, hβs, hβsp, hsumH'] at hIev
    have hcomb : matI + αi • e10 + βs • e01 + βsp • e01 +
        (∑ l : Fin c, if M s l = true then βp l else 0) • e01 =
        matI + αi • e10 +
        (βs + βsp + ∑ l : Fin c, if M s l = true then βp l else 0) • e01 := by
      simp only [add_smul, add_assoc]
    rw [hcomb, evalS_of_tag_data_I, hαi1, hβs1, hβsp0, one_mul, add_zero] at hIev
    have hsum_single : (∑ l : Fin c, if M s l = true then βp l else 0) =
        if M s t = true then 1 else 0 := by
      rw [Finset.sum_eq_single t]
      · simp [hβpt1]
      · intro l _ hlt
        split_ifs
        · exact hβp0 l hlt
        · rfl
      · intro ht; exact absurd (Finset.mem_univ t) ht
    rw [hsum_single] at hIev
    cases hM : M s t
    · simp [hM] at hIev
    · rfl
  · intro hMst
    let αI : Fin a → F2 := fun i => if i = s.1 then 1 else 0
    let αR : Fin c → F2 := fun l => if l = t then 1 else 0
    let βS : Fin b → F2 := fun j => if M (s.1, j) t = true then 1 else 0
    let βP : Fin c → F2 := fun l => if l = t then 1 else 0
    refine ⟨mkH αI αR βS 0 βP, fun v hv => ?_⟩
    rcases Finset.mem_insert.mp hv with rfl | hv1
    · rw [mkH_eval_zL]; simp [αI, βS, hMst]
    · rcases Finset.mem_insert.mp hv1 with rfl | hvZ
      · rw [mkH_eval_zR]; simp [αR, βP]
      · simp only [ZVec, Finset.mem_union] at hvZ
        rcases hvZ with (hcp | hr) | hi
        · exact mkH_serves_ZCore_ZPin _ _ _ _ _ (Finset.mem_union.mpr hcp)
        · rcases Finset.mem_union.mp hr with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨l, _, rfl⟩
            simp [mkH_eval_zRouteSp]
          · rcases Finset.mem_image.mp h2 with ⟨p, hp, rfl⟩
            have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
            rw [mkH_eval_zRoutePay]
            by_cases h1 : p.1 = t
            · have h2 : p.2 ≠ t := by intro heq; exact hne (h1.trans heq.symm)
              simp [αR, βP, h1, h2]
            · simp [αR, h1]
        · rcases Finset.mem_image.mp hi with ⟨s', _, rfl⟩
          rw [mkH_eval_zInfo]
          by_cases hi1 : s'.1 = s.1
          · have hsum_s' : (∑ l : Fin c, if M s' l = true then βP l else 0) =
                if M s' t = true then 1 else 0 := by
              rw [Finset.sum_eq_single t]
              · simp [βP]
              · intro l _ hlt; simp [βP, hlt]
              · intro ht; exact absurd (Finset.mem_univ t) ht
            rw [hsum_s']
            have hs'_eq : s' = (s.1, s'.2) := Prod.ext hi1 rfl
            rw [hs'_eq]
            cases hMb : M (s.1, s'.2) t <;> simp [αI, βS, hMb]
            decide
          · simp [αI, hi1]

private lemma embed_serves_iff
    {K : Type} [Field K] [DecidableEq K] [Algebra F2 K] [FiniteDimensional F2 K]
    {a b c : ℕ} (hk : 2 * (5 + a + b + 2 * c) ≤ Module.finrank F2 K)
    (α : K) (B : Module.Basis (Fin (Module.finrank F2 K)) F2 K)
    (hB : ∀ i : Fin (Module.finrank F2 K), B i = α ^ i.val)
    (Y : Finset (Vec a b c)) (h0 : (0 : Vec a b c) ∉ Y) :
    let D := 5 + a + b + 2 * c
    let embed : Vec a b c →ₗ[F2] K :=
      { toFun := fun v => ∑ x : Coord a b c, v x • B ⟨(coordEquiv a b c x).val, by omega⟩
        map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r u => by simp [Finset.smul_sum, smul_smul] }
    (∃ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[F2] F2)),
      ∀ z ∈ Y.image (fun v => (embed v)⁻¹),
        let H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) F2 := fun i j => f i (z⁻¹ * u j)
        let sub := fun (J : Finset (Fin 1 × Fin 2)) =>
          Matrix.submatrix H (fun i : ↥J => i.val) (fun j : ↥J => j.val)
        ∃ U : Finset (Fin 1), U.Nonempty ∧
          (∑ J ∈ ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
            (fun J => J.image Prod.fst = U)), Matrix.det (sub J)) ≠ 0) ↔
    ServesVec Y := by
  intro D embed
  constructor
  · rintro ⟨u, f, hf⟩
    let Hlin : Vec a b c →ₗ[F2] M4 :=
      { toFun := fun v =>
          ![f (0, 0) (embed v * u (0, 0)), f (0, 0) (embed v * u (0, 1)),
            f (0, 1) (embed v * u (0, 0)), f (0, 1) (embed v * u (0, 1))]
        map_add' := fun v1 v2 => by
          ext p; fin_cases p <;> simp [map_add, add_mul]
        map_smul' := fun r v => by
          ext p; fin_cases p <;> simp [map_smul] }
    refine ⟨Hlin, fun v hv => ?_⟩
    have hfv := hf (embed v)⁻¹ (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
    rw [inv_inv] at hfv
    exact (det_sum_s1_iff _).mp hfv
  · rintro ⟨Hlin, hHlin⟩
    let φ : K →ₗ[F2] F2 := B.constr F2 fun i : Fin (Module.finrank F2 K) =>
      if h1 : i.val < D then Hlin (single ((coordEquiv a b c).symm ⟨i.val, h1⟩)) 0
      else if h2 : i.val < 2 * D then Hlin (single ((coordEquiv a b c).symm ⟨i.val - D, by omega⟩)) 1
      else 0
    let ψ : K →ₗ[F2] F2 := B.constr F2 fun i : Fin (Module.finrank F2 K) =>
      if h1 : i.val < D then Hlin (single ((coordEquiv a b c).symm ⟨i.val, h1⟩)) 2
      else if h2 : i.val < 2 * D then Hlin (single ((coordEquiv a b c).symm ⟨i.val - D, by omega⟩)) 3
      else 0
    let u : Fin 1 × Fin 2 → K := fun p => if p.2 = 0 then 1 else α ^ D
    let f : Fin 1 × Fin 2 → (K →ₗ[F2] F2) := fun p => if p.2 = 0 then φ else ψ
    have hφ0 : ∀ v : Vec a b c, φ (embed v) = Hlin v 0 := by
      intro v
      have hv_sum : v = ∑ x : Coord a b c, v x • single x := by
        ext y; simp [single, Finset.sum_apply]
      conv_rhs => rw [hv_sum, map_sum]
      simp only [embed, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro x _
      congr 1
      simp only [φ, Module.Basis.constr_basis]
      have hlt : (coordEquiv a b c x).val < D := (coordEquiv a b c x).isLt
      simp only [hlt, ↓reduceDIte]
      have hfin : (⟨(coordEquiv a b c x).val, hlt⟩ : Fin D) = coordEquiv a b c x := by ext; rfl
      rw [hfin, Equiv.symm_apply_apply]
    have hψ0 : ∀ v : Vec a b c, ψ (embed v) = Hlin v 2 := by
      intro v
      have hv_sum : v = ∑ x : Coord a b c, v x • single x := by
        ext y; simp [single, Finset.sum_apply]
      conv_rhs => rw [hv_sum, map_sum]
      simp only [embed, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro x _
      congr 1
      simp only [ψ, Module.Basis.constr_basis]
      have hlt : (coordEquiv a b c x).val < D := (coordEquiv a b c x).isLt
      simp only [hlt, ↓reduceDIte]
      have hfin : (⟨(coordEquiv a b c x).val, hlt⟩ : Fin D) = coordEquiv a b c x := by ext; rfl
      rw [hfin, Equiv.symm_apply_apply]
    have hmul_B : ∀ x : Coord a b c,
        B ⟨(coordEquiv a b c x).val, by omega⟩ * α ^ D =
        B ⟨D + (coordEquiv a b c x).val, by omega⟩ := by
      intro x
      rw [hB, hB, ← pow_add, add_comm]
    have hφ1 : ∀ v : Vec a b c, φ (embed v * α ^ D) = Hlin v 1 := by
      intro v
      have hv_sum : v = ∑ x : Coord a b c, v x • single x := by
        ext y; simp [single, Finset.sum_apply]
      conv_rhs => rw [hv_sum, map_sum]
      simp only [embed, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, smul_mul_assoc,
        map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro x _
      congr 1
      rw [hmul_B x]
      simp only [φ, Module.Basis.constr_basis]
      have hlt1 : ¬ (D + (coordEquiv a b c x).val < D) := by omega
      have hlt2 : D + (coordEquiv a b c x).val < 2 * D := by
        have := (coordEquiv a b c x).isLt; omega
      simp only [hlt1, ↓reduceDIte, hlt2]
      have hfin : (⟨D + (coordEquiv a b c x).val - D, by omega⟩ : Fin D) = coordEquiv a b c x := by
        ext; dsimp only; omega
      rw [hfin, Equiv.symm_apply_apply]
    have hψ1 : ∀ v : Vec a b c, ψ (embed v * α ^ D) = Hlin v 3 := by
      intro v
      have hv_sum : v = ∑ x : Coord a b c, v x • single x := by
        ext y; simp [single, Finset.sum_apply]
      conv_rhs => rw [hv_sum, map_sum]
      simp only [embed, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, smul_mul_assoc,
        map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro x _
      congr 1
      rw [hmul_B x]
      simp only [ψ, Module.Basis.constr_basis]
      have hlt1 : ¬ (D + (coordEquiv a b c x).val < D) := by omega
      have hlt2 : D + (coordEquiv a b c x).val < 2 * D := by
        have := (coordEquiv a b c x).isLt; omega
      simp only [hlt1, ↓reduceDIte, hlt2]
      have hfin : (⟨D + (coordEquiv a b c x).val - D, by omega⟩ : Fin D) = coordEquiv a b c x := by
        ext; dsimp only; omega
      rw [hfin, Equiv.symm_apply_apply]
    refine ⟨u, f, fun z hz => ?_⟩
    rcases Finset.mem_image.mp hz with ⟨v, hv, rfl⟩
    refine (det_sum_s1_iff (fun i j => f i ((embed v)⁻¹⁻¹ * u j))).mpr ?_
    simp only [inv_inv, u, f, ↓reduceIte, mul_one, show (1 : Fin 2) ≠ 0 by decide]
    rw [hφ0 v, hφ1 v, hψ0 v, hψ1 v]
    have heq : ![Hlin v 0, Hlin v 1, Hlin v 2, Hlin v 3] = Hlin v := by
      ext p; fin_cases p <;> rfl
    rw [heq]
    exact hHlin v hv

private lemma embed_inj
    {K : Type} [Field K] [Algebra F2 K] [FiniteDimensional F2 K]
    {a b c : ℕ} (hk : 2 * (5 + a + b + 2 * c) ≤ Module.finrank F2 K)
    (B : Module.Basis (Fin (Module.finrank F2 K)) F2 K) :
    Function.Injective (fun v : Vec a b c =>
      ∑ x : Coord a b c, v x • B ⟨(coordEquiv a b c x).val, by omega⟩) := by
  intro v1 v2 h
  have hsub : ∑ x : Coord a b c, (v1 x - v2 x) • B ⟨(coordEquiv a b c x).val, by omega⟩ = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
    exact h
  have hinj_idx : Function.Injective (fun x : Coord a b c =>
      (⟨(coordEquiv a b c x).val, by omega⟩ : Fin (Module.finrank F2 K))) := by
    intro x y hxy
    exact (coordEquiv a b c).injective (Fin.ext (Fin.mk.inj hxy))
  have hli := B.linearIndependent.comp _ hinj_idx
  have h0 := Fintype.linearIndependent_iff.mp hli (fun x => v1 x - v2 x) hsub
  ext x
  exact sub_eq_zero.mp (h0 x)

end PEqualNP.Outside.L_meta_59381

theorem PEqualNP.Outside.L_meta_59381 : (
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
  k % 2 = 1 → ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    2*(5+a+b+2*c) ≤ k →
    ∃ (L : Fin a × Fin b → K) (R : Fin c → K),
      Function.Injective L ∧ Function.Injective R ∧ (∀ s t, L s ≠ R t) ∧
      (∀ s, L s ≠ 0) ∧ (∀ t, R t ≠ 0) ∧
      ∀ M : (Fin a × Fin b) → Fin c → Bool, ∃ Z : Finset K,
        (0 : K) ∉ Z ∧ Z.card = 10+6*(1+a+b+2*c)+a*b+c^2 ∧
        (∀ s, L s ∉ Z) ∧ (∀ t, R t ∉ Z) ∧
        ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
          serves basis bit Z ∧ (∀ s, serves basis bit (insert (L s) Z)) ∧
          (∀ t, serves basis bit (insert (R t) Z)) ∧ ∀ s t,
          (serves basis bit (insert (L s) (insert (R t) Z)) ↔ M s t = true)) := by
  intro nonlinear depths fits F K _ _ _ _ k serves hodd a b c _ _ _ hk
  have hk' : 2 * (5 + a + b + 2 * c) ≤ Module.finrank PEqualNP.Outside.L_meta_59381.F2 K := hk
  obtain ⟨α, B, hB⟩ := PEqualNP.Outside.L_meta_59381.exists_power_basis K
  let D := 5 + a + b + 2 * c
  let embed : PEqualNP.Outside.L_meta_59381.Vec a b c →ₗ[ZMod 2] K :=
    { toFun := fun v => ∑ x : PEqualNP.Outside.L_meta_59381.Coord a b c,
        v x • B ⟨(PEqualNP.Outside.L_meta_59381.coordEquiv a b c x).val, by
          have := (PEqualNP.Outside.L_meta_59381.coordEquiv a b c x).isLt; omega⟩
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r u => by simp [Finset.smul_sum, smul_smul] }
  have hembed_inj : Function.Injective embed :=
    PEqualNP.Outside.L_meta_59381.embed_inj hk' B
  have hphi_inj : Function.Injective (fun v => (embed v)⁻¹) :=
    inv_injective.comp hembed_inj
  have hphi_ne_zero : ∀ v, v ≠ 0 → (embed v)⁻¹ ≠ 0 := by
    intro v hv
    apply inv_ne_zero
    intro h0
    exact hv (hembed_inj (h0.trans (map_zero embed).symm))
  let L : Fin a × Fin b → K := fun s => (embed (PEqualNP.Outside.L_meta_59381.zL s))⁻¹
  let R : Fin c → K := fun t => (embed (PEqualNP.Outside.L_meta_59381.zR t))⁻¹
  refine ⟨L, R, hphi_inj.comp PEqualNP.Outside.L_meta_59381.zL_inj,
    hphi_inj.comp PEqualNP.Outside.L_meta_59381.zR_inj,
    fun s t h => PEqualNP.Outside.L_meta_59381.zL_ne_zR s t (hphi_inj h),
    fun s => hphi_ne_zero _ (PEqualNP.Outside.L_meta_59381.zL_ne_zero s),
    fun t => hphi_ne_zero _ (PEqualNP.Outside.L_meta_59381.zR_ne_zero t), ?_⟩
  intro M
  let Z : Finset K := (PEqualNP.Outside.L_meta_59381.ZVec M).image (fun v => (embed v)⁻¹)
  have h0Z : (0 : K) ∉ Z := by
    intro h0
    rcases Finset.mem_image.mp h0 with ⟨v, hv, hveq⟩
    have hv0 : v = 0 := by
      by_contra hne
      exact hphi_ne_zero v hne hveq
    subst hv0
    exact PEqualNP.Outside.L_meta_59381.zero_notMem_ZVec M hv
  have hcardZ : Z.card = 10 + 6 * (1 + a + b + 2 * c) + a * b + c ^ 2 := by
    rw [Finset.card_image_of_injective _ hphi_inj, PEqualNP.Outside.L_meta_59381.ZVec_card]
  have hLZ : ∀ s, L s ∉ Z := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨v, hv, hveq⟩
    have := hphi_inj hveq
    rw [this] at hv
    exact PEqualNP.Outside.L_meta_59381.zL_notMem_ZVec M s hv
  have hRZ : ∀ t, R t ∉ Z := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨v, hv, hveq⟩
    have := hphi_inj hveq
    rw [this] at hv
    exact PEqualNP.Outside.L_meta_59381.zR_notMem_ZVec M t hv
  refine ⟨Z, h0Z, hcardZ, hLZ, hRZ, ?_⟩
  intro basis bit hbit
  have hbridge : ∀ (Y : Finset (PEqualNP.Outside.L_meta_59381.Vec a b c)),
      (0 : PEqualNP.Outside.L_meta_59381.Vec a b c) ∉ Y →
      (serves basis bit (Y.image (fun v => (embed v)⁻¹)) ↔
        PEqualNP.Outside.L_meta_59381.ServesVec Y) := by
    intro Y h0Y
    have h0im : (0 : K) ∉ Y.image (fun v => (embed v)⁻¹) := by
      intro h0
      rcases Finset.mem_image.mp h0 with ⟨v, hv, hveq⟩
      have hv0 : v = 0 := by
        by_contra hne
        exact hphi_ne_zero v hne hveq
      subst hv0; exact h0Y hv
    have h29 := PEqualNP.Outside.L_meta_29768 K k basis bit hbit hodd 1
      (Y.image (fun v => (embed v)⁻¹)) h0im
    exact h29.trans (PEqualNP.Outside.L_meta_59381.embed_serves_iff hk α B hB Y h0Y)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hbridge _ (PEqualNP.Outside.L_meta_59381.zero_notMem_ZVec M)).mpr
      (PEqualNP.Outside.L_meta_59381.servesVec_Z M)
  · intro s
    have him : insert (L s) Z =
        (insert (PEqualNP.Outside.L_meta_59381.zL s) (PEqualNP.Outside.L_meta_59381.ZVec M)).image
          (fun v => (embed v)⁻¹) := by
      simp [Z, L]
    rw [him]
    have h0Y : (0 : PEqualNP.Outside.L_meta_59381.Vec a b c) ∉
        insert (PEqualNP.Outside.L_meta_59381.zL s) (PEqualNP.Outside.L_meta_59381.ZVec M) := by
      simp [Ne.symm (PEqualNP.Outside.L_meta_59381.zL_ne_zero s),
        PEqualNP.Outside.L_meta_59381.zero_notMem_ZVec M]
    exact (hbridge _ h0Y).mpr (PEqualNP.Outside.L_meta_59381.servesVec_insert_L M s)
  · intro t
    have him : insert (R t) Z =
        (insert (PEqualNP.Outside.L_meta_59381.zR t) (PEqualNP.Outside.L_meta_59381.ZVec M)).image
          (fun v => (embed v)⁻¹) := by
      simp [Z, R]
    rw [him]
    have h0Y : (0 : PEqualNP.Outside.L_meta_59381.Vec a b c) ∉
        insert (PEqualNP.Outside.L_meta_59381.zR t) (PEqualNP.Outside.L_meta_59381.ZVec M) := by
      simp [Ne.symm (PEqualNP.Outside.L_meta_59381.zR_ne_zero t),
        PEqualNP.Outside.L_meta_59381.zero_notMem_ZVec M]
    exact (hbridge _ h0Y).mpr (PEqualNP.Outside.L_meta_59381.servesVec_insert_R M t)
  · intro s t
    have him : insert (L s) (insert (R t) Z) =
        (insert (PEqualNP.Outside.L_meta_59381.zL s)
          (insert (PEqualNP.Outside.L_meta_59381.zR t) (PEqualNP.Outside.L_meta_59381.ZVec M))).image
          (fun v => (embed v)⁻¹) := by
      simp [Z, L, R]
    rw [him]
    have h0Y : (0 : PEqualNP.Outside.L_meta_59381.Vec a b c) ∉
        insert (PEqualNP.Outside.L_meta_59381.zL s)
          (insert (PEqualNP.Outside.L_meta_59381.zR t) (PEqualNP.Outside.L_meta_59381.ZVec M)) := by
      simp [Ne.symm (PEqualNP.Outside.L_meta_59381.zL_ne_zero s),
        Ne.symm (PEqualNP.Outside.L_meta_59381.zR_ne_zero t),
        PEqualNP.Outside.L_meta_59381.zero_notMem_ZVec M]
    exact (hbridge _ h0Y).trans (PEqualNP.Outside.L_meta_59381.servesVec_insert_LR_iff M s t)
