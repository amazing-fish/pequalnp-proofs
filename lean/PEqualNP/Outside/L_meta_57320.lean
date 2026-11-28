import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57320

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover

private def pop (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else n % 2 + pop (n / 2)
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

private lemma pop_zero : pop 0 = 0 := by
  unfold pop; simp

private lemma pop_succ (n : ℕ) : pop (n + 1) = (n + 1) % 2 + pop ((n + 1) / 2) := by
  conv_lhs => unfold pop
  simp

private lemma pop_eq_zero_iff (n : ℕ) : pop n = 0 ↔ n = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [pop_zero]
    | succ k =>
      rw [pop_succ]
      simp only [Nat.add_eq_zero_iff, Nat.succ_ne_zero, iff_false, not_and]
      intro hmod hdiv
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by decide)
      have h0 := (ih _ hlt).mp hdiv
      omega

private lemma pop_add_pow (a : ℕ) : ∀ b < 2 ^ a, pop (2 ^ a + b) = pop b + 1 := by
  induction a with
  | zero =>
    intro b hb
    have hb0 : b = 0 := by omega
    subst hb0
    rw [pow_zero, Nat.add_zero, show (1 : ℕ) = 0 + 1 from rfl, pop_succ, pop_zero]
  | succ a ih =>
    intro b hb
    have hpos : 0 < 2 ^ (a + 1) + b := by
      have : 0 < 2 ^ (a + 1) := Nat.two_pow_pos (a + 1)
      omega
    have hstep : pop (2 ^ (a + 1) + b) = (2 ^ (a + 1) + b) % 2 + pop ((2 ^ (a + 1) + b) / 2) := by
      cases h : 2 ^ (a + 1) + b with
      | zero => omega
      | succ k => exact pop_succ k
    have hpow : 2 ^ (a + 1) = 2 * 2 ^ a := by ring
    have hmod : (2 ^ (a + 1) + b) % 2 = b % 2 := by rw [hpow]; omega
    have hdiv : (2 ^ (a + 1) + b) / 2 = 2 ^ a + b / 2 := by rw [hpow]; omega
    have hbdiv : b / 2 < 2 ^ a := by rw [hpow] at hb; omega
    rw [hstep, hmod, hdiv, ih (b / 2) hbdiv]
    cases b with
    | zero => simp [pop_zero]
    | succ k => rw [pop_succ]; omega

private def G (D k : ℕ) : ℕ :=
  ((Finset.range D).filter (fun m => pop m ≤ k)).card

private lemma G_zero_left (k : ℕ) : G 0 k = 0 := by simp [G]

private lemma G_zero_right (D : ℕ) : G D 0 = if D = 0 then 0 else 1 := by
  unfold G
  split_ifs with h
  · subst h; simp
  · have heq : (Finset.range D).filter (fun m => pop m ≤ 0) = {0} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Nat.le_zero, pop_eq_zero_iff,
        Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    rw [heq, Finset.card_singleton]

private lemma G_mono_left {D₁ D₂ : ℕ} (h : D₁ ≤ D₂) (k : ℕ) : G D₁ k ≤ G D₂ k := by
  apply Finset.card_le_card
  intro m hm
  simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
  exact ⟨by omega, hm.2⟩

private lemma G_mono_right (D : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : G D k₁ ≤ G D k₂ := by
  apply Finset.card_le_card
  intro m hm
  simp only [Finset.mem_filter] at hm ⊢
  exact ⟨hm.1, le_trans hm.2 h⟩

private lemma G_add_pow (a b k : ℕ) (hb : b ≤ 2 ^ a) (hk : 1 ≤ k) :
    G (2 ^ a + b) k = G (2 ^ a) k + G b (k - 1) := by
  unfold G
  set A := (Finset.range (2 ^ a)).filter (fun m => pop m ≤ k)
  set B := ((Finset.range b).filter (fun m => pop m ≤ k - 1)).image (fun m => 2 ^ a + m)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, Finset.mem_filter, Finset.mem_range] at hxA
    simp only [B, Finset.mem_image] at hxB
    rcases hxB with ⟨m, _, rfl⟩
    omega
  have hunion : (Finset.range (2 ^ a + b)).filter (fun m => pop m ≤ k) = A ∪ B := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hx, hpop⟩
      by_cases hlt : x < 2 ^ a
      · exact Or.inl ⟨hlt, hpop⟩
      · refine Or.inr ⟨x - 2 ^ a, ⟨by omega, ?_⟩, by omega⟩
        have hlt2 : x - 2 ^ a < 2 ^ a := by omega
        have hp := pop_add_pow a (x - 2 ^ a) hlt2
        rw [show 2 ^ a + (x - 2 ^ a) = x by omega] at hp
        omega
    · rintro (⟨hx, hpop⟩ | ⟨m, ⟨hm, hpop⟩, rfl⟩)
      · exact ⟨by omega, hpop⟩
      · have hlt2 : m < 2 ^ a := by omega
        have hp := pop_add_pow a m hlt2
        exact ⟨by omega, by omega⟩
  have hBcard : B.card = ((Finset.range b).filter (fun m => pop m ≤ k - 1)).card :=
    Finset.card_image_of_injective _ (fun x y hxy => by omega)
  rw [hunion, Finset.card_union_of_disjoint hdisj, hBcard]

private lemma G_pow_succ (a k : ℕ) (hk : 1 ≤ k) :
    G (2 ^ (a + 1)) k = G (2 ^ a) k + G (2 ^ a) (k - 1) := by
  rw [show 2 ^ (a + 1) = 2 ^ a + 2 ^ a by ring]
  exact G_add_pow a (2 ^ a) k (le_refl _) hk

private lemma G_pow_choose (a : ℕ) :
    ∀ k, G (2 ^ a) k = ∑ j ∈ Finset.range (k + 1), Nat.choose a j := by
  induction a with
  | zero =>
    intro k
    have hG : G 1 k = 1 := by
      have h1 : G 1 0 = 1 := by simp [G_zero_right]
      have hle1 : G 1 k ≤ 1 := by
        calc G 1 k ≤ (Finset.range 1).card := Finset.card_filter_le _ _
          _ = 1 := by simp
      have hge1 : 1 ≤ G 1 k := by
        calc 1 = G 1 0 := h1.symm
          _ ≤ G 1 k := G_mono_right 1 (Nat.zero_le k)
      omega
    rw [pow_zero, hG]
    have hsum : ∀ m, ∑ j ∈ Finset.range (m + 1), Nat.choose 0 j = 1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm => rw [Finset.sum_range_succ, ihm, Nat.choose_zero_succ, Nat.add_zero]
    exact (hsum k).symm
  | succ a ih =>
    intro k
    cases k with
    | zero =>
      rw [G_zero_right, ite_eq_right_iff.mpr (fun h => by have := Nat.two_pow_pos (a + 1); omega)]
      simp
    | succ k =>
      rw [G_pow_succ a (k + 1) (by omega), Nat.add_sub_cancel, ih (k + 1), ih k]
      rw [Finset.sum_range_succ' _ (k + 1), Finset.sum_range_succ' _ (k + 1)]
      simp only [Nat.choose_zero_right]
      rw [Nat.add_right_comm, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.choose_succ_succ, Nat.add_comm]

private lemma G_pow_one (a : ℕ) : G (2 ^ a) 1 = 1 + a := by
  rw [G_pow_choose, Finset.sum_range_succ, Finset.sum_range_one]
  simp

private lemma G_rect_mono {u v r₁ r₂ : ℕ} (huv : u ≤ v) (hr : r₁ ≤ r₂) :
    G v r₁ + G u r₂ ≤ G v r₂ + G u r₁ := by
  have hsplit : ∀ r, G v r = G u r + ((Finset.Ico u v).filter (fun m => pop m ≤ r)).card := by
    intro r
    unfold G
    have hdisj : Disjoint ((Finset.range u).filter (fun m => pop m ≤ r))
        ((Finset.Ico u v).filter (fun m => pop m ≤ r)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hx1 hx2
      omega
    have hunion : (Finset.range v).filter (fun m => pop m ≤ r) =
        (Finset.range u).filter (fun m => pop m ≤ r) ∪
        (Finset.Ico u v).filter (fun m => pop m ≤ r) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨hx, hp⟩
        by_cases hxu : x < u
        · exact Or.inl ⟨hxu, hp⟩
        · exact Or.inr ⟨⟨by omega, hx⟩, hp⟩
      · rintro (⟨hx, hp⟩ | ⟨⟨_, hx⟩, hp⟩)
        · exact ⟨by omega, hp⟩
        · exact ⟨hx, hp⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hle : ((Finset.Ico u v).filter (fun m => pop m ≤ r₁)).card ≤
      ((Finset.Ico u v).filter (fun m => pop m ≤ r₂)).card := by
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, le_trans hx.2 hr⟩
  rw [hsplit r₁, hsplit r₂]
  omega

private lemma G_split_and_merge (a : ℕ) :
    (∀ r u v, u ≤ 2 ^ a → v ≤ 2 ^ a → 2 ^ a ≤ u + v →
      G (2 ^ a) r + G (u + v - 2 ^ a) r ≤ G u r + G v r) ∧
    (∀ k x y, 1 ≤ k → y ≤ x → x + y ≤ 2 ^ (a + 1) →
      G (x + y) k ≤ G x k + G y (k - 1)) := by
  induction a with
  | zero =>
    constructor
    · intro r u v hu hv huv
      simp only [pow_zero] at hu hv huv ⊢
      have hcases : (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 1) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [Nat.add_zero, Nat.zero_add, Nat.sub_self, Nat.add_sub_cancel] <;> omega
    · intro k x y hk hyx hxy
      have h2 : 2 ^ (0 + 1) = 2 := rfl
      rw [h2] at hxy
      have hcases : (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 0) ∨ (x = 1 ∧ y = 1) := by
        omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [Nat.add_zero]; omega
      · simp only [Nat.add_zero]; omega
      · simp only [Nat.add_zero]; omega
      · have h := G_add_pow 0 1 k (by simp) hk
        simpa using le_of_eq h
  | succ a ih =>
    rcases ih with ⟨ih_split, ih_merge⟩
    have hsplit_next : ∀ r u v, u ≤ 2 ^ (a + 1) → v ≤ 2 ^ (a + 1) → 2 ^ (a + 1) ≤ u + v →
        G (2 ^ (a + 1)) r + G (u + v - 2 ^ (a + 1)) r ≤ G u r + G v r := by
      have hsym : ∀ r u v, v ≤ u → u ≤ 2 ^ (a + 1) → v ≤ 2 ^ (a + 1) → 2 ^ (a + 1) ≤ u + v →
          G (2 ^ (a + 1)) r + G (u + v - 2 ^ (a + 1)) r ≤ G u r + G v r := by
        intro r u v hvu hu hv huv
        have hpow : 2 ^ (a + 1) = 2 ^ a + 2 ^ a := by ring
        cases r with
        | zero =>
          simp only [G_zero_right]
          split_ifs <;> omega
        | succ r =>
          have hu_ge : 2 ^ a ≤ u := by omega
          set u' := u - 2 ^ a
          have hu_eq : u = 2 ^ a + u' := by omega
          have hu'_le : u' ≤ 2 ^ a := by omega
          rw [hu_eq, G_add_pow a u' (r + 1) hu'_le (by omega), Nat.add_sub_cancel]
          by_cases hv_ge : 2 ^ a ≤ v
          · set v' := v - 2 ^ a
            have hv_eq : v = 2 ^ a + v' := by omega
            have hv'_le : v' ≤ 2 ^ a := by omega
            have hv'_le_u' : v' ≤ u' := by omega
            rw [hv_eq, G_add_pow a v' (r + 1) hv'_le (by omega), Nat.add_sub_cancel]
            have hrem : 2 ^ a + u' + (2 ^ a + v') - 2 ^ (a + 1) = u' + v' := by omega
            rw [hrem, G_pow_succ a (r + 1) (by omega), Nat.add_sub_cancel]
            by_cases hsum : u' + v' ≤ 2 ^ a
            · have hm := ih_merge (r + 1) u' v' (by omega) hv'_le_u' (by omega)
              rw [Nat.add_sub_cancel] at hm
              have hrect := G_rect_mono hu'_le (show r ≤ r + 1 by omega)
              omega
            · have hsum_ge : 2 ^ a ≤ u' + v' := by omega
              have hw_le : u' + v' - 2 ^ a ≤ 2 ^ a := by omega
              have huv'_eq : u' + v' = 2 ^ a + (u' + v' - 2 ^ a) := by omega
              rw [huv'_eq, G_add_pow a (u' + v' - 2 ^ a) (r + 1) hw_le (by omega), Nat.add_sub_cancel]
              have hs := ih_split r u' v' hu'_le hv'_le hsum_ge
              omega
          · have hv_le : v ≤ 2 ^ a := by omega
            have hsum_ge : 2 ^ a ≤ u' + v := by omega
            have hrem : 2 ^ a + u' + v - 2 ^ (a + 1) = u' + v - 2 ^ a := by omega
            rw [hrem, G_pow_succ a (r + 1) (by omega), Nat.add_sub_cancel]
            have hs := ih_split (r + 1) u' v hu'_le hv_le hsum_ge
            have hrect := G_rect_mono hu'_le (show r ≤ r + 1 by omega)
            omega
      intro r u v hu hv huv
      by_cases hvu : v ≤ u
      · exact hsym r u v hvu hu hv huv
      · have h := hsym r v u (by omega) hv hu (by omega)
        rw [Nat.add_comm v u] at h
        omega
    refine ⟨hsplit_next, ?_⟩
    intro k x y hk hyx hxy
    have hpow2 : 2 ^ (a + 2) = 2 ^ (a + 1) + 2 ^ (a + 1) := by ring
    have hpow1 : 2 ^ (a + 1) = 2 ^ a + 2 ^ a := by ring
    by_cases hle1 : x + y ≤ 2 ^ (a + 1)
    · exact ih_merge k x y hk hyx hle1
    · set z := x + y - 2 ^ (a + 1)
      have hz_pos : 0 < z := by omega
      have hz_le : z ≤ 2 ^ (a + 1) := by omega
      have hxy_eq : x + y = 2 ^ (a + 1) + z := by omega
      rw [hxy_eq, G_add_pow (a + 1) z k hz_le hk]
      by_cases hx_le : x ≤ 2 ^ (a + 1)
      · have hx_ge : 2 ^ a < x := by omega
        set x' := x - 2 ^ a
        have hx_eq : x = 2 ^ a + x' := by omega
        have hx'_pos : 0 < x' := by omega
        have hx'_le : x' ≤ 2 ^ a := by omega
        rw [hx_eq, G_add_pow a x' k hx'_le hk]
        cases hk1 : k with
        | zero => omega
        | succ k' =>
          cases k' with
          | zero =>
            simp only [Nat.add_sub_cancel]
            have hy_pos : 0 < y := by omega
            rw [G_pow_one (a + 1), G_pow_one a, G_zero_right z, G_zero_right x', G_zero_right y]
            split_ifs <;> omega
          | succ k'' =>
            simp only [Nat.add_sub_cancel]
            rw [G_pow_succ a (k'' + 1 + 1) (by omega), Nat.add_sub_cancel]
            by_cases hy_ge : 2 ^ a ≤ y
            · set y' := y - 2 ^ a
              have hy_eq : y = 2 ^ a + y' := by omega
              have hy'_le : y' ≤ 2 ^ a := by omega
              have hy'_le_x' : y' ≤ x' := by omega
              have hz_eq : z = x' + y' := by omega
              rw [hy_eq, G_add_pow a y' (k'' + 1) hy'_le (by omega), Nat.add_sub_cancel, hz_eq]
              have hm := ih_merge (k'' + 1) x' y' (by omega) hy'_le_x' (by omega)
              rw [Nat.add_sub_cancel] at hm
              omega
            · have hy_le : y ≤ 2 ^ a := by omega
              have hxy'_ge : 2 ^ a ≤ x' + y := by omega
              have hz_eq : z = x' + y - 2 ^ a := by omega
              rw [hz_eq]
              have hs := ih_split (k'' + 1) x' y hx'_le hy_le hxy'_ge
              omega
      · have hx_ge : 2 ^ (a + 1) < x := by omega
        set x'' := x - 2 ^ (a + 1)
        have hx_eq : x = 2 ^ (a + 1) + x'' := by omega
        have hx''_pos : 0 < x'' := by omega
        have hx''_le : x'' ≤ 2 ^ (a + 1) := by omega
        have hz_eq : z = x'' + y := by omega
        rw [hx_eq, G_add_pow (a + 1) x'' k hx''_le hk, hz_eq]
        have hsub : ∀ r u v, u + v ≤ 2 ^ (a + 1) → G (u + v) r ≤ G u r + G v r := by
          intro r u v huv
          cases r with
          | zero =>
            simp only [G_zero_right]
            split_ifs <;> omega
          | succ r =>
            by_cases hvu : v ≤ u
            · have hm := ih_merge (r + 1) u v (by omega) hvu huv
              have hmono := G_mono_right v (show r ≤ r + 1 by omega)
              rw [Nat.add_sub_cancel] at hm
              omega
            · have hm := ih_merge (r + 1) v u (by omega) (by omega) (by omega)
              have hmono := G_mono_right u (show r ≤ r + 1 by omega)
              rw [Nat.add_sub_cancel, Nat.add_comm v u] at hm
              omega
        have hs := hsub (k - 1) x'' y (by omega)
        omega

private lemma G_merge {k x y : ℕ} (hk : 1 ≤ k) (hyx : y ≤ x) :
    G (x + y) k ≤ G x k + G y (k - 1) := by
  have hlt : x + y ≤ 2 ^ (x + y + 1) := by
    have h1 := Nat.lt_two_pow_self (n := x + y)
    have h2 : 2 ^ (x + y) ≤ 2 ^ (x + y + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact (G_split_and_merge (x + y)).2 k x y hk hyx hlt

private def DownClosed {N : ℕ} (F : Finset (Finset (Fin N))) : Prop :=
  ∀ A ∈ F, ∀ B, B ⊆ A → B ∈ F

private lemma hered_cum_ge : ∀ (N : ℕ) (F : Finset (Finset (Fin N))),
    DownClosed F → ∀ k : ℕ, G F.card k ≤ (F.filter (fun A => A.card ≤ k)).card := by
  intro N
  induction N with
  | zero =>
    intro F hF k
    by_cases hne : F.Nonempty
    · have hF_eq : F = {∅} := by
        ext A
        simp only [Finset.mem_singleton]
        constructor
        · intro _; exact Finset.eq_empty_of_isEmpty A
        · rintro rfl
          rcases hne with ⟨B, hB⟩
          exact hF B hB ∅ (Finset.empty_subset B)
      subst hF_eq
      have hcard : ({∅} : Finset (Finset (Fin 0))).card = 1 := Finset.card_singleton _
      rw [hcard]
      have hle : G 1 k ≤ 1 := by
        calc G 1 k ≤ (Finset.range 1).card := Finset.card_filter_le _ _
          _ = 1 := by simp
      have hfilt : ({∅} : Finset (Finset (Fin 0))).filter (fun A => A.card ≤ k) = {∅} := by
        ext A; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
        rintro rfl; simp
      rw [hfilt, Finset.card_singleton]
      exact hle
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne; simp [G_zero_left]
  | succ N ih =>
    intro F hF k
    by_cases hk0 : k = 0
    · subst hk0
      rw [G_zero_right]
      split_ifs with hcard0
      · exact Nat.zero_le _
      · have hne : F.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hcard0)
        rcases hne with ⟨B, hB⟩
        have hempty : ∅ ∈ F := hF B hB ∅ (Finset.empty_subset B)
        have hmem : ∅ ∈ F.filter (fun A => A.card ≤ 0) := by simp [hempty]
        exact Finset.one_le_card.mpr ⟨∅, hmem⟩
    · have hk1 : 1 ≤ k := by omega
      let emb : Fin N ↪ Fin (N + 1) := Fin.castSuccEmb
      let last : Fin (N + 1) := Fin.last N
      let F0 : Finset (Finset (Fin N)) := Finset.univ.filter (fun A => A.map emb ∈ F)
      let F1 : Finset (Finset (Fin N)) := Finset.univ.filter (fun A => insert last (A.map emb) ∈ F)
      have hF0_dc : DownClosed F0 := by
        intro A hA B hBA
        simp only [F0, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
        exact hF (A.map emb) hA (B.map emb) (Finset.map_subset_map.mpr hBA)
      have hF1_dc : DownClosed F1 := by
        intro A hA B hBA
        simp only [F1, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
        exact hF (insert last (A.map emb)) hA (insert last (B.map emb))
          (Finset.insert_subset_insert last (Finset.map_subset_map.mpr hBA))
      have hF1_sub_F0 : F1 ⊆ F0 := by
        intro A hA
        simp only [F0, F1, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
        exact hF (insert last (A.map emb)) hA (A.map emb) (Finset.subset_insert _ _)
      have hnot_last : ∀ A : Finset (Fin N), last ∉ A.map emb := by
        intro A hmem
        rw [Finset.mem_map] at hmem
        rcases hmem with ⟨i, _, hi⟩
        have := congrArg Fin.val hi
        dsimp [emb, last] at this
        omega
      have hdecomp : ∀ A : Finset (Fin (N + 1)),
          ∃ B : Finset (Fin N),
            (last ∉ A ∧ A = B.map emb) ∨ (last ∈ A ∧ A = insert last (B.map emb)) := by
        intro A
        let B : Finset (Fin N) := Finset.univ.filter (fun i => emb i ∈ A)
        refine ⟨B, ?_⟩
        by_cases hlast : last ∈ A
        · right
          refine ⟨hlast, ?_⟩
          ext x
          simp only [Finset.mem_insert, Finset.mem_map, B, Finset.mem_filter, Finset.mem_univ,
            true_and]
          constructor
          · intro hx
            by_cases hxl : x = last
            · exact Or.inl hxl
            · right
              have hlt : x.val < N := by
                have := x.isLt
                have hne : x.val ≠ N := fun heq => hxl (Fin.ext heq)
                omega
              refine ⟨⟨x.val, hlt⟩, ?_, Fin.ext rfl⟩
              convert hx using 1
              exact Fin.ext rfl
          · rintro (rfl | ⟨i, hi, rfl⟩)
            · exact hlast
            · exact hi
        · left
          refine ⟨hlast, ?_⟩
          ext x
          simp only [Finset.mem_map, B, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hx
            have hne : x ≠ last := fun heq => hlast (heq ▸ hx)
            have hlt : x.val < N := by
              have := x.isLt
              have hnev : x.val ≠ N := fun heq => hne (Fin.ext heq)
              omega
            refine ⟨⟨x.val, hlt⟩, ?_, Fin.ext rfl⟩
            convert hx using 1
            exact Fin.ext rfl
          · rintro ⟨i, hi, rfl⟩
            exact hi
      have hcard_split : ∀ (P : Finset (Fin (N + 1)) → Prop) [DecidablePred P],
          (F.filter P).card =
            (F0.filter (fun B => P (B.map emb))).card +
            (F1.filter (fun B => P (insert last (B.map emb)))).card := by
        intro P _
        set X0 := (F0.filter (fun B => P (B.map emb))).image (fun B => B.map emb)
        set X1 := (F1.filter (fun B => P (insert last (B.map emb)))).image
          (fun B => insert last (B.map emb))
        have hdisj : Disjoint X0 X1 := by
          rw [Finset.disjoint_left]
          intro A h0 h1
          simp only [X0, X1, Finset.mem_image] at h0 h1
          rcases h0 with ⟨B0, _, rfl⟩
          rcases h1 with ⟨B1, _, heq⟩
          have hmem : last ∈ B0.map emb := heq ▸ Finset.mem_insert_self last _
          exact hnot_last B0 hmem
        have hunion : F.filter P = X0 ∪ X1 := by
          ext A
          simp only [Finset.mem_union, Finset.mem_filter, X0, X1, Finset.mem_image, F0, F1,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hAF, hPA⟩
            rcases hdecomp A with ⟨B, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
            · exact Or.inl ⟨B, ⟨hAF, hPA⟩, rfl⟩
            · exact Or.inr ⟨B, ⟨hAF, hPA⟩, rfl⟩
          · rintro (⟨B, ⟨hBF, hPB⟩, rfl⟩ | ⟨B, ⟨hBF, hPB⟩, rfl⟩)
            · exact ⟨hBF, hPB⟩
            · exact ⟨hBF, hPB⟩
        have hinj0 : Function.Injective (fun B : Finset (Fin N) => B.map emb) := by
          intro B₁ B₂ h
          ext i
          have := Finset.ext_iff.mp h (emb i)
          simpa using this
        have hinj1 : Function.Injective (fun B : Finset (Fin N) => insert last (B.map emb)) := by
          intro B₁ B₂ h
          ext i
          have hne : emb i ≠ last := fun heq => hnot_last {i} (by simp [heq])
          have := Finset.ext_iff.mp h (emb i)
          simpa [hne] using this
        rw [hunion, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ hinj0, Finset.card_image_of_injective _ hinj1]
      have hF_card : F.card = F0.card + F1.card := by
        have h := hcard_split (fun _ => True)
        simpa using h
      have hFk_card : (F.filter (fun A => A.card ≤ k)).card =
          (F0.filter (fun B => B.card ≤ k)).card +
          (F1.filter (fun B => B.card ≤ k - 1)).card := by
        have h := hcard_split (fun A => A.card ≤ k)
        rw [h]
        congr 1
        · apply congrArg Finset.card
          apply Finset.filter_congr
          intro B _
          simp
        · apply congrArg Finset.card
          apply Finset.filter_congr
          intro B _
          rw [Finset.card_insert_of_notMem (hnot_last B), Finset.card_map]
          exact ⟨fun h => by omega, fun h => by omega⟩
      have h0 := ih F0 hF0_dc k
      have h1 := ih F1 hF1_dc (k - 1)
      have hle : F1.card ≤ F0.card := Finset.card_le_card hF1_sub_F0
      have hm := G_merge hk1 hle
      rw [hF_card, hFk_card]
      omega

private lemma sum_by_parts_rat (f S : ℕ → ℚ)
    (h0 : S 0 = f 0) (hstep : ∀ k, S (k + 1) = S k + f (k + 1)) :
    ∀ M : ℕ,
      ∑ k ∈ Finset.range (M + 1), f k / ((k : ℚ) + 1) =
        S M / ((M : ℚ) + 1) +
        ∑ k ∈ Finset.range M, S k / (((k : ℚ) + 1) * ((k : ℚ) + 2)) := by
  intro M
  induction M with
  | zero =>
    simp [h0]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have hM1 : ((M : ℚ) + 1) ≠ 0 := by positivity
    have hM2 : ((M : ℚ) + 2) ≠ 0 := by positivity
    have hf : f (M + 1) = S (M + 1) - S M := by linarith [hstep M]
    rw [hf]
    push_cast
    field_simp [hM1, hM2]
    ring

private lemma choose_mul_succ_eq : ∀ r k : ℕ,
    Nat.choose r k * (r + 1) = Nat.choose (r + 1) (k + 1) * (k + 1) := by
  intro r
  induction r with
  | zero =>
    intro k
    cases k with
    | zero => decide
    | succ k =>
      rw [Nat.choose_zero_succ, Nat.choose_eq_zero_of_lt (show 1 < k + 1 + 1 by omega)]
      simp
  | succ r ih =>
    intro k
    cases k with
    | zero => simp
    | succ k =>
      have h1 := ih (k + 1)
      have h2 := ih k
      have h3 : Nat.choose (r + 1) (k + 1) = Nat.choose r k + Nat.choose r (k + 1) :=
        Nat.choose_succ_succ r k
      have h4 : Nat.choose (r + 2) (k + 2) = Nat.choose (r + 1) (k + 1) + Nat.choose (r + 1) (k + 2) :=
        Nat.choose_succ_succ (r + 1) (k + 1)
      rw [h4]
      calc Nat.choose (r + 1) (k + 1) * (r + 1 + 1)
          = (Nat.choose r k + Nat.choose r (k + 1)) * (r + 1) + Nat.choose (r + 1) (k + 1) := by
            rw [← h3]; ring
        _ = Nat.choose r k * (r + 1) + Nat.choose r (k + 1) * (r + 1) + Nat.choose (r + 1) (k + 1) := by
            ring
        _ = Nat.choose (r + 1) (k + 1) * (k + 1) + Nat.choose (r + 1) (k + 2) * (k + 2) +
              Nat.choose (r + 1) (k + 1) := by
            rw [h2, h1]
        _ = (Nat.choose (r + 1) (k + 1) + Nat.choose (r + 1) (k + 2)) * (k + 1 + 1) := by
            ring

private lemma choose_reciprocal_sum (r M : ℕ) (hM : r ≤ M) :
    ∑ k ∈ Finset.range (M + 1), ((Nat.choose r k : ℕ) : ℚ) / ((k : ℚ) + 1) =
      (((2 ^ (r + 1) - 1 : ℕ) : ℚ)) / ((r : ℚ) + 1) := by
  have hr1 : ((r : ℚ) + 1) ≠ 0 := by positivity
  rw [eq_div_iff hr1]
  rw [Finset.sum_mul]
  have hterm : ∀ k ∈ Finset.range (M + 1),
      ((Nat.choose r k : ℕ) : ℚ) / ((k : ℚ) + 1) * ((r : ℚ) + 1) =
        ((Nat.choose (r + 1) (k + 1) : ℕ) : ℚ) := by
    intro k _
    have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
    rw [div_mul_eq_mul_div, div_eq_iff hk1]
    have hnat : Nat.choose r k * (r + 1) = Nat.choose (r + 1) (k + 1) * (k + 1) :=
      choose_mul_succ_eq r k
    exact_mod_cast hnat
  rw [Finset.sum_congr rfl hterm]
  have hsplit : ∑ k ∈ Finset.range (M + 1), ((Nat.choose (r + 1) (k + 1) : ℕ) : ℚ) =
      ∑ k ∈ Finset.range (r + 1), ((Nat.choose (r + 1) (k + 1) : ℕ) : ℚ) := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k _ hk
    rw [Finset.mem_range] at hk
    have hgt : r + 1 < k + 1 := by omega
    simp [Nat.choose_eq_zero_of_lt hgt]
  rw [hsplit]
  have hbinom : (∑ j ∈ Finset.range (r + 2), Nat.choose (r + 1) j) = 2 ^ (r + 1) :=
    Nat.sum_range_choose (r + 1)
  rw [Finset.sum_range_succ' _ (r + 1), Nat.choose_zero_right] at hbinom
  have hpow : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow
  have hnat_sum : ∑ k ∈ Finset.range (r + 1), Nat.choose (r + 1) (k + 1) = 2 ^ (r + 1) - 1 := by
    omega
  exact_mod_cast hnat_sum

private lemma reciprocal_charge_bound {N t : ℕ} (ht : 0 < t)
    (F : Finset (Finset (Fin N))) (hF : DownClosed F) (hcard : 2 ^ (t - 1) ≤ F.card) :
    let R : ℚ := ∑ A ∈ F, (1 : ℚ) / ((A.card : ℚ) + 1)
    let f1 : ℕ := (F.filter (fun A => A.card = 1)).card
    ((2 ^ t - 1 : ℕ) : ℚ) / (t : ℚ) ≤ R ∧
    (((f1 : ℚ) - ((t - 1 : ℕ) : ℚ)) / 6) ≤ R - ((2 ^ t - 1 : ℕ) : ℚ) / (t : ℚ) := by
  set r := t - 1
  have htr : r + 1 = t := by omega
  set M := max N (max r 2)
  have hMN : N ≤ M := le_max_left _ _
  have hMr : r ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM2 : 2 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  let f : ℕ → ℚ := fun k => ((F.filter (fun A => A.card = k)).card : ℚ)
  let S : ℕ → ℚ := fun k => ((F.filter (fun A => A.card ≤ k)).card : ℚ)
  let c : ℕ → ℚ := fun k => ((Nat.choose r k : ℕ) : ℚ)
  let C : ℕ → ℚ := fun k => ((G (2 ^ r) k : ℕ) : ℚ)
  have hR_eq : (∑ A ∈ F, (1 : ℚ) / ((A.card : ℚ) + 1)) =
      ∑ k ∈ Finset.range (M + 1), f k / ((k : ℚ) + 1) := by
    have hmap : ∀ A ∈ F, A.card ∈ Finset.range (M + 1) := by
      intro A _
      rw [Finset.mem_range]
      have hle : A.card ≤ N := by
        calc A.card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_card (Finset.subset_univ A)
          _ = N := by simp
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    apply Finset.sum_congr rfl
    intro k _
    calc ∑ A ∈ F.filter (fun A => A.card = k), (1 : ℚ) / ((A.card : ℚ) + 1)
        = ∑ _A ∈ F.filter (fun A => A.card = k), (1 : ℚ) / ((k : ℚ) + 1) := by
          apply Finset.sum_congr rfl
          intro A hA
          rw [(Finset.mem_filter.mp hA).2]
      _ = f k / ((k : ℚ) + 1) := by simp [f, div_eq_mul_inv]
  have hS0 : S 0 = f 0 := by
    simp only [S, f]
    congr 2; apply Finset.filter_congr; intro A _
    exact ⟨fun h => by omega, fun h => by omega⟩
  have hSstep : ∀ k, S (k + 1) = S k + f (k + 1) := by
    intro k
    simp only [S, f]
    have hdisj : Disjoint (F.filter (fun A => A.card ≤ k)) (F.filter (fun A => A.card = k + 1)) := by
      rw [Finset.disjoint_left]; intro A h1 h2
      simp only [Finset.mem_filter] at h1 h2; omega
    have hunion : F.filter (fun A => A.card ≤ k + 1) =
        F.filter (fun A => A.card ≤ k) ∪ F.filter (fun A => A.card = k + 1) := by
      ext A; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hA, hle⟩
        by_cases h1 : A.card ≤ k
        · exact Or.inl ⟨hA, h1⟩
        · exact Or.inr ⟨hA, by omega⟩
      · rintro (⟨hA, h1⟩ | ⟨hA, h2⟩) <;> exact ⟨hA, by omega⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
  have hC0 : C 0 = c 0 := by
    simp [C, c, G_pow_choose]
  have hCstep : ∀ k, C (k + 1) = C k + c (k + 1) := by
    intro k
    simp only [C, c, G_pow_choose, Finset.sum_range_succ, Nat.cast_add]
  have hR_parts := sum_by_parts_rat f S hS0 hSstep M
  have hC_parts := sum_by_parts_rat c C hC0 hCstep M
  have hC_val : ∑ k ∈ Finset.range (M + 1), c k / ((k : ℚ) + 1) =
      ((2 ^ t - 1 : ℕ) : ℚ) / (t : ℚ) := by
    have h := choose_reciprocal_sum r M hMr
    have htrQ : ((r : ℚ) + 1) = (t : ℚ) := by exact_mod_cast htr
    rw [htr, htrQ] at h
    exact h
  have hterm_ge : ∀ k, C k ≤ S k := by
    intro k
    simp only [C, S]
    have h1 : G (2 ^ r) k ≤ G F.card k := G_mono_left hcard k
    have h2 : G F.card k ≤ (F.filter (fun A => A.card ≤ k)).card := hered_cum_ge N F hF k
    exact_mod_cast le_trans h1 h2
  have hdiff : (∑ A ∈ F, (1 : ℚ) / ((A.card : ℚ) + 1)) - ((2 ^ t - 1 : ℕ) : ℚ) / (t : ℚ) =
      (S M - C M) / ((M : ℚ) + 1) +
      ∑ k ∈ Finset.range M, (S k - C k) / (((k : ℚ) + 1) * ((k : ℚ) + 2)) := by
    rw [hR_eq, hR_parts, ← hC_val, hC_parts]
    have hsub_sum :
        (∑ k ∈ Finset.range M, S k / (((k : ℚ) + 1) * ((k : ℚ) + 2))) -
        (∑ k ∈ Finset.range M, C k / (((k : ℚ) + 1) * ((k : ℚ) + 2))) =
        ∑ k ∈ Finset.range M, (S k - C k) / (((k : ℚ) + 1) * ((k : ℚ) + 2)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _; ring
    linarith [show (S M / ((M : ℚ) + 1) - C M / ((M : ℚ) + 1)) = (S M - C M) / ((M : ℚ) + 1) by ring]
  have hnonneg_each : ∀ k, 0 ≤ (S k - C k) / (((k : ℚ) + 1) * ((k : ℚ) + 2)) := by
    intro k
    apply div_nonneg (sub_nonneg.mpr (hterm_ge k))
    positivity
  have hM_nonneg : 0 ≤ (S M - C M) / ((M : ℚ) + 1) :=
    div_nonneg (sub_nonneg.mpr (hterm_ge M)) (by positivity)
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range M, (S k - C k) / (((k : ℚ) + 1) * ((k : ℚ) + 2)) :=
    Finset.sum_nonneg (fun k _ => hnonneg_each k)
  have h1_mem : (1 : ℕ) ∈ Finset.range M := Finset.mem_range.mpr (by omega)
  have hsingle : (S 1 - C 1) / (((1 : ℕ) : ℚ) + 1) / (((1 : ℕ) : ℚ) + 2) ≤
      ∑ k ∈ Finset.range M, (S k - C k) / (((k : ℚ) + 1) * ((k : ℚ) + 2)) := by
    have hle := Finset.single_le_sum (f := fun k => (S k - C k) / (((k : ℚ) + 1) * ((k : ℚ) + 2)))
      (fun k _ => hnonneg_each k) h1_mem
    linarith [show (S 1 - C 1) / (((1 : ℕ) : ℚ) + 1) / (((1 : ℕ) : ℚ) + 2) =
      (S 1 - C 1) / ((((1 : ℕ) : ℚ) + 1) * (((1 : ℕ) : ℚ) + 2)) by ring]
  have hF_empty : ∅ ∈ F := by
    have hpos : 0 < F.card := lt_of_lt_of_le (Nat.two_pow_pos r) hcard
    rcases Finset.card_pos.mp hpos with ⟨A, hA⟩
    exact hF A hA ∅ (Finset.empty_subset A)
  have hS0_eq : S 0 = 1 := by
    have heq : F.filter (fun A => A.card ≤ 0) = {∅} := by
      ext A
      simp only [Finset.mem_filter, Nat.le_zero, Finset.card_eq_zero, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hF_empty, h⟩⟩
    change ((F.filter (fun A => A.card ≤ 0)).card : ℚ) = 1
    rw [heq]; simp
  have hS1_eq : S 1 = 1 + f 1 := by
    rw [hSstep 0, hS0_eq]
  have hC1_eq : C 1 = 1 + (r : ℚ) := by
    simp only [C, G_pow_one, Nat.cast_add, Nat.cast_one]
  dsimp only
  constructor
  · linarith
  · have h6 : (S 1 - C 1) / (((1 : ℕ) : ℚ) + 1) / (((1 : ℕ) : ℚ) + 2) =
        (f 1 - (r : ℚ)) / 6 := by
      rw [hS1_eq, hC1_eq]; ring
    linarith

private def bitsOf (K a : ℕ) : Finset (Fin K) :=
  Finset.univ.filter (fun b : Fin K => a.testBit b.val)

private def valOf (K : ℕ) (T : Finset (Fin K)) : ℕ :=
  ∑ b ∈ T, 2 ^ b.val

private lemma valOf_bitsOf : ∀ (K a : ℕ), a < 2 ^ K → valOf K (bitsOf K a) = a := by
  intro K
  induction K with
  | zero =>
    intro a ha
    have ha0 : a = 0 := by omega
    subst ha0; simp [valOf, bitsOf]
  | succ K ih =>
    intro a ha
    unfold valOf bitsOf
    rw [Finset.sum_filter, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ]
    have hdiv_lt : a / 2 < 2 ^ K := by
      rw [pow_succ] at ha; omega
    have hstep : ∑ i : Fin K, (if a.testBit (i.val + 1) = true then 2 ^ (i.val + 1) else 0) =
        2 * ∑ i : Fin K, (if (a / 2).testBit i.val = true then 2 ^ i.val else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Nat.testBit_succ]
      split_ifs <;> ring
    rw [hstep]
    have hih := ih (a / 2) hdiv_lt
    unfold valOf bitsOf at hih
    rw [Finset.sum_filter] at hih
    rw [hih, Nat.testBit_zero]
    have hmod : a % 2 = 0 ∨ a % 2 = 1 := Nat.mod_two_eq_zero_or_one a
    rcases hmod with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

private lemma bitsOf_valOf : ∀ (K : ℕ) (T : Finset (Fin K)), bitsOf K (valOf K T) = T := by
  intro K
  induction K with
  | zero =>
    intro T; exact Subsingleton.elim _ _
  | succ K ih =>
    intro T
    let T' : Finset (Fin K) := Finset.univ.filter (fun i : Fin K => i.succ ∈ T)
    have hval : valOf (K + 1) T = (if (0 : Fin (K + 1)) ∈ T then 1 else 0) + 2 * valOf K T' := by
      unfold valOf
      have hfilt : T = Finset.univ.filter (fun i : Fin (K + 1) => i ∈ T) := by
        ext x; simp
      conv_lhs => rw [hfilt]
      rw [Finset.sum_filter, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Fin.val_succ]
      congr 1
      rw [Finset.mul_sum]
      unfold T'
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> ring
    ext x
    simp only [bitsOf, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hval]
    refine Fin.cases ?_ ?_ x
    · simp only [Fin.val_zero, Nat.testBit_zero]
      split_ifs with h0
      · simp [h0]
      · simp [h0]
    · intro i
      simp only [Fin.val_succ, Nat.testBit_succ]
      have hdiv : ((if (0 : Fin (K + 1)) ∈ T then 1 else 0) + 2 * valOf K T') / 2 = valOf K T' := by
        split_ifs <;> omega
      rw [hdiv]
      have hmem := Finset.ext_iff.mp (ih T') i
      simp only [bitsOf, T', Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact hmem

private lemma bitsOf_zero (K : ℕ) : bitsOf K 0 = ∅ := by
  ext b; simp [bitsOf]

private lemma bitsOf_one_card (K : ℕ) (hK : 1 ≤ K) : (bitsOf K 1).card = 1 := by
  have heq : bitsOf K 1 = {⟨0, by omega⟩} := by
    ext b
    simp only [bitsOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hb
      cases hv : b.val with
      | zero => exact Fin.ext hv
      | succ k =>
        rw [hv] at hb
        simp [Nat.testBit_succ] at hb
    · rintro rfl; simp
  rw [heq, Finset.card_singleton]

private lemma sum_insert_bijection {n : ℕ} {M : Type*} [AddCommMonoid M]
    (i : Fin n) (g : Finset (Fin n) → M) :
    (∑ S : Finset (Fin n), if i ∈ S then 0 else g (insert i S)) =
      ∑ A : Finset (Fin n), if i ∈ A then g A else 0 := by
  have h1 : (∑ S : Finset (Fin n), if i ∈ S then (0 : M) else g (insert i S)) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S), g (insert i S) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro S _
    by_cases hi : i ∈ S <;> simp [hi]
  have h2 : (∑ A : Finset (Fin n), if i ∈ A then g A else (0 : M)) =
      ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => i ∈ A), g A := by
    rw [Finset.sum_filter]
  rw [h1, h2]
  symm
  apply Finset.sum_nbij (fun A => A.erase i)
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
    exact Finset.notMem_erase i A
  · intro A₁ hA₁ A₂ hA₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hA₁ hA₂
    dsimp only at heq
    rw [← Finset.insert_erase hA₁, ← Finset.insert_erase hA₂, heq]
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact ⟨insert i S, by simp, Finset.erase_insert hS⟩
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
    rw [Finset.insert_erase hA]

private lemma link_bounds {n t : ℕ} (ht : 0 < t)
    (c : Finset (Fin n) → ℕ)
    (hsort : ∀ A B : Finset (Fin n), A ⊆ B → c B ≤ c A)
    (i : Fin n)
    (hdeg : 2 ^ (t - 1) ≤ ∑ A : Finset (Fin n), if i ∈ A then c A else 0) :
    let Ri : ℚ := ∑ A : Finset (Fin n), if i ∈ A then (c A : ℚ) / (A.card : ℚ) else 0
    let Ni : Finset (Fin n) := Finset.univ.filter (fun j => j ≠ i ∧ 1 ≤ c {i, j})
    let δi : ℚ := Ri - ((2 ^ t - 1 : ℕ) : ℚ) / (t : ℚ)
    0 ≤ δi ∧
    (Ni.card : ℚ) ≤ ((t - 1 : ℕ) : ℚ) + 6 * δi ∧
    (¬ (c {i} = 1 ∧ Ni.card = t - 1 ∧
        ∀ A : Finset (Fin n), i ∈ A → c A = if A ⊆ insert i Ni then 1 else 0) →
      (1 : ℚ) / 6 ≤ δi) := by
  let w : Finset (Fin n) → ℕ := fun S => if i ∈ S then 0 else c (insert i S)
  have hw_mono : ∀ S' S, S' ⊆ S → w S ≤ w S' := by
    intro S' S hsub
    dsimp only [w]
    by_cases hiS : i ∈ S
    · simp [hiS]
    · have hiS' : i ∉ S' := fun h => hiS (hsub h)
      simp only [hiS, hiS', ↓reduceIte]
      exact hsort (insert i S') (insert i S) (Finset.insert_subset_insert i hsub)
  let K : ℕ := w ∅
  have hK_eq : K = c {i} := by simp [K, w]
  have hw_lt : ∀ S, w S < 2 ^ K := by
    intro S
    have h1 : w S ≤ K := hw_mono ∅ S (Finset.empty_subset S)
    have h2 : K < 2 ^ K := Nat.lt_two_pow_self
    omega
  let emb : Finset (Fin n) → Finset (Fin K) → Finset (Fin (n + K)) :=
    fun S T => S.map (Fin.castAddEmb K) ∪ T.map (Fin.natAddEmb n)
  have hemb_disj : ∀ (S : Finset (Fin n)) (T : Finset (Fin K)),
      Disjoint (S.map (Fin.castAddEmb K)) (T.map (Fin.natAddEmb n)) := by
    intro S T
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_map] at hx1 hx2
    rcases hx1 with ⟨a, _, rfl⟩
    rcases hx2 with ⟨b, _, hab⟩
    have hval := congrArg Fin.val hab
    simp only [Fin.castAddEmb_apply, Fin.natAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at hval
    omega
  have hemb_card : ∀ S T, (emb S T).card = S.card + T.card := by
    intro S T
    rw [Finset.card_union_of_disjoint (hemb_disj S T), Finset.card_map, Finset.card_map]
  have hemb_inj : ∀ S₁ T₁ S₂ T₂, emb S₁ T₁ = emb S₂ T₂ → S₁ = S₂ ∧ T₁ = T₂ := by
    intro S₁ T₁ S₂ T₂ h
    constructor
    · ext a
      have hm := Finset.ext_iff.mp h (Fin.castAddEmb K a)
      simp only [emb, Finset.mem_union, Finset.mem_map] at hm
      constructor
      · intro ha
        rcases hm.mp (Or.inl ⟨a, ha, rfl⟩) with ⟨a', ha', heq⟩ | ⟨b, _, heq⟩
        · have : a' = a := (Fin.castAddEmb K).injective heq
          rwa [← this]
        · exfalso
          have hval := congrArg Fin.val heq
          simp only [Fin.castAddEmb_apply, Fin.natAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at hval
          omega
      · intro ha
        rcases hm.mpr (Or.inl ⟨a, ha, rfl⟩) with ⟨a', ha', heq⟩ | ⟨b, _, heq⟩
        · have : a' = a := (Fin.castAddEmb K).injective heq
          rwa [← this]
        · exfalso
          have hval := congrArg Fin.val heq
          simp only [Fin.castAddEmb_apply, Fin.natAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at hval
          omega
    · ext b
      have hm := Finset.ext_iff.mp h (Fin.natAddEmb n b)
      simp only [emb, Finset.mem_union, Finset.mem_map] at hm
      constructor
      · intro hb
        rcases hm.mp (Or.inr ⟨b, hb, rfl⟩) with ⟨a, _, heq⟩ | ⟨b', hb', heq⟩
        · exfalso
          have hval := congrArg Fin.val heq
          simp only [Fin.castAddEmb_apply, Fin.natAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at hval
          omega
        · have : b' = b := (Fin.natAddEmb n).injective heq
          rwa [← this]
      · intro hb
        rcases hm.mpr (Or.inr ⟨b, hb, rfl⟩) with ⟨a, _, heq⟩ | ⟨b', hb', heq⟩
        · exfalso
          have hval := congrArg Fin.val heq
          simp only [Fin.castAddEmb_apply, Fin.natAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at hval
          omega
        · have : b' = b := (Fin.natAddEmb n).injective heq
          rwa [← this]
  let piece : Finset (Fin n) → Finset (Finset (Fin (n + K))) :=
    fun S => (Finset.range (w S)).image (fun a => emb S (bitsOf K a))
  let F : Finset (Finset (Fin (n + K))) := (Finset.univ : Finset (Finset (Fin n))).biUnion piece
  have hmem_F : ∀ X, X ∈ F ↔ ∃ S : Finset (Fin n), ∃ a < w S, X = emb S (bitsOf K a) := by
    intro X
    simp only [F, piece, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_range]
    exact ⟨fun ⟨S, a, ha, heq⟩ => ⟨S, a, ha, heq.symm⟩, fun ⟨S, a, ha, heq⟩ => ⟨S, a, ha, heq.symm⟩⟩
  have hF_dc : DownClosed F := by
    intro X hX Y hYX
    rw [hmem_F] at hX ⊢
    rcases hX with ⟨S, a, ha, rfl⟩
    let S' : Finset (Fin n) := Finset.univ.filter (fun u => Fin.castAddEmb K u ∈ Y)
    let T' : Finset (Fin K) := Finset.univ.filter (fun b => Fin.natAddEmb n b ∈ Y)
    have hS'_sub : S' ⊆ S := by
      intro u hu
      have huY : Fin.castAddEmb K u ∈ Y := (Finset.mem_filter.mp hu).2
      have huX := hYX huY
      simp only [emb, Finset.mem_union, Finset.mem_map] at huX
      rcases huX with ⟨u', hu', heq⟩ | ⟨b, _, heq⟩
      · have : u' = u := (Fin.castAddEmb K).injective heq
        rwa [← this]
      · exfalso
        have hval := congrArg Fin.val heq
        simp only [Fin.castAddEmb_apply, Fin.natAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at hval
        omega
    have hT'_sub : T' ⊆ bitsOf K a := by
      intro b hb
      have hbY : Fin.natAddEmb n b ∈ Y := (Finset.mem_filter.mp hb).2
      have hbX := hYX hbY
      simp only [emb, Finset.mem_union, Finset.mem_map] at hbX
      rcases hbX with ⟨u, _, heq⟩ | ⟨b', hb', heq⟩
      · exfalso
        have hval := congrArg Fin.val heq
        simp only [Fin.castAddEmb_apply, Fin.natAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at hval
        omega
      · have : b' = b := (Fin.natAddEmb n).injective heq
        rwa [← this]
    have hY_eq : Y = emb S' T' := by
      ext x
      simp only [emb, Finset.mem_union, Finset.mem_map, S', T', Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro hx
        by_cases hxn : x.val < n
        · left
          refine ⟨⟨x.val, hxn⟩, ?_, Fin.ext rfl⟩
          convert hx using 1; exact Fin.ext rfl
        · right
          have hfeq : Fin.natAddEmb n ⟨x.val - n, by omega⟩ = x :=
            Fin.ext (by simp only [Fin.natAddEmb_apply, Fin.val_natAdd]; omega)
          refine ⟨⟨x.val - n, by omega⟩, ?_, hfeq⟩
          rwa [hfeq]
      · rintro (⟨u, hu, rfl⟩ | ⟨b, hb, rfl⟩)
        · exact hu
        · exact hb
    set a' := valOf K T'
    have ha'_le : a' ≤ a := by
      calc a' = valOf K T' := rfl
        _ ≤ valOf K (bitsOf K a) := Finset.sum_le_sum_of_subset hT'_sub
        _ = a := valOf_bitsOf K a (lt_trans ha (hw_lt S))
    have ha'_lt : a' < w S' := lt_of_le_of_lt ha'_le (lt_of_lt_of_le ha (hw_mono S' S hS'_sub))
    refine ⟨S', a', ha'_lt, ?_⟩
    rw [hY_eq, bitsOf_valOf K T']
  have hpiece_disj : Set.PairwiseDisjoint ((Finset.univ : Finset (Finset (Fin n))) : Set (Finset (Fin n))) piece := by
    intro S₁ _ S₂ _ hne
    change Disjoint (piece S₁) (piece S₂)
    rw [Finset.disjoint_left]
    intro X hX1 hX2
    simp only [piece, Finset.mem_image, Finset.mem_range] at hX1 hX2
    rcases hX1 with ⟨a₁, _, rfl⟩
    rcases hX2 with ⟨a₂, _, heq⟩
    exact hne (hemb_inj S₁ _ S₂ _ heq.symm).1
  have hpiece_inj : ∀ S, Set.InjOn (fun a => emb S (bitsOf K a)) (Finset.range (w S) : Set ℕ) := by
    intro S a₁ ha₁ a₂ ha₂ heq
    simp only [Finset.mem_coe, Finset.mem_range] at ha₁ ha₂
    have hbits : bitsOf K a₁ = bitsOf K a₂ := (hemb_inj S _ S _ heq).2
    have h1 := valOf_bitsOf K a₁ (lt_trans ha₁ (hw_lt S))
    have h2 := valOf_bitsOf K a₂ (lt_trans ha₂ (hw_lt S))
    rw [← h1, ← h2, hbits]
  have hF_card : F.card = ∑ A : Finset (Fin n), if i ∈ A then c A else 0 := by
    rw [Finset.card_biUnion hpiece_disj]
    have h1 : ∀ S : Finset (Fin n), (piece S).card = w S := by
      intro S
      rw [Finset.card_image_of_injOn (hpiece_inj S), Finset.card_range]
    simp only [h1]
    exact sum_insert_bijection i c
  have hRi_eq : (∑ A : Finset (Fin n), if i ∈ A then (c A : ℚ) / (A.card : ℚ) else 0) =
      ∑ S : Finset (Fin n), ∑ _a ∈ Finset.range (w S), (1 : ℚ) / ((S.card : ℚ) + 1) := by
    have h1 : (∑ A : Finset (Fin n), if i ∈ A then (c A : ℚ) / (A.card : ℚ) else 0) =
        ∑ S : Finset (Fin n), if i ∈ S then (0 : ℚ) else (c (insert i S) : ℚ) / ((insert i S).card : ℚ) :=
      (sum_insert_bijection i (fun A => (c A : ℚ) / (A.card : ℚ))).symm
    rw [h1]
    apply Finset.sum_congr rfl
    intro S _
    by_cases hiS : i ∈ S
    · simp [w, hiS]
    · simp only [w, hiS, ↓reduceIte, Finset.card_insert_of_notMem hiS, Nat.cast_add, Nat.cast_one,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
  have hRF_eq : (∑ X ∈ F, (1 : ℚ) / ((X.card : ℚ) + 1)) =
      ∑ S : Finset (Fin n), ∑ a ∈ Finset.range (w S),
        (1 : ℚ) / ((S.card : ℚ) + ((bitsOf K a).card : ℚ) + 1) := by
    rw [Finset.sum_biUnion hpiece_disj]
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.sum_image (hpiece_inj S)]
    apply Finset.sum_congr rfl
    intro a _
    rw [hemb_card, Nat.cast_add]
  have hterm_diff : ∀ S : Finset (Fin n), ∀ a ∈ Finset.range (w S),
      (1 : ℚ) / ((S.card : ℚ) + ((bitsOf K a).card : ℚ) + 1) ≤ (1 : ℚ) / ((S.card : ℚ) + 1) := by
    intro S a _
    have hpos1 : (0 : ℚ) < (S.card : ℚ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
    have hle : (S.card : ℚ) + 1 ≤ (S.card : ℚ) + ((bitsOf K a).card : ℚ) + 1 := add_le_add (le_add_of_nonneg_right (Nat.cast_nonneg _)) (le_refl 1)
    exact one_div_le_one_div_of_le hpos1 hle
  have hRF_le_Ri : (∑ X ∈ F, (1 : ℚ) / ((X.card : ℚ) + 1)) ≤
      ∑ A : Finset (Fin n), if i ∈ A then (c A : ℚ) / (A.card : ℚ) else 0 := by
    rw [hRF_eq, hRi_eq]
    apply Finset.sum_le_sum
    intro S _
    apply Finset.sum_le_sum
    intro a ha
    exact hterm_diff S a ha
  have hF_ge : 2 ^ (t - 1) ≤ F.card := by rw [hF_card]; exact hdeg
  have hrc := reciprocal_charge_bound ht F hF_dc hF_ge
  dsimp only at hrc
  set Ri : ℚ := ∑ A : Finset (Fin n), if i ∈ A then (c A : ℚ) / (A.card : ℚ) else 0
  set Ni : Finset (Fin n) := Finset.univ.filter (fun j => j ≠ i ∧ 1 ≤ c {i, j})
  set δi : ℚ := Ri - ((2 ^ t - 1 : ℕ) : ℚ) / (t : ℚ)
  have hδ_nonneg : 0 ≤ δi := by linarith [hrc.1, hRF_le_Ri]

  have hNi_le_f1 : Ni.card ≤ (F.filter (fun X => X.card = 1)).card := by
    let g : Fin n → Finset (Fin (n + K)) := fun j => emb {j} ∅
    have hsub : Ni.image g ⊆ F.filter (fun X => X.card = 1) := by
      intro X hX
      rw [Finset.mem_image] at hX
      rcases hX with ⟨j, hj, rfl⟩
      simp only [Ni, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [Finset.mem_filter, hmem_F]
      refine ⟨⟨{j}, 0, ?_, by rw [bitsOf_zero]⟩, by rw [hemb_card]; simp⟩
      have hnotmem : i ∉ ({j} : Finset (Fin n)) := by simp [hj.1.symm]
      dsimp only [w]
      rw [if_neg hnotmem]
      exact hj.2
    have hinj : Function.Injective g := by
      intro j₁ j₂ h
      have hs : ({j₁} : Finset (Fin n)) = {j₂} := (hemb_inj _ _ _ _ h).1
      exact Finset.singleton_injective hs
    calc Ni.card = (Ni.image g).card := (Finset.card_image_of_injective Ni hinj).symm
      _ ≤ (F.filter (fun X => X.card = 1)).card := Finset.card_le_card hsub
  have hNi_bound : (Ni.card : ℚ) ≤ ((t - 1 : ℕ) : ℚ) + 6 * δi := by
    have h1 : (Ni.card : ℚ) ≤ ((F.filter (fun X => X.card = 1)).card : ℚ) := by
      exact_mod_cast hNi_le_f1
    linarith [hrc.2, hRF_le_Ri]
  refine ⟨hδ_nonneg, hNi_bound, ?_⟩
  intro hnotcube
  by_cases hK2 : 2 ≤ c {i}
  ·
    have hgap_half : (1 : ℚ) / 2 ≤ Ri - ∑ X ∈ F, (1 : ℚ) / ((X.card : ℚ) + 1) := by
      rw [hRi_eq, hRF_eq, ← Finset.sum_sub_distrib]
      have hterm_nonneg : ∀ S : Finset (Fin n),
          0 ≤ (∑ _a ∈ Finset.range (w S), (1 : ℚ) / ((S.card : ℚ) + 1)) -
              (∑ a ∈ Finset.range (w S), (1 : ℚ) / ((S.card : ℚ) + ((bitsOf K a).card : ℚ) + 1)) := by
        intro S
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_nonneg (fun a ha => sub_nonneg.mpr (hterm_diff S a ha))
      have hle_empty := Finset.single_le_sum (fun S _ => hterm_nonneg S) (Finset.mem_univ (∅ : Finset (Fin n)))
      rw [← Finset.sum_sub_distrib] at hle_empty
      have h1_mem : (1 : ℕ) ∈ Finset.range (w ∅) := Finset.mem_range.mpr (by rw [← hK_eq] at hK2; omega)
      have hle_one := Finset.single_le_sum
        (f := fun a => (1 : ℚ) / (((∅ : Finset (Fin n)).card : ℚ) + 1) -
          (1 : ℚ) / (((∅ : Finset (Fin n)).card : ℚ) + ((bitsOf K a).card : ℚ) + 1))
        (fun a ha => sub_nonneg.mpr (hterm_diff ∅ a ha)) h1_mem
      have hbits1 : (bitsOf K 1).card = 1 := bitsOf_one_card K (by omega)
      have hval1 : (1 : ℚ) / 2 =
          (1 : ℚ) / (((∅ : Finset (Fin n)).card : ℚ) + 1) -
          (1 : ℚ) / (((∅ : Finset (Fin n)).card : ℚ) + ((bitsOf K 1).card : ℚ) + 1) := by
        rw [Finset.card_empty, hbits1]; norm_num
      exact le_trans (hval1 ▸ hle_one) hle_empty
    linarith [hrc.1]
  ·
    have hc_pos : 1 ≤ c {i} := by
      by_contra h0
      have hc0 : c {i} = 0 := by omega
      have hall0 : ∀ A : Finset (Fin n), i ∈ A → c A = 0 := by
        intro A hiA
        have hle := hsort {i} A (Finset.singleton_subset_iff.mpr hiA)
        omega
      have hsum0 : (∑ A : Finset (Fin n), if i ∈ A then c A else 0) = 0 :=
        Finset.sum_eq_zero (fun A _ => by split_ifs with h <;> simp [hall0, h])
      have hpow : 1 ≤ 2 ^ (t - 1) := Nat.one_le_two_pow
      omega
    have hc1 : c {i} = 1 := by omega
    have hle1 : ∀ A : Finset (Fin n), i ∈ A → c A ≤ 1 := by
      intro A hiA
      have := hsort {i} A (Finset.singleton_subset_iff.mpr hiA)
      omega
    have hsub_Ni : ∀ A : Finset (Fin n), i ∈ A → 1 ≤ c A → A ⊆ insert i Ni := by
      intro A hiA hcA j hjA
      rw [Finset.mem_insert]
      by_cases hji : j = i
      · exact Or.inl hji
      · right
        simp only [Ni, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hji, ?_⟩
        have hsub2 : ({i, j} : Finset (Fin n)) ⊆ A := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        exact le_trans hcA (hsort {i, j} A hsub2)

    have hdeg_le_pow : (∑ A : Finset (Fin n), if i ∈ A then c A else 0) ≤ 2 ^ Ni.card := by
      rw [← sum_insert_bijection i c]
      have hsub_pow : (Finset.univ.filter (fun S : Finset (Fin n) => 1 ≤ w S)) ⊆ Ni.powerset := by
        intro S hS
        rw [Finset.mem_powerset]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, w] at hS
        by_cases hiS : i ∈ S
        · simp [hiS] at hS
        · simp only [hiS, ↓reduceIte] at hS
          have hsub := hsub_Ni (insert i S) (Finset.mem_insert_self i S) hS
          intro j hjS
          have hj_ins := hsub (Finset.mem_insert_of_mem hjS)
          rw [Finset.mem_insert] at hj_ins
          rcases hj_ins with rfl | hjNi
          · exact absurd hjS hiS
          · exact hjNi
      calc (∑ S : Finset (Fin n), if i ∈ S then 0 else c (insert i S))
          = ∑ S : Finset (Fin n), w S := rfl
        _ = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => 1 ≤ w S), w S := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro S _
            by_cases h : 1 ≤ w S
            · simp [h]
            · have hw0 : w S = 0 := by omega
              simp [h, hw0]
        _ ≤ ∑ _S ∈ Finset.univ.filter (fun S : Finset (Fin n) => 1 ≤ w S), 1 := by
            apply Finset.sum_le_sum
            intro S _
            dsimp only [w]
            split_ifs with hiS
            · exact Nat.zero_le 1
            · exact hle1 (insert i S) (Finset.mem_insert_self i S)
        _ = (Finset.univ.filter (fun S : Finset (Fin n) => 1 ≤ w S)).card := by simp
        _ ≤ Ni.powerset.card := Finset.card_le_card hsub_pow
        _ = 2 ^ Ni.card := Finset.card_powerset Ni
    have hNi_ge : t - 1 ≤ Ni.card := by
      have hpow : 2 ^ (t - 1) ≤ 2 ^ Ni.card := le_trans hdeg hdeg_le_pow
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
    by_cases hNi_gt : t ≤ Ni.card
    · have h1 : ((t : ℚ) - ((t - 1 : ℕ) : ℚ)) = 1 := by
        have hnat : (t - 1) + 1 = t := by omega
        have hq : ((t - 1 : ℕ) : ℚ) + 1 = (t : ℚ) := by exact_mod_cast hnat
        linarith
      have hNiQ : (t : ℚ) ≤ (Ni.card : ℚ) := by exact_mod_cast hNi_gt
      linarith [hNi_bound]
    ·
      exfalso
      have hNi_eq : Ni.card = t - 1 := by omega
      apply hnotcube
      refine ⟨hc1, hNi_eq, ?_⟩

      have hfilt_eq : Finset.univ.filter (fun S : Finset (Fin n) => 1 ≤ w S) = Ni.powerset := by
        apply Finset.eq_of_subset_of_card_le
        · intro S hS
          rw [Finset.mem_powerset]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, w] at hS
          by_cases hiS : i ∈ S
          · simp [hiS] at hS
          · simp only [hiS, ↓reduceIte] at hS
            have hsub := hsub_Ni (insert i S) (Finset.mem_insert_self i S) hS
            intro j hjS
            have hj_ins := hsub (Finset.mem_insert_of_mem hjS)
            rw [Finset.mem_insert] at hj_ins
            rcases hj_ins with rfl | hjNi
            · exact absurd hjS hiS
            · exact hjNi
        · rw [Finset.card_powerset, hNi_eq]
          calc 2 ^ (t - 1) ≤ ∑ A : Finset (Fin n), if i ∈ A then c A else 0 := hdeg
            _ = ∑ S : Finset (Fin n), w S := (sum_insert_bijection i c).symm
            _ = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => 1 ≤ w S), w S := by
                rw [Finset.sum_filter]
                apply Finset.sum_congr rfl
                intro S _
                by_cases h : 1 ≤ w S
                · simp [h]
                · have hw0 : w S = 0 := by omega
                  simp [h, hw0]
            _ ≤ ∑ _S ∈ Finset.univ.filter (fun S : Finset (Fin n) => 1 ≤ w S), 1 := by
                apply Finset.sum_le_sum
                intro S _
                dsimp only [w]
                split_ifs with hiS
                · exact Nat.zero_le 1
                · exact hle1 (insert i S) (Finset.mem_insert_self i S)
            _ = (Finset.univ.filter (fun S : Finset (Fin n) => 1 ≤ w S)).card := by simp
      intro A hiA
      split_ifs with hAsub
      · have hS_sub : A.erase i ⊆ Ni := by
          intro j hj
          rw [Finset.mem_erase] at hj
          have hj_ins := hAsub hj.2
          rw [Finset.mem_insert] at hj_ins
          exact hj_ins.resolve_left hj.1
        have hmem : A.erase i ∈ Finset.univ.filter (fun S : Finset (Fin n) => 1 ≤ w S) := by
          rw [hfilt_eq, Finset.mem_powerset]; exact hS_sub
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, w, Finset.notMem_erase,
          ↓reduceIte, Finset.insert_erase hiA] at hmem
        have hle := hle1 A hiA
        omega
      · by_contra hne0
        have hcA : 1 ≤ c A := by omega
        exact hAsub (hsub_Ni A hiA hcA)

private lemma main_clean (n t : ℕ) (hn : 0 < n) (ht : 0 < t)
    (m : ℕ) (row : Fin m → Finset (Fin n)) (e : ℕ)
    (hkeeps : ∀ (lost : Finset (Fin m)), lost.card < 2 ^ (t - 1) →
      ∀ (S : Finset (Fin n)) (p : ℕ),
        letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
        let bit := fun (i : Fin n) (x : Finset (Fin n)) => decide (i ∈ x)
        let neg := fun (i : Fin n) (x : Finset (Fin n)) => !(bit i x)
        let raw : Finset (Finset (Fin n) → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
        let L := (raw ∪ S.image neg).toList
        (∃ C : Circuit,
          Monotone2 C ∧ ReadsBack L.length C ∧
          C.output < L.length + C.size ∧ C.size ≤ p ∧ ∀ i : Fin n, ∃ j < L.length + C.size,
            ∀ k : Fin m, k ∉ lost → (C.wires (L.map (fun g => g (row k)))).getD j false = neg i (row k)) ↔
          S = Finset.univ)
    (hsort : ∀ A B : Finset (Fin n), A ⊆ B →
      (Finset.univ.filter (fun k => row k = B)).card ≤
      (Finset.univ.filter (fun k => row k = A)).card)
    (hm : t * m = t + n * (2 ^ t - 1) + e) :
    ∃ (core : Finset (Fin n)) (blocks : Finset (Finset (Fin n))),
      t * core.card ≤ 6 * (t + 1) * e ∧
      (∀ B ∈ blocks, B.card = t ∧ Disjoint B core) ∧
      (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
      (∀ i : Fin n, i ∈ core ∨ ∃ B ∈ blocks, i ∈ B) ∧
      (∀ A : Finset (Fin n), ¬ A ⊆ core →
        (Finset.univ.filter (fun k => row k = A)).card =
          if ∃ B ∈ blocks, A ⊆ B then 1 else 0) := by
  let c : Finset (Fin n) → ℕ := fun A => (Finset.univ.filter (fun k => row k = A)).card

  have hdeg : ∀ i : Fin n, 2 ^ (t - 1) ≤ ∑ A : Finset (Fin n), if i ∈ A then c A else 0 := by
    intro i
    let Hi : Finset (Fin m) := Finset.univ.filter (fun k => i ∈ row k)
    have hsum_Hi : (∑ A : Finset (Fin n), if i ∈ A then c A else 0) = Hi.card := by
      have h1 : (∑ A : Finset (Fin n), if i ∈ A then c A else 0) =
          ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => i ∈ A), c A :=
        (Finset.sum_filter _ _).symm
      rw [h1]
      have h2 : ∀ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => i ∈ A),
          c A = (Hi.filter (fun k => row k = A)).card := by
        intro A hA
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
        dsimp only [c, Hi]
        congr 1; ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨h ▸ hA, h⟩, fun h => h.2⟩
      rw [Finset.sum_congr rfl h2]
      have hmaps : ∀ k ∈ Hi, row k ∈ Finset.univ.filter (fun A : Finset (Fin n) => i ∈ A) := by
        intro k hk
        simp only [Hi, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact hk
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
      apply Finset.sum_congr rfl
      intro A _
      simp
    rw [hsum_Hi]
    by_contra hlt
    have hlt' : Hi.card < 2 ^ (t - 1) := by omega
    have hiff := hkeeps Hi hlt' (Finset.univ.erase i) 0
    have hne : (Finset.univ.erase i : Finset (Fin n)) ≠ Finset.univ := by
      intro heq
      have hmem : i ∈ (Finset.univ.erase i : Finset (Fin n)) := heq.symm ▸ Finset.mem_univ i
      exact (Finset.notMem_erase i Finset.univ) hmem
    have hHi_not : ∀ k : Fin m, k ∉ Hi → i ∉ row k := by
      intro k hk hmem
      exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hmem⟩)
    have hmem_erase : ∀ a : Fin n, a ≠ i → a ∈ Finset.univ.erase i :=
      fun a hai => Finset.mem_erase.mpr ⟨hai, Finset.mem_univ a⟩
    apply hne
    apply hiff.mp
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    have hempty_witness :
        ∀ (L : List (Finset (Fin n) → Bool)),
          (fun _ : Finset (Fin n) => true) ∈ L →
          (∀ a : Fin n, a ≠ i → (fun x : Finset (Fin n) => !decide (a ∈ x)) ∈ L) →
          ∃ C : Circuit,
            Monotone2 C ∧ ReadsBack L.length C ∧
            C.output < L.length + C.size ∧ C.size ≤ 0 ∧
            ∀ a : Fin n, ∃ j < L.length + C.size,
              ∀ k : Fin m, k ∉ Hi →
                (C.wires (L.map (fun g => g (row k)))).getD j false = !decide (a ∈ row k) := by
      intro L htrue hneg
      have hL_pos : 0 < L.length := List.length_pos_of_mem htrue
      refine ⟨⟨[], 0⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro _ hg; cases hg
      · intro _ hj; cases hj
      · simp only [Circuit.size, List.length_nil, Nat.add_zero]; exact hL_pos
      · simp [Circuit.size]
      intro a
      by_cases hai : a = i
      · rcases List.getElem_of_mem htrue with ⟨j, hj, hLj⟩
        refine ⟨j, by simpa [Circuit.size] using hj, ?_⟩
        intro k hk
        simp only [Circuit.wires, List.foldl_nil, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some, hLj]
        have hnoti : i ∉ row k := hHi_not k hk
        rw [hai]
        have hf : @decide (i ∈ row k) (Classical.propDecidable _) = false := decide_eq_false hnoti
        rw [hf]; rfl
      · rcases List.getElem_of_mem (hneg a hai) with ⟨j, hj, hLj⟩
        refine ⟨j, by simpa [Circuit.size] using hj, ?_⟩
        intro k _
        simp only [Circuit.wires, List.foldl_nil, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some, hLj]
    apply hempty_witness
    · rw [Finset.mem_toList, Finset.mem_union]
      left; simp
    · intro a hai
      rw [Finset.mem_toList, Finset.mem_union]
      right
      exact Finset.mem_image.mpr ⟨a, hmem_erase a hai, rfl⟩

  have hc_empty_pos : 1 ≤ c ∅ := by
    let i0 : Fin n := ⟨0, hn⟩
    have hpos : 0 < ∑ A : Finset (Fin n), if i0 ∈ A then c A else 0 :=
      lt_of_lt_of_le (Nat.two_pow_pos (t - 1)) (hdeg i0)
    have hex : ∃ A : Finset (Fin n), 0 < (if i0 ∈ A then c A else 0) := by
      by_contra hnone
      have h0 : ∑ A : Finset (Fin n), (if i0 ∈ A then c A else 0) = 0 :=
        Finset.sum_eq_zero (fun A _ => by
          by_contra hne
          exact hnone ⟨A, Nat.pos_of_ne_zero hne⟩)
      omega
    rcases hex with ⟨A, hA⟩
    split_ifs at hA with hiA
    · have hle : c A ≤ c ∅ := hsort ∅ A (Finset.empty_subset A)
      omega
    · omega

  have hsum_c : ∑ A : Finset (Fin n), c A = m := by
    have h1 : ∀ k ∈ (Finset.univ : Finset (Fin m)), row k ∈ (Finset.univ : Finset (Finset (Fin n))) :=
      fun _ _ => Finset.mem_univ _
    calc ∑ A : Finset (Fin n), c A
        = ∑ A : Finset (Fin n), ∑ _k ∈ Finset.univ.filter (fun k => row k = A), 1 := by
          apply Finset.sum_congr rfl; intro A _; simp [c]
      _ = ∑ _k : Fin m, 1 := Finset.sum_fiberwise_of_maps_to h1 (fun _ => 1)
      _ = m := by simp

  let R : Fin n → ℚ := fun i => ∑ A : Finset (Fin n), if i ∈ A then (c A : ℚ) / (A.card : ℚ) else 0
  let N : Fin n → Finset (Fin n) := fun i => Finset.univ.filter (fun j => j ≠ i ∧ 1 ≤ c {i, j})
  let δ : Fin n → ℚ := fun i => R i - ((2 ^ t - 1 : ℕ) : ℚ) / (t : ℚ)
  have hsum_R : ∑ i : Fin n, R i = (m : ℚ) - (c ∅ : ℚ) := by
    calc ∑ i : Fin n, R i
        = ∑ A : Finset (Fin n), ∑ i : Fin n, if i ∈ A then (c A : ℚ) / (A.card : ℚ) else 0 :=
          Finset.sum_comm
      _ = ∑ A : Finset (Fin n), if A = ∅ then (0 : ℚ) else (c A : ℚ) := by
          apply Finset.sum_congr rfl
          intro A _
          rw [← Finset.sum_filter]
          have hfilt : Finset.univ.filter (fun i : Fin n => i ∈ A) = A := by ext i; simp
          rw [hfilt, Finset.sum_const, nsmul_eq_mul]
          by_cases hA : A = ∅
          · subst hA; simp
          · have hpos : (A.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hA))
            rw [ite_eq_right_iff.mpr (fun h => absurd h hA), mul_div_cancel₀ _ hpos]
      _ = (∑ A : Finset (Fin n), (c A : ℚ)) - (c ∅ : ℚ) := by
          have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Finset (Fin n))) (fun A => (c A : ℚ)) (Finset.mem_univ ∅)
          have hsub : (∑ A : Finset (Fin n), if A = ∅ then (0 : ℚ) else (c A : ℚ)) =
              ∑ A ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, (c A : ℚ) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)]
            simp only [↓reduceIte, zero_add]
            apply Finset.sum_congr rfl
            intro A hA
            rw [ite_eq_right_iff.mpr (fun h => absurd h (Finset.mem_erase.mp hA).1)]
          linarith
      _ = (m : ℚ) - (c ∅ : ℚ) := by
          have hq : ∑ A : Finset (Fin n), (c A : ℚ) = (m : ℚ) := by exact_mod_cast hsum_c
          rw [hq]
  have hsum_δ : ∑ i : Fin n, δ i ≤ (e : ℚ) / (t : ℚ) := by
    have htpos : (0 : ℚ) < (t : ℚ) := Nat.cast_pos.mpr ht
    have htne : (t : ℚ) ≠ 0 := ne_of_gt htpos
    have hsum_eq : ∑ i : Fin n, δ i = (m : ℚ) - (c ∅ : ℚ) - (n : ℚ) * (((2 ^ t - 1 : ℕ) : ℚ) / (t : ℚ)) := by
      simp only [δ, Finset.sum_sub_distrib, hsum_R, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hmQ : (t : ℚ) * (m : ℚ) = (t : ℚ) + (n : ℚ) * ((2 ^ t - 1 : ℕ) : ℚ) + (e : ℚ) := by
      exact_mod_cast hm
    have hcQ : (1 : ℚ) ≤ (c ∅ : ℚ) := by exact_mod_cast hc_empty_pos
    rw [hsum_eq, le_div_iff₀ htpos]
    have hcalc : ((m : ℚ) - (c ∅ : ℚ) - (n : ℚ) * (((2 ^ t - 1 : ℕ) : ℚ) / (t : ℚ))) * (t : ℚ) =
        (t : ℚ) * (m : ℚ) - (t : ℚ) * (c ∅ : ℚ) - (n : ℚ) * ((2 ^ t - 1 : ℕ) : ℚ) := by
      field_simp [htne]
    rw [hcalc]
    nlinarith

  let IsUnitCube : Fin n → Prop := fun i =>
    c {i} = 1 ∧ (N i).card = t - 1 ∧
      ∀ A : Finset (Fin n), i ∈ A → c A = if A ⊆ insert i (N i) then 1 else 0
  have hlink : ∀ i : Fin n,
      0 ≤ δ i ∧ ((N i).card : ℚ) ≤ ((t - 1 : ℕ) : ℚ) + 6 * δ i ∧
      (¬ IsUnitCube i → (1 : ℚ) / 6 ≤ δ i) :=
    fun i => link_bounds ht c hsort i (hdeg i)
  let _decCube : DecidablePred IsUnitCube := Classical.decPred _
  let bad : Finset (Fin n) := Finset.univ.filter (fun i => ¬ IsUnitCube i)
  let core : Finset (Fin n) := bad.biUnion (fun i => insert i (N i))
  let Bof : Fin n → Finset (Fin n) := fun i => insert i (N i)
  let blocks : Finset (Finset (Fin n)) := (Finset.univ \ core).image Bof

  have hcore_card : t * core.card ≤ 6 * (t + 1) * e := by
    have hcore_le : (core.card : ℚ) ≤ ∑ i ∈ bad, ((1 + (N i).card : ℕ) : ℚ) := by
      have h1 : core.card ≤ ∑ i ∈ bad, (insert i (N i)).card := Finset.card_biUnion_le
      have h2 : ∑ i ∈ bad, (insert i (N i)).card ≤ ∑ i ∈ bad, (1 + (N i).card) := by
        apply Finset.sum_le_sum
        intro i _
        have hnoti : i ∉ N i := by simp [N]
        rw [Finset.card_insert_of_notMem hnoti, Nat.add_comm]
      exact_mod_cast le_trans h1 h2
    have hterm_le : ∀ i ∈ bad, ((1 + (N i).card : ℕ) : ℚ) ≤ 6 * ((t : ℚ) + 1) * δ i := by
      intro i hi
      have hnb : ¬ IsUnitCube i := (Finset.mem_filter.mp hi).2
      have ⟨_, hNle, hδge⟩ := hlink i
      have hδ16 : (1 : ℚ) / 6 ≤ δ i := hδge hnb
      have htr : ((t - 1 : ℕ) : ℚ) + 1 = (t : ℚ) := by
        have : (t - 1) + 1 = t := by omega
        exact_mod_cast this
      push_cast
      have ht_nonneg : (0 : ℚ) ≤ (t : ℚ) := Nat.cast_nonneg t
      nlinarith
    have hsum_bad_le : ∑ i ∈ bad, δ i ≤ ∑ i : Fin n, δ i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ bad)
      intro i _ _
      exact (hlink i).1
    have hcore_rat : (core.card : ℚ) ≤ 6 * ((t : ℚ) + 1) * ((e : ℚ) / (t : ℚ)) := by
      calc (core.card : ℚ) ≤ ∑ i ∈ bad, ((1 + (N i).card : ℕ) : ℚ) := hcore_le
        _ ≤ ∑ i ∈ bad, 6 * ((t : ℚ) + 1) * δ i := Finset.sum_le_sum hterm_le
        _ = 6 * ((t : ℚ) + 1) * ∑ i ∈ bad, δ i := (Finset.mul_sum _ _ _).symm
        _ ≤ 6 * ((t : ℚ) + 1) * ∑ i : Fin n, δ i := by
            apply mul_le_mul_of_nonneg_left hsum_bad_le (by positivity)
        _ ≤ 6 * ((t : ℚ) + 1) * ((e : ℚ) / (t : ℚ)) := by
            apply mul_le_mul_of_nonneg_left hsum_δ (by positivity)
    have htpos : (0 : ℚ) < (t : ℚ) := Nat.cast_pos.mpr ht
    have htne : (t : ℚ) ≠ 0 := ne_of_gt htpos
    have hmul : (t : ℚ) * (core.card : ℚ) ≤ 6 * ((t : ℚ) + 1) * (e : ℚ) := by
      have h1 := mul_le_mul_of_nonneg_left hcore_rat (le_of_lt htpos)
      have h2 : (t : ℚ) * (6 * ((t : ℚ) + 1) * ((e : ℚ) / (t : ℚ))) = 6 * ((t : ℚ) + 1) * (e : ℚ) := by
        field_simp [htne]
      linarith
    exact_mod_cast hmul

  have hbad_sub_core : bad ⊆ core := by
    intro i hi
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_insert_self i _⟩

  have hgood_props : ∀ i : Fin n, i ∉ core →
      IsUnitCube i ∧ (Bof i).card = t ∧ Disjoint (Bof i) core := by
    intro i hicore
    have hcube : IsUnitCube i := by
      by_contra hnb
      exact hicore (hbad_sub_core (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnb⟩))
    have hnoti : i ∉ N i := by simp [N]
    have hcardB : (Bof i).card = t := by
      dsimp only [Bof]
      rw [Finset.card_insert_of_notMem hnoti, hcube.2.1]
      omega
    have hdisj : Disjoint (Bof i) core := by
      rw [Finset.disjoint_left]
      intro j hjB hjcore
      rw [Finset.mem_biUnion] at hjcore
      rcases hjcore with ⟨b, hb_bad, hjb⟩
      have hbi_mem : i ∈ insert b (N b) := by
        by_cases hji : j = i
        · subst hji; exact hjb
        · have hjNi : j ∈ N i := (Finset.mem_insert.mp hjB).resolve_left hji
          by_cases hjb_eq : j = b
          · subst hjb_eq
            rw [Finset.mem_insert]
            right
            simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hjNi ⊢
            refine ⟨Ne.symm hjNi.1, ?_⟩
            rw [Finset.pair_comm]; exact hjNi.2
          · have hjNb : j ∈ N b := (Finset.mem_insert.mp hjb).resolve_left hjb_eq
            by_cases hjbad : j ∈ bad
            · exfalso
              have hji_N : i ∈ insert j (N j) := by
                rw [Finset.mem_insert]; right
                simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hjNi ⊢
                refine ⟨Ne.symm hjNi.1, ?_⟩
                rw [Finset.pair_comm]; exact hjNi.2
              exact hicore (Finset.mem_biUnion.mpr ⟨j, hjbad, hji_N⟩)
            · have hjcube : IsUnitCube j := by
                by_contra hnb; exact hjbad (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnb⟩)
              have hiNj : i ∈ N j := by
                simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hjNi ⊢
                exact ⟨Ne.symm hjNi.1, by rw [Finset.pair_comm]; exact hjNi.2⟩
              have hbNj : b ∈ N j := by
                simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hjNb ⊢
                exact ⟨Ne.symm hjNb.1, by rw [Finset.pair_comm]; exact hjNb.2⟩
              have htriple_sub : ({i, j, b} : Finset (Fin n)) ⊆ insert j (N j) := by
                intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                rcases hx with rfl | rfl | rfl
                · exact Or.inr hiNj
                · exact Or.inl rfl
                · exact Or.inr hbNj
              have hc3 : c {i, j, b} = 1 := by
                have h := hjcube.2.2 {i, j, b} (by simp)
                rw [ite_eq_left_iff.mpr (fun hn => absurd htriple_sub hn)] at h; exact h
              have hc_bi : 1 ≤ c {b, i} := by
                have hsub2 : ({b, i} : Finset (Fin n)) ⊆ {i, j, b} := by
                  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                  rcases hx with rfl | rfl <;> tauto
                have hle : c {i, j, b} ≤ c {b, i} := hsort {b, i} {i, j, b} hsub2
                omega
              rw [Finset.mem_insert]
              by_cases hib : i = b
              · exact Or.inl hib
              · right
                simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨hib, hc_bi⟩
      exact hicore (Finset.mem_biUnion.mpr ⟨b, hb_bad, hbi_mem⟩)
    exact ⟨hcube, hcardB, hdisj⟩

  have hBof_eq : ∀ i : Fin n, i ∉ core → ∀ k ∈ Bof i, Bof k = Bof i := by
    intro i hicore k hk
    have ⟨hicube, hicard, hidisj⟩ := hgood_props i hicore
    have hkcore : k ∉ core := fun h => Finset.disjoint_left.mp hidisj hk h
    have ⟨hkcube, hkcard, _⟩ := hgood_props k hkcore
    have hsub : Bof i ⊆ Bof k := by
      intro x hx
      by_cases hxk : x = k
      · rw [hxk]; exact Finset.mem_insert_self k _
      · rw [Finset.mem_insert]; right
        simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hxk, ?_⟩
        have hpair_sub : ({i, k, x} : Finset (Fin n)) ⊆ Bof i := by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with hy | hy | hy
          · rw [hy]; exact Finset.mem_insert_self i _
          · rw [hy]; exact hk
          · rw [hy]; exact hx
        have hc3 : c {i, k, x} = 1 := by
          have h := hicube.2.2 {i, k, x} (by simp)
          rw [ite_eq_left_iff.mpr (fun hn => absurd hpair_sub hn)] at h; exact h
        have hsub2 : ({k, x} : Finset (Fin n)) ⊆ {i, k, x} := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
          rcases hy with rfl | rfl <;> tauto
        have hle : c {i, k, x} ≤ c {k, x} := hsort {k, x} {i, k, x} hsub2
        omega
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  refine ⟨core, blocks, hcore_card, ?_, ?_, ?_, ?_⟩
  ·
    intro B hB
    rw [Finset.mem_image] at hB
    rcases hB with ⟨i, hi, rfl⟩
    have hicore : i ∉ core := (Finset.mem_sdiff.mp hi).2
    have ⟨_, hcard, hdisj⟩ := hgood_props i hicore
    exact ⟨hcard, hdisj⟩
  ·
    intro A hA B hB hne
    rw [Finset.mem_image] at hA hB
    rcases hA with ⟨i, hi, rfl⟩
    rcases hB with ⟨j, hj, rfl⟩
    have hicore : i ∉ core := (Finset.mem_sdiff.mp hi).2
    have hjcore : j ∉ core := (Finset.mem_sdiff.mp hj).2
    rw [Finset.disjoint_left]
    intro k hkA hkB
    have h1 := hBof_eq i hicore k hkA
    have h2 := hBof_eq j hjcore k hkB
    exact hne (h1.symm.trans h2)
  ·
    intro i
    by_cases hi : i ∈ core
    · exact Or.inl hi
    · right
      refine ⟨Bof i, Finset.mem_image.mpr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩,
        Finset.mem_insert_self i _⟩
  ·
    intro A hAnot
    have hex_i : ∃ i ∈ A, i ∉ core := by
      by_contra hnone
      apply hAnot
      intro i hiA
      by_contra hi
      exact hnone ⟨i, hiA, hi⟩
    rcases hex_i with ⟨i, hiA, hicore⟩
    have ⟨hicube, _, _⟩ := hgood_props i hicore
    have hci := hicube.2.2 A hiA
    change c A = _
    rw [hci]
    have hiff : A ⊆ Bof i ↔ ∃ B ∈ blocks, A ⊆ B := by
      constructor
      · intro hsub
        exact ⟨Bof i, Finset.mem_image.mpr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hicore⟩, rfl⟩, hsub⟩
      · rintro ⟨B, hB, hAB⟩
        rw [Finset.mem_image] at hB
        rcases hB with ⟨j, hj, rfl⟩
        have hjcore : j ∉ core := (Finset.mem_sdiff.mp hj).2
        have hiBj : i ∈ Bof j := hAB hiA
        have heq := hBof_eq j hjcore i hiBj
        rwa [heq]
    by_cases h1 : A ⊆ Bof i
    · rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn),
        ite_eq_left_iff.mpr (fun hn => absurd (hiff.mp h1) hn)]
    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h1),
        ite_eq_right_iff.mpr (fun hp => absurd (hiff.mpr hp) h1)]

end PEqualNP.Outside.L_meta_57320

theorem PEqualNP.Outside.L_meta_57320 : (∀ (n t : Nat), 0 < n → 0 < t →
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let keeps := fun (m : Nat) (row : Fin m → W) =>
    ∀ (lost : Finset (Fin m)), lost.card < 2^(t-1) → ∀ (S : W) (p : Nat),
      let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
      let neg := fun (i : Fin n) (x : W) => !(bit i x)
      let raw : Finset (W → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
      let L := (raw ∪ S.image neg).toList
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
        C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ i : Fin n, ∃ j < L.length+C.size,
          ∀ k : Fin m, k ∉ lost → (C.wires (L.map (fun g => g (row k)))).getD j false = neg i (row k)) ↔
        S = Finset.univ
  let counts := fun (m : Nat) (row : Fin m → W) (A : W) =>
    (Finset.univ.filter (fun k => row k = A)).card
  ∀ (m : Nat) (row : Fin m → W) (e : Nat),
    keeps m row → (∀ A B : W, A ⊆ B → counts m row B ≤ counts m row A) →
    t*m = t+n*(2^t-1)+e →
    ∃ (core : W) (blocks : Finset W),
      t*core.card ≤ 6*(t+1)*e ∧
      (∀ B ∈ blocks, B.card = t ∧ Disjoint B core) ∧
      (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
      (∀ i : Fin n, i ∈ core ∨ ∃ B ∈ blocks, i ∈ B) ∧
      (∀ A : W, ¬ A ⊆ core →
        counts m row A = if ∃ B ∈ blocks, A ⊆ B then 1 else 0)) := by
  intro n t hn ht
  dsimp only
  intro m row e hkeeps hsort hm
  have hfilt_eq : ∀ (A : Finset (Fin n)),
      @Finset.filter (Fin m) (fun k => row k = A) (fun a => Classical.propDecidable _) Finset.univ =
      Finset.univ.filter (fun k => row k = A) := by
    intro A; ext k; simp
  have hsort' : ∀ A B : Finset (Fin n), A ⊆ B →
      (Finset.univ.filter (fun k => row k = B)).card ≤
      (Finset.univ.filter (fun k => row k = A)).card := by
    intro A B hAB
    rw [← hfilt_eq A, ← hfilt_eq B]
    exact hsort A B hAB
  rcases PEqualNP.Outside.L_meta_57320.main_clean n t hn ht m row e hkeeps hsort' hm with
    ⟨core, blocks, h1, h2, h3, h4, h5⟩
  refine ⟨core, blocks, h1, h2, h3, h4, fun A hA => ?_⟩
  rw [hfilt_eq A, h5 A hA]
  by_cases h : ∃ B ∈ blocks, A ⊆ B <;> simp [h]
