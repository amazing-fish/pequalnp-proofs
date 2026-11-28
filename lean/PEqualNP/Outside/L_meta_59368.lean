import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_59368

private def pop (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else n % 2 + pop (n / 2)
termination_by n
decreasing_by omega

private lemma pop_zero : pop 0 = 0 := by
  rw [pop]; rfl

private lemma pop_succ (n : ℕ) : pop (n + 1) = (n + 1) % 2 + pop ((n + 1) / 2) := by
  conv_lhs => rw [pop]
  simp

private lemma pop_add_pow (a : ℕ) : ∀ b < 2 ^ a, pop (2 ^ a + b) = pop b + 1 := by
  induction a with
  | zero =>
    intro b hb
    have hb0 : b = 0 := by omega
    subst hb0
    rw [pow_zero, Nat.add_zero, show (1 : ℕ) = 0 + 1 from rfl, pop_succ 0, pop_zero]
  | succ a ih =>
    intro b hb
    have hpos : 0 < 2 ^ (a + 1) + b := Nat.add_pos_left (Nat.two_pow_pos (a + 1)) b
    have hne : 2 ^ (a + 1) + b ≠ 0 := by omega
    conv_lhs => rw [pop]
    simp only [hne, ↓reduceDIte]
    have hpow : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ]; ring
    have hdiv : (2 ^ (a + 1) + b) / 2 = 2 ^ a + b / 2 := by omega
    have hmod : (2 ^ (a + 1) + b) % 2 = b % 2 := by omega
    rw [hdiv, hmod, ih (b / 2) (by omega)]
    by_cases hb0 : b = 0
    · subst hb0; simp [pop_zero]
    · conv_rhs => rw [pop]
      simp only [hb0, ↓reduceDIte]
      omega

private lemma pop_compl (r : ℕ) : ∀ i < 2 ^ r, pop (2 ^ r - 1 - i) + pop i = r := by
  induction r with
  | zero =>
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0; simp [pop_zero]
  | succ r ih =>
    intro i hi
    have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ]; ring
    by_cases hlt : i < 2 ^ r
    · have h1 : 2 ^ (r + 1) - 1 - i = 2 ^ r + (2 ^ r - 1 - i) := by omega
      rw [h1, pop_add_pow r (2 ^ r - 1 - i) (by omega)]
      have := ih i hlt
      omega
    · have hj : i - 2 ^ r < 2 ^ r := by omega
      have h1 : i = 2 ^ r + (i - 2 ^ r) := by omega
      have h2 : 2 ^ (r + 1) - 1 - i = 2 ^ r - 1 - (i - 2 ^ r) := by omega
      have hp1 : pop i = pop (i - 2 ^ r) + 1 := by
        conv_lhs => rw [h1]
        exact pop_add_pow r (i - 2 ^ r) hj
      rw [h2, hp1]
      have := ih (i - 2 ^ r) hj
      omega

private def hartF (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, pop i

private lemma hartF_zero : hartF 0 = 0 := by simp [hartF]

private lemma hartF_add_pow (r u : ℕ) (hu : u ≤ 2 ^ r) :
    hartF (2 ^ r + u) = hartF (2 ^ r) + hartF u + u := by
  unfold hartF
  rw [Finset.sum_range_add]
  have h1 : (∑ x ∈ Finset.range u, pop (2 ^ r + x)) = ∑ x ∈ Finset.range u, (pop x + 1) := by
    apply Finset.sum_congr rfl
    intro x hx
    exact pop_add_pow r x (lt_of_lt_of_le (Finset.mem_range.mp hx) hu)
  rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  ring

private lemma hartF_pow (r : ℕ) : 2 * hartF (2 ^ r) = r * 2 ^ r := by
  induction r with
  | zero =>
    simp [hartF, pop_zero]
  | succ r ih =>
    have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ]; ring
    rw [hpow, hartF_add_pow r (2 ^ r) le_rfl]
    linarith

private lemma hartF_sub_pow (r t : ℕ) (ht : t ≤ 2 ^ r) :
    hartF (2 ^ r - t) + r * t = hartF (2 ^ r) + hartF t := by
  have hsplit : hartF (2 ^ r) = hartF (2 ^ r - t) + ∑ i ∈ Finset.range t, pop (2 ^ r - t + i) := by
    unfold hartF
    have heq : 2 ^ r = (2 ^ r - t) + t := by omega
    conv_lhs => rw [heq, Finset.sum_range_add]
  have hrev : (∑ i ∈ Finset.range t, pop (2 ^ r - t + i)) + hartF t = r * t := by
    unfold hartF
    have hbij : (∑ i ∈ Finset.range t, pop (2 ^ r - t + i)) =
        ∑ j ∈ Finset.range t, pop (2 ^ r - 1 - j) := by
      apply Finset.sum_nbij (fun i => t - 1 - i)
      · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
      · intro i1 hi1 i2 hi2 heq; simp only [Finset.mem_coe, Finset.mem_range] at hi1 hi2; dsimp only at heq; omega
      · intro j hj; simp only [Finset.mem_coe, Finset.mem_range] at hj
        exact ⟨t - 1 - j, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
      · intro i hi; simp only [Finset.mem_range] at hi
        congr 1; omega
    rw [hbij, ← Finset.sum_add_distrib]
    have hcongr : (∑ j ∈ Finset.range t, (pop (2 ^ r - 1 - j) + pop j)) = ∑ _j ∈ Finset.range t, r := by
      apply Finset.sum_congr rfl
      intro j hj
      exact pop_compl r j (lt_of_lt_of_le (Finset.mem_range.mp hj) ht)
    rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm]
  omega

private lemma exists_pow_bracket (m : ℕ) (hm : 1 < m) :
    ∃ r : ℕ, 2 ^ r < m ∧ m ≤ 2 ^ (r + 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h1 : m = 1
    · subst h1; exact ⟨0, by norm_num, by norm_num⟩
    · rcases ih (by omega) with ⟨r, hlo, hhi⟩
      by_cases heq : m = 2 ^ (r + 1)
      · exact ⟨r + 1, by omega, by rw [pow_succ]; omega⟩
      · exact ⟨r, by omega, by omega⟩

private lemma hartF_superadd_aux : ∀ s : ℕ, ∀ a b : ℕ, a + b = s →
    hartF a + hartF b + min a b ≤ hartF (a + b) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b hab
    wlog hle : a ≤ b generalizing a b
    · have := this b a (by omega) (by omega)
      rwa [add_comm b a, min_comm b a, add_comm (hartF b) (hartF a)] at this
    rw [min_eq_left hle]
    by_cases ha0 : a = 0
    · subst ha0; simp [hartF_zero]
    · have hsgt : 1 < s := by omega
      rcases exists_pow_bracket s hsgt with ⟨r, hlo, hhi⟩
      have hpow2 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ]; ring
      have ha_le : a ≤ 2 ^ r := by omega
      by_cases hb_le : b ≤ 2 ^ r
      · let ta := 2 ^ r - a
        let tb := 2 ^ r - b
        have hta : ta ≤ 2 ^ r := Nat.sub_le _ _
        have htb : tb ≤ 2 ^ r := Nat.sub_le _ _
        have htatb : ta + tb ≤ 2 ^ r := by omega
        have hsum_lt : ta + tb < s := by omega
        have hsub1 := hartF_sub_pow r ta hta
        have hsub2 := hartF_sub_pow r tb htb
        have hsub3 := hartF_sub_pow r (ta + tb) htatb
        have ha_eq : 2 ^ r - ta = a := by omega
        have hb_eq : 2 ^ r - tb = b := by omega
        have hu_eq : a + b = 2 ^ r + (2 ^ r - (ta + tb)) := by omega
        rw [ha_eq] at hsub1
        rw [hb_eq] at hsub2
        rw [hu_eq, hartF_add_pow r (2 ^ r - (ta + tb)) (Nat.sub_le _ _)]
        have hind := ih (ta + tb) hsum_lt ta tb rfl
        have hmin_t : min ta tb = tb := by omega
        rw [hmin_t] at hind
        have hr_mul : r * (ta + tb) = r * ta + r * tb := Nat.mul_add r ta tb
        omega
      · let b' := b - 2 ^ r
        have hb'_le : b' ≤ 2 ^ r := by omega
        have hab'_le : a + b' ≤ 2 ^ r := by omega
        have hsum_lt : a + b' < s := by
          have := Nat.two_pow_pos r; omega
        have hb_eq : b = 2 ^ r + b' := by omega
        have h1 : hartF b = hartF (2 ^ r) + hartF b' + b' := by
          rw [hb_eq]; exact hartF_add_pow r b' hb'_le
        have h2 : hartF (a + b) = hartF (2 ^ r) + hartF (a + b') + (a + b') := by
          rw [show a + b = 2 ^ r + (a + b') by omega]
          exact hartF_add_pow r (a + b') hab'_le
        have hind := ih (a + b') hsum_lt a b' rfl
        omega

private def cubeEdges {m : ℕ} (A : Finset (Fin m → Bool)) : ℕ :=
  ∑ i : Fin m, (A.filter (fun x => x i = false ∧ Function.update x i true ∈ A)).card

private lemma cubeEdges_le_hartF : ∀ (m : ℕ) (A : Finset (Fin m → Bool)),
    cubeEdges A ≤ hartF A.card := by
  intro m
  induction m with
  | zero =>
    intro A
    simp [cubeEdges]
  | succ m ih =>
    intro A
    let A0 : Finset (Fin m → Bool) :=
      (A.filter (fun x => x 0 = false)).image (fun x => fun i : Fin m => x i.succ)
    let A1 : Finset (Fin m → Bool) :=
      (A.filter (fun x => x 0 = true)).image (fun x => fun i : Fin m => x i.succ)
    have hcard0 : A0.card = (A.filter (fun x => x 0 = false)).card := by
      apply Finset.card_image_of_injOn
      intro x hx y hy heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
      funext j
      refine Fin.cases ?_ (fun i => congrFun heq i) j
      rw [hx.2, hy.2]
    have hcard1 : A1.card = (A.filter (fun x => x 0 = true)).card := by
      apply Finset.card_image_of_injOn
      intro x hx y hy heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
      funext j
      refine Fin.cases ?_ (fun i => congrFun heq i) j
      rw [hx.2, hy.2]
    have hcard_sum : A0.card + A1.card = A.card := by
      rw [hcard0, hcard1]
      have hdisj : Disjoint (A.filter (fun x => x 0 = false)) (A.filter (fun x => x 0 = true)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]
      cases h0 : x 0 <;> simp [h0]
    have h0_le_A0 : (A.filter (fun x => x 0 = false ∧ Function.update x 0 true ∈ A)).card ≤ A0.card := by
      rw [hcard0]
      exact Finset.card_le_card (fun x hx => by simp_all)
    have h0_le_A1 : (A.filter (fun x => x 0 = false ∧ Function.update x 0 true ∈ A)).card ≤ A1.card := by
      rw [hcard1]
      have hinj : Set.InjOn (fun x : Fin (m + 1) → Bool => Function.update x 0 true)
          (A.filter (fun x => x 0 = false ∧ Function.update x 0 true ∈ A)) := by
        intro x hx y hy heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
        funext j
        refine Fin.cases ?_ (fun i => ?_) j
        · rw [hx.2.1, hy.2.1]
        · have h := congrFun heq i.succ
          simpa [Function.update, Fin.succ_ne_zero] using h
      have hsub : (A.filter (fun x => x 0 = false ∧ Function.update x 0 true ∈ A)).image
          (fun x => Function.update x 0 true) ⊆ A.filter (fun x => x 0 = true) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.2.2, by simp [Function.update]⟩
      calc _ = ((A.filter (fun x => x 0 = false ∧ Function.update x 0 true ∈ A)).image
              (fun x => Function.update x 0 true)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ _ := Finset.card_le_card hsub
    have h0_le_min : (A.filter (fun x => x 0 = false ∧ Function.update x 0 true ∈ A)).card ≤
        min A0.card A1.card := le_min h0_le_A0 h0_le_A1
    have hsucc : ∀ i : Fin m,
        (A.filter (fun x => x i.succ = false ∧ Function.update x i.succ true ∈ A)).card ≤
        (A0.filter (fun y => y i = false ∧ Function.update y i true ∈ A0)).card +
        (A1.filter (fun y => y i = false ∧ Function.update y i true ∈ A1)).card := by
      intro i
      let S := A.filter (fun x => x i.succ = false ∧ Function.update x i.succ true ∈ A)
      let S0 := S.filter (fun x => x 0 = false)
      let S1 := S.filter (fun x => x 0 = true)
      have hS_split : S.card = S0.card + S1.card := by
        have hdisj : Disjoint S0 S1 := by
          rw [Finset.disjoint_left]; intro x h1 h2
          simp only [S0, S1, Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
        rw [← Finset.card_union_of_disjoint hdisj]
        congr 1; ext x; simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
        cases h0 : x 0 <;> simp [h0]
      have hS0_le : S0.card ≤ (A0.filter (fun y => y i = false ∧ Function.update y i true ∈ A0)).card := by
        have hinj : Set.InjOn (fun x : Fin (m + 1) → Bool => fun k : Fin m => x k.succ) S0 := by
          intro x hx y hy heq
          simp only [S0, Finset.mem_coe, Finset.mem_filter] at hx hy
          funext j
          refine Fin.cases ?_ (fun k => congrFun heq k) j
          rw [hx.2, hy.2]
        have hsub : S0.image (fun x => fun k : Fin m => x k.succ) ⊆
            A0.filter (fun y => y i = false ∧ Function.update y i true ∈ A0) := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          simp only [S0, S, Finset.mem_filter] at hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx.1.1, hx.2⟩, rfl⟩,
            hx.1.2.1, Finset.mem_image.mpr ⟨Function.update x i.succ true,
              Finset.mem_filter.mpr ⟨hx.1.2.2, by simp [Function.update, (Fin.succ_ne_zero i).symm, hx.2]⟩, ?_⟩⟩
          funext k
          by_cases hk : k = i
          · subst hk; simp [Function.update]
          · have hne : k.succ ≠ i.succ := fun h => hk (Fin.succ_inj.mp h)
            simp [Function.update, hk, hne]
        calc S0.card = (S0.image (fun x => fun k : Fin m => x k.succ)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ _ := Finset.card_le_card hsub
      have hS1_le : S1.card ≤ (A1.filter (fun y => y i = false ∧ Function.update y i true ∈ A1)).card := by
        have hinj : Set.InjOn (fun x : Fin (m + 1) → Bool => fun k : Fin m => x k.succ) S1 := by
          intro x hx y hy heq
          simp only [S1, Finset.mem_coe, Finset.mem_filter] at hx hy
          funext j
          refine Fin.cases ?_ (fun k => congrFun heq k) j
          rw [hx.2, hy.2]
        have hsub : S1.image (fun x => fun k : Fin m => x k.succ) ⊆
            A1.filter (fun y => y i = false ∧ Function.update y i true ∈ A1) := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          simp only [S1, S, Finset.mem_filter] at hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx.1.1, hx.2⟩, rfl⟩,
            hx.1.2.1, Finset.mem_image.mpr ⟨Function.update x i.succ true,
              Finset.mem_filter.mpr ⟨hx.1.2.2, by simp [Function.update, (Fin.succ_ne_zero i).symm, hx.2]⟩, ?_⟩⟩
          funext k
          by_cases hk : k = i
          · subst hk; simp [Function.update]
          · have hne : k.succ ≠ i.succ := fun h => hk (Fin.succ_inj.mp h)
            simp [Function.update, hk, hne]
        calc S1.card = (S1.image (fun x => fun k : Fin m => x k.succ)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ _ := Finset.card_le_card hsub
      exact le_trans (le_of_eq hS_split) (Nat.add_le_add hS0_le hS1_le)
    unfold cubeEdges
    rw [Fin.sum_univ_succ]
    have hrest : (∑ i : Fin m, (A.filter (fun x => x i.succ = false ∧ Function.update x i.succ true ∈ A)).card) ≤
        cubeEdges A0 + cubeEdges A1 := by
      unfold cubeEdges
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun i _ => hsucc i)
    have hih0 := ih A0
    have hih1 := ih A1
    have hsup := hartF_superadd_aux A.card A0.card A1.card hcard_sum
    rw [hcard_sum] at hsup
    omega

private lemma cubeEdges_pow_bound {m s : ℕ} (A : Finset (Fin m → Bool)) (hcard : A.card = 2 ^ (s + 1)) :
    cubeEdges A ≤ (s + 1) * 2 ^ s := by
  have h1 := cubeEdges_le_hartF m A
  rw [hcard] at h1
  have h2 := hartF_pow (s + 1)
  have hpow : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; ring
  have h2' : 2 * hartF (2 ^ (s + 1)) = 2 * ((s + 1) * 2 ^ s) := by
    rw [h2, hpow]; ring
  omega

private lemma bmatching_of_hall {c s k : ℕ} {α : Type*} [DecidableEq α]
    (P : Finset α) (adj : Fin c → α → Prop) [∀ j z, Decidable (adj j z)]
    (hhall : ∀ T : Finset (Fin c),
      k * T.card ≤ P.sum (fun z => min (s + 1) (T.filter (fun j => adj j z)).card)) :
    ∃ M : Finset (Fin c × α),
      (∀ p ∈ M, p.2 ∈ P ∧ adj p.1 p.2) ∧
      (∀ j : Fin c, (P.filter (fun z => (j, z) ∈ M)).card = k) ∧
      (∀ z ∈ P, (Finset.univ.filter (fun j : Fin c => (j, z) ∈ M)).card ≤ s + 1) := by
  classical
  let deg (z : α) : ℕ := (Finset.univ.filter (fun j : Fin c => adj j z)).card
  let L := (Fin c × Fin k) ⊕ (Σ z : P, Fin (deg z.1 - (s + 1)))
  let R := Fin c × α
  let t : L → Finset R := fun x =>
    match x with
    | Sum.inl (j, _) => (P.filter (fun z => adj j z)).image (fun z => (j, z))
    | Sum.inr ⟨z, _⟩ => (Finset.univ.filter (fun j : Fin c => adj j z.1)).image (fun j => (j, z.1))
  have hhall_L : ∀ S : Finset L, S.card ≤ (S.biUnion t).card := by
    intro S
    let T : Finset (Fin c) := Finset.univ.filter (fun j => ∃ r : Fin k, Sum.inl (j, r) ∈ S)
    let Q : Finset P := Finset.univ.filter (fun z : P => ∃ u : Fin (deg z.1 - (s + 1)), Sum.inr ⟨z, u⟩ ∈ S)
    have hS_le : S.card ≤ k * T.card + ∑ z ∈ Q, (deg z.1 - (s + 1)) := by
      let S1 : Finset (Fin c × Fin k) := Finset.univ.filter (fun p => Sum.inl p ∈ S)
      let S2 : Finset (Σ z : P, Fin (deg z.1 - (s + 1))) := Finset.univ.filter (fun p => Sum.inr p ∈ S)
      have hScard : S.card = S1.card + S2.card := by
        have hdisj : Disjoint (S1.image Sum.inl) (S2.image Sum.inr) := by
          rw [Finset.disjoint_left]; intro x h1 h2
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
          cases h
        have hunion : S = S1.image Sum.inl ∪ S2.image Sum.inr := by
          ext x
          rcases x with p | p
          · simp only [S1, S2, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
              true_and, reduceCtorEq, and_false, exists_false, or_false]
            exact ⟨fun h => ⟨p, h, rfl⟩, fun ⟨a, ha, h⟩ => (Sum.inl.inj h) ▸ ha⟩
          · simp only [S1, S2, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
              true_and, reduceCtorEq, and_false, exists_false, false_or]
            exact ⟨fun h => ⟨p, h, rfl⟩, fun ⟨a, ha, h⟩ => (Sum.inr.inj h) ▸ ha⟩
        rw [hunion, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective]
      have hS1_le : S1.card ≤ k * T.card := by
        have hsub : S1 ⊆ T ×ˢ (Finset.univ : Finset (Fin k)) := by
          intro ⟨j, r⟩ h
          simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at h
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨r, h⟩⟩, Finset.mem_univ r⟩
        calc S1.card ≤ (T ×ˢ (Finset.univ : Finset (Fin k))).card := Finset.card_le_card hsub
          _ = T.card * k := by simp
          _ = k * T.card := Nat.mul_comm _ _
      have hS2_le : S2.card ≤ ∑ z ∈ Q, (deg z.1 - (s + 1)) := by
        have hsub : S2 ⊆ Q.sigma (fun z => (Finset.univ : Finset (Fin (deg z.1 - (s + 1))))) := by
          intro ⟨z, u⟩ h
          simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at h
          exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z, ⟨u, h⟩⟩, Finset.mem_univ u⟩
        calc S2.card ≤ (Q.sigma (fun z => (Finset.univ : Finset (Fin (deg z.1 - (s + 1)))))).card :=
              Finset.card_le_card hsub
          _ = ∑ z ∈ Q, (deg z.1 - (s + 1)) := by simp
      omega
    let Eall : Finset (Fin c × α) := (Finset.univ ×ˢ P).filter (fun p => adj p.1 p.2)
    let Ecov : Finset (Fin c × α) :=
      Eall.filter (fun p => p.1 ∈ T ∨ ∃ hp : p.2 ∈ P, (⟨p.2, hp⟩ : P) ∈ Q)
    have hEcov_sub : Ecov ⊆ S.biUnion t := by
      intro ⟨j, z⟩ h
      simp only [Ecov, Eall, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h
      rcases h with ⟨⟨hzP, hadj⟩, hT | ⟨hzP', hQ⟩⟩
      · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hT
        rcases hT with ⟨r, hr⟩
        exact Finset.mem_biUnion.mpr ⟨Sum.inl (j, r), hr,
          Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hzP, hadj⟩, rfl⟩⟩
      · simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hQ
        rcases hQ with ⟨u, hu⟩
        exact Finset.mem_biUnion.mpr ⟨Sum.inr ⟨⟨z, hzP'⟩, u⟩, hu,
          Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hadj⟩, rfl⟩⟩
    have hEcov_card : Ecov.card =
        ∑ z : P, if z ∈ Q then deg z.1 else (T.filter (fun j => adj j z.1)).card := by
      have hmaps : ∀ p ∈ Ecov, p.2 ∈ P := by
        intro p hp
        simp only [Ecov, Eall, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
        exact hp.1.1
      have hsum_P : Ecov.card = ∑ z ∈ P, (Ecov.filter (fun p => p.2 = z)).card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
        apply Finset.sum_congr rfl; intro z _; simp
      rw [hsum_P, ← Finset.sum_coe_sort P (fun z => (Ecov.filter (fun p => p.2 = z)).card)]
      apply Finset.sum_congr rfl
      intro z _
      by_cases hzQ : z ∈ Q
      · rw [if_pos hzQ]
        apply Finset.card_bij (fun p _ => p.1)
        · intro p hp
          simp only [Ecov, Eall, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ p.1, hp.2 ▸ hp.1.1.2⟩
        · intro p1 hp1 p2 hp2 heq
          have h1 := (Finset.mem_filter.mp hp1).2
          have h2 := (Finset.mem_filter.mp hp2).2
          exact Prod.ext heq (h1.trans h2.symm)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨(j, z.1), ?_, rfl⟩
          simp only [Ecov, Eall, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          exact ⟨⟨⟨z.2, hj⟩, Or.inr ⟨z.2, hzQ⟩⟩, trivial⟩
      · rw [if_neg hzQ]
        apply Finset.card_bij (fun p _ => p.1)
        · intro p hp
          simp only [Ecov, Eall, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
          rcases hp with ⟨⟨⟨_, hadj⟩, hT | ⟨hp2, hQ⟩⟩, hz⟩
          · exact Finset.mem_filter.mpr ⟨hT, hz ▸ hadj⟩
          · exfalso
            have heq : (⟨p.2, hp2⟩ : P) = z := Subtype.ext hz
            exact hzQ (heq ▸ hQ)
        · intro p1 hp1 p2 hp2 heq
          have h1 := (Finset.mem_filter.mp hp1).2
          have h2 := (Finset.mem_filter.mp hp2).2
          exact Prod.ext heq (h1.trans h2.symm)
        · intro j hj
          simp only [Finset.mem_filter] at hj
          refine ⟨(j, z.1), ?_, rfl⟩
          simp only [Ecov, Eall, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          exact ⟨⟨⟨z.2, hj.2⟩, Or.inl hj.1⟩, trivial⟩
    have hT_bound : k * T.card ≤ ∑ z : P, min (s + 1) (T.filter (fun j => adj j z.1)).card := by
      rw [Finset.sum_coe_sort P (fun z => min (s + 1) (T.filter (fun j => adj j z)).card)]
      exact hhall T
    have hQ_sum : (∑ z ∈ Q, (deg z.1 - (s + 1))) =
        ∑ z : P, if z ∈ Q then deg z.1 - (s + 1) else 0 := by
      rw [← Finset.sum_filter]
      congr 1; ext z; simp
    have hpt : ∀ z : P,
        min (s + 1) (T.filter (fun j => adj j z.1)).card + (if z ∈ Q then deg z.1 - (s + 1) else 0) ≤
        if z ∈ Q then deg z.1 else (T.filter (fun j => adj j z.1)).card := by
      intro z
      have hle_deg : (T.filter (fun j => adj j z.1)).card ≤ deg z.1 :=
        Finset.card_le_card (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2⟩)
      split_ifs <;> omega
    have hsum_le : (∑ z : P, min (s + 1) (T.filter (fun j => adj j z.1)).card) +
        (∑ z ∈ Q, (deg z.1 - (s + 1))) ≤ Ecov.card := by
      rw [hQ_sum, hEcov_card, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun z _ => hpt z)
    have hEcov_le := Finset.card_le_card hEcov_sub
    omega
  rcases (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall_L with ⟨f, hfinj, hfmem⟩
  let M : Finset (Fin c × α) := (Finset.univ : Finset (Fin c × Fin k)).image (fun p => f (Sum.inl p))
  have hf_inl : ∀ (j : Fin c) (r : Fin k), (f (Sum.inl (j, r))).1 = j ∧
      (f (Sum.inl (j, r))).2 ∈ P ∧ adj j (f (Sum.inl (j, r))).2 := by
    intro j r
    have hm := hfmem (Sum.inl (j, r))
    simp only [t, Finset.mem_image, Finset.mem_filter] at hm
    rcases hm with ⟨z, ⟨hzP, hadj⟩, heq⟩
    rw [← heq]; exact ⟨rfl, hzP, hadj⟩
  have hf_inr : ∀ (z : P) (u : Fin (deg z.1 - (s + 1))),
      (f (Sum.inr ⟨z, u⟩)).2 = z.1 ∧ adj (f (Sum.inr ⟨z, u⟩)).1 z.1 := by
    intro z u
    have hm := hfmem (Sum.inr ⟨z, u⟩)
    simp only [t, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    rcases hm with ⟨j, hadj, heq⟩
    rw [← heq]; exact ⟨rfl, hadj⟩
  refine ⟨M, ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨⟨j, r⟩, _, rfl⟩
    have h := hf_inl j r
    exact ⟨h.2.1, h.1.symm ▸ h.2.2⟩
  · intro j
    have hbij : (P.filter (fun z => (j, z) ∈ M)).card = (Finset.univ : Finset (Fin k)).card := by
      symm
      apply Finset.card_bij (fun (r : Fin k) _ => (f (Sum.inl (j, r))).2)
      · intro r _
        have h := hf_inl j r
        refine Finset.mem_filter.mpr ⟨h.2.1, Finset.mem_image.mpr ⟨(j, r), Finset.mem_univ _, ?_⟩⟩
        exact Prod.ext h.1 rfl
      · intro r1 _ r2 _ heq
        have h1 := hf_inl j r1
        have h2 := hf_inl j r2
        have hf_eq : f (Sum.inl (j, r1)) = f (Sum.inl (j, r2)) :=
          Prod.ext (h1.1.trans h2.1.symm) heq
        exact Prod.mk.inj (Sum.inl.inj (hfinj hf_eq)) |>.2
      · intro z hz
        rcases Finset.mem_filter.mp hz with ⟨_, hM⟩
        rcases Finset.mem_image.mp hM with ⟨⟨j', r⟩, _, hfeq⟩
        have h := hf_inl j' r
        have hjj' : j' = j := h.1.symm.trans (congrArg Prod.fst hfeq)
        subst hjj'
        exact ⟨r, Finset.mem_univ r, congrArg Prod.snd hfeq⟩
    simpa using hbij
  · intro z hzP
    let A1 : Finset (Fin c) := Finset.univ.filter (fun j : Fin c => (j, z) ∈ M)
    let A2 : Finset (Fin c) := (Finset.univ : Finset (Fin (deg z - (s + 1)))).image
      (fun u => (f (Sum.inr ⟨⟨z, hzP⟩, u⟩)).1)
    have hsub1 : A1 ⊆ Finset.univ.filter (fun j : Fin c => adj j z) := by
      intro j hj
      have hM := (Finset.mem_filter.mp hj).2
      rcases Finset.mem_image.mp hM with ⟨⟨j', r⟩, _, hfeq⟩
      have h := hf_inl j' r
      have h1 : j' = j := h.1.symm.trans (congrArg Prod.fst hfeq)
      have h2 : (f (Sum.inl (j', r))).2 = z := congrArg Prod.snd hfeq
      subst h1; rw [h2] at h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j', h.2.2⟩
    have hsub2 : A2 ⊆ Finset.univ.filter (fun j : Fin c => adj j z) := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨u, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf_inr ⟨z, hzP⟩ u).2⟩
    have hdisj : Disjoint A1 A2 := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      have hM := (Finset.mem_filter.mp h1).2
      rcases Finset.mem_image.mp hM with ⟨⟨j', r⟩, _, hfeq1⟩
      rcases Finset.mem_image.mp h2 with ⟨u, _, hjeq⟩
      have hfeq2 : f (Sum.inr ⟨⟨z, hzP⟩, u⟩) = (j, z) :=
        Prod.ext hjeq (hf_inr ⟨z, hzP⟩ u).1
      have heq := hfinj (hfeq1.trans hfeq2.symm)
      exact Sum.inl_ne_inr heq
    have hA1_le : A1.card ≤ deg z := Finset.card_le_card hsub1
    have hA2_card : A2.card = deg z - (s + 1) := by
      have hinj : Function.Injective (fun u : Fin (deg z - (s + 1)) => (f (Sum.inr ⟨⟨z, hzP⟩, u⟩)).1) := by
        intro u1 u2 heq
        have hfeq : f (Sum.inr ⟨⟨z, hzP⟩, u1⟩) = f (Sum.inr ⟨⟨z, hzP⟩, u2⟩) :=
          Prod.ext heq ((hf_inr ⟨z, hzP⟩ u1).1.trans (hf_inr ⟨z, hzP⟩ u2).1.symm)
        have hsig := Sum.inr.inj (hfinj hfeq)
        exact eq_of_heq (Sigma.ext_iff.mp hsig).2
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hunion_le : (A1 ∪ A2).card ≤ deg z :=
      Finset.card_le_card (Finset.union_subset hsub1 hsub2)
    rw [Finset.card_union_of_disjoint hdisj, hA2_card] at hunion_le
    change A1.card ≤ s + 1
    omega

private lemma bool_diff_eq_iff (b1 b2 c1 c2 : Bool)
    (h : (b1.toNat : ℤ) - (b2.toNat : ℤ) = (c1.toNat : ℤ) - (c2.toNat : ℤ)) :
    (b1 ≠ c1) ↔ (b2 ≠ c2) := by
  cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> simp at h ⊢

private lemma bool_diff_ne_imp (b1 b2 c1 c2 : Bool)
    (h : (b1.toNat : ℤ) - (b2.toNat : ℤ) ≠ (c1.toNat : ℤ) - (c2.toNat : ℤ)) :
    b1 ≠ c1 ∨ b2 ≠ c2 := by
  cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> simp at h ⊢

private def bitFn {n : ℕ} (i : Fin n) (x : Finset (Fin n)) : Bool := decide (i ∈ x)
private def negFn {n : ℕ} (i : Fin n) (x : Finset (Fin n)) : Bool := !(bitFn i x)
private def sameFn {n : ℕ} (e : Fin n × Fin n) (x : Finset (Fin n)) : Bool :=
  bitFn e.1 x == bitFn e.2 x

private def rawSet {n : ℕ} (E : Finset (Fin n × Fin n)) : Finset (Finset (Fin n) → Bool) :=
  {fun _ => false, fun _ => true} ∪ Finset.univ.image bitFn ∪
    E.image sameFn ∪ E.image (fun e x => !(sameFn e x))

private def needSet {n : ℕ} (E : Finset (Fin n × Fin n)) : Finset (Finset (Fin n) → Bool) :=
  Finset.univ.image negFn ∪ E.image (fun e x => negFn e.1 x && negFn e.2 x) ∪
    E.image (fun e x => bitFn e.1 x && negFn e.2 x) ∪
    E.image (fun e x => negFn e.1 x && bitFn e.2 x)

private def compSet {n c : ℕ} (color : Fin n → Fin c) (j : Fin c) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => color i = j)

private def normSet {n c : ℕ} (color : Fin n → Fin c) (x : Finset (Fin n)) : Finset (Fin n) :=
  x.filter (fun i => ¬ compSet color (color i) ⊆ x)

private def deltaFn {n c : ℕ} (color : Fin n → Fin c) (f : Finset (Fin n) → Bool) (j : Fin c) : ℤ :=
  ((f (compSet color j)).toNat : ℤ) - ((f ∅).toNat : ℤ)

private def canonMassFn {n c : ℕ} (color : Fin n → Fin c) (w : Finset (Fin n) → ℕ)
    (z : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter (fun x : Finset (Fin n) => normSet color x = z)).sum w

private def comparablePred {n c : ℕ} (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c)
    (f g : Finset (Fin n) → Bool) : Prop :=
  f ∈ needSet E ∧ (g ∈ rawSet E ∨ (g ∈ needSet E ∧ f ≠ g)) ∧ deltaFn color f = deltaFn color g

private def distFn {n : ℕ} (M : Finset (Fin n) → ℕ) (f g : Finset (Fin n) → Bool) : ℕ :=
  (Finset.univ.filter (fun z : Finset (Fin n) => f z ≠ g z)).sum M

private def flipsFn {n c : ℕ} (color : Fin n → Fin c) (w : Finset (Fin n) → ℕ) (j : Fin c) : ℕ :=
  (Finset.univ.filter (fun u : Finset (Fin n) => Disjoint u (compSet color j))).sum
    (fun u => min (w u) (w (u ∪ compSet color j)))

private def flipsZFn {n c : ℕ} (color : Fin n → Fin c) (w : Finset (Fin n) → ℕ)
    (z : Finset (Fin n)) (j : Fin c) : ℕ :=
  (Finset.univ.filter (fun u : Finset (Fin n) =>
    normSet color u = z ∧ Disjoint u (compSet color j))).sum
    (fun u => min (w u) (w (u ∪ compSet color j)))

private lemma hedge_col_of_ax {n c : ℕ} (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c)
    (hcomp_ax : ∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
      ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z)) :
    ∀ e ∈ E, color e.1 = color e.2 := by
  intro e he
  have hc := (hcomp_ax (compSet color (color e.1))).mpr (fun i j hij => by simp [compSet, hij])
  have hm : e.1 ∈ compSet color (color e.1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  exact ((Finset.mem_filter.mp ((hc e he).mp hm)).2).symm

private lemma compSet_nonempty {n c : ℕ} (color : Fin n → Fin c)
    (hsurj : Function.Surjective color) (j : Fin c) : (compSet color j).Nonempty := by
  rcases hsurj j with ⟨i, hi⟩
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

private lemma compSet_disjoint {n c : ℕ} (color : Fin n → Fin c)
    {j1 j2 : Fin c} (hne : j1 ≠ j2) : Disjoint (compSet color j1) (compSet color j2) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact hne (h1.symm.trans h2)

private lemma normSet_union_comp {n c : ℕ} (color : Fin n → Fin c)
    (u : Finset (Fin n)) (j : Fin c) (hdisj : Disjoint u (compSet color j)) :
    normSet color (u ∪ compSet color j) = normSet color u := by
  ext i
  simp only [normSet, Finset.mem_filter, Finset.mem_union]
  by_cases hci : color i = j
  · subst hci
    have hic : i ∈ compSet color (color i) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
    have hnotu : i ∉ u := fun hu => Finset.disjoint_left.mp hdisj hu hic
    have hsub : compSet color (color i) ⊆ u ∪ compSet color (color i) := Finset.subset_union_right
    simp [hnotu, hsub]
  · have hnotc : i ∉ compSet color j := by simp [compSet, hci]
    have hsub_iff : compSet color (color i) ⊆ u ∪ compSet color j ↔ compSet color (color i) ⊆ u := by
      constructor
      · intro hsub i' hi'
        rcases Finset.mem_union.mp (hsub hi') with hu | hcj
        · exact hu
        · exact False.elim (Finset.disjoint_left.mp (compSet_disjoint color hci) hi' hcj)
      · exact fun h => h.trans Finset.subset_union_left
    simp only [hnotc, or_false, hsub_iff]

private lemma normSet_no_comp {n c : ℕ} (color : Fin n → Fin c)
    (hsurj : Function.Surjective color) (z : Finset (Fin n)) (j : Fin c)
    (hnz : normSet color z = z) : ¬ compSet color j ⊆ z := by
  intro hsub
  rcases compSet_nonempty color hsurj j with ⟨i, hi⟩
  have hci : color i = j := (Finset.mem_filter.mp hi).2
  have hiz : i ∈ z := hsub hi
  have hiz' : i ∈ normSet color z := hnz.symm ▸ hiz
  exact (Finset.mem_filter.mp hiz').2 (hci.symm ▸ hsub)

private lemma normSet_biUnion {n c : ℕ} (color : Fin n → Fin c)
    (z : Finset (Fin n)) (S : Finset (Fin c))
    (hdisj : ∀ j ∈ S, Disjoint z (compSet color j)) :
    normSet color (z ∪ S.biUnion (compSet color)) = normSet color z := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.biUnion_empty, Finset.union_empty]
  | insert a S ha ih =>
    rw [Finset.biUnion_insert]
    have hrew : z ∪ (compSet color a ∪ S.biUnion (compSet color)) =
        (z ∪ S.biUnion (compSet color)) ∪ compSet color a := by
      ext i; simp only [Finset.mem_union]; tauto
    rw [hrew]
    have hda : Disjoint (z ∪ S.biUnion (compSet color)) (compSet color a) := by
      rw [Finset.disjoint_union_left]
      refine ⟨hdisj a (Finset.mem_insert_self a S), ?_⟩
      rw [Finset.disjoint_biUnion_left]
      intro j hj
      exact compSet_disjoint color (fun heq => ha (heq ▸ hj))
    rw [normSet_union_comp color _ a hda]
    exact ih (fun j hj => hdisj j (Finset.mem_insert_of_mem hj))

private lemma x_decomp {n c : ℕ} (color : Fin n → Fin c) (x : Finset (Fin n)) :
    let S := Finset.univ.filter (fun j : Fin c => compSet color j ⊆ x)
    (∀ j ∈ S, Disjoint (normSet color x) (compSet color j)) ∧
      x = normSet color x ∪ S.biUnion (compSet color) := by
  dsimp only
  constructor
  · intro j hj
    have hsub : compSet color j ⊆ x := (Finset.mem_filter.mp hj).2
    rw [Finset.disjoint_left]
    intro i hi hcj
    have hci : color i = j := (Finset.mem_filter.mp hcj).2
    exact (Finset.mem_filter.mp hi).2 (hci.symm ▸ hsub)
  · ext i
    simp only [normSet, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    constructor
    · intro hi
      by_cases hsub : compSet color (color i) ⊆ x
      · right; exact ⟨color i, hsub, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
      · left; exact ⟨hi, hsub⟩
    · rintro (⟨hi, _⟩ | ⟨j, hsub, hij⟩)
      · exact hi
      · exact hsub hij

private lemma biUnion_comp_iff {n c : ℕ} (color : Fin n → Fin c)
    (hsurj : Function.Surjective color) (z : Finset (Fin n)) (hnz : normSet color z = z)
    (S : Finset (Fin c)) (hdisj : ∀ j ∈ S, Disjoint z (compSet color j)) :
    Finset.univ.filter (fun j : Fin c => compSet color j ⊆ z ∪ S.biUnion (compSet color)) = S := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hsub
    by_contra hjS
    have hsub_z : compSet color j ⊆ z := by
      intro i hi
      rcases Finset.mem_union.mp (hsub hi) with hz | hbi
      · exact hz
      · rcases Finset.mem_biUnion.mp hbi with ⟨j', hj', hij'⟩
        exact False.elim (Finset.disjoint_left.mp (compSet_disjoint color (fun h => hjS (by rw [h]; exact hj'))) hi hij')
    exact normSet_no_comp color hsurj z j hnz hsub_z
  · intro hjS
    exact (Finset.subset_biUnion_of_mem (compSet color) hjS).trans Finset.subset_union_right

private lemma add_delta_eq {n c : ℕ} (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c)
    (hedge_col : ∀ e ∈ E, color e.1 = color e.2)
    (f : Finset (Fin n) → Bool) (hf : f ∈ rawSet E ∨ f ∈ needSet E)
    (u : Finset (Fin n)) (j : Fin c) (hdisj : Disjoint u (compSet color j)) :
    ((f (u ∪ compSet color j)).toNat : ℤ) - ((f u).toNat : ℤ) = deltaFn color f j := by
  have hbit_u : ∀ i : Fin n, bitFn i (u ∪ compSet color j) = if color i = j then true else bitFn i u := by
    intro i
    by_cases hci : color i = j
    · have hic : i ∈ compSet color j := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩
      simp [bitFn, hci, Finset.mem_union, hic]
    · have hnotc : i ∉ compSet color j := by simp [compSet, hci]
      simp [bitFn, hci, Finset.mem_union, hnotc]
  have hbit_u0 : ∀ i : Fin n, color i = j → bitFn i u = false := by
    intro i hci
    have hic : i ∈ compSet color j := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩
    have hnotu : i ∉ u := fun hu => Finset.disjoint_left.mp hdisj hu hic
    simp [bitFn, hnotu]
  have hbit_cj : ∀ i : Fin n, bitFn i (compSet color j) = decide (color i = j) := by
    intro i
    simp only [bitFn, compSet, Finset.mem_filter, Finset.mem_univ, true_and]
  have hbit_emp : ∀ i : Fin n, bitFn i ∅ = false := by
    intro i; simp [bitFn]
  rcases hf with hraw | hneed
  · simp only [rawSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hraw
    rcases hraw with (((rfl | rfl) | ⟨i, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
    · simp [deltaFn]
    · simp [deltaFn]
    · simp only [deltaFn, hbit_u, hbit_cj, hbit_emp]
      by_cases hci : color i = j
      · simp [hci, hbit_u0 i hci]
      · simp [hci]
    · have hcol := hedge_col e he
      simp only [deltaFn, sameFn, hbit_u, hbit_cj, hbit_emp, hcol]
      by_cases hci : color e.2 = j
      · have h1 := hbit_u0 e.1 (hcol.trans hci)
        have h2 := hbit_u0 e.2 hci
        simp [hci, h1, h2]
      · simp [hci]
    · have hcol := hedge_col e he
      simp only [deltaFn, sameFn, hbit_u, hbit_cj, hbit_emp, hcol]
      by_cases hci : color e.2 = j
      · have h1 := hbit_u0 e.1 (hcol.trans hci)
        have h2 := hbit_u0 e.2 hci
        simp [hci, h1, h2]
      · simp [hci]
  · simp only [needSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hneed
    rcases hneed with ((⟨i, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
    · simp only [deltaFn, negFn, hbit_u, hbit_cj, hbit_emp]
      by_cases hci : color i = j
      · simp [hci, hbit_u0 i hci]
      · simp [hci]
    · have hcol := hedge_col e he
      simp only [deltaFn, negFn, hbit_u, hbit_cj, hbit_emp, hcol]
      by_cases hci : color e.2 = j
      · have h1 := hbit_u0 e.1 (hcol.trans hci)
        have h2 := hbit_u0 e.2 hci
        simp [hci, h1, h2]
      · simp [hci]
    · have hcol := hedge_col e he
      simp only [deltaFn, negFn, hbit_u, hbit_cj, hbit_emp, hcol]
      by_cases hci : color e.2 = j
      · have h1 := hbit_u0 e.1 (hcol.trans hci)
        have h2 := hbit_u0 e.2 hci
        simp [hci, h1, h2]
      · simp [hci]
    · have hcol := hedge_col e he
      simp only [deltaFn, negFn, hbit_u, hbit_cj, hbit_emp, hcol]
      by_cases hci : color e.2 = j
      · have h1 := hbit_u0 e.1 (hcol.trans hci)
        have h2 := hbit_u0 e.2 hci
        simp [hci, h1, h2]
      · simp [hci]

private lemma comp_inv {n c : ℕ} (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c)
    (hedge_col : ∀ e ∈ E, color e.1 = color e.2)
    (f g : Finset (Fin n) → Bool) (hcmp : comparablePred E color f g) (x : Finset (Fin n)) :
    (f x ≠ g x) ↔ (f (normSet color x) ≠ g (normSet color x)) := by
  rcases hcmp with ⟨hf, hg, hdel⟩
  have hf' : f ∈ rawSet E ∨ f ∈ needSet E := Or.inr hf
  have hg' : g ∈ rawSet E ∨ g ∈ needSet E := hg.elim Or.inl (fun h => Or.inr h.1)
  have hstep : ∀ (z : Finset (Fin n)) (S : Finset (Fin c)),
      (∀ j ∈ S, Disjoint z (compSet color j)) →
      ((f (z ∪ S.biUnion (compSet color)) ≠ g (z ∪ S.biUnion (compSet color))) ↔ (f z ≠ g z)) := by
    intro z S
    induction S using Finset.induction_on with
    | empty => intro _; rw [Finset.biUnion_empty, Finset.union_empty]
    | insert a S ha ih =>
      intro hdisj
      rw [Finset.biUnion_insert]
      have hrew : z ∪ (compSet color a ∪ S.biUnion (compSet color)) =
          (z ∪ S.biUnion (compSet color)) ∪ compSet color a := by
        ext i; simp only [Finset.mem_union]; tauto
      rw [hrew]
      have hda : Disjoint (z ∪ S.biUnion (compSet color)) (compSet color a) := by
        rw [Finset.disjoint_union_left]
        refine ⟨hdisj a (Finset.mem_insert_self a S), ?_⟩
        rw [Finset.disjoint_biUnion_left]
        intro j hj
        exact compSet_disjoint color (fun heq => ha (heq ▸ hj))
      have hd1 := add_delta_eq E color hedge_col f hf' (z ∪ S.biUnion (compSet color)) a hda
      have hd2 := add_delta_eq E color hedge_col g hg' (z ∪ S.biUnion (compSet color)) a hda
      have hdeq := congrFun hdel a
      have heq_int : ((f ((z ∪ S.biUnion (compSet color)) ∪ compSet color a)).toNat : ℤ) -
            ((f (z ∪ S.biUnion (compSet color))).toNat : ℤ) =
          ((g ((z ∪ S.biUnion (compSet color)) ∪ compSet color a)).toNat : ℤ) -
            ((g (z ∪ S.biUnion (compSet color))).toNat : ℤ) := by
        rw [hd1, hd2, hdeq]
      exact (bool_diff_eq_iff _ _ _ _ heq_int).trans
        (ih (fun j hj => hdisj j (Finset.mem_insert_of_mem hj)))
  rcases x_decomp color x with ⟨hd, hx⟩
  conv_lhs => rw [hx]
  exact hstep (normSet color x) _ hd

private lemma dist_comp_eq {n c : ℕ} (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c)
    (hedge_col : ∀ e ∈ E, color e.1 = color e.2)
    (w M : Finset (Fin n) → ℕ) (hcm : canonMassFn color w = M)
    (f g : Finset (Fin n) → Bool) (hcmp : comparablePred E color f g) :
    distFn w f g = distFn M f g := by
  have h1 : distFn w f g = ∑ z : Finset (Fin n),
      ((Finset.univ.filter (fun x : Finset (Fin n) => f x ≠ g x)).filter
        (fun x => normSet color x = z)).sum w := by
    dsimp only [distFn]
    rw [← Finset.sum_fiberwise_of_maps_to (g := normSet color) (fun _ _ => Finset.mem_univ _)]
  have h2 : distFn M f g = ∑ z : Finset (Fin n), if f z ≠ g z then M z else 0 := by
    dsimp only [distFn]
    rw [Finset.sum_filter]
  rw [h1, h2]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hfg : f z ≠ g z
  · rw [if_pos hfg, ← hcm]
    dsimp only [canonMassFn]
    congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact And.right
    · intro hnx; exact ⟨(comp_inv E color hedge_col f g hcmp x).mpr (hnx.symm ▸ hfg), hnx⟩
  · rw [if_neg hfg]
    apply Finset.sum_eq_zero
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact False.elim (hfg (hx.2 ▸ (comp_inv E color hedge_col f g hcmp x).mp hx.1))

private lemma flips_le_dist_of_delta_ne {n c : ℕ} (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c)
    (hedge_col : ∀ e ∈ E, color e.1 = color e.2)
    (w : Finset (Fin n) → ℕ) (f g : Finset (Fin n) → Bool)
    (hf : f ∈ rawSet E ∨ f ∈ needSet E) (hg : g ∈ rawSet E ∨ g ∈ needSet E)
    (hne : deltaFn color f ≠ deltaFn color g) :
    ∃ j : Fin c, flipsFn color w j ≤ distFn w f g := by
  have hex : ∃ j : Fin c, deltaFn color f j ≠ deltaFn color g j := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  rcases hex with ⟨j, hj⟩
  refine ⟨j, ?_⟩
  let L := Finset.univ.filter (fun u : Finset (Fin n) => Disjoint u (compSet color j))
  let pick (u : Finset (Fin n)) : Finset (Fin n) := if f u ≠ g u then u else u ∪ compSet color j
  have hpick_mem : ∀ u ∈ L, pick u ∈ Finset.univ.filter (fun x : Finset (Fin n) => f x ≠ g x) := by
    intro u hu
    have hdisj : Disjoint u (compSet color j) := (Finset.mem_filter.mp hu).2
    have hd1 := add_delta_eq E color hedge_col f hf u j hdisj
    have hd2 := add_delta_eq E color hedge_col g hg u j hdisj
    have hne_int : ((f (u ∪ compSet color j)).toNat : ℤ) - ((f u).toNat : ℤ) ≠
        ((g (u ∪ compSet color j)).toNat : ℤ) - ((g u).toNat : ℤ) := by
      rw [hd1, hd2]; exact hj
    have hor := bool_diff_ne_imp _ _ _ _ hne_int
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pick]
    split_ifs with h1
    · exact h1
    · exact hor.resolve_right h1
  have hpick_rec : ∀ u ∈ L, pick u \ compSet color j = u := by
    intro u hu
    have hdisj : Disjoint u (compSet color j) := (Finset.mem_filter.mp hu).2
    dsimp only [pick]
    split_ifs
    · exact Finset.sdiff_eq_self_of_disjoint hdisj
    · exact Finset.union_sdiff_cancel_right hdisj
  have hpick_inj : Set.InjOn pick L := by
    intro u1 hu1 u2 hu2 heq
    exact (hpick_rec u1 hu1).symm.trans ((congrArg (fun x => x \ compSet color j) heq).trans (hpick_rec u2 hu2))
  calc flipsFn color w j = L.sum (fun u => min (w u) (w (u ∪ compSet color j))) := rfl
    _ ≤ L.sum (fun u => w (pick u)) := Finset.sum_le_sum fun u _ => by
          dsimp only [pick]; split_ifs
          · exact min_le_left _ _
          · exact min_le_right _ _
    _ = (L.image pick).sum w := (Finset.sum_image hpick_inj).symm
    _ ≤ distFn w f g := Finset.sum_le_sum_of_subset (by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
          exact hpick_mem u hu)

private lemma flipsZ_sum_le_bound {n c s : ℕ} (color : Fin n → Fin c)
    (hsurj : Function.Surjective color) (w : Finset (Fin n) → ℕ) (z : Finset (Fin n))
    (hFz_sum : canonMassFn color w z = 2 * 2 ^ s) :
    (∑ j : Fin c, flipsZFn color w z j) ≤ (s + 1) * 2 ^ s := by
  let Fz := Finset.univ.filter (fun x : Finset (Fin n) => normSet color x = z)
  let toVec (x : Finset (Fin n)) (t : ℕ) : Fin (c + (s + 1)) → Bool := fun idx =>
    if h1 : idx.val < c then decide (compSet color ⟨idx.val, h1⟩ ⊆ x)
    else t.testBit (idx.val - c)
  let A : Finset (Fin (c + (s + 1)) → Bool) :=
    Fz.biUnion (fun x => (Finset.range (w x)).image (fun t => toVec x t))
  have htoVec_inj : ∀ x1 ∈ Fz, ∀ t1 < w x1, ∀ x2 ∈ Fz, ∀ t2 < w x2,
      toVec x1 t1 = toVec x2 t2 → x1 = x2 ∧ t1 = t2 := by
    intro x1 hx1 t1 ht1 x2 hx2 t2 ht2 heq
    have hx1z : normSet color x1 = z := (Finset.mem_filter.mp hx1).2
    have hx2z : normSet color x2 = z := (Finset.mem_filter.mp hx2).2
    have hS_eq : Finset.univ.filter (fun j : Fin c => compSet color j ⊆ x1) =
        Finset.univ.filter (fun j : Fin c => compSet color j ⊆ x2) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h := congrFun heq ⟨j.val, by omega⟩
      simp only [toVec, j.isLt, ↓reduceDIte] at h
      exact decide_eq_decide.mp h
    have hx_eq : x1 = x2 := by
      rw [(x_decomp color x1).2, (x_decomp color x2).2, hx1z, hx2z, hS_eq]
    have hw1 : w x1 ≤ 2 ^ (s + 1) := by
      have hle : w x1 ≤ Fz.sum w := Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) hx1
      have hpow : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; ring
      change Fz.sum w = 2 * 2 ^ s at hFz_sum
      omega
    have hw2 : w x2 ≤ 2 ^ (s + 1) := by
      have hle : w x2 ≤ Fz.sum w := Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) hx2
      have hpow : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; ring
      change Fz.sum w = 2 * 2 ^ s at hFz_sum
      omega
    have ht_eq : t1 = t2 := by
      apply Nat.eq_of_testBit_eq
      intro b
      by_cases hb : b < s + 1
      · have h := congrFun heq ⟨c + b, by omega⟩
        have hnc : ¬ (c + b < c) := by omega
        have hsub : c + b - c = b := by omega
        simpa [toVec, hnc, hsub] using h
      · have h1 : t1 < 2 ^ b := lt_of_lt_of_le (lt_of_lt_of_le ht1 hw1)
          (Nat.pow_le_pow_right (by omega) (by omega))
        have h2 : t2 < 2 ^ b := lt_of_lt_of_le (lt_of_lt_of_le ht2 hw2)
          (Nat.pow_le_pow_right (by omega) (by omega))
        rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
    exact ⟨hx_eq, ht_eq⟩
  have hA_card : A.card = 2 ^ (s + 1) := by
    have hdisj : Set.PairwiseDisjoint (↑Fz : Set (Finset (Fin n)))
        (fun x => (Finset.range (w x)).image (fun t => toVec x t)) := by
      intro x1 hx1 x2 hx2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rcases Finset.mem_image.mp hv1 with ⟨t1, ht1, rfl⟩
      rcases Finset.mem_image.mp hv2 with ⟨t2, ht2, heq⟩
      exact hne (htoVec_inj x1 hx1 t1 (Finset.mem_range.mp ht1) x2 hx2 t2
        (Finset.mem_range.mp ht2) heq.symm).1
    rw [Finset.card_biUnion hdisj]
    have hterm : ∀ x ∈ Fz, ((Finset.range (w x)).image (fun t => toVec x t)).card = w x := by
      intro x hx
      rw [Finset.card_image_of_injOn (fun t1 ht1 t2 ht2 heq =>
        (htoVec_inj x hx t1 (Finset.mem_range.mp ht1) x hx t2 (Finset.mem_range.mp ht2) heq).2),
        Finset.card_range]
    rw [Finset.sum_congr rfl hterm]
    change Fz.sum w = 2 * 2 ^ s at hFz_sum
    rw [hFz_sum, pow_succ]; ring
  let emb : Fin c → Fin (c + (s + 1)) := fun j => ⟨j.val, Nat.lt_add_right (s + 1) j.isLt⟩
  have hdir : ∀ j : Fin c,
      flipsZFn color w z j ≤ (A.filter (fun v => v (emb j) = false ∧
        Function.update v (emb j) true ∈ A)).card := by
    intro j
    let Lz := Finset.univ.filter (fun u : Finset (Fin n) =>
      normSet color u = z ∧ Disjoint u (compSet color j))
    let Pairs : Finset (Σ u : Finset (Fin n), Fin (min (w u) (w (u ∪ compSet color j)))) :=
      Lz.sigma (fun _ => Finset.univ)
    have hPcard : Pairs.card = flipsZFn color w z j := by
      simp [Pairs, flipsZFn, Lz]
    rw [← hPcard]
    have hmaps : ∀ p ∈ Pairs, toVec p.1 p.2.val ∈
        A.filter (fun v => v (emb j) = false ∧
          Function.update v (emb j) true ∈ A) := by
      intro ⟨u, t⟩ hp
      have huLz : u ∈ Lz := (Finset.mem_sigma.mp hp).1
      rcases (Finset.mem_filter.mp huLz).2 with ⟨hnu, hdu⟩
      have ht1 : t.val < w u := lt_of_lt_of_le t.isLt (min_le_left _ _)
      have ht2 : t.val < w (u ∪ compSet color j) := lt_of_lt_of_le t.isLt (min_le_right _ _)
      have huFz : u ∈ Fz := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hnu⟩
      have hu'Fz : u ∪ compSet color j ∈ Fz :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (normSet_union_comp color u j hdu).trans hnu⟩
      have hnot_sub : ¬ compSet color j ⊆ u := by
        intro hsub; rcases compSet_nonempty color hsurj j with ⟨i, hi⟩
        exact Finset.disjoint_left.mp hdu (hsub hi) hi
      have hupd : Function.update (toVec u t.val) (emb j) true =
          toVec (u ∪ compSet color j) t.val := by
        funext idx
        by_cases h1 : idx.val < c
        · by_cases hij : idx.val = j.val
          · have hidx : idx = emb j := Fin.ext hij
            rw [hidx]
            simp only [Function.update_self, toVec, emb, j.isLt, ↓reduceDIte]
            exact (decide_eq_true_iff.mpr Finset.subset_union_right).symm
          · have hne : idx ≠ emb j := fun h => hij (congrArg Fin.val h)
            have hjne : (⟨idx.val, h1⟩ : Fin c) ≠ j := fun h => hij (congrArg Fin.val h)
            simp only [Function.update, hne, toVec, h1, ↓reduceDIte]
            congr 1; apply propext
            constructor
            · exact fun h => h.trans Finset.subset_union_left
            · intro h i hi
              rcases Finset.mem_union.mp (h hi) with hu | hcj
              · exact hu
              · exact False.elim (Finset.disjoint_left.mp (compSet_disjoint color hjne) hi hcj)
        · have hne : idx ≠ emb j := fun h => by
            have hv : idx.val = j.val := congrArg Fin.val h
            have hj : j.val < c := j.isLt
            omega
          simp [Function.update, hne, toVec, h1]
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨u, huFz,
          Finset.mem_image.mpr ⟨t.val, Finset.mem_range.mpr ht1, rfl⟩⟩, ?_, ?_⟩
      · simp only [toVec, emb, j.isLt, ↓reduceDIte, decide_eq_false_iff_not]; exact hnot_sub
      · rw [hupd]
        exact Finset.mem_biUnion.mpr ⟨u ∪ compSet color j, hu'Fz,
          Finset.mem_image.mpr ⟨t.val, Finset.mem_range.mpr ht2, rfl⟩⟩
    have hinj : Set.InjOn
        (fun p : Σ u : Finset (Fin n), Fin (min (w u) (w (u ∪ compSet color j))) => toVec p.1 p.2.val)
        Pairs := by
      intro ⟨u1, t1⟩ hp1 ⟨u2, t2⟩ hp2 heq
      have hu1 : u1 ∈ Fz :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_sigma.mp hp1).1).2.1⟩
      have hu2 : u2 ∈ Fz :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_sigma.mp hp2).1).2.1⟩
      have ht1 : t1.val < w u1 := lt_of_lt_of_le t1.isLt (min_le_left _ _)
      have ht2 : t2.val < w u2 := lt_of_lt_of_le t2.isLt (min_le_left _ _)
      rcases htoVec_inj u1 hu1 t1.val ht1 u2 hu2 t2.val ht2 heq with ⟨rfl, ht⟩
      exact Sigma.ext rfl (heq_of_eq (Fin.ext ht))
    calc Pairs.card = (Pairs.image (fun p => toVec p.1 p.2.val)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ _ := Finset.card_le_card (fun v hv => by
          rcases Finset.mem_image.mp hv with ⟨p, hp, rfl⟩; exact hmaps p hp)
  have hsum_edges : (∑ j : Fin c, flipsZFn color w z j) ≤ cubeEdges A := by
    unfold cubeEdges
    have hsub : (Finset.univ : Finset (Fin c)).image emb ⊆ Finset.univ := Finset.subset_univ _
    have hstep1 : (∑ j : Fin c, flipsZFn color w z j) ≤
        ∑ j : Fin c, (A.filter (fun v => v (emb j) = false ∧
          Function.update v (emb j) true ∈ A)).card :=
      Finset.sum_le_sum (fun j _ => hdir j)
    have hstep2 : (∑ j : Fin c, (A.filter (fun v => v (emb j) = false ∧
          Function.update v (emb j) true ∈ A)).card) =
        ∑ idx ∈ (Finset.univ : Finset (Fin c)).image emb,
          (A.filter (fun v => v idx = false ∧ Function.update v idx true ∈ A)).card := by
      rw [Finset.sum_image (g := emb) (fun j1 _ j2 _ h => Fin.ext (congrArg (Fin.val : Fin (c + (s + 1)) → ℕ) h))]
    exact le_trans hstep1 (hstep2 ▸ Finset.sum_le_sum_of_subset hsub)
  exact le_trans hsum_edges (cubeEdges_pow_bound A hA_card)

private lemma main_forward (n c : ℕ) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c)
    (hsurj : Function.Surjective color)
    (hcomp_ax : ∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
      ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z))
    (s k : ℕ) (P : Finset (Finset (Fin n))) :
    let H : ℕ := 2 ^ s
    let M := fun z : Finset (Fin n) => if z ∈ P then 2 * H else 0
    (∃ w : Finset (Fin n) → ℕ, canonMassFn color w = M ∧
      (∀ j : Fin c, k * H ≤ flipsFn color w j) ∧
      (∀ f ∈ needSet E, ∀ g ∈ needSet E, f ≠ g → k * H ≤ distFn w f g) ∧
      (∀ f ∈ needSet E, ∀ g ∈ rawSet E, k * H ≤ distFn w f g)) →
    (∀ f g, comparablePred E color f g → k * H ≤ distFn M f g) ∧
    ∀ T : Finset (Fin c), k * T.card ≤
      P.sum (fun z => min (s + 1) ((T.filter (fun j => Disjoint z (compSet color j))).card)) := by
  intro H M
  rintro ⟨w, hcm, hfl, hnn, hnr⟩
  have hedge_col := hedge_col_of_ax E color hcomp_ax
  refine ⟨?_, ?_⟩
  · intro f g hcmp
    rw [← dist_comp_eq E color hedge_col w M hcm f g hcmp]
    rcases hcmp with ⟨hf, hgr | ⟨hgn, hne⟩, _⟩
    · exact hnr f hf g hgr
    · exact hnn f hf g hgn hne
  · intro T
    have hfl_split : ∀ j : Fin c, flipsFn color w j = P.sum (fun z => flipsZFn color w z j) := by
      intro j
      have hall : flipsFn color w j = ∑ z : Finset (Fin n), flipsZFn color w z j := by
        dsimp only [flipsFn, flipsZFn]
        rw [← Finset.sum_fiberwise_of_maps_to (g := normSet color) (fun _ _ => Finset.mem_univ _)]
        apply Finset.sum_congr rfl; intro z _
        congr 1; ext u; simp [and_comm]
      rw [hall]
      have hzero : ∀ z : Finset (Fin n), z ∉ P → flipsZFn color w z j = 0 := by
        intro z hzP
        have hcmz : canonMassFn color w z = 0 := by rw [hcm]; simp [M, hzP]
        apply Finset.sum_eq_zero
        intro u hu
        have hnu : normSet color u = z := (Finset.mem_filter.mp hu).2.1
        have hwu0 : w u = 0 := by
          have hle : w u ≤ canonMassFn color w z :=
            Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hnu⟩)
          omega
        simp [hwu0]
      rw [← Finset.sum_subset (Finset.subset_univ P) (fun z _ hzP => hzero z hzP)]
    have hflZ_zero : ∀ z ∈ P, ∀ j : Fin c, ¬ Disjoint z (compSet color j) → flipsZFn color w z j = 0 := by
      intro z _ j hnd
      apply Finset.sum_eq_zero
      intro u hu
      rcases (Finset.mem_filter.mp hu).2 with ⟨rfl, hdu⟩
      exact False.elim (hnd (Disjoint.mono_left (Finset.filter_subset _ u) hdu))
    have hflZ_le_H : ∀ z ∈ P, ∀ j : Fin c, flipsZFn color w z j ≤ H := by
      intro z hzP j
      let Lz := Finset.univ.filter (fun u : Finset (Fin n) =>
        normSet color u = z ∧ Disjoint u (compSet color j))
      let Fz := Finset.univ.filter (fun x : Finset (Fin n) => normSet color x = z)
      have h2le : 2 * flipsZFn color w z j ≤ Fz.sum w := by
        have hsub1 : Lz ⊆ Fz := fun u hu =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2.1⟩
        have hsub2 : Lz.image (fun u => u ∪ compSet color j) ⊆ Fz := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
          rcases (Finset.mem_filter.mp hu).2 with ⟨hnu, hdu⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (normSet_union_comp color u j hdu).trans hnu⟩
        have hdisj : Disjoint Lz (Lz.image (fun u => u ∪ compSet color j)) := by
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          rcases Finset.mem_image.mp hu2 with ⟨u', _, rfl⟩
          have hdu := (Finset.mem_filter.mp hu1).2.2
          rcases compSet_nonempty color hsurj j with ⟨i, hi⟩
          exact Finset.disjoint_left.mp hdu (Finset.mem_union_right u' hi) hi
        have hinj : Set.InjOn (fun u => u ∪ compSet color j) Lz := by
          intro u1 hu1 u2 hu2 heq
          have h1 := Finset.union_sdiff_cancel_right (Finset.mem_filter.mp hu1).2.2
          have h2 := Finset.union_sdiff_cancel_right (Finset.mem_filter.mp hu2).2.2
          exact h1.symm.trans ((congrArg (fun x => x \ compSet color j) heq).trans h2)
        have hsum_add : Lz.sum w + (Lz.image (fun u => u ∪ compSet color j)).sum w ≤ Fz.sum w := by
          rw [← Finset.sum_union hdisj]
          exact Finset.sum_le_sum_of_subset (Finset.union_subset hsub1 hsub2)
        rw [Finset.sum_image hinj] at hsum_add
        have hmin2 : 2 * flipsZFn color w z j ≤ Lz.sum w + Lz.sum (fun u => w (u ∪ compSet color j)) := by
          dsimp only [flipsZFn]
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun u _ => by omega
        exact le_trans hmin2 hsum_add
      have hFz_sum : Fz.sum w = 2 * H := by
        change canonMassFn color w z = 2 * H
        rw [hcm]; simp [M, hzP]
      omega
    have hT_z : ∀ z ∈ P, (∑ j ∈ T, flipsZFn color w z j) ≤
        min (s + 1) ((T.filter (fun j => Disjoint z (compSet color j))).card) * H := by
      intro z hzP
      have hFz_sum : canonMassFn color w z = 2 * 2 ^ s := by
        rw [hcm]; simp [M, H, hzP]
      have hle1 : (∑ j ∈ T, flipsZFn color w z j) ≤ (s + 1) * H :=
        le_trans (Finset.sum_le_sum_of_subset (Finset.subset_univ T))
          (flipsZ_sum_le_bound color hsurj w z hFz_sum)
      have hle2 : (∑ j ∈ T, flipsZFn color w z j) ≤
          (T.filter (fun j => Disjoint z (compSet color j))).card * H := by
        have hfilt : (∑ j ∈ T, flipsZFn color w z j) =
            ∑ j ∈ T.filter (fun j => Disjoint z (compSet color j)), flipsZFn color w z j := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ T)
          intro j hjT hnot
          exact hflZ_zero z hzP j (fun hd => hnot (Finset.mem_filter.mpr ⟨hjT, hd⟩))
        rw [hfilt]
        calc _ ≤ ∑ _j ∈ T.filter (fun j => Disjoint z (compSet color j)), H :=
              Finset.sum_le_sum (fun j _ => hflZ_le_H z hzP j)
          _ = _ := by simp
      rcases le_total (s + 1) ((T.filter (fun j => Disjoint z (compSet color j))).card) with h | h
      · rw [min_eq_left h]; exact hle1
      · rw [min_eq_right h]; exact hle2
    have htot : k * H * T.card ≤
        (P.sum (fun z => min (s + 1) ((T.filter (fun j => Disjoint z (compSet color j))).card))) * H := by
      calc k * H * T.card = ∑ _j ∈ T, (k * H) := by simp [Nat.mul_comm]
        _ ≤ ∑ j ∈ T, flipsFn color w j := Finset.sum_le_sum (fun j _ => hfl j)
        _ = ∑ j ∈ T, ∑ z ∈ P, flipsZFn color w z j := Finset.sum_congr rfl (fun j _ => hfl_split j)
        _ = ∑ z ∈ P, ∑ j ∈ T, flipsZFn color w z j := Finset.sum_comm
        _ ≤ ∑ z ∈ P, min (s + 1) ((T.filter (fun j => Disjoint z (compSet color j))).card) * H :=
              Finset.sum_le_sum (fun z hz => hT_z z hz)
        _ = _ := (Finset.sum_mul _ _ _).symm
    have hHpos : 0 < H := Nat.two_pow_pos s
    have hrew : k * T.card * H = k * H * T.card := by ring
    rw [← hrew] at htot
    exact Nat.le_of_mul_le_mul_right htot hHpos

private lemma main_backward (n c : ℕ) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c)
    (hsurj : Function.Surjective color)
    (hcomp_ax : ∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
      ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z))
    (s k : ℕ) (P : Finset (Finset (Fin n)))
    (hP : ∀ z ∈ P, normSet color z = z) :
    let H : ℕ := 2 ^ s
    let M := fun z : Finset (Fin n) => if z ∈ P then 2 * H else 0
    ((∀ f g, comparablePred E color f g → k * H ≤ distFn M f g) ∧
      ∀ T : Finset (Fin c), k * T.card ≤
        P.sum (fun z => min (s + 1) ((T.filter (fun j => Disjoint z (compSet color j))).card))) →
    ∃ w : Finset (Fin n) → ℕ, canonMassFn color w = M ∧
      (∀ j : Fin c, k * H ≤ flipsFn color w j) ∧
      (∀ f ∈ needSet E, ∀ g ∈ needSet E, f ≠ g → k * H ≤ distFn w f g) ∧
      (∀ f ∈ needSet E, ∀ g ∈ rawSet E, k * H ≤ distFn w f g) := by
  intro H M
  rintro ⟨hcmp_dist, hhall⟩
  have hedge_col := hedge_col_of_ax E color hcomp_ax
  rcases bmatching_of_hall P (fun j z => Disjoint z (compSet color j)) hhall with
    ⟨BM, hBM_sub, hBM_degL, hBM_degR⟩
  let J (z : Finset (Fin n)) : Finset (Fin c) := Finset.univ.filter (fun j : Fin c => (j, z) ∈ BM)
  let w : Finset (Fin n) → ℕ := fun x =>
    let z := normSet color x
    let S := Finset.univ.filter (fun j : Fin c => compSet color j ⊆ x)
    if z ∈ P ∧ S ⊆ J z then 2 ^ (s + 1 - (J z).card) else 0
  have hJz_le : ∀ z ∈ P, (J z).card ≤ s + 1 := fun z hz => hBM_degR z hz
  have hJz_disj : ∀ z ∈ P, ∀ j ∈ J z, Disjoint z (compSet color j) := fun z _ j hj =>
    (hBM_sub (j, z) (Finset.mem_filter.mp hj).2).2
  have hcm : canonMassFn color w = M := by
    funext z
    dsimp only [canonMassFn, M]
    by_cases hzP : z ∈ P
    · rw [if_pos hzP]
      have hnz : normSet color z = z := hP z hzP
      let Fz := Finset.univ.filter (fun x : Finset (Fin n) => normSet color x = z)
      let FzGood := Fz.filter (fun x : Finset (Fin n) =>
        Finset.univ.filter (fun j : Fin c => compSet color j ⊆ x) ⊆ J z)
      have hsum_good : Fz.sum w = FzGood.sum (fun _ => 2 ^ (s + 1 - (J z).card)) := by
        have h1 : Fz.sum w = FzGood.sum w := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ Fz)
          intro x hx hnot
          have hnx : normSet color x = z := (Finset.mem_filter.mp hx).2
          have hnsub : ¬ Finset.univ.filter (fun j : Fin c => compSet color j ⊆ x) ⊆ J z :=
            fun h => hnot (Finset.mem_filter.mpr ⟨hx, h⟩)
          simp [w, hnx, hnsub]
        rw [h1]
        apply Finset.sum_congr rfl
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxF, hsub⟩
        have hnx : normSet color x = z := (Finset.mem_filter.mp hxF).2
        simp [w, hnx, hzP, hsub]
      have hcard_good : FzGood.card = (J z).powerset.card := by
        symm
        apply Finset.card_bij (fun (S : Finset (Fin c)) _ => z ∪ S.biUnion (compSet color))
        · intro S hS
          have hSJ : S ⊆ J z := Finset.mem_powerset.mp hS
          have hdisj : ∀ j ∈ S, Disjoint z (compSet color j) := fun j hj => hJz_disj z hzP j (hSJ hj)
          have hnorm_eq : normSet color (z ∪ S.biUnion (compSet color)) = z :=
            (normSet_biUnion color z S hdisj).trans hnz
          have hS_eq := biUnion_comp_iff color hsurj z hnz S hdisj
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnorm_eq⟩, hS_eq.symm ▸ hSJ⟩
        · intro S1 hS1 S2 hS2 heq
          have h1 := biUnion_comp_iff color hsurj z hnz S1
            (fun j hj => hJz_disj z hzP j (Finset.mem_powerset.mp hS1 hj))
          have h2 := biUnion_comp_iff color hsurj z hnz S2
            (fun j hj => hJz_disj z hzP j (Finset.mem_powerset.mp hS2 hj))
          rw [← h1, ← h2, heq]
        · intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxF, hsub⟩
          have hnx : normSet color x = z := (Finset.mem_filter.mp hxF).2
          refine ⟨Finset.univ.filter (fun j : Fin c => compSet color j ⊆ x),
            Finset.mem_powerset.mpr hsub, ?_⟩
          have hd := (x_decomp color x).2
          rw [hnx] at hd; exact hd.symm
      rw [hsum_good, Finset.sum_const, smul_eq_mul, hcard_good, Finset.card_powerset, ← pow_add]
      have hle := hJz_le z hzP
      have hexp : (J z).card + (s + 1 - (J z).card) = s + 1 := by omega
      rw [hexp]; dsimp only [H]; rw [pow_succ]; ring
    · rw [if_neg hzP]
      apply Finset.sum_eq_zero
      intro x hx
      have hnx : normSet color x = z := (Finset.mem_filter.mp hx).2
      simp [w, hnx, hzP]
  have hfl : ∀ j : Fin c, k * H ≤ flipsFn color w j := by
    intro j
    let Pj : Finset (Finset (Fin n)) := P.filter (fun z => (j, z) ∈ BM)
    have hPj_card : Pj.card = k := hBM_degL j
    have hfl_ge : Pj.sum (fun z => flipsZFn color w z j) ≤ flipsFn color w j := by
      have hall : flipsFn color w j = ∑ z : Finset (Fin n), flipsZFn color w z j := by
        dsimp only [flipsFn, flipsZFn]
        rw [← Finset.sum_fiberwise_of_maps_to (g := normSet color) (fun _ _ => Finset.mem_univ _)]
        apply Finset.sum_congr rfl; intro z _; congr 1; ext u; simp [and_comm]
      rw [hall]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ Pj)
    have hsub_eq : ∀ z ∈ Pj, H ≤ flipsZFn color w z j := by
      intro z hzPj
      rcases Finset.mem_filter.mp hzPj with ⟨hzP, hjBM⟩
      have hnz : normSet color z = z := hP z hzP
      have hjJ : j ∈ J z := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjBM⟩
      let J' := (J z).erase j
      let img : Finset (Finset (Fin n)) := J'.powerset.image (fun S => z ∪ S.biUnion (compSet color))
      have himg_sub : img ⊆ Finset.univ.filter (fun u : Finset (Fin n) =>
          normSet color u = z ∧ Disjoint u (compSet color j)) := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨S, hS, rfl⟩
        have hSJ' : S ⊆ J' := Finset.mem_powerset.mp hS
        have hSJ : S ⊆ J z := hSJ'.trans (Finset.erase_subset j (J z))
        have hdisj : ∀ j' ∈ S, Disjoint z (compSet color j') := fun j' hj' => hJz_disj z hzP j' (hSJ hj')
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (normSet_biUnion color z S hdisj).trans hnz, ?_⟩
        rw [Finset.disjoint_union_left]
        refine ⟨hJz_disj z hzP j hjJ, ?_⟩
        rw [Finset.disjoint_biUnion_left]
        intro j' hj'
        exact compSet_disjoint color (Finset.mem_erase.mp (hSJ' hj')).1
      have himg_val : ∀ u ∈ img, min (w u) (w (u ∪ compSet color j)) = 2 ^ (s + 1 - (J z).card) := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨S, hS, rfl⟩
        have hSJ' : S ⊆ J' := Finset.mem_powerset.mp hS
        have hSJ : S ⊆ J z := hSJ'.trans (Finset.erase_subset j (J z))
        have hdisj : ∀ j' ∈ S, Disjoint z (compSet color j') := fun j' hj' => hJz_disj z hzP j' (hSJ hj')
        have hnorm1 : normSet color (z ∪ S.biUnion (compSet color)) = z :=
          (normSet_biUnion color z S hdisj).trans hnz
        have hS1 : Finset.univ.filter (fun j' : Fin c =>
            compSet color j' ⊆ z ∪ S.biUnion (compSet color)) = S :=
          biUnion_comp_iff color hsurj z hnz S hdisj
        have hdisj_u : Disjoint (z ∪ S.biUnion (compSet color)) (compSet color j) := by
          rw [Finset.disjoint_union_left]
          refine ⟨hJz_disj z hzP j hjJ, ?_⟩
          rw [Finset.disjoint_biUnion_left]
          intro j' hj'; exact compSet_disjoint color (Finset.mem_erase.mp (hSJ' hj')).1
        have hnorm2 : normSet color ((z ∪ S.biUnion (compSet color)) ∪ compSet color j) = z :=
          (normSet_union_comp color _ j hdisj_u).trans hnorm1
        have hrew : (z ∪ S.biUnion (compSet color)) ∪ compSet color j =
            z ∪ (insert j S).biUnion (compSet color) := by
          rw [Finset.biUnion_insert]; ext i; simp only [Finset.mem_union]; tauto
        have hSJ2 : insert j S ⊆ J z := Finset.insert_subset hjJ hSJ
        have hS2 : Finset.univ.filter (fun j' : Fin c =>
            compSet color j' ⊆ (z ∪ S.biUnion (compSet color)) ∪ compSet color j) = insert j S := by
          rw [hrew]
          exact biUnion_comp_iff color hsurj z hnz (insert j S)
            (fun j' hj' => hJz_disj z hzP j' (hSJ2 hj'))
        have hw1 : w (z ∪ S.biUnion (compSet color)) = 2 ^ (s + 1 - (J z).card) := by
          dsimp only [w]; rw [hnorm1, hS1, if_pos ⟨hzP, hSJ⟩]
        have hw2 : w ((z ∪ S.biUnion (compSet color)) ∪ compSet color j) = 2 ^ (s + 1 - (J z).card) := by
          dsimp only [w]; rw [hnorm2, hS2, if_pos ⟨hzP, hSJ2⟩]
        rw [hw1, hw2, min_self]
      have himg_card : img.card = 2 ^ ((J z).card - 1) := by
        have hinj : Set.InjOn (fun S : Finset (Fin c) => z ∪ S.biUnion (compSet color)) J'.powerset := by
          intro S1 hS1 S2 hS2 heq
          dsimp only at heq
          have h1 := biUnion_comp_iff color hsurj z hnz S1 (fun j' hj' =>
            hJz_disj z hzP j' ((Finset.mem_powerset.mp hS1).trans (Finset.erase_subset j (J z)) hj'))
          have h2 := biUnion_comp_iff color hsurj z hnz S2 (fun j' hj' =>
            hJz_disj z hzP j' ((Finset.mem_powerset.mp hS2).trans (Finset.erase_subset j (J z)) hj'))
          rw [← h1, ← h2, heq]
        rw [Finset.card_image_of_injOn hinj, Finset.card_powerset, Finset.card_erase_of_mem hjJ]
      have hsum_img : img.sum (fun u => min (w u) (w (u ∪ compSet color j))) = H := by
        rw [Finset.sum_congr rfl himg_val, Finset.sum_const, smul_eq_mul, himg_card, ← pow_add]
        have hpos : 1 ≤ (J z).card := Finset.card_pos.mpr ⟨j, hjJ⟩
        have hle := hJz_le z hzP
        have hexp : (J z).card - 1 + (s + 1 - (J z).card) = s := by omega
        rw [hexp]
      rw [← hsum_img]
      exact Finset.sum_le_sum_of_subset himg_sub
    calc k * H = Pj.card * H := by rw [hPj_card]
      _ = ∑ _z ∈ Pj, H := by simp
      _ ≤ Pj.sum (fun z => flipsZFn color w z j) := Finset.sum_le_sum hsub_eq
      _ ≤ flipsFn color w j := hfl_ge
  refine ⟨w, hcm, hfl, ?_, ?_⟩
  · intro f hf g hg hne
    by_cases hdel : deltaFn color f = deltaFn color g
    · have hcmp : comparablePred E color f g := ⟨hf, Or.inr ⟨hg, hne⟩, hdel⟩
      rw [dist_comp_eq E color hedge_col w M hcm f g hcmp]
      exact hcmp_dist f g hcmp
    · rcases flips_le_dist_of_delta_ne E color hedge_col w f g (Or.inr hf) (Or.inr hg) hdel with ⟨j, hj⟩
      exact le_trans (hfl j) hj
  · intro f hf g hg
    by_cases hdel : deltaFn color f = deltaFn color g
    · have hcmp : comparablePred E color f g := ⟨hf, Or.inl hg, hdel⟩
      rw [dist_comp_eq E color hedge_col w M hcm f g hcmp]
      exact hcmp_dist f g hcmp
    · rcases flips_le_dist_of_delta_ne E color hedge_col w f g (Or.inr hf) (Or.inl hg) hdel with ⟨j, hj⟩
      exact le_trans (hfl j) hj

private lemma main_clean (n c : ℕ) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c)
    (hsurj : Function.Surjective color)
    (hcomp_ax : ∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
      ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z))
    (s k : ℕ) (P : Finset (Finset (Fin n)))
    (hP : ∀ z ∈ P, normSet color z = z) :
    let H : ℕ := 2 ^ s
    let M := fun z : Finset (Fin n) => if z ∈ P then 2 * H else 0
    (∃ w : Finset (Fin n) → ℕ, canonMassFn color w = M ∧
      (∀ j : Fin c, k * H ≤ flipsFn color w j) ∧
      (∀ f ∈ needSet E, ∀ g ∈ needSet E, f ≠ g → k * H ≤ distFn w f g) ∧
      (∀ f ∈ needSet E, ∀ g ∈ rawSet E, k * H ≤ distFn w f g)) ↔
    (∀ f g, comparablePred E color f g → k * H ≤ distFn M f g) ∧
    ∀ T : Finset (Fin c), k * T.card ≤
      P.sum (fun z => min (s + 1) ((T.filter (fun j => Disjoint z (compSet color j))).card)) :=
  ⟨main_forward n c E color hsurj hcomp_ax s k P,
   main_backward n c E color hsurj hcomp_ax s k P hP⟩

private lemma valid_iff_clean (n c : ℕ) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c)
    (hE : ∀ e ∈ E, e.1 < e.2) (hsurj : Function.Surjective color)
    (hcomp_ax : ∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
      ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z))
    (D : ℕ) (hpos : 0 < D) (w : Finset (Fin n) → ℕ) :
    (∀ lost : Finset (Fin n) → ℕ, (∑ x, lost x) < D →
      ∀ (S : Finset (Fin n)) (p : ℕ),
        let L := (({fun _ => false, fun _ => true} ∪ Finset.univ.image (fun i x => decide (i ∈ x)) ∪
          E.image (fun e x => (decide (e.1 ∈ x) == decide (e.2 ∈ x))) ∪
          E.image (fun e x => !(decide (e.1 ∈ x) == decide (e.2 ∈ x)))) ∪
          S.image (fun i x => !(decide (i ∈ x)))).toList
        (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
          PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
          C.output < L.length + C.size ∧ C.size ≤ p ∧
          ∀ f ∈ (Finset.univ.image (fun i x => !(decide (i ∈ x))) ∪
            E.image (fun e x => !(decide (e.1 ∈ x)) && !(decide (e.2 ∈ x))) ∪
            E.image (fun e x => decide (e.1 ∈ x) && !(decide (e.2 ∈ x))) ∪
            E.image (fun e x => !(decide (e.1 ∈ x)) && decide (e.2 ∈ x))),
            ∃ j < L.length + C.size,
              ∀ x ∈ Finset.univ.filter (fun x => lost x < w x),
                (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
        (∀ j, ∃ i ∈ S, color i = j) ∧ n + 3 * E.card - S.card ≤ p) ↔
    ((∀ j : Fin c, D ≤ flipsFn color w j) ∧
     (∀ f ∈ needSet E, ∀ g ∈ needSet E, f ≠ g → D ≤ distFn w f g) ∧
     (∀ f ∈ needSet E, ∀ g ∈ rawSet E, D ≤ distFn w f g)) := by
  let d : ℕ := D - 1
  have hd_succ : d + 1 = D := Nat.sub_add_cancel hpos
  let A : Finset (Finset (Fin n)) := Finset.univ.filter (fun x => 0 < w x)
  have hcrit := PEqualNP.GraphSampleDistance.criterion n c E color hsurj hE hcomp_ax A w d
    (fun u hu => (Finset.mem_filter.mp hu).2)
  dsimp only at hcrit
  let val : ((Fin n → Bool) → Bool) → (Finset (Fin n) → Bool) :=
    fun f u => f (fun i => decide (i ∈ u))
  have hval_inj : Function.Injective val := by
    intro f1 f2 heq
    funext x
    have h := congrFun heq (Finset.univ.filter (fun i => x i = true))
    have hfx : (fun i : Fin n => decide (i ∈ Finset.univ.filter (fun i => x i = true))) = x := by
      funext i; cases hx : x i <;> simp [hx]
    simpa [val, hfx] using h
  have htarget_eq : (Finset.univ.image (fun (i : Fin n) (x : Fin n → Bool) => !(x i)) ∪
      E.image (fun e (x : Fin n → Bool) => !(x e.1) && !(x e.2)) ∪
      E.image (fun e (x : Fin n → Bool) => x e.1 && !(x e.2)) ∪
      E.image (fun e (x : Fin n → Bool) => !(x e.1) && x e.2)).image val =
      (Finset.univ.image (fun i x => !(decide (i ∈ x))) ∪
        E.image (fun e x => !(decide (e.1 ∈ x)) && !(decide (e.2 ∈ x))) ∪
        E.image (fun e x => decide (e.1 ∈ x) && !(decide (e.2 ∈ x))) ∪
        E.image (fun e x => !(decide (e.1 ∈ x)) && decide (e.2 ∈ x))) := by
    ext f
    simp only [val, Finset.mem_image, Finset.mem_union, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨g, ((⟨i, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩, rfl⟩
      · left; left; left; exact ⟨i, rfl⟩
      · left; left; right; exact ⟨e, he, rfl⟩
      · left; right; exact ⟨e, he, rfl⟩
      · right; exact ⟨e, he, rfl⟩
    · rintro (((⟨i, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩)
      · exact ⟨fun x => !(x i), Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)), rfl⟩
      · exact ⟨fun x => !(x e.1) && !(x e.2), Or.inl (Or.inl (Or.inr ⟨e, he, rfl⟩)), rfl⟩
      · exact ⟨fun x => x e.1 && !(x e.2), Or.inl (Or.inr ⟨e, he, rfl⟩), rfl⟩
      · exact ⟨fun x => !(x e.1) && x e.2, Or.inr ⟨e, he, rfl⟩, rfl⟩
  have hraw_eq : (({fun _ : Fin n → Bool => false, fun _ => true} : Finset ((Fin n → Bool) → Bool)) ∪
      Finset.univ.image (fun (i : Fin n) (x : Fin n → Bool) => x i) ∪
      E.image (fun e (x : Fin n → Bool) => x e.1 == x e.2) ∪
      E.image (fun e (x : Fin n → Bool) => xor (x e.1) (x e.2))).image val =
      ({fun _ => false, fun _ => true} ∪ Finset.univ.image (fun i x => decide (i ∈ x)) ∪
        E.image (fun e x => (decide (e.1 ∈ x) == decide (e.2 ∈ x))) ∪
        E.image (fun e x => !(decide (e.1 ∈ x) == decide (e.2 ∈ x)))) := by
    ext f
    simp only [val, Finset.mem_image, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨g, (((rfl | rfl) | ⟨i, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩, rfl⟩
      · left; left; left; left; rfl
      · left; left; left; right; rfl
      · left; left; right; exact ⟨i, rfl⟩
      · left; right; exact ⟨e, he, rfl⟩
      · right; refine ⟨e, he, funext fun x => ?_⟩
        by_cases h1 : e.1 ∈ x <;> by_cases h2 : e.2 ∈ x <;> simp [h1, h2]
    · rintro ((((rfl | rfl) | ⟨i, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩)
      · exact ⟨fun _ => false, Or.inl (Or.inl (Or.inl (Or.inl rfl))), rfl⟩
      · exact ⟨fun _ => true, Or.inl (Or.inl (Or.inl (Or.inr rfl))), rfl⟩
      · exact ⟨fun x => x i, Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)), rfl⟩
      · exact ⟨fun x => x e.1 == x e.2, Or.inl (Or.inr ⟨e, he, rfl⟩), rfl⟩
      · refine ⟨fun x => xor (x e.1) (x e.2), Or.inr ⟨e, he, rfl⟩, funext fun x => ?_⟩
        by_cases h1 : e.1 ∈ x <;> by_cases h2 : e.2 ∈ x <;> simp [h1, h2]
  have hbank_eq : ∀ S : Finset (Fin n),
      (({fun _ : Finset (Fin n) => false, fun _ => true} : Finset (Finset (Fin n) → Bool)) ∪
        Finset.univ.image (fun i u => decide (i ∈ u)) ∪
        E.image (fun e u => decide (e.1 ∈ u ↔ e.2 ∈ u)) ∪
        E.image (fun e u => !(decide (e.1 ∈ u ↔ e.2 ∈ u))) ∪
        S.image (fun i u => decide (i ∉ u))) =
      (({fun _ => false, fun _ => true} ∪ Finset.univ.image (fun i x => decide (i ∈ x)) ∪
        E.image (fun e x => (decide (e.1 ∈ x) == decide (e.2 ∈ x))) ∪
        E.image (fun e x => !(decide (e.1 ∈ x) == decide (e.2 ∈ x)))) ∪
        S.image (fun i x => !(decide (i ∈ x)))) := by
    intro S
    ext f
    have h1 : ∀ e : Fin n × Fin n, (fun u : Finset (Fin n) => decide (e.1 ∈ u ↔ e.2 ∈ u)) =
        (fun x : Finset (Fin n) => (decide (e.1 ∈ x) == decide (e.2 ∈ x))) := by
      intro e; funext u; by_cases h1 : e.1 ∈ u <;> by_cases h2 : e.2 ∈ u <;> simp [h1, h2]
    have h2 : ∀ e : Fin n × Fin n, (fun u : Finset (Fin n) => !(decide (e.1 ∈ u ↔ e.2 ∈ u))) =
        (fun x : Finset (Fin n) => !(decide (e.1 ∈ x) == decide (e.2 ∈ x))) := by
      intro e; funext u; by_cases h1 : e.1 ∈ u <;> by_cases h2 : e.2 ∈ u <;> simp [h1, h2]
    have h3 : ∀ i : Fin n, (fun u : Finset (Fin n) => decide (i ∉ u)) =
        (fun x : Finset (Fin n) => !(decide (i ∈ x))) := by
      intro i; funext u; by_cases h1 : i ∈ u <;> simp [h1]
    simp only [Finset.mem_union, Finset.mem_image, h1, h2, h3]
  have hLHS_iff : (∀ lost : Finset (Fin n) → ℕ, (∑ x, lost x) < D →
        ∀ (S : Finset (Fin n)) (p : ℕ),
          let L := (({fun _ => false, fun _ => true} ∪ Finset.univ.image (fun i x => decide (i ∈ x)) ∪
            E.image (fun e x => (decide (e.1 ∈ x) == decide (e.2 ∈ x))) ∪
            E.image (fun e x => !(decide (e.1 ∈ x) == decide (e.2 ∈ x)))) ∪
            S.image (fun i x => !(decide (i ∈ x)))).toList
          (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
            PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
            C.output < L.length + C.size ∧ C.size ≤ p ∧
            ∀ f ∈ (Finset.univ.image (fun i x => !(decide (i ∈ x))) ∪
              E.image (fun e x => !(decide (e.1 ∈ x)) && !(decide (e.2 ∈ x))) ∪
              E.image (fun e x => decide (e.1 ∈ x) && !(decide (e.2 ∈ x))) ∪
              E.image (fun e x => !(decide (e.1 ∈ x)) && decide (e.2 ∈ x))),
              ∃ j < L.length + C.size,
                ∀ x ∈ Finset.univ.filter (fun x => lost x < w x),
                  (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
          (∀ j, ∃ i ∈ S, color i = j) ∧ n + 3 * E.card - S.card ≤ p) ↔
      (∀ lost : Finset (Fin n) → ℕ, A.sum lost ≤ d →
        ∀ (S : Finset (Fin n)) (p : ℕ),
          (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
            PEqualNP.MetaComplexity.Monotone2 C ∧
            PEqualNP.MetaComplexity.NestedCover.ReadsBack
              (({fun _ : Finset (Fin n) => false, fun _ => true} : Finset (Finset (Fin n) → Bool)) ∪
                Finset.univ.image (fun i u => decide (i ∈ u)) ∪
                E.image (fun e u => decide (e.1 ∈ u ↔ e.2 ∈ u)) ∪
                E.image (fun e u => !(decide (e.1 ∈ u ↔ e.2 ∈ u))) ∪
                S.image (fun i u => decide (i ∉ u))).toList.length C ∧
            C.output <
              (({fun _ : Finset (Fin n) => false, fun _ => true} : Finset (Finset (Fin n) → Bool)) ∪
                Finset.univ.image (fun i u => decide (i ∈ u)) ∪
                E.image (fun e u => decide (e.1 ∈ u ↔ e.2 ∈ u)) ∪
                E.image (fun e u => !(decide (e.1 ∈ u ↔ e.2 ∈ u))) ∪
                S.image (fun i u => decide (i ∉ u))).toList.length + C.size ∧
            C.size ≤ p ∧
            ∀ f ∈ (Finset.univ.image (fun (i : Fin n) (x : Fin n → Bool) => !(x i)) ∪
              E.image (fun e (x : Fin n → Bool) => !(x e.1) && !(x e.2)) ∪
              E.image (fun e (x : Fin n → Bool) => x e.1 && !(x e.2)) ∪
              E.image (fun e (x : Fin n → Bool) => !(x e.1) && x e.2)).image val,
              ∃ j <
                (({fun _ : Finset (Fin n) => false, fun _ => true} : Finset (Finset (Fin n) → Bool)) ∪
                  Finset.univ.image (fun i u => decide (i ∈ u)) ∪
                  E.image (fun e u => decide (e.1 ∈ u ↔ e.2 ∈ u)) ∪
                  E.image (fun e u => !(decide (e.1 ∈ u ↔ e.2 ∈ u))) ∪
                  S.image (fun i u => decide (i ∉ u))).toList.length + C.size,
                ∀ u ∈ A.filter (fun u => lost u < w u),
                  (C.wires ((({fun _ : Finset (Fin n) => false, fun _ => true} : Finset (Finset (Fin n) → Bool)) ∪
                    Finset.univ.image (fun i u => decide (i ∈ u)) ∪
                    E.image (fun e u => decide (e.1 ∈ u ↔ e.2 ∈ u)) ∪
                    E.image (fun e u => !(decide (e.1 ∈ u ↔ e.2 ∈ u))) ∪
                    S.image (fun i u => decide (i ∉ u))).toList.map (fun g => g u))).getD j false = f u) ↔
          (∀ j, ∃ i ∈ S, color i = j) ∧ n + 3 * E.card - S.card ≤ p) := by
    have hfilt_eq : ∀ lost : Finset (Fin n) → ℕ,
        Finset.univ.filter (fun x => lost x < w x) = A.filter (fun u => lost u < w u) := by
      intro lost; ext x; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨lt_of_le_of_lt (Nat.zero_le _) h, h⟩, And.right⟩
    constructor
    · intro h lost hle S p
      let lost' : Finset (Fin n) → ℕ := fun x => if x ∈ A then lost x else 0
      have hsum' : (∑ x : Finset (Fin n), lost' x) < D := by
        have heq : (∑ x : Finset (Fin n), lost' x) = A.sum lost := by
          dsimp only [lost']; rw [← Finset.sum_filter]; congr 1; ext x; simp
        omega
      have hf' : Finset.univ.filter (fun x => lost' x < w x) = A.filter (fun u => lost u < w u) := by
        ext x; simp only [lost', A, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hx : 0 < w x <;> simp [hx]
      have h0 := h lost' hsum' S p
      dsimp only at h0
      rw [hf'] at h0
      simpa only [hbank_eq S, htarget_eq] using h0
    · intro h lost hlt S p
      have hle : A.sum lost ≤ d := by
        have hsub : A.sum lost ≤ ∑ x : Finset (Fin n), lost x :=
          Finset.sum_le_sum_of_subset (f := lost) (Finset.subset_univ A)
        omega
      have h0 := h lost hle S p
      rw [← hfilt_eq lost] at h0
      simpa only [hbank_eq S, htarget_eq] using h0
  rw [hLHS_iff, hcrit]
  have hfl_eq : ∀ j : Fin c,
      (A.filter (fun u => Disjoint u (Finset.univ.filter (fun i => color i = j)) ∧
        u ∪ Finset.univ.filter (fun i => color i = j) ∈ A)).sum
        (fun u => min (w u) (w (u ∪ Finset.univ.filter (fun i => color i = j)))) =
      flipsFn color w j := by
    intro j
    dsimp only [flipsFn]
    have hcomp_eq : Finset.univ.filter (fun i : Fin n => color i = j) = compSet color j := by
      ext i; simp [compSet]
    rw [hcomp_eq]
    apply Finset.sum_subset
    · intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2.1⟩
    · intro u hu hnot
      have hdu := (Finset.mem_filter.mp hu).2
      by_cases h1 : 0 < w u
      · by_cases h2 : 0 < w (u ∪ compSet color j)
        · exfalso
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, h1⟩, hdu,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩)
        · have : w (u ∪ compSet color j) = 0 := by omega
          simp [this]
      · have : w u = 0 := by omega
        simp [this]
  have hgap_eq : ∀ f g : (Fin n → Bool) → Bool,
      (A.filter (fun u => val f u ≠ val g u)).sum w = distFn w (val f) (val g) := by
    intro f g
    dsimp only [distFn]
    apply Finset.sum_subset
    · intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2⟩
    · intro u hu hnot
      by_cases h1 : 0 < w u
      · exfalso
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, h1⟩,
          (Finset.mem_filter.mp hu).2⟩)
      · omega
  have hneed_eq : (Finset.univ.image (fun (i : Fin n) (x : Fin n → Bool) => !(x i)) ∪
      E.image (fun e (x : Fin n → Bool) => !(x e.1) && !(x e.2)) ∪
      E.image (fun e (x : Fin n → Bool) => x e.1 && !(x e.2)) ∪
      E.image (fun e (x : Fin n → Bool) => !(x e.1) && x e.2)).image val = needSet E := by
    rw [htarget_eq]
    rfl
  have hraw_eq' : (({fun _ : Fin n → Bool => false, fun _ => true} : Finset ((Fin n → Bool) → Bool)) ∪
      Finset.univ.image (fun (i : Fin n) (x : Fin n → Bool) => x i) ∪
      E.image (fun e (x : Fin n → Bool) => x e.1 == x e.2) ∪
      E.image (fun e (x : Fin n → Bool) => xor (x e.1) (x e.2))).image val = rawSet E := by
    rw [hraw_eq]
    rfl
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun j => by have := h1 j; rw [hfl_eq j] at this; omega, ?_, ?_⟩
    · intro f hf g hg hne
      rw [← hneed_eq] at hf hg
      rcases Finset.mem_image.mp hf with ⟨f', hf', rfl⟩
      rcases Finset.mem_image.mp hg with ⟨g', hg', rfl⟩
      have hne' : f' ≠ g' := fun h => hne (congrArg val h)
      have := h2 f' hf' g' hg' hne'
      rw [hgap_eq f' g'] at this; omega
    · intro f hf g hg
      rw [← hneed_eq] at hf
      rw [← hraw_eq'] at hg
      rcases Finset.mem_image.mp hf with ⟨f', hf', rfl⟩
      rcases Finset.mem_image.mp hg with ⟨g', hg', rfl⟩
      have := h3 f' hf' g' hg'
      rw [hgap_eq f' g'] at this; omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun j => by have := h1 j; rw [hfl_eq j]; omega, ?_, ?_⟩
    · intro f' hf' g' hg' hne'
      have hf := hneed_eq ▸ Finset.mem_image_of_mem val hf'
      have hg := hneed_eq ▸ Finset.mem_image_of_mem val hg'
      have hne : val f' ≠ val g' := fun h => hne' (hval_inj h)
      have := h2 (val f') hf (val g') hg hne
      rw [hgap_eq f' g']; omega
    · intro f' hf' g' hg'
      have hf := hneed_eq ▸ Finset.mem_image_of_mem val hf'
      have hg := hraw_eq' ▸ Finset.mem_image_of_mem val hg'
      have := h3 (val f') hf (val g') hg
      rw [hgap_eq f' g']; omega

private lemma valid_cls_iff (n c : ℕ) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c)
    (D : ℕ) (w : Finset (Fin n) → ℕ) :
    (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
     ∀ lost : Finset (Fin n) → ℕ, (∑ x, lost x) < D →
       ∀ (S : Finset (Fin n)) (p : ℕ),
         let L := (({fun _ => false, fun _ => true} ∪ Finset.univ.image (fun i x => decide (i ∈ x)) ∪
           E.image (fun e x => (decide (e.1 ∈ x) == decide (e.2 ∈ x))) ∪
           E.image (fun e x => !(decide (e.1 ∈ x) == decide (e.2 ∈ x)))) ∪
           S.image (fun i x => !(decide (i ∈ x)))).toList
         (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
           PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
           C.output < L.length + C.size ∧ C.size ≤ p ∧
           ∀ f ∈ (Finset.univ.image (fun i x => !(decide (i ∈ x))) ∪
             E.image (fun e x => !(decide (e.1 ∈ x)) && !(decide (e.2 ∈ x))) ∪
             E.image (fun e x => decide (e.1 ∈ x) && !(decide (e.2 ∈ x))) ∪
             E.image (fun e x => !(decide (e.1 ∈ x)) && decide (e.2 ∈ x))),
             ∃ j < L.length + C.size,
               ∀ x ∈ Finset.univ.filter (fun x => lost x < w x),
                 (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
         (∀ j, ∃ i ∈ S, color i = j) ∧ n + 3 * E.card - S.card ≤ p) ↔
    (∀ lost : Finset (Fin n) → ℕ, (∑ x, lost x) < D →
      ∀ (S : Finset (Fin n)) (p : ℕ),
        let L := (({fun _ => false, fun _ => true} ∪ Finset.univ.image (fun i x => decide (i ∈ x)) ∪
          E.image (fun e x => (decide (e.1 ∈ x) == decide (e.2 ∈ x))) ∪
          E.image (fun e x => !(decide (e.1 ∈ x) == decide (e.2 ∈ x)))) ∪
          S.image (fun i x => !(decide (i ∈ x)))).toList
        (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
          PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
          C.output < L.length + C.size ∧ C.size ≤ p ∧
          ∀ f ∈ (Finset.univ.image (fun i x => !(decide (i ∈ x))) ∪
            E.image (fun e x => !(decide (e.1 ∈ x)) && !(decide (e.2 ∈ x))) ∪
            E.image (fun e x => decide (e.1 ∈ x) && !(decide (e.2 ∈ x))) ∪
            E.image (fun e x => !(decide (e.1 ∈ x)) && decide (e.2 ∈ x))),
            ∃ j < L.length + C.size,
              ∀ x ∈ Finset.univ.filter (fun x => lost x < w x),
                (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
        (∀ j, ∃ i ∈ S, color i = j) ∧ n + 3 * E.card - S.card ≤ p) := by
  have hdec : ∀ (i : Fin n) (x : Finset (Fin n)),
      @decide (i ∈ x) (Classical.propDecidable _) = decide (i ∈ x) :=
    fun _ _ => congrArg (@decide _) (Subsingleton.elim _ _)
  have hbeq : ∀ a b : Bool,
      @BEq.beq Bool (@instBEqOfDecidableEq Bool fun x y => Classical.propDecidable (x = y)) a b =
      (a == b) := fun a b => by cases a <;> cases b <;> simp [BEq.beq]
  have hL_eq : ∀ S : Finset (Fin n),
      (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
       ({fun _ : Finset (Fin n) => false, fun _ => true} ∪
         Finset.univ.image (fun (i : Fin n) (x : Finset (Fin n)) => decide (i ∈ x)) ∪
         E.image (fun e (x : Finset (Fin n)) => (decide (e.1 ∈ x) == decide (e.2 ∈ x))) ∪
         E.image (fun e (x : Finset (Fin n)) => !(decide (e.1 ∈ x) == decide (e.2 ∈ x)))) ∪
         S.image (fun i (x : Finset (Fin n)) => !(decide (i ∈ x)))) =
      (({fun _ : Finset (Fin n) => false, fun _ => true} ∪
        Finset.univ.image (fun (i : Fin n) (x : Finset (Fin n)) => decide (i ∈ x)) ∪
        E.image (fun e (x : Finset (Fin n)) => (decide (e.1 ∈ x) == decide (e.2 ∈ x))) ∪
        E.image (fun e (x : Finset (Fin n)) => !(decide (e.1 ∈ x) == decide (e.2 ∈ x)))) ∪
        S.image (fun i (x : Finset (Fin n)) => !(decide (i ∈ x)))) := by
    intro S; ext f
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_univ, true_and, hdec, hbeq]
  have hN_eq :
      (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
       Finset.univ.image (fun (i : Fin n) (x : Finset (Fin n)) => !(decide (i ∈ x))) ∪
         E.image (fun e (x : Finset (Fin n)) => !(decide (e.1 ∈ x)) && !(decide (e.2 ∈ x))) ∪
         E.image (fun e (x : Finset (Fin n)) => decide (e.1 ∈ x) && !(decide (e.2 ∈ x))) ∪
         E.image (fun e (x : Finset (Fin n)) => !(decide (e.1 ∈ x)) && decide (e.2 ∈ x))) =
      (Finset.univ.image (fun (i : Fin n) (x : Finset (Fin n)) => !(decide (i ∈ x))) ∪
        E.image (fun e (x : Finset (Fin n)) => !(decide (e.1 ∈ x)) && !(decide (e.2 ∈ x))) ∪
        E.image (fun e (x : Finset (Fin n)) => decide (e.1 ∈ x) && !(decide (e.2 ∈ x))) ∪
        E.image (fun e (x : Finset (Fin n)) => !(decide (e.1 ∈ x)) && decide (e.2 ∈ x))) := by
    ext f
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, hdec]
  have hF_eq : ∀ lost : Finset (Fin n) → ℕ,
      (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
       Finset.univ.filter (fun x => lost x < w x)) =
      Finset.univ.filter (fun x => lost x < w x) := by
    intro lost; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  dsimp only
  simp only [hL_eq, hN_eq, hF_eq]

private def Mstd {n : ℕ} (s : ℕ) (P : Finset (Finset (Fin n))) : Finset (Fin n) → ℕ :=
  fun z => if z ∈ P then 2 * 2 ^ s else 0

private def hallRhsStd {n c : ℕ} (color : Fin n → Fin c) (s : ℕ) (P : Finset (Finset (Fin n)))
    (T : Finset (Fin c)) : ℕ :=
  P.sum (fun z => min (s + 1) ((T.filter (fun j => Disjoint z (compSet color j))).card))

private lemma needSet_eq_cls {n : ℕ} (E : Finset (Fin n × Fin n)) :
    (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
     Finset.univ.image (fun (i : Fin n) (x : Finset (Fin n)) => !(decide (i ∈ x))) ∪
       E.image (fun e (x : Finset (Fin n)) => !(decide (e.1 ∈ x)) && !(decide (e.2 ∈ x))) ∪
       E.image (fun e (x : Finset (Fin n)) => decide (e.1 ∈ x) && !(decide (e.2 ∈ x))) ∪
       E.image (fun e (x : Finset (Fin n)) => !(decide (e.1 ∈ x)) && decide (e.2 ∈ x))) =
    needSet E := by
  have hdec : ∀ (i : Fin n) (x : Finset (Fin n)),
      @decide (i ∈ x) (Classical.propDecidable _) = decide (i ∈ x) :=
    fun _ _ => congrArg (@decide _) (Subsingleton.elim _ _)
  have hneg_fn : negFn = fun (i : Fin n) (x : Finset (Fin n)) => !(decide (i ∈ x)) := rfl
  ext f
  simp only [needSet, hneg_fn, bitFn, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, hdec]

private lemma rawSet_eq_cls {n : ℕ} (E : Finset (Fin n × Fin n)) :
    (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
     {fun _ : Finset (Fin n) => false, fun _ => true} ∪
       Finset.univ.image (fun (i : Fin n) (x : Finset (Fin n)) => decide (i ∈ x)) ∪
       E.image (fun e (x : Finset (Fin n)) => (decide (e.1 ∈ x) == decide (e.2 ∈ x))) ∪
       E.image (fun e (x : Finset (Fin n)) => !(decide (e.1 ∈ x) == decide (e.2 ∈ x)))) =
    rawSet E := by
  have hdec : ∀ (i : Fin n) (x : Finset (Fin n)),
      @decide (i ∈ x) (Classical.propDecidable _) = decide (i ∈ x) :=
    fun _ _ => congrArg (@decide _) (Subsingleton.elim _ _)
  have hbeq : ∀ a b : Bool,
      @BEq.beq Bool (@instBEqOfDecidableEq Bool fun x y => Classical.propDecidable (x = y)) a b =
      (a == b) := fun a b => by cases a <;> cases b <;> simp [BEq.beq]
  have hbit_fn : bitFn = fun (i : Fin n) (x : Finset (Fin n)) => decide (i ∈ x) := rfl
  have hsame_fn : sameFn = fun (e : Fin n × Fin n) (x : Finset (Fin n)) =>
      (decide (e.1 ∈ x) == decide (e.2 ∈ x)) := rfl
  ext f
  simp only [rawSet, hsame_fn, hbit_fn, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_univ, true_and, hdec, hbeq]

end PEqualNP.Outside.L_meta_59368

theorem PEqualNP.Outside.L_meta_59368 : (∀ (n c : Nat) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c),
  (∀ e ∈ E, e.1 < e.2) → Function.Surjective color →
  (∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
    ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z)) →
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let same := fun (e : Fin n × Fin n) (x : W) => bit e.1 x == bit e.2 x
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit ∪
    E.image same ∪ E.image (fun e x => !(same e x))
  let need := Finset.univ.image neg ∪ E.image (fun e x => neg e.1 x && neg e.2 x) ∪
    E.image (fun e x => bit e.1 x && neg e.2 x) ∪ E.image (fun e x => neg e.1 x && bit e.2 x)
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ j, ∃ i ∈ S, color i = j) ∧ n+3*E.card-S.card ≤ p
  let valid := fun (D : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))
  let comp := fun j : Fin c => Finset.univ.filter (fun i : Fin n => color i = j)
  let norm := fun x : W => x.filter (fun i => ¬ comp (color i) ⊆ x)
  let delta := fun (f : W → Bool) (j : Fin c) =>
    ((f (comp j)).toNat : Int) - ((f ∅).toNat : Int)
  let canonMass := fun (w : W → Nat) (z : W) =>
    (Finset.univ.filter (fun x : W => norm x = z)).sum w
  let comparable := fun (f g : W → Bool) =>
    f ∈ need ∧ (g ∈ raw ∨ (g ∈ need ∧ f ≠ g)) ∧ delta f = delta g
  let dist := fun (M : W → Nat) (f g : W → Bool) =>
    (Finset.univ.filter (fun z : W => f z ≠ g z)).sum M
  ∀ (s k : Nat) (P : Finset W) (_hP : ∀ z ∈ P, norm z = z),
    let H : Nat := 2^s
    let M := fun z : W => if z ∈ P then 2*H else 0
    (∃ w : W → Nat, canonMass w = M ∧ valid (k*H) w) ↔
    (∀ f g, comparable f g → k*H ≤ dist M f g) ∧
    ∀ T : Finset (Fin c), k*T.card ≤
      P.sum (fun z => min (s+1) ((T.filter (fun j => Disjoint z (comp j))).card))) := by
  intro n c E color hE hsurj hcomp_ax W
  dsimp only
  intro s k P hP
  simp only [W]
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.zero_mul, Nat.zero_le, implies_true, and_self, iff_true]
    let M : Finset (Fin n) → ℕ := fun z => if z ∈ P then 2 * 2 ^ s else 0
    refine ⟨M, ?_, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    funext z
    by_cases hzP : z ∈ P
    · have hnz := hP z hzP
      rw [if_pos hzP]
      rw [Finset.sum_eq_single z]
      · simp [hzP]
      · intro x hx hne
        by_cases hxP : x ∈ P
        · exfalso
          have hnx := hP x hxP
          have hxf := (Finset.mem_filter.mp hx).2
          exact hne (hnx.symm.trans hxf)
        · simp [hxP]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hnz⟩)
    · rw [if_neg hzP]
      apply Finset.sum_eq_zero
      intro x hx
      by_cases hxP : x ∈ P
      · exfalso
        have hnx := hP x hxP
        have hxf := (Finset.mem_filter.mp hx).2
        exact hzP (by rw [← hxf, hnx]; exact hxP)
      · simp [hxP]
  · have hpos : 0 < k * 2 ^ s := Nat.mul_pos (Nat.pos_of_ne_zero hk0) (Nat.two_pow_pos s)
    have hdec : ∀ (i : Fin n) (x : Finset (Fin n)),
        @decide (i ∈ x) (Classical.propDecidable _) = @decide (i ∈ x) (Finset.decidableMem i x) :=
      fun _ _ => congrArg (@decide _) (Subsingleton.elim _ _)
    have hcomp_eq : ∀ j : Fin c,
        Finset.univ.filter (fun i : Fin n => color i = j) =
        PEqualNP.Outside.L_meta_59368.compSet color j := by
      intro j; ext i; simp [PEqualNP.Outside.L_meta_59368.compSet]
    have hnorm_eq : ∀ x : Finset (Fin n),
        x.filter (fun i => ¬ Finset.univ.filter (fun i' : Fin n => color i' = color i) ⊆ x) =
        PEqualNP.Outside.L_meta_59368.normSet color x := by
      intro x; ext i
      simp only [PEqualNP.Outside.L_meta_59368.normSet, PEqualNP.Outside.L_meta_59368.compSet,
        Finset.mem_filter, Finset.subset_iff, Finset.mem_univ, true_and]
    have hP' : ∀ z ∈ P, PEqualNP.Outside.L_meta_59368.normSet color z = z := fun z hz =>
      (hnorm_eq z).symm.trans (hP z hz)
    have hmain := PEqualNP.Outside.L_meta_59368.main_clean n c E color hsurj hcomp_ax s k P hP'
    dsimp only at hmain
    have hM_eq : (fun z : Finset (Fin n) => if z ∈ P then 2 * 2 ^ s else 0) =
        PEqualNP.Outside.L_meta_59368.Mstd s P := by
      funext z; dsimp only [PEqualNP.Outside.L_meta_59368.Mstd]
      by_cases hz : z ∈ P <;> simp [hz]
    have hcm_eq : ∀ w : Finset (Fin n) → ℕ,
        (fun z : Finset (Fin n) =>
          (Finset.univ.filter (fun x : Finset (Fin n) =>
            x.filter (fun i => ¬ Finset.univ.filter (fun i' : Fin n => color i' = color i) ⊆ x) = z)).sum w) =
        PEqualNP.Outside.L_meta_59368.canonMassFn color w := by
      intro w; funext z
      dsimp only [PEqualNP.Outside.L_meta_59368.canonMassFn]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hnorm_eq]
    have hdist_eq : ∀ f g : Finset (Fin n) → Bool,
        (Finset.univ.filter (fun z : Finset (Fin n) => f z ≠ g z)).sum
          (fun z => if z ∈ P then 2 * 2 ^ s else 0) =
        PEqualNP.Outside.L_meta_59368.distFn (PEqualNP.Outside.L_meta_59368.Mstd s P) f g := by
      intro f g
      dsimp only [PEqualNP.Outside.L_meta_59368.distFn]
      rw [hM_eq]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hT_eq : ∀ (T : Finset (Fin c))
        (di : ∀ j : Fin c, DecidablePred (fun i : Fin n => color i = j))
        (dj : ∀ z : Finset (Fin n), DecidablePred (fun j : Fin c =>
          Disjoint z (@Finset.filter (Fin n) (fun i => color i = j) (di j) Finset.univ))),
        P.sum (fun z => min (s + 1) ((@Finset.filter (Fin c) _ (dj z) T).card)) =
        PEqualNP.Outside.L_meta_59368.hallRhsStd color s P T := by
      intro T di dj
      dsimp only [PEqualNP.Outside.L_meta_59368.hallRhsStd]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      congr 2; ext j
      have hcj : @Finset.filter (Fin n) (fun i => color i = j) (di j) Finset.univ =
          PEqualNP.Outside.L_meta_59368.compSet color j := by
        ext i; simp [PEqualNP.Outside.L_meta_59368.compSet]
      simp only [Finset.mem_filter, hcj]
    have hneed_eq_cls : ∀ f : Finset (Fin n) → Bool,
        f ∈ (Finset.univ.image (fun i x => !(decide (i ∈ x))) ∪
          E.image (fun e x => !(decide (e.1 ∈ x)) && !(decide (e.2 ∈ x))) ∪
          E.image (fun e x => decide (e.1 ∈ x) && !(decide (e.2 ∈ x))) ∪
          E.image (fun e x => !(decide (e.1 ∈ x)) && decide (e.2 ∈ x))) ↔
        f ∈ PEqualNP.Outside.L_meta_59368.needSet E := by
      intro f; rw [PEqualNP.Outside.L_meta_59368.needSet_eq_cls E]
    have hraw_eq_cls : ∀ g : Finset (Fin n) → Bool,
        g ∈ ({fun _ => false, fun _ => true} ∪ Finset.univ.image (fun i x => decide (i ∈ x)) ∪
          E.image (fun e x => (decide (e.1 ∈ x) == decide (e.2 ∈ x))) ∪
          E.image (fun e x => !(decide (e.1 ∈ x) == decide (e.2 ∈ x)))) ↔
        g ∈ PEqualNP.Outside.L_meta_59368.rawSet E := by
      intro g; rw [PEqualNP.Outside.L_meta_59368.rawSet_eq_cls E]
    have hdelta_eq : ∀ f : Finset (Fin n) → Bool,
        (fun j : Fin c => ((f (Finset.univ.filter (fun i : Fin n => color i = j))).toNat : ℤ) -
          ((f ∅).toNat : ℤ)) =
        PEqualNP.Outside.L_meta_59368.deltaFn color f := by
      intro f; funext j; dsimp only [PEqualNP.Outside.L_meta_59368.deltaFn]; rw [hcomp_eq j]
    constructor
    · rintro ⟨w, hcm, hval⟩
      have hcm' : PEqualNP.Outside.L_meta_59368.canonMassFn color w =
          PEqualNP.Outside.L_meta_59368.Mstd s P := by
        rw [← hcm_eq w, ← hM_eq]; exact hcm
      have hval' := (PEqualNP.Outside.L_meta_59368.valid_iff_clean n c E color hE hsurj hcomp_ax
        (k * 2 ^ s) hpos w).mp ((PEqualNP.Outside.L_meta_59368.valid_cls_iff n c E color
        (k * 2 ^ s) w).mp hval)
      have hrhs := hmain.mp ⟨w, hcm', hval'⟩
      refine ⟨fun f g hcmp => ?_, fun T => ?_⟩
      · rw [hdist_eq f g]
        rcases hcmp with ⟨h1, h2, h3⟩
        refine hrhs.1 f g ⟨(hneed_eq_cls f).mp h1, ?_, ?_⟩
        · rcases h2 with h2a | ⟨h2b, h2c⟩
          · exact Or.inl ((hraw_eq_cls g).mp h2a)
          · exact Or.inr ⟨(hneed_eq_cls g).mp h2b, h2c⟩
        · rw [← hdelta_eq f, ← hdelta_eq g]; exact h3
      · refine le_trans (hrhs.2 T) (Finset.sum_le_sum fun z _ => ?_)
        refine le_min (min_le_left _ _) (le_trans (min_le_right _ _) (le_of_eq ?_))
        congr 1; ext j
        simp only [Finset.mem_filter, hcomp_eq]
    · rintro ⟨h1, h2⟩
      have hrhs : (∀ f g, PEqualNP.Outside.L_meta_59368.comparablePred E color f g →
          k * 2 ^ s ≤ PEqualNP.Outside.L_meta_59368.distFn
            (PEqualNP.Outside.L_meta_59368.Mstd s P) f g) ∧
          ∀ T : Finset (Fin c), k * T.card ≤ PEqualNP.Outside.L_meta_59368.hallRhsStd color s P T := by
        refine ⟨fun f g hcmp => ?_, fun T => ?_⟩
        · rw [← hdist_eq f g]
          rcases hcmp with ⟨h1a, h2a, h3a⟩
          refine h1 f g ⟨(hneed_eq_cls f).mpr h1a, ?_, ?_⟩
          · rcases h2a with h2b | ⟨h2b, h2c⟩
            · exact Or.inl ((hraw_eq_cls g).mpr h2b)
            · exact Or.inr ⟨(hneed_eq_cls g).mpr h2b, h2c⟩
          · rw [hdelta_eq f, hdelta_eq g]; exact h3a
        · refine le_trans (h2 T) (Finset.sum_le_sum fun z _ => ?_)
          refine le_min (min_le_left _ _) (le_trans (min_le_right _ _) (le_of_eq ?_))
          congr 1; ext j
          simp only [Finset.mem_filter, hcomp_eq]
      rcases hmain.mpr hrhs with ⟨w, hcm', hval'⟩
      refine ⟨w, ?_, (PEqualNP.Outside.L_meta_59368.valid_cls_iff n c E color
        (k * 2 ^ s) w).mpr ((PEqualNP.Outside.L_meta_59368.valid_iff_clean n c E color hE hsurj hcomp_ax
        (k * 2 ^ s) hpos w).mpr hval')⟩
      rw [hcm_eq w, hM_eq]; exact hcm'



