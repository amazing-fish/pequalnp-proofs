import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_607

open scoped Classical

private abbrev BoardCell := Fin 3 × Fin 3
private abbrev Perm3 := Equiv.Perm (Fin 3)

private def oddSign3 (σ : Perm3) : Bool :=
  decide ((Equiv.Perm.sign σ : ℤ) = -1)

private def signInt (σ : Perm3) : ℤ :=
  (Equiv.Perm.sign σ : ℤ)

private def boardParity (M : Finset BoardCell) (σ : Perm3) : Bool :=
  decide (((M.filter (fun e => σ e.1 = e.2)).card % 2) = 1)

private def boardChi (M : Finset BoardCell) (σ : Perm3) : ℤ :=
  if boardParity M σ then -1 else 1

private lemma signInt_eq (σ : Perm3) : signInt σ = if oddSign3 σ then -1 else 1 := by
  revert σ; decide

private lemma boardChi_eq_prod (M : Finset BoardCell) (σ : Perm3) :
    boardChi M σ =
      (if (0, σ 0) ∈ M then (-1 : ℤ) else 1) *
      (if (1, σ 1) ∈ M then (-1 : ℤ) else 1) *
      (if (2, σ 2) ∈ M then (-1 : ℤ) else 1) := by
  have hcard : (M.filter (fun e => σ e.1 = e.2)).card =
      ((Finset.univ : Finset (Fin 3)).filter (fun r => (r, σ r) ∈ M)).card := by
    apply Finset.card_bij (fun e _ => e.1)
    · intro e he
      have h1 := Finset.mem_filter.mp he
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have heq : (e.1, σ e.1) = e := Prod.ext rfl h1.2
      rw [heq]; exact h1.1
    · intro e1 h1 e2 h2 heq
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      exact Prod.ext heq (by rw [← h1', ← h2', heq])
    · intro r hr
      exact ⟨(r, σ r), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).2, rfl⟩, rfl⟩
  have hsum : ((Finset.univ : Finset (Fin 3)).filter (fun r => (r, σ r) ∈ M)).card =
      (if (0, σ 0) ∈ M then 1 else 0) +
      (if (1, σ 1) ∈ M then 1 else 0) +
      (if (2, σ 2) ∈ M then 1 else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_three]
  have hpar : boardParity M σ = decide ((((if (0, σ 0) ∈ M then 1 else 0) +
      (if (1, σ 1) ∈ M then 1 else 0) + (if (2, σ 2) ∈ M then 1 else 0)) % 2) = 1) := by
    dsimp only [boardParity]
    rw [hcard, hsum]
  dsimp only [boardChi]
  rw [hpar]
  by_cases h0 : (0, σ 0) ∈ M <;> by_cases h1 : (1, σ 1) ∈ M <;> by_cases h2 : (2, σ 2) ∈ M <;>
    simp [h0, h1, h2]

private lemma full_board_div_four (M : Finset BoardCell) :
    (4 : ℤ) ∣ ∑ σ : Perm3, signInt σ * boardChi M σ := by
  let p0 : Perm3 := 1
  let p1 : Perm3 := Equiv.swap (1 : Fin 3) 2
  let p2 : Perm3 := Equiv.swap (0 : Fin 3) 1
  let p3 : Perm3 := Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2
  let p4 : Perm3 := Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1
  let p5 : Perm3 := Equiv.swap (0 : Fin 3) 2
  have huniv : (Finset.univ : Finset Perm3) = {p0, p1, p2, p3, p4, p5} := by decide
  rw [huniv]
  rw [Finset.sum_insert (by decide : p0 ∉ ({p1, p2, p3, p4, p5} : Finset Perm3)),
      Finset.sum_insert (by decide : p1 ∉ ({p2, p3, p4, p5} : Finset Perm3)),
      Finset.sum_insert (by decide : p2 ∉ ({p3, p4, p5} : Finset Perm3)),
      Finset.sum_insert (by decide : p3 ∉ ({p4, p5} : Finset Perm3)),
      Finset.sum_insert (by decide : p4 ∉ ({p5} : Finset Perm3)),
      Finset.sum_singleton]
  have hs0 : signInt p0 = 1 := by decide
  have hs1 : signInt p1 = -1 := by decide
  have hs2 : signInt p2 = -1 := by decide
  have hs3 : signInt p3 = 1 := by decide
  have hs4 : signInt p4 = 1 := by decide
  have hs5 : signInt p5 = -1 := by decide
  rw [hs0, hs1, hs2, hs3, hs4, hs5]
  rw [boardChi_eq_prod M p0, boardChi_eq_prod M p1, boardChi_eq_prod M p2,
      boardChi_eq_prod M p3, boardChi_eq_prod M p4, boardChi_eq_prod M p5]
  have hp : p0 0 = 0 ∧ p0 1 = 1 ∧ p0 2 = 2 ∧
      p1 0 = 0 ∧ p1 1 = 2 ∧ p1 2 = 1 ∧
      p2 0 = 1 ∧ p2 1 = 0 ∧ p2 2 = 2 ∧
      p3 0 = 1 ∧ p3 1 = 2 ∧ p3 2 = 0 ∧
      p4 0 = 2 ∧ p4 1 = 0 ∧ p4 2 = 1 ∧
      p5 0 = 2 ∧ p5 1 = 1 ∧ p5 2 = 0 := by decide
  rcases hp with ⟨e00, e01, e02, e10, e11, e12, e20, e21, e22,
    e30, e31, e32, e40, e41, e42, e50, e51, e52⟩
  rw [e00, e01, e02, e10, e11, e12, e20, e21, e22,
      e30, e31, e32, e40, e41, e42, e50, e51, e52]
  let b : Fin 3 → Fin 3 → ℤ := fun r c => if (r, c) ∈ M then 1 else 0
  have hx : ∀ r c : Fin 3, (if (r, c) ∈ M then (-1 : ℤ) else 1) = 1 - 2 * b r c := by
    intro r c; dsimp only [b]; split_ifs <;> norm_num
  simp only [hx]
  refine ⟨(1 - 2 * b 0 0) * ((b 0 1 - b 1 1) * (b 0 2 - b 2 2) - (b 0 2 - b 1 2) * (b 0 1 - b 2 1)) -
      (1 - 2 * b 0 1) * ((b 0 0 - b 1 0) * (b 0 2 - b 2 2) - (b 0 2 - b 1 2) * (b 0 0 - b 2 0)) +
      (1 - 2 * b 0 2) * ((b 0 0 - b 1 0) * (b 0 1 - b 2 1) - (b 0 1 - b 1 1) * (b 0 0 - b 2 0)), ?_⟩
  ring

private lemma full_board_even_odd_card :
    (Finset.univ.filter (fun σ : Perm3 => oddSign3 σ = true)).card = 3 ∧
    (Finset.univ.filter (fun σ : Perm3 => oddSign3 σ = false)).card = 3 := by
  decide

private def cellMaskOfMissing (p : BoardCell) : Finset BoardCell :=
  {(p.1 + 1, p.2 + 1), (p.1 + 2, p.2 + 2)}

private lemma oddSign3_of_missing (p : BoardCell) (σ : Perm3) (h : σ p.1 ≠ p.2) :
    oddSign3 σ = boardParity (cellMaskOfMissing p) σ := by
  revert p σ h; decide

private lemma oddSign3_of_zero_one_true (σ : Perm3) (h : σ 0 = 1) :
    oddSign3 σ = boardParity {(1, 0)} σ := by
  revert σ h; decide

private lemma oddSign3_of_zero_one_false (σ : Perm3) (h : σ 0 ≠ 1) :
    oddSign3 σ = boardParity {(1, 2), (2, 0)} σ := by
  revert σ h; decide

private lemma digits_sum_zero : (Nat.digits 2 0).sum = 0 := by
  simp

private lemma digits_sum_two_mul {k : ℕ} (hk : 0 < k) :
    (Nat.digits 2 (2 * k)).sum = (Nat.digits 2 k).sum := by
  rw [Nat.digits_def' (by omega : 2 ≤ 2) (by omega : 0 < 2 * k)]
  have hmod : (2 * k) % 2 = 0 := by omega
  have hdiv : (2 * k) / 2 = k := by omega
  rw [hmod, hdiv, List.sum_cons, zero_add]

private lemma digits_sum_two_mul_add_one (k : ℕ) :
    (Nat.digits 2 (2 * k + 1)).sum = (Nat.digits 2 k).sum + 1 := by
  rw [Nat.digits_def' (by omega : 2 ≤ 2) (by omega : 0 < 2 * k + 1)]
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [hmod, hdiv, List.sum_cons, add_comm]

private lemma digits_sum_le (n : ℕ) : (Nat.digits 2 n).sum ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n'
    · simp
    · rcases Nat.even_or_odd (n' + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hk_eq : n' + 1 = 2 * k := by omega
        have hk_pos : 0 < k := by omega
        rw [hk_eq, digits_sum_two_mul hk_pos]
        have := ih k (by omega)
        omega
      · rw [hk, digits_sum_two_mul_add_one]
        have := ih k (by omega)
        omega

private lemma digits_sum_pos {n : ℕ} (hn : 0 < n) : 1 ≤ (Nat.digits 2 n).sum := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk_eq : n = 2 * k := by omega
      have hk_pos : 0 < k := by omega
      rw [hk_eq, digits_sum_two_mul hk_pos]
      exact ih k (by omega) hk_pos
    · rw [hk, digits_sum_two_mul_add_one]; omega

private lemma digits_sum_succ_le (n : ℕ) :
    (Nat.digits 2 (n + 1)).sum ≤ (Nat.digits 2 n).sum + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk_eq : n = 2 * k := by omega
      rw [hk_eq, digits_sum_two_mul_add_one]
      rcases k with _ | k'
      · simp
      · rw [digits_sum_two_mul (by omega : 0 < k' + 1)]
    · have h1 : n + 1 = 2 * (k + 1) := by omega
      rw [h1, digits_sum_two_mul (by omega : 0 < k + 1), hk, digits_sum_two_mul_add_one]
      have := ih k (by omega)
      omega

private lemma sub_digits_sum_mono {a b : ℕ} (h : a ≤ b) :
    a - (Nat.digits 2 a).sum ≤ b - (Nat.digits 2 b).sum := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    have hle := digits_sum_le m
    have hle' := digits_sum_le (m + 1)
    have hstep := digits_sum_succ_le m
    change a - (Nat.digits 2 a).sum ≤ m + 1 - (Nat.digits 2 (m + 1)).sum
    omega

private lemma sub_digits_sum_half (m : ℕ) :
    m / 2 + (m / 2 - (Nat.digits 2 (m / 2)).sum) = m - (Nat.digits 2 m).sum := by
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hm : m = 2 * k := by omega
    have hdiv : m / 2 = k := by omega
    rw [hdiv, hm]
    rcases k with _ | k'
    · simp
    · rw [digits_sum_two_mul (by omega : 0 < k' + 1)]
      have := digits_sum_le (k' + 1)
      omega
  · have hdiv : m / 2 = k := by omega
    rw [hdiv, hk, digits_sum_two_mul_add_one]
    have := digits_sum_le k
    omega

private lemma factorial_two_mul_split (k : ℕ) :
    ∃ odd : ℕ, odd % 2 = 1 ∧ (2 * k).factorial = 2 ^ k * k.factorial * odd := by
  induction k with
  | zero => exact ⟨1, by omega, by simp⟩
  | succ k ih =>
    rcases ih with ⟨odd, hodd, hfac⟩
    refine ⟨(2 * k + 1) * odd, by rw [Nat.mul_mod, hodd]; omega, ?_⟩
    have h1 : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
      have heq : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [heq, Nat.factorial_succ, Nat.factorial_succ, mul_assoc]
    rw [h1, hfac, pow_succ, Nat.factorial_succ]
    ring

private lemma legendre_two (n : ℕ) :
    ∃ odd : ℕ, odd % 2 = 1 ∧ n.factorial = 2 ^ (n - (Nat.digits 2 n).sum) * odd := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n'
    · exact ⟨1, by omega, by simp⟩
    · rcases Nat.even_or_odd (n' + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hne : n' + 1 = 2 * k := by omega
        have hk_pos : 0 < k := by omega
        rcases ih k (by omega) with ⟨o1, ho1, hf1⟩
        rcases factorial_two_mul_split k with ⟨o2, ho2, hf2⟩
        refine ⟨o1 * o2, by rw [Nat.mul_mod, ho1, ho2], ?_⟩
        rw [hne, digits_sum_two_mul hk_pos, hf2, hf1]
        have hle := digits_sum_le k
        have hexp : 2 * k - (Nat.digits 2 k).sum = k + (k - (Nat.digits 2 k).sum) := by omega
        rw [hexp, pow_add]; ring
      · rw [hk, digits_sum_two_mul_add_one]
        rcases k with _ | k'
        · exact ⟨1, by omega, by simp⟩
        · rcases ih (2 * (k' + 1)) (by omega) with ⟨o1, ho1, hf1⟩
          refine ⟨(2 * (k' + 1) + 1) * o1, by rw [Nat.mul_mod, ho1]; omega, ?_⟩
          rw [Nat.factorial_succ, hf1, digits_sum_two_mul (by omega : 0 < k' + 1)]
          have hle := digits_sum_le (k' + 1)
          have hexp : 2 * (k' + 1) + 1 - ((Nat.digits 2 (k' + 1)).sum + 1) =
              2 * (k' + 1) - (Nat.digits 2 (k' + 1)).sum := by omega
          rw [hexp]; ring

private lemma not_pow_dvd_choose_mid {t : ℕ} (ht : 0 < t) :
    ¬ (2 ^ (Nat.digits 2 t).sum ∣ Nat.choose (t - 1) (t / 2)) := by
  have hm_le : t / 2 ≤ t - 1 := by omega
  have hch := Nat.choose_mul_factorial_mul_factorial hm_le
  rcases legendre_two (t - 1) with ⟨o1, ho1, hf1⟩
  rcases legendre_two (t / 2) with ⟨o2, ho2, hf2⟩
  rcases legendre_two (t - 1 - t / 2) with ⟨o3, ho3, hf3⟩
  have hexp : (t - 1 - (Nat.digits 2 (t - 1)).sum) =
      (t / 2 - (Nat.digits 2 (t / 2)).sum) +
      (t - 1 - t / 2 - (Nat.digits 2 (t - 1 - t / 2)).sum) +
      ((Nat.digits 2 t).sum - 1) := by
    rcases Nat.even_or_odd t with ⟨k, hk⟩ | ⟨k, hk⟩
    · have ht2 : t = 2 * k := by omega
      have hk1 : 1 ≤ k := by omega
      have hdiv : t / 2 = k := by omega
      have hsub : t - 1 - t / 2 = k - 1 := by omega
      have ht1 : t - 1 = 2 * (k - 1) + 1 := by omega
      rw [hsub, hdiv, ht1, digits_sum_two_mul_add_one, ht2, digits_sum_two_mul (by omega : 0 < k)]
      have hle1 := digits_sum_le k
      have hle2 := digits_sum_le (k - 1)
      have hpos := digits_sum_pos (by omega : 0 < k)
      omega
    · have hdiv : t / 2 = k := by omega
      have hsub : t - 1 - t / 2 = k := by omega
      have ht1 : t - 1 = 2 * k := by omega
      rw [hsub, hdiv, ht1, hk, digits_sum_two_mul_add_one]
      rcases k with _ | k'
      · simp
      · rw [digits_sum_two_mul (by omega : 0 < k' + 1)]
        have hle := digits_sum_le (k' + 1)
        omega
  intro hdvd
  rcases hdvd with ⟨q, hq⟩
  rw [hq, hf1, hf2, hf3, hexp] at hch
  have hspos := digits_sum_pos ht
  have hpow : 2 ^ (Nat.digits 2 t).sum = 2 ^ ((Nat.digits 2 t).sum - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hspos]
  rw [hpow, pow_add, pow_add] at hch
  set P := 2 ^ (t / 2 - (Nat.digits 2 (t / 2)).sum) *
    2 ^ (t - 1 - t / 2 - (Nat.digits 2 (t - 1 - t / 2)).sum) *
    2 ^ ((Nat.digits 2 t).sum - 1)
  have hPpos : 0 < P := by positivity
  have hmul : P * (2 * (q * o2 * o3)) = P * o1 := by
    calc P * (2 * (q * o2 * o3))
        = (2 ^ ((Nat.digits 2 t).sum - 1) * 2 * q) *
            (2 ^ (t / 2 - (Nat.digits 2 (t / 2)).sum) * o2) *
            (2 ^ (t - 1 - t / 2 - (Nat.digits 2 (t - 1 - t / 2)).sum) * o3) := by ring
      _ = P * o1 := by rw [hch]
  have heq : 2 * (q * o2 * o3) = o1 := Nat.eq_of_mul_eq_mul_left hPpos hmul
  omega

private lemma alt_sum_choose_tail (t : ℕ) (ht : 0 < t) (m : ℕ) (hm : m ≤ t - 1) :
    (∑ k ∈ Finset.Icc (m + 1) t, ((-1 : ℤ) ^ k * (Nat.choose t k : ℤ))) =
      (-1 : ℤ) ^ (m + 1) * (Nat.choose (t - 1) m : ℤ) := by
  have hsum : ∀ j : ℕ, j ≤ t - 1 - m →
      (∑ k ∈ Finset.Icc (m + 1) (m + 1 + j), ((-1 : ℤ) ^ k * (Nat.choose t k : ℤ))) =
      (-1 : ℤ) ^ (m + 1) * (Nat.choose (t - 1) m : ℤ) +
      (-1 : ℤ) ^ (m + 1 + j) * (Nat.choose (t - 1) (m + 1 + j) : ℤ) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
      have hpas : Nat.choose t (m + 1) = Nat.choose (t - 1) m + Nat.choose (t - 1) (m + 1) := by
        cases t with
        | zero => omega
        | succ t' => exact Nat.choose_succ_succ t' m
      rw [hpas, Nat.cast_add]; ring
    | succ j ih =>
      intro hj
      have hsplit : Finset.Icc (m + 1) (m + 1 + (j + 1)) =
          insert (m + 1 + (j + 1)) (Finset.Icc (m + 1) (m + 1 + j)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnm : m + 1 + (j + 1) ∉ Finset.Icc (m + 1) (m + 1 + j) := by
        simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnm, ih (by omega)]
      have hpas : Nat.choose t (m + 1 + (j + 1)) =
          Nat.choose (t - 1) (m + 1 + j) + Nat.choose (t - 1) (m + 1 + (j + 1)) := by
        cases t with
        | zero => omega
        | succ t' => exact Nat.choose_succ_succ t' (m + 1 + j)
      rw [hpas, Nat.cast_add]
      have hpow : (-1 : ℤ) ^ (m + 1 + (j + 1)) = -((-1 : ℤ) ^ (m + 1 + j)) := by
        have : m + 1 + (j + 1) = (m + 1 + j) + 1 := by omega
        rw [this, pow_succ]; ring
      rw [hpow]; ring
  have hfin := hsum (t - 1 - m) le_rfl
  have heq : m + 1 + (t - 1 - m) = t := by omega
  rw [heq] at hfin
  have hzero : Nat.choose (t - 1) t = 0 := Nat.choose_eq_zero_of_lt (by omega)
  rw [hzero, Nat.cast_zero, mul_zero, add_zero] at hfin
  exact hfin

private lemma alt_sum_maj_bool (t : ℕ) (ht : 0 < t) :
    (∑ b ∈ (Finset.univ : Finset (Fin t → Bool)).filter
        (fun b => t < 2 * (Finset.univ.filter (fun i : Fin t => b i = true)).card),
      ∏ i : Fin t, if b i then (-1 : ℤ) else 1) =
    (-1 : ℤ) ^ (t / 2 + 1) * (Nat.choose (t - 1) (t / 2) : ℤ) := by
  let wt : (Fin t → Bool) → ℕ := fun b => (Finset.univ.filter (fun i : Fin t => b i = true)).card
  have hprod : ∀ b : Fin t → Bool, (∏ i : Fin t, if b i then (-1 : ℤ) else 1) = (-1 : ℤ) ^ wt b := by
    intro b
    have hsplit : Finset.univ =
        (Finset.univ.filter (fun i : Fin t => b i = true)) ∪
        (Finset.univ.filter (fun i : Fin t => b i = false)) := by
      ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      cases b i <;> simp
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin t => b i = true))
        (Finset.univ.filter (fun i : Fin t => b i = false)) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
      rw [e1] at e2; exact Bool.noConfusion e2
    conv_lhs => rw [hsplit, Finset.prod_union hdisj]
    have p1 : (∏ i ∈ Finset.univ.filter (fun i : Fin t => b i = true),
        if b i then (-1 : ℤ) else 1) = (-1 : ℤ) ^ wt b := by
      rw [Finset.prod_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2])]
      simp [wt]
    have p2 : (∏ i ∈ Finset.univ.filter (fun i : Fin t => b i = false),
        if b i then (-1 : ℤ) else 1) = 1 := by
      rw [Finset.prod_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2])]
      simp
    rw [p1, p2, mul_one]
  have hfib : ∀ k : ℕ, (Finset.univ.filter (fun b : Fin t → Bool => wt b = k)).card =
      Nat.choose t k := by
    intro k
    have hbij : (Finset.univ.filter (fun b : Fin t → Bool => wt b = k)).card =
        (Finset.powersetCard k (Finset.univ : Finset (Fin t))).card := by
      apply Finset.card_bij (fun b _ => Finset.univ.filter (fun i : Fin t => b i = true))
      · intro b hb
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hb).2⟩
      · intro b1 _ b2 _ heq
        funext i
        have hi : i ∈ Finset.univ.filter (fun j => b1 j = true) ↔
            i ∈ Finset.univ.filter (fun j => b2 j = true) := by rw [heq]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        cases hb1 : b1 i <;> cases hb2 : b2 i <;> simp_all
      · intro S hS
        refine ⟨fun i => decide (i ∈ S), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hf : Finset.univ.filter (fun i : Fin t => decide (i ∈ S) = true) = S := by
            ext i; simp
          dsimp only [wt]; rw [hf]
          exact (Finset.mem_powersetCard.mp hS).2
        · ext i; simp
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hgroup : (∑ b ∈ (Finset.univ : Finset (Fin t → Bool)).filter (fun b => t < 2 * wt b),
      (-1 : ℤ) ^ wt b) =
      ∑ k ∈ Finset.Icc (t / 2 + 1) t, ((-1 : ℤ) ^ k * (Nat.choose t k : ℤ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := wt) (t := Finset.Icc (t / 2 + 1) t)]
    · apply Finset.sum_congr rfl; intro k hk
      have hflt : ((Finset.univ : Finset (Fin t → Bool)).filter (fun b => t < 2 * wt b)).filter
          (fun b => wt b = k) = Finset.univ.filter (fun b : Fin t → Bool => wt b = k) := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hk1 := (Finset.mem_Icc.mp hk).1
        constructor
        · exact And.right
        · intro hwk; exact ⟨by omega, hwk⟩
      rw [hflt, Finset.sum_congr rfl (fun b hb => by rw [(Finset.mem_filter.mp hb).2])]
      rw [Finset.sum_const, hfib k, nsmul_eq_mul, mul_comm]
    · intro b hb
      have hgt := (Finset.mem_filter.mp hb).2
      have hle : wt b ≤ t := by
        calc wt b ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_filter_le _ _
          _ = t := by simp
      exact Finset.mem_Icc.mpr ⟨by omega, hle⟩
  rw [Finset.sum_congr rfl (fun b _ => hprod b), hgroup]
  exact alt_sum_choose_tail t ht (t / 2) (by omega)

private def readE {t : ℕ} (M : Finset (Fin t × BoardCell)) (π : Fin t → Perm3) : Bool :=
  decide (((M.filter (fun e => π e.1 e.2.1 = e.2.2)).card % 2) = 1)

private def pastFn {d : ℕ} (a : Fin d → Bool) (i : Fin d) (j : Fin i.val) : Bool :=
  a ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩

private lemma readE_symmDiff {t : ℕ} (M1 M2 : Finset (Fin t × BoardCell)) (π : Fin t → Perm3) :
    readE (symmDiff M1 M2) π = Bool.xor (readE M1 π) (readE M2 π) := by
  let P : Fin t × BoardCell → Prop := fun e => π e.1 e.2.1 = e.2.2
  have h1 : (symmDiff M1 M2).filter P = (M1 \ M2).filter P ∪ (M2 \ M1).filter P := by
    ext e; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_symmDiff]; tauto
  have hd1 : Disjoint ((M1 \ M2).filter P) ((M2 \ M1).filter P) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1
  have hM1 : M1.filter P = (M1 \ M2).filter P ∪ (M1 ∩ M2).filter P := by
    ext e; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hdM1 : Disjoint ((M1 \ M2).filter P) ((M1 ∩ M2).filter P) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2
      (Finset.mem_inter.mp (Finset.mem_filter.mp h2).1).2
  have hM2 : M2.filter P = (M2 \ M1).filter P ∪ (M1 ∩ M2).filter P := by
    ext e; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hdM2 : Disjoint ((M2 \ M1).filter P) ((M1 ∩ M2).filter P) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2
      (Finset.mem_inter.mp (Finset.mem_filter.mp h2).1).1
  have hc1 : ((symmDiff M1 M2).filter P).card = ((M1 \ M2).filter P).card + ((M2 \ M1).filter P).card := by
    rw [h1, Finset.card_union_of_disjoint hd1]
  have hcM1 : (M1.filter P).card = ((M1 \ M2).filter P).card + ((M1 ∩ M2).filter P).card := by
    rw [hM1, Finset.card_union_of_disjoint hdM1]
  have hcM2 : (M2.filter P).card = ((M2 \ M1).filter P).card + ((M1 ∩ M2).filter P).card := by
    rw [hM2, Finset.card_union_of_disjoint hdM2]
  dsimp only [readE]
  by_cases b1 : (M1.filter P).card % 2 = 1 <;> by_cases b2 : (M2.filter P).card % 2 = 1
  · have h0 : ((symmDiff M1 M2).filter P).card % 2 ≠ 1 := by omega
    simp [P, b1, b2, h0]
  · have h0 : ((symmDiff M1 M2).filter P).card % 2 = 1 := by omega
    simp [P, b1, b2, h0]
  · have h0 : ((symmDiff M1 M2).filter P).card % 2 = 1 := by omega
    simp [P, b1, b2, h0]
  · have h0 : ((symmDiff M1 M2).filter P).card % 2 ≠ 1 := by omega
    simp [P, b1, b2, h0]

private def sliceBoard {t : ℕ} (M : Finset (Fin t × BoardCell)) (i : Fin t) : Finset BoardCell :=
  (M.filter (fun e => e.1 = i)).image Prod.snd

private lemma chi_readE_eq_prod {t : ℕ} (M : Finset (Fin t × BoardCell)) (π : Fin t → Perm3) :
    (if readE M π then (-1 : ℤ) else 1) = ∏ i : Fin t, boardChi (sliceBoard M i) (π i) := by
  have hcard : (M.filter (fun e => π e.1 e.2.1 = e.2.2)).card =
      ∑ i : Fin t, ((sliceBoard M i).filter (fun p => π i p.1 = p.2)).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_const, smul_eq_mul, mul_one]
    apply Finset.card_bij (fun e _ => e.2)
    · intro e he
      have h1 := Finset.mem_filter.mp he
      have h2 := Finset.mem_filter.mp h1.1
      refine Finset.mem_filter.mpr ⟨?_, by rw [← h1.2]; exact h2.2⟩
      exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨h2.1, h1.2⟩, rfl⟩
    · intro e1 h1 e2 h2 heq
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      exact Prod.ext (h1'.trans h2'.symm) heq
    · intro p hp
      have hp1 := Finset.mem_filter.mp hp
      rcases Finset.mem_image.mp hp1.1 with ⟨e, he, rfl⟩
      have he1 := Finset.mem_filter.mp he
      refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he1.1, ?_⟩, he1.2⟩, rfl⟩
      rw [he1.2]; exact hp1.2
  have hprod_pow : ∀ (s : Finset (Fin t)) (f : Fin t → ℕ),
      (∏ i ∈ s, if f i % 2 = 1 then (-1 : ℤ) else 1) =
      if (∑ i ∈ s, f i) % 2 = 1 then (-1 : ℤ) else 1 := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]
      by_cases h1 : f i % 2 = 1 <;> by_cases h2 : (∑ j ∈ s, f j) % 2 = 1
      · have h3 : ¬ ((f i + ∑ j ∈ s, f j) % 2 = 1) := by omega
        simp [h1, h2, h3]
      · have h3 : (f i + ∑ j ∈ s, f j) % 2 = 1 := by omega
        simp [h1, h2, h3]
      · have h3 : (f i + ∑ j ∈ s, f j) % 2 = 1 := by omega
        simp [h1, h2, h3]
      · have h3 : ¬ ((f i + ∑ j ∈ s, f j) % 2 = 1) := by omega
        simp [h1, h2, h3]
  have hp := hprod_pow Finset.univ (fun i => ((sliceBoard M i).filter (fun p => π i p.1 = p.2)).card)
  rw [← hcard] at hp
  dsimp only [readE, boardChi, boardParity]
  convert hp.symm using 1
  · split_ifs <;> simp_all
  · apply Finset.prod_congr rfl; intro i _; split_ifs <;> simp_all

private lemma trace_exists_unique {t d : ℕ}
    (ask : (i : Fin d) → (Fin i.val → Bool) → Finset (Fin t × BoardCell))
    (π : Fin t → Perm3) :
    ∃! a : Fin d → Bool, ∀ i : Fin d, a i = readE (ask i (pastFn a i)) π := by
  have hrec : ∀ (k : ℕ) (hkd : k ≤ d),
      ∃! a : Fin k → Bool, ∀ i : Fin k,
        a i = readE (ask ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkd⟩
          (fun j => a ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)) π := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun b _ => funext (fun i => Fin.elim0 i)⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨a0, ha0, huniq0⟩
      let nextVal : Bool := readE (ask ⟨k, hk⟩ a0) π
      let a1 : Fin (k + 1) → Bool := Fin.snoc (α := fun _ => Bool) a0 nextVal
      have ha1 : ∀ i : Fin (k + 1),
          a1 i = readE (ask ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩
            (fun j => a1 ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)) π := by
        intro i
        by_cases hi : i.val < k
        · have hi_eq : i = Fin.castSucc ⟨i.val, hi⟩ := Fin.ext rfl
          rw [hi_eq]
          dsimp only [a1]
          rw [Fin.snoc_castSucc]
          have harg : (fun j : Fin i.val => Fin.snoc (α := fun _ => Bool) a0 nextVal ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) =
              (fun j : Fin i.val => a0 ⟨j.val, Nat.lt_trans j.isLt hi⟩) := by
            funext j
            have hj : (⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ : Fin (k + 1)) =
                Fin.castSucc ⟨j.val, Nat.lt_trans j.isLt hi⟩ := Fin.ext rfl
            rw [hj, Fin.snoc_castSucc]
          simpa only [Fin.val_castSucc, harg] using ha0 ⟨i.val, hi⟩
        · have hi_eq : i = Fin.last k := Fin.ext (by simp only [Fin.val_last]; omega)
          rw [hi_eq]
          dsimp only [a1]
          rw [Fin.snoc_last]
          have harg : (fun j : Fin k => Fin.snoc (α := fun _ => Bool) a0 nextVal ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self k)⟩) = a0 := by
            funext j
            have hj : (⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self k)⟩ : Fin (k + 1)) = Fin.castSucc j :=
              Fin.ext rfl
            rw [hj, Fin.snoc_castSucc]
          simp only [Fin.val_last, harg]; rfl
      refine ⟨a1, ha1, fun b hb => ?_⟩
      let b0 : Fin k → Bool := fun j => b (Fin.castSucc j)
      have hb0 : ∀ i : Fin k,
          b0 i = readE (ask ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by omega)⟩
            (fun j => b0 ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)) π := by
        intro i
        exact hb (Fin.castSucc i)
      have hb0_eq : b0 = a0 := huniq0 b0 hb0
      funext i
      by_cases hi : i.val < k
      · have hi_eq : i = Fin.castSucc ⟨i.val, hi⟩ := Fin.ext rfl
        rw [hi_eq]
        change b0 ⟨i.val, hi⟩ = Fin.snoc (α := fun _ => Bool) a0 nextVal (Fin.castSucc ⟨i.val, hi⟩)
        rw [hb0_eq, Fin.snoc_castSucc]
      · have hi_eq : i = Fin.last k := Fin.ext (by simp only [Fin.val_last]; omega)
        rw [hi_eq, hb (Fin.last k)]
        dsimp only [a1]
        rw [Fin.snoc_last]
        have harg : (fun j : Fin k => b ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self k)⟩) = a0 := by
          funext j
          have hj : (⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self k)⟩ : Fin (k + 1)) = Fin.castSucc j :=
            Fin.ext rfl
          rw [hj]; exact congrFun hb0_eq j
        simp only [Fin.val_last, harg]; rfl
  exact hrec d le_rfl

private lemma leaf_indicator_expand {t d : ℕ}
    (M : Fin d → Finset (Fin t × BoardCell)) (a : Fin d → Bool) (π : Fin t → Perm3) :
    (if ∀ j : Fin d, readE (M j) π = a j then (2 : ℤ) ^ d else 0) =
    ∑ S : Finset (Fin d),
      (∏ j ∈ S, if a j then (-1 : ℤ) else 1) *
      (∏ j ∈ S, if readE (M j) π then (-1 : ℤ) else 1) := by
  have hprod : (∏ j : Fin d, (1 + (if a j then (-1 : ℤ) else 1) *
      (if readE (M j) π then (-1 : ℤ) else 1))) =
      if ∀ j : Fin d, readE (M j) π = a j then (2 : ℤ) ^ d else 0 := by
    by_cases hall : ∀ j : Fin d, readE (M j) π = a j
    · rw [if_pos hall]
      have hterm : ∀ j : Fin d,
          1 + (if a j then (-1 : ℤ) else 1) * (if readE (M j) π then (-1 : ℤ) else 1) = 2 := by
        intro j; rw [hall j]; cases a j <;> decide
      rw [Finset.prod_congr rfl (fun j _ => hterm j), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · rw [if_neg hall]
      have hex : ∃ j : Fin d, readE (M j) π ≠ a j := by
        by_contra h; exact hall (fun j => by by_contra hne; exact h ⟨j, hne⟩)
      rcases hex with ⟨j0, hj0⟩
      apply Finset.prod_eq_zero (Finset.mem_univ j0)
      cases ha : a j0 <;> cases hr : readE (M j0) π <;> simp_all
  rw [← hprod, Finset.prod_one_add]
  apply Finset.sum_congr rfl; intro S _
  rw [Finset.prod_mul_distrib]

private lemma prod_chi_readE_eq {t d : ℕ}
    (M : Fin d → Finset (Fin t × BoardCell)) (S : Finset (Fin d)) :
    ∃ MS : Finset (Fin t × BoardCell), ∀ π : Fin t → Perm3,
      (∏ j ∈ S, if readE (M j) π then (-1 : ℤ) else 1) =
        if readE MS π then (-1 : ℤ) else 1 := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨∅, fun π => ?_⟩
    simp [readE]
  | @insert j S hj ih =>
    rcases ih with ⟨MS, hMS⟩
    refine ⟨symmDiff (M j) MS, fun π => ?_⟩
    rw [Finset.prod_insert hj, hMS π, readE_symmDiff]
    cases readE (M j) π <;> cases readE MS π <;> decide

private lemma lower_bound_part (t d : ℕ) (H : Fin t → Finset BoardCell)
    (hboth : ∀ i b, ∃ σ : Perm3, (∀ r, (r, σ r) ∈ H i) ∧ oddSign3 σ = b)
    (ask : (i : Fin d) → (Fin i.val → Bool) → Finset (Fin t × BoardCell))
    (out : (Fin d → Bool) → Bool)
    (hworks : ∀ (π : Fin t → Perm3) (a : Fin d → Bool),
      (∀ i r, (r, π i r) ∈ H i) →
      (∀ i, a i = readE (ask i (pastFn a i)) π) →
      out a = decide (t < 2 * (Finset.univ.filter (fun i : Fin t => oddSign3 (π i) = true)).card)) :
    (if t = 0 then 0 else
      ((Finset.univ : Finset (Fin t)).filter (fun i => H i = Finset.univ)).card +
      (t - (Nat.digits 2 t).sum) + 1) ≤ d := by
  by_cases ht0 : t = 0
  · simp [ht0]
  rw [if_neg ht0]
  have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
  let full := (Finset.univ : Finset (Fin t)).filter (fun i => H i = Finset.univ)
  let q := full.card
  let D : Fin t → Finset Perm3 := fun i =>
    if H i = Finset.univ then Finset.univ
    else {Classical.choose (hboth i false), Classical.choose (hboth i true)}
  have hD_legal : ∀ i σ, σ ∈ D i → ∀ r, (r, σ r) ∈ H i := by
    intro i σ hσ r
    dsimp only [D] at hσ
    by_cases hf : H i = Finset.univ
    · rw [hf]; exact Finset.mem_univ _
    · rw [if_neg hf] at hσ
      rcases Finset.mem_insert.mp hσ with rfl | h1
      · exact (Classical.choose_spec (hboth i false)).1 r
      · rw [Finset.mem_singleton.mp h1]
        exact (Classical.choose_spec (hboth i true)).1 r
  have hD_count : ∀ i b, (D i |>.filter (fun σ => oddSign3 σ = b)).card =
      if H i = Finset.univ then 3 else 1 := by
    intro i b
    dsimp only [D]
    by_cases hf : H i = Finset.univ
    · rw [if_pos hf, if_pos hf]
      cases b
      · exact full_board_even_odd_card.2
      · exact full_board_even_odd_card.1
    · rw [if_neg hf, if_neg hf]
      have h0 := (Classical.choose_spec (hboth i false)).2
      have h1 := (Classical.choose_spec (hboth i true)).2
      cases b
      · have hfilt : ({Classical.choose (hboth i false), Classical.choose (hboth i true)} : Finset Perm3).filter
            (fun σ => oddSign3 σ = false) = {Classical.choose (hboth i false)} := by
          ext σ
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hs⟩
            · rfl
            · rw [h1] at hs; exact Bool.noConfusion hs
          · rintro rfl; exact ⟨Or.inl rfl, h0⟩
        rw [hfilt, Finset.card_singleton]
      · have hfilt : ({Classical.choose (hboth i false), Classical.choose (hboth i true)} : Finset Perm3).filter
            (fun σ => oddSign3 σ = true) = {Classical.choose (hboth i true)} := by
          ext σ
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hs⟩
            · rw [h0] at hs; exact Bool.noConfusion hs
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, h1⟩
        rw [hfilt, Finset.card_singleton]
  have hD_div : ∀ (i : Fin t) (M : Finset BoardCell),
      (if H i = Finset.univ then (4 : ℤ) else 2) ∣ ∑ σ ∈ D i, signInt σ * boardChi M σ := by
    intro i M
    dsimp only [D]
    by_cases hf : H i = Finset.univ
    · rw [if_pos hf, if_pos hf]
      exact full_board_div_four M
    · rw [if_neg hf, if_neg hf]
      have h0 := (Classical.choose_spec (hboth i false)).2
      have h1 := (Classical.choose_spec (hboth i true)).2
      have hne : Classical.choose (hboth i false) ≠ Classical.choose (hboth i true) := by
        intro heq; rw [heq, h1] at h0; exact Bool.noConfusion h0
      rw [Finset.sum_pair hne]
      have hs0 : signInt (Classical.choose (hboth i false)) = 1 := by rw [signInt_eq, h0]; rfl
      have hs1 : signInt (Classical.choose (hboth i true)) = -1 := by rw [signInt_eq, h1]; rfl
      rw [hs0, hs1]
      dsimp only [boardChi]
      cases boardParity M (Classical.choose (hboth i false)) <;>
      cases boardParity M (Classical.choose (hboth i true)) <;> decide
  let Ω : Finset (Fin t → Perm3) := Fintype.piFinset D
  let χ : (Fin t → Perm3) → ℤ := fun π => ∏ i : Fin t, signInt (π i)
  let A : ℤ := ∑ π ∈ Ω.filter (fun π => t < 2 * (Finset.univ.filter (fun i : Fin t => oddSign3 (π i) = true)).card), χ π
  have hA_val : A = (3 : ℤ) ^ q * ((-1 : ℤ) ^ (t / 2 + 1) * (Nat.choose (t - 1) (t / 2) : ℤ)) := by
    let sgn : (Fin t → Perm3) → (Fin t → Bool) := fun π i => oddSign3 (π i)
    rw [← alt_sum_maj_bool t ht_pos, Finset.mul_sum]
    dsimp only [A]
    rw [← Finset.sum_fiberwise_of_maps_to (g := sgn)
      (t := (Finset.univ : Finset (Fin t → Bool)).filter
        (fun b => t < 2 * (Finset.univ.filter (fun i : Fin t => b i = true)).card))]
    · apply Finset.sum_congr rfl; intro b hb
      have hfib_eq : (Ω.filter (fun π => t < 2 * (Finset.univ.filter (fun i : Fin t => oddSign3 (π i) = true)).card)).filter
          (fun π => sgn π = b) = Fintype.piFinset (fun i => (D i).filter (fun σ => oddSign3 σ = b i)) := by
        ext π
        simp only [Finset.mem_filter, Ω, Fintype.mem_piFinset]
        constructor
        · rintro ⟨⟨hπD, _⟩, hsgn⟩ i
          exact ⟨hπD i, congrFun hsgn i⟩
        · intro hall
          have hsgn : sgn π = b := funext (fun i => (hall i).2)
          refine ⟨⟨fun i => (hall i).1, ?_⟩, hsgn⟩
          have hb_gt := (Finset.mem_filter.mp hb).2
          have h1 : ∀ i, oddSign3 (π i) = b i := congrFun hsgn
          simpa only [h1] using hb_gt
      have hχ_const : ∀ π ∈ Fintype.piFinset (fun i => (D i).filter (fun σ => oddSign3 σ = b i)),
          χ π = ∏ i : Fin t, if b i then (-1 : ℤ) else 1 := by
        intro π hπ
        apply Finset.prod_congr rfl; intro i _
        rw [signInt_eq, (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hπ) i)).2]
      rw [hfib_eq, Finset.sum_congr rfl hχ_const, Finset.sum_const, nsmul_eq_mul]
      have hcard_fib : (Fintype.piFinset (fun i => (D i).filter (fun σ => oddSign3 σ = b i))).card = 3 ^ q := by
        rw [Fintype.card_piFinset]
        have h1 : (∏ i : Fin t, ((D i).filter (fun σ => oddSign3 σ = b i)).card) =
            ∏ i : Fin t, if H i = Finset.univ then 3 else 1 :=
          Finset.prod_congr rfl (fun i _ => hD_count i (b i))
        rw [h1, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      rw [hcard_fib]; push_cast; rfl
    · intro π hπ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hπ).2⟩
  have hpow_div : ∀ M : Finset (Fin t × BoardCell),
      (2 : ℤ) ^ (t + q) ∣ ∑ π ∈ Ω, χ π * (if readE M π then (-1 : ℤ) else 1) := by
    intro M
    have hfact : (∑ π ∈ Ω, χ π * (if readE M π then (-1 : ℤ) else 1)) =
        ∏ i : Fin t, ∑ σ ∈ D i, signInt σ * boardChi (sliceBoard M i) σ := by
      have h1 : ∀ π ∈ Ω, χ π * (if readE M π then (-1 : ℤ) else 1) =
          ∏ i : Fin t, signInt (π i) * boardChi (sliceBoard M i) (π i) := by
        intro π _
        rw [chi_readE_eq_prod, ← Finset.prod_mul_distrib]
      rw [Finset.sum_congr rfl h1]
      let g : Fin t → Perm3 → ℤ := fun i σ => if σ ∈ D i then signInt σ * boardChi (sliceBoard M i) σ else 0
      have hrhs : (∏ i : Fin t, ∑ σ ∈ D i, signInt σ * boardChi (sliceBoard M i) σ) =
          ∏ i : Fin t, ∑ σ : Perm3, g i σ := by
        apply Finset.prod_congr rfl; intro i _
        dsimp only [g]; rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [hrhs, Fintype.prod_sum]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ Ω)]
      · apply Finset.sum_congr rfl; intro x hx
        apply Finset.prod_congr rfl; intro i _
        have hxi : x i ∈ D i := (Fintype.mem_piFinset.mp hx) i
        dsimp only [g]; simp [hxi]
      · intro x _ hx
        have hex : ∃ i : Fin t, x i ∉ D i := by
          by_contra hall
          apply hx; exact Fintype.mem_piFinset.mpr (fun i => by by_contra hni; exact hall ⟨i, hni⟩)
        rcases hex with ⟨i0, hi0⟩
        apply Finset.prod_eq_zero (Finset.mem_univ i0)
        dsimp only [g]; simp [hi0]
    rw [hfact]
    have hprod_div : (∏ i : Fin t, if H i = Finset.univ then (4 : ℤ) else 2) ∣
        ∏ i : Fin t, ∑ σ ∈ D i, signInt σ * boardChi (sliceBoard M i) σ :=
      Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => hD_div i (sliceBoard M i))
    have hpow_eq : (∏ i : Fin t, if H i = Finset.univ then (4 : ℤ) else 2) = (2 : ℤ) ^ (t + q) := by
      have h2 : ∀ i : Fin t, (if H i = Finset.univ then (4 : ℤ) else 2) =
          2 * (if H i = Finset.univ then (2 : ℤ) else 1) := by
        intro i; split_ifs <;> norm_num
      rw [Finset.prod_congr rfl (fun i _ => h2 i), Finset.prod_mul_distrib,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, ← pow_add]
    rwa [hpow_eq] at hprod_div
  have h2dA_div : (2 : ℤ) ^ (t + q) ∣ (2 : ℤ) ^ d * A := by
    have hpart : (2 : ℤ) ^ d * A =
        ∑ a ∈ Finset.univ.filter (fun a : Fin d → Bool => out a = true),
          ∑ π ∈ Ω, χ π * (if ∀ j : Fin d, readE (ask j (pastFn a j)) π = a j then (2 : ℤ) ^ d else 0) := by
      rw [Finset.sum_comm]
      have hinner : ∀ π ∈ Ω,
          (∑ a ∈ Finset.univ.filter (fun a : Fin d → Bool => out a = true),
            χ π * (if ∀ j : Fin d, readE (ask j (pastFn a j)) π = a j then (2 : ℤ) ^ d else 0)) =
          if t < 2 * (Finset.univ.filter (fun i : Fin t => oddSign3 (π i) = true)).card
          then (2 : ℤ) ^ d * χ π else 0 := by
        intro π hπ
        rcases trace_exists_unique ask π with ⟨a0, ha0, huniq⟩
        have hout0 : out a0 = decide (t < 2 * (Finset.univ.filter (fun i : Fin t => oddSign3 (π i) = true)).card) :=
          hworks π a0 (fun i r => hD_legal i (π i) ((Fintype.mem_piFinset.mp hπ) i) r) ha0
        have hcond : ∀ a : Fin d → Bool, (∀ j : Fin d, readE (ask j (pastFn a j)) π = a j) ↔ a = a0 := by
          intro a
          constructor
          · intro hall; exact huniq a (fun j => (hall j).symm)
          · rintro rfl j; exact (ha0 j).symm
        have hpt : ∀ a : Fin d → Bool,
            χ π * (if ∀ j : Fin d, readE (ask j (pastFn a j)) π = a j then (2 : ℤ) ^ d else 0) =
            if a = a0 then (2 : ℤ) ^ d * χ π else 0 := by
          intro a
          by_cases ha : a = a0
          · rw [if_pos ((hcond a).mpr ha), if_pos ha]; ring
          · rw [if_neg (mt (hcond a).mp ha), if_neg ha, mul_zero]
        rw [Finset.sum_congr rfl (fun a _ => hpt a), Finset.sum_ite_eq']
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hout0, decide_eq_true_eq]
      rw [Finset.sum_congr rfl hinner]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
    rw [hpart]
    apply Finset.dvd_sum; intro a _
    have hexp : (∑ π ∈ Ω, χ π * (if ∀ j : Fin d, readE (ask j (pastFn a j)) π = a j then (2 : ℤ) ^ d else 0)) =
        ∑ S : Finset (Fin d), (∏ j ∈ S, if a j then (-1 : ℤ) else 1) *
          ∑ π ∈ Ω, χ π * (∏ j ∈ S, if readE (ask j (pastFn a j)) π then (-1 : ℤ) else 1) := by
      have h1 : ∀ π ∈ Ω,
          χ π * (if ∀ j : Fin d, readE (ask j (pastFn a j)) π = a j then (2 : ℤ) ^ d else 0) =
          ∑ S : Finset (Fin d), (∏ j ∈ S, if a j then (-1 : ℤ) else 1) *
            (χ π * (∏ j ∈ S, if readE (ask j (pastFn a j)) π then (-1 : ℤ) else 1)) := by
        intro π _
        rw [leaf_indicator_expand (fun j => ask j (pastFn a j)) a π, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro S _; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro S _
      rw [← Finset.mul_sum]
    rw [hexp]
    apply Finset.dvd_sum; intro S _
    apply dvd_mul_of_dvd_right
    rcases prod_chi_readE_eq (fun j => ask j (pastFn a j)) S with ⟨MS, hMS⟩
    rw [Finset.sum_congr rfl (fun π _ => by rw [hMS π])]
    exact hpow_div MS
  by_contra hlt
  have hle_exp : d + (Nat.digits 2 t).sum ≤ t + q := by
    have := digits_sum_le t
    dsimp only [q, full]
    omega
  have hdvd_nat : 2 ^ (t + q) ∣ (2 ^ d * (3 ^ q * Nat.choose (t - 1) (t / 2))) := by
    have hnat := Int.natAbs_dvd_natAbs.mpr h2dA_div
    rw [hA_val] at hnat
    have habsL : ((2 : ℤ) ^ (t + q)).natAbs = 2 ^ (t + q) := by
      rw [Int.natAbs_pow]; norm_num
    have habsR : ((2 : ℤ) ^ d * ((3 : ℤ) ^ q * ((-1 : ℤ) ^ (t / 2 + 1) * (Nat.choose (t - 1) (t / 2) : ℤ)))).natAbs =
        2 ^ d * (3 ^ q * Nat.choose (t - 1) (t / 2)) := by
      simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul,
        Int.natAbs_natCast]
      norm_num
    rwa [habsL, habsR] at hnat
  have hdvd_sub : 2 ^ (d + (Nat.digits 2 t).sum) ∣ 2 ^ d * (3 ^ q * Nat.choose (t - 1) (t / 2)) :=
    dvd_trans (Nat.pow_dvd_pow 2 hle_exp) hdvd_nat
  rw [pow_add] at hdvd_sub
  have hdvd_3c : 2 ^ (Nat.digits 2 t).sum ∣ 3 ^ q * Nat.choose (t - 1) (t / 2) :=
    (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ d)).mp hdvd_sub
  have hcop : Nat.Coprime (2 ^ (Nat.digits 2 t).sum) (3 ^ q) :=
    Nat.Coprime.pow _ _ (by decide)
  have hdvd_c : 2 ^ (Nat.digits 2 t).sum ∣ Nat.choose (t - 1) (t / 2) :=
    hcop.dvd_of_dvd_mul_left hdvd_3c
  exact not_pow_dvd_choose_mid ht_pos hdvd_c

private inductive DTree (t : ℕ) : ℕ → Type
  | leaf : Bool → DTree t 0
  | node {k : ℕ} : Finset (Fin t × BoardCell) → (Bool → DTree t k) → DTree t (k + 1)

private def DTree.castEq {t n m : ℕ} (h : n = m) (T : DTree t n) : DTree t m :=
  h ▸ T

private def DTree.ask {t : ℕ} : {d : ℕ} → DTree t d → (i : Fin d) → (Fin i.val → Bool) → Finset (Fin t × BoardCell)
  | 0, .leaf _, i, _ => Fin.elim0 i
  | _ + 1, .node M next, i, p =>
    Fin.cases (motive := fun idx => (Fin idx.val → Bool) → Finset (Fin t × BoardCell))
      (fun _ => M)
      (fun j q => (next (q ⟨0, Nat.zero_lt_succ j.val⟩)).ask j
        (fun l => q ⟨l.val + 1, Nat.succ_lt_succ l.isLt⟩)) i p

private def DTree.out {t : ℕ} : {d : ℕ} → DTree t d → (Fin d → Bool) → Bool
  | 0, .leaf b, _ => b
  | _ + 1, .node _ next, a => (next (a 0)).out (fun j => a j.succ)

private def DTree.eval {t : ℕ} : {d : ℕ} → DTree t d → (Fin t → Perm3) → Bool
  | 0, .leaf b, _ => b
  | _ + 1, .node M next, π => (next (readE M π)).eval π

private lemma DTree.castEq_eval {t n m : ℕ} (h : n = m) (T : DTree t n) (π : Fin t → Perm3) :
    (T.castEq h).eval π = T.eval π := by
  subst h; rfl

private lemma DTree.castEq_ask {t n m : ℕ} (h : n = m) (T : DTree t n)
    (i : Fin m) (p : Fin i.val → Bool) :
    (T.castEq h).ask i p = T.ask (i.cast h.symm) p := by
  subst h; rfl

private lemma DTree.out_eq_eval {t : ℕ} : {d : ℕ} → (T : DTree t d) →
    ∀ (π : Fin t → Perm3) (a : Fin d → Bool),
      (∀ i : Fin d, a i = readE (T.ask i (pastFn a i)) π) →
      T.out a = T.eval π
  | 0, .leaf _, _, _, _ => rfl
  | _ + 1, .node M next, π, a, h => by
    have h0 : a 0 = readE M π := h 0
    simp only [DTree.out, DTree.eval, h0]
    apply DTree.out_eq_eval (next (readE M π)) π (fun j => a j.succ)
    intro j
    have hj := h j.succ
    have hpast : (pastFn a j.succ ⟨0, Nat.zero_lt_succ j.val⟩) = readE M π := h0
    have harg : (fun l : Fin j.val => pastFn a j.succ ⟨l.val + 1, Nat.succ_lt_succ l.isLt⟩) =
        pastFn (fun k => a k.succ) j := by
      funext l; rfl
    simpa only [DTree.ask, Fin.cases_succ, hpast, harg] using hj

private def DTree.AllWidthLe2 {t : ℕ} : {d : ℕ} → DTree t d → Prop
  | 0, .leaf _ => True
  | _ + 1, .node M next => (M.image Prod.fst).card ≤ 2 ∧ ∀ b, (next b).AllWidthLe2

private lemma DTree.castEq_width {t n m : ℕ} (h : n = m) (T : DTree t n) :
    (T.castEq h).AllWidthLe2 ↔ T.AllWidthLe2 := by
  subst h; rfl

private lemma DTree.ask_width_le {t : ℕ} : {d : ℕ} → (T : DTree t d) →
    T.AllWidthLe2 → ∀ (i : Fin d) (p : Fin i.val → Bool), ((T.ask i p).image Prod.fst).card ≤ 2
  | 0, .leaf _, _, i, _ => Fin.elim0 i
  | _ + 1, .node M next, h, i, p => by
    rcases h with ⟨hM, hnext⟩
    refine Fin.cases (motive := fun idx => ∀ q : Fin idx.val → Bool,
        (((DTree.node M next).ask idx q).image Prod.fst).card ≤ 2) ?_ ?_ i p
    · intro _; simpa only [DTree.ask, Fin.cases_zero] using hM
    · intro j q
      simpa only [DTree.ask, Fin.cases_succ] using
        DTree.ask_width_le (next (q ⟨0, Nat.zero_lt_succ j.val⟩)) (hnext _) j _

private def DTree.pad {t : ℕ} : {d : ℕ} → (k : ℕ) → DTree t d → DTree t (k + d)
  | d, 0, T => T.castEq (Nat.zero_add d).symm
  | d, k + 1, T =>
    (DTree.node ∅ (fun _ => T.pad k)).castEq (Nat.succ_add k d).symm

private lemma DTree.pad_eval {t : ℕ} : {d : ℕ} → (k : ℕ) → (T : DTree t d) →
    ∀ π, (T.pad k).eval π = T.eval π
  | _, 0, T, π => by
    dsimp only [DTree.pad]
    exact DTree.castEq_eval _ T π
  | _, k + 1, T, π => by
    dsimp only [DTree.pad]
    rw [DTree.castEq_eval]
    exact DTree.pad_eval k T π

private lemma DTree.pad_width {t : ℕ} : {d : ℕ} → (k : ℕ) → (T : DTree t d) →
    T.AllWidthLe2 → (T.pad k).AllWidthLe2
  | _, 0, T, hT => by
    dsimp only [DTree.pad]
    exact (DTree.castEq_width _ T).mpr hT
  | _, k + 1, T, hT => by
    dsimp only [DTree.pad]
    rw [DTree.castEq_width]
    exact ⟨by simp, fun _ => DTree.pad_width k T hT⟩

private def pairMask {t : ℕ} (M : Fin t → Finset BoardCell) (r1 r2 : Fin t) :
    Finset (Fin t × BoardCell) :=
  (M r1).image (fun p => (r1, p)) ∪ (M r2).image (fun p => (r2, p))

private def singleMask {t : ℕ} (M : Fin t → Finset BoardCell) (r : Fin t) :
    Finset (Fin t × BoardCell) :=
  (M r).image (fun p => (r, p))

private lemma singleMask_width {t : ℕ} (M : Fin t → Finset BoardCell) (r : Fin t) :
    ((singleMask M r).image Prod.fst).card ≤ 2 := by
  have hsub : (singleMask M r).image Prod.fst ⊆ {r} := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨e, he, rfl⟩
    rcases Finset.mem_image.mp he with ⟨p, _, rfl⟩
    simp
  calc ((singleMask M r).image Prod.fst).card ≤ ({r} : Finset (Fin t)).card := Finset.card_le_card hsub
    _ = 1 := Finset.card_singleton r
    _ ≤ 2 := by omega

private lemma pairMask_width {t : ℕ} (M : Fin t → Finset BoardCell) (r1 r2 : Fin t) :
    ((pairMask M r1 r2).image Prod.fst).card ≤ 2 := by
  have hsub : (pairMask M r1 r2).image Prod.fst ⊆ {r1, r2} := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨e, he, rfl⟩
    rcases Finset.mem_union.mp he with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨p, _, rfl⟩; simp
    · rcases Finset.mem_image.mp h2 with ⟨p, _, rfl⟩; simp
  calc ((pairMask M r1 r2).image Prod.fst).card ≤ ({r1, r2} : Finset (Fin t)).card :=
        Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

private lemma readE_singleMask {t : ℕ} (M : Fin t → Finset BoardCell) (r : Fin t)
    (π : Fin t → Perm3) :
    readE (singleMask M r) π = boardParity (M r) (π r) := by
  dsimp only [readE, boardParity, singleMask]
  have hc : (((M r).image (fun p => (r, p))).filter (fun e => π e.1 e.2.1 = e.2.2)).card =
      ((M r).filter (fun p => π r p.1 = p.2)).card := by
    apply Finset.card_bij (fun e _ => e.2)
    · intro e he
      have h1 := Finset.mem_filter.mp he
      rcases Finset.mem_image.mp h1.1 with ⟨p, hp, rfl⟩
      exact Finset.mem_filter.mpr ⟨hp, h1.2⟩
    · intro e1 h1 e2 h2 heq
      rcases Finset.mem_image.mp (Finset.mem_filter.mp h1).1 with ⟨p1, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp h2).1 with ⟨p2, _, rfl⟩
      exact Prod.ext rfl heq
    · intro p hp
      have hp1 := Finset.mem_filter.mp hp
      exact ⟨(r, p), Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p, hp1.1, rfl⟩, hp1.2⟩, rfl⟩
  rw [hc]

private lemma readE_pairMask {t : ℕ} (M : Fin t → Finset BoardCell) {r1 r2 : Fin t}
    (hne : r1 ≠ r2) (π : Fin t → Perm3) :
    readE (pairMask M r1 r2) π = Bool.xor (boardParity (M r1) (π r1)) (boardParity (M r2) (π r2)) := by
  have hdisj : Disjoint (singleMask M r1) (singleMask M r2) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨p1, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨p2, _, heq⟩
    exact hne (congrArg Prod.fst heq).symm
  have hsym : pairMask M r1 r2 = symmDiff (singleMask M r1) (singleMask M r2) := by
    ext e
    simp only [pairMask, singleMask, Finset.mem_union, Finset.mem_symmDiff]
    constructor
    · intro h; rcases h with h1 | h2
      · exact Or.inl ⟨h1, Finset.disjoint_left.mp hdisj h1⟩
      · exact Or.inr ⟨h2, Finset.disjoint_right.mp hdisj h2⟩
    · rintro (⟨h1, _⟩ | ⟨h2, _⟩)
      · exact Or.inl h1
      · exact Or.inr h2
  rw [hsym, readE_symmDiff, readE_singleMask, readE_singleMask]

private def listBal {t : ℕ} (x : Fin t → Bool) (L : List (Fin t)) : ℤ :=
  (L.map (fun r => if x r then (1 : ℤ) else -1)).sum

private def runPairs {t : ℕ} (M : Fin t → Finset BoardCell) (drem : ℕ) :
    (cur : List (Fin t)) → (acc : List (Fin t)) →
    (∀ nxt : List (Fin t), nxt.length ≤ acc.length + cur.length / 2 → DTree t drem) →
    DTree t (cur.length / 2 + drem)
  | [], acc, cont =>
    (cont acc (by simp)).castEq (by simp)
  | [_], acc, cont =>
    (cont acc (by simp)).castEq (by simp)
  | r1 :: r2 :: rest, acc, cont =>
    (DTree.node (pairMask M r1 r2) fun diff =>
      if diff then
        runPairs M drem rest acc (fun nxt h => cont nxt (by simp only [List.length_cons] at h ⊢; omega))
      else
        runPairs M drem rest (r1 :: acc) (fun nxt h => cont nxt (by simp only [List.length_cons] at h ⊢; omega))).castEq
      (by simp only [List.length_cons]; omega)

private lemma runPairs_spec {t : ℕ} (M : Fin t → Finset BoardCell) (drem : ℕ)
    (π : Fin t → Perm3) (x : Fin t → Bool) (hM : ∀ i, boardParity (M i) (π i) = x i) :
    ∀ (cur acc : List (Fin t))
      (hnd : cur.Nodup) (hacc_nd : acc.Nodup) (hdisj : ∀ r ∈ cur, r ∉ acc)
      (cont : ∀ nxt : List (Fin t), nxt.length ≤ acc.length + cur.length / 2 → DTree t drem),
      ∃ (nxt : List (Fin t)) (hlen : nxt.length ≤ acc.length + cur.length / 2),
        nxt.Nodup ∧
        2 * listBal x nxt = 2 * listBal x acc + listBal x cur -
          (if h : cur.length % 2 = 1 then
            (if x (cur.getLast (by intro h0; simp [h0] at h)) then (1 : ℤ) else -1) else 0) ∧
        (runPairs M drem cur acc cont).eval π = (cont nxt hlen).eval π
  | [], acc, _, hacc_nd, _, cont => by
    refine ⟨acc, by simp, hacc_nd, by simp [listBal], ?_⟩
    dsimp only [runPairs]
    exact DTree.castEq_eval _ _ π
  | [r0], acc, _, hacc_nd, _, cont => by
    refine ⟨acc, by simp, hacc_nd, ?_, ?_⟩
    · simp only [listBal, List.map_singleton, List.sum_singleton, List.length_singleton,
        Nat.one_mod, ↓reduceDIte, List.getLast_singleton]
      by_cases hxr : x r0 = true <;> simp [hxr]
    · dsimp only [runPairs]
      exact DTree.castEq_eval _ _ π
  | r1 :: r2 :: rest, acc, hnd, hacc_nd, hdisj, cont => by
    have hnd1 := List.nodup_cons.mp hnd
    have hnd2 := List.nodup_cons.mp hnd1.2
    have hr12 : r1 ≠ r2 := fun h => hnd1.1 (by simp [h])
    have hr1_rest : r1 ∉ rest := fun h => hnd1.1 (by simp [h])
    have hread : readE (pairMask M r1 r2) π = Bool.xor (x r1) (x r2) := by
      rw [readE_pairMask M hr12 π, hM r1, hM r2]
    dsimp only [runPairs]
    rw [DTree.castEq_eval]
    simp only [DTree.eval, hread]
    have hmod_eq : (r1 :: r2 :: rest).length % 2 = 1 ↔ rest.length % 2 = 1 := by
      simp only [List.length_cons]; omega
    have hlast_eq : ∀ (h1 : rest.length % 2 = 1),
        (r1 :: r2 :: rest).getLast (by simp) = rest.getLast (by intro h0; simp [h0] at h1) := by
      intro h1
      have hrne : rest ≠ [] := by intro h0; simp [h0] at h1
      simp [List.getLast_cons hrne]
    by_cases hdiff : Bool.xor (x r1) (x r2) = true
    · rw [if_pos hdiff]
      have hdisj' : ∀ r ∈ rest, r ∉ acc := fun r hr => hdisj r (by simp [hr])
      rcases runPairs_spec M drem π x hM rest acc hnd2.2 hacc_nd hdisj'
        (fun nxt h => cont nxt (by simp only [List.length_cons] at h ⊢; omega))
        with ⟨nxt, hlen, hnxt_nd, hbal, heval⟩
      refine ⟨nxt, by simp only [List.length_cons] at hlen ⊢; omega, hnxt_nd, ?_, heval⟩
      have hcancel : (if x r1 then (1 : ℤ) else -1) + (if x r2 then (1 : ℤ) else -1) = 0 := by
        cases hx1 : x r1 <;> cases hx2 : x r2 <;> simp_all
      have hcur_bal : listBal x (r1 :: r2 :: rest) = listBal x rest := by
        simp only [listBal, List.map_cons, List.sum_cons]
        linarith
      rw [hcur_bal]
      by_cases hodd : rest.length % 2 = 1
      · rw [dif_pos (hmod_eq.mpr hodd), hlast_eq hodd]
        rw [dif_pos hodd] at hbal; exact hbal
      · rw [dif_neg (mt hmod_eq.mp hodd)]
        rw [dif_neg hodd] at hbal; exact hbal
    · rw [if_neg hdiff]
      have heqx : x r1 = x r2 := by
        cases hx1 : x r1 <;> cases hx2 : x r2 <;> simp_all
      have hacc_nd' : (r1 :: acc).Nodup :=
        List.nodup_cons.mpr ⟨hdisj r1 (by simp), hacc_nd⟩
      have hdisj' : ∀ r ∈ rest, r ∉ r1 :: acc := fun r hr hm => by
        rcases List.mem_cons.mp hm with rfl | ha
        · exact hr1_rest hr
        · exact hdisj r (by simp [hr]) ha
      rcases runPairs_spec M drem π x hM rest (r1 :: acc) hnd2.2 hacc_nd' hdisj'
        (fun nxt h => cont nxt (by simp only [List.length_cons] at h ⊢; omega))
        with ⟨nxt, hlen, hnxt_nd, hbal, heval⟩
      refine ⟨nxt, by simp only [List.length_cons] at hlen ⊢; omega, hnxt_nd, ?_, heval⟩
      have hcur_bal : listBal x (r1 :: r2 :: rest) =
          2 * (if x r1 then (1 : ℤ) else -1) + listBal x rest := by
        simp only [listBal, List.map_cons, List.sum_cons, heqx]; ring
      have hacc_bal : listBal x (r1 :: acc) = (if x r1 then (1 : ℤ) else -1) + listBal x acc := by
        simp only [listBal, List.map_cons, List.sum_cons]
      rw [hcur_bal]
      rw [hacc_bal] at hbal
      by_cases hodd : rest.length % 2 = 1
      · rw [dif_pos (hmod_eq.mpr hodd), hlast_eq hodd]
        rw [dif_pos hodd] at hbal; linarith
      · rw [dif_neg (mt hmod_eq.mp hodd)]
        rw [dif_neg hodd] at hbal; linarith

private lemma runPairs_width {t : ℕ} (M : Fin t → Finset BoardCell) (drem : ℕ) :
    ∀ (cur acc : List (Fin t))
      (cont : ∀ nxt : List (Fin t), nxt.length ≤ acc.length + cur.length / 2 → DTree t drem),
      (∀ nxt h, (cont nxt h).AllWidthLe2) →
      (runPairs M drem cur acc cont).AllWidthLe2
  | [], acc, cont, hcont => by
    dsimp only [runPairs]
    exact (DTree.castEq_width _ _).mpr (hcont acc (by simp))
  | [_], acc, cont, hcont => by
    dsimp only [runPairs]
    exact (DTree.castEq_width _ _).mpr (hcont acc (by simp))
  | r1 :: r2 :: rest, acc, cont, hcont => by
    dsimp only [runPairs]
    rw [DTree.castEq_width]
    refine ⟨pairMask_width M r1 r2, fun diff => ?_⟩
    dsimp only
    by_cases hd : diff = true
    · rw [if_pos hd]
      exact runPairs_width M drem rest acc _ (fun nxt h => hcont nxt _)
    · rw [if_neg hd]
      exact runPairs_width M drem rest (r1 :: acc) _ (fun nxt h => hcont nxt _)

private def tournament {t : ℕ} (M : Fin t → Finset BoardCell) :
    (cur : List (Fin t)) → (best : Option (Fin t)) → (bud : ℕ) →
    (cur.length - (Nat.digits 2 cur.length).sum ≤ bud) →
    DTree t (bud + 1)
  | [], none, bud, _ =>
    ((DTree.leaf false).pad (bud + 1)).castEq (by omega)
  | [], some r, bud, _ =>
    ((DTree.node (singleMask M r) (fun b => DTree.leaf b)).pad bud).castEq (by omega)
  | r0 :: rest, best, bud, hbud =>
    let best' : Option (Fin t) :=
      if (r0 :: rest).length % 2 = 1 then some ((r0 :: rest).getLast (by simp)) else best
    have hhalf_le : (r0 :: rest).length / 2 ≤ bud := by
      have h1 := sub_digits_sum_half (r0 :: rest).length
      omega
    (runPairs M (bud - (r0 :: rest).length / 2 + 1) (r0 :: rest) [] fun nxt hnxt =>
      have hbud' : nxt.length - (Nat.digits 2 nxt.length).sum ≤ bud - (r0 :: rest).length / 2 := by
        simp only [List.length_nil, zero_add] at hnxt
        have hm := sub_digits_sum_mono hnxt
        have hh := sub_digits_sum_half (r0 :: rest).length
        omega
      tournament M nxt best' (bud - (r0 :: rest).length / 2) hbud').castEq (by omega)
termination_by cur => cur.length
decreasing_by
  simp only [List.length_nil, zero_add] at hnxt
  simp only [List.length_cons] at hnxt ⊢
  omega

private lemma tournament_width {t : ℕ} (M : Fin t → Finset BoardCell)
    (cur : List (Fin t)) (best : Option (Fin t)) (bud : ℕ)
    (hbud : cur.length - (Nat.digits 2 cur.length).sum ≤ bud) :
    (tournament M cur best bud hbud).AllWidthLe2 := by
  match cur with
  | [] =>
    cases best with
    | none =>
      rw [tournament, DTree.castEq_width]
      exact DTree.pad_width (bud + 1) (DTree.leaf false) trivial
    | some r =>
      rw [tournament, DTree.castEq_width]
      exact DTree.pad_width bud (DTree.node (singleMask M r) (fun b => DTree.leaf b))
        ⟨singleMask_width M r, fun _ => trivial⟩
  | r0 :: rest =>
    rw [tournament, DTree.castEq_width]
    apply runPairs_width
    intro nxt hnxt
    exact tournament_width M nxt _ _ _
termination_by cur.length
decreasing_by
  simp only [List.length_nil, zero_add] at hnxt
  simp only [List.length_cons] at hnxt ⊢
  omega

private lemma tournament_eval {t : ℕ} (M : Fin t → Finset BoardCell)
    (π : Fin t → Perm3) (x : Fin t → Bool) (hM : ∀ i, boardParity (M i) (π i) = x i)
    (cur : List (Fin t)) (hnd : cur.Nodup) (best : Option (Fin t))
    (sz : ℕ) (hsz : 0 < sz) (savedBal : ℤ)
    (hbound : |savedBal| < (sz : ℤ))
    (hbest_spec : match best with
      | none => savedBal = 0
      | some r => (x r = true → 0 < savedBal) ∧ (x r = false → savedBal < 0))
    (bud : ℕ) (hbud : cur.length - (Nat.digits 2 cur.length).sum ≤ bud) :
    (tournament M cur best bud hbud).eval π =
      decide (0 < savedBal + (sz : ℤ) * listBal x cur) := by
  match cur with
  | [] =>
    cases best with
    | none =>
      rw [tournament, DTree.castEq_eval, DTree.pad_eval]
      simp [DTree.eval, listBal, hbest_spec]
    | some r =>
      rw [tournament, DTree.castEq_eval, DTree.pad_eval]
      simp only [DTree.eval, readE_singleMask, hM r, listBal, List.map_nil, List.sum_nil,
        mul_zero, add_zero]
      cases hxr : x r
      · have hlt := hbest_spec.2 hxr
        have hnot : ¬ (0 < savedBal) := by omega
        simp [hnot]
      · have hgt := hbest_spec.1 hxr
        simp [hgt]
  | r0 :: rest =>
    rw [tournament, DTree.castEq_eval]
    rcases runPairs_spec M (bud - (r0 :: rest).length / 2 + 1) π x hM (r0 :: rest) [] hnd
      List.nodup_nil (fun _ _ => by simp) _ with ⟨nxt, hlen, hnxt_nd, hbal, heval⟩
    rw [heval]
    let best' : Option (Fin t) :=
      if (r0 :: rest).length % 2 = 1 then some ((r0 :: rest).getLast (by simp)) else best
    let savedBal' : ℤ :=
      savedBal + if (r0 :: rest).length % 2 = 1 then
        (sz : ℤ) * (if x ((r0 :: rest).getLast (by simp)) then 1 else -1) else 0
    have hbound' : |savedBal'| < ((2 * sz : ℕ) : ℤ) := by
      dsimp only [savedBal']
      split_ifs with hodd hxr
      · rw [abs_lt] at hbound ⊢; push_cast; omega
      · rw [abs_lt] at hbound ⊢; push_cast; omega
      · rw [abs_lt] at hbound ⊢; push_cast; omega
    have hbest_spec' : match best' with
        | none => savedBal' = 0
        | some r => (x r = true → 0 < savedBal') ∧ (x r = false → savedBal' < 0) := by
      dsimp only [best', savedBal']
      by_cases hodd : (r0 :: rest).length % 2 = 1
      · rw [if_pos hodd, if_pos hodd]
        rw [abs_lt] at hbound
        constructor
        · intro ht; rw [if_pos ht]; omega
        · intro hf; rw [if_neg (by simp [hf])]; omega
      · rw [if_neg hodd, if_neg hodd, add_zero]
        exact hbest_spec
    have hbud' : nxt.length - (Nat.digits 2 nxt.length).sum ≤ bud - (r0 :: rest).length / 2 := by
      simp only [List.length_nil, zero_add] at hlen
      have hm := sub_digits_sum_mono hlen
      have hh := sub_digits_sum_half (r0 :: rest).length
      omega
    have hih := tournament_eval M π x hM nxt hnxt_nd best' (2 * sz) (by omega) savedBal'
      hbound' hbest_spec' (bud - (r0 :: rest).length / 2) hbud'
    rw [hih]
    congr 1
    have htot : savedBal' + ((2 * sz : ℕ) : ℤ) * listBal x nxt =
        savedBal + (sz : ℤ) * listBal x (r0 :: rest) := by
      dsimp only [savedBal']
      simp only [listBal, List.map_nil, List.sum_nil, mul_zero, zero_add] at hbal
      push_cast
      by_cases hodd : (r0 :: rest).length % 2 = 1
      · rw [if_pos hodd]
        rw [dif_pos hodd] at hbal
        have hbal' : 2 * listBal x nxt = listBal x (r0 :: rest) -
            (if x ((r0 :: rest).getLast (by simp)) then (1 : ℤ) else -1) := hbal
        nlinarith
      · rw [if_neg hodd, add_zero]
        rw [dif_neg hodd] at hbal
        have hbal' : 2 * listBal x nxt = listBal x (r0 :: rest) := by
          rw [sub_zero] at hbal; exact hbal
        nlinarith
    rw [htot]
termination_by cur.length
decreasing_by
  simp only [List.length_nil, zero_add] at hlen
  simp only [List.length_cons] at hlen ⊢
  omega

private def prefixFull {t : ℕ} : (q : ℕ) → (order : Fin q → Fin t) →
    (drem : ℕ) → ((Fin q → Bool) → DTree t drem) → DTree t (q + drem)
  | 0, _, drem, cont => (cont Fin.elim0).castEq (Nat.zero_add drem).symm
  | q + 1, order, drem, cont =>
    (DTree.node {(order 0, (0, 1))} fun b0 =>
      prefixFull q (fun j => order j.succ) drem (fun rest => cont (Fin.cons b0 rest))).castEq
      (by omega : (q + drem) + 1 = q + 1 + drem)

private lemma prefixFull_eval {t : ℕ} : (q : ℕ) → (order : Fin q → Fin t) →
    (drem : ℕ) → (cont : (Fin q → Bool) → DTree t drem) →
    ∀ π : Fin t → Perm3,
      (prefixFull q order drem cont).eval π =
        (cont (fun j => decide (π (order j) 0 = 1))).eval π
  | 0, _, drem, cont, π => by
    dsimp only [prefixFull]
    rw [DTree.castEq_eval]
    apply congrArg (fun f => (cont f).eval π)
    funext j; exact Fin.elim0 j
  | q + 1, order, drem, cont, π => by
    dsimp only [prefixFull]
    rw [DTree.castEq_eval]
    simp only [DTree.eval]
    have hr0 : readE {(order 0, (0, 1))} π = decide (π (order 0) 0 = 1) := by
      dsimp only [readE]
      by_cases h : π (order 0) 0 = 1 <;> simp [Finset.filter_singleton, h]
    rw [hr0, prefixFull_eval q (fun j => order j.succ) drem _ π]
    apply congrArg (fun f => (cont f).eval π)
    funext j
    refine Fin.cases ?_ ?_ j <;> simp

private lemma prefixFull_ask_lt {t : ℕ} : (q : ℕ) → (order : Fin q → Fin t) →
    (drem : ℕ) → (cont : (Fin q → Bool) → DTree t drem) →
    ∀ (i : Fin (q + drem)) (h : i.val < q) (p : Fin i.val → Bool),
      (prefixFull q order drem cont).ask i p = {(order ⟨i.val, h⟩, (0, 1))}
  | 0, _, _, _, _, h, _ => by omega
  | q + 1, order, drem, cont, ⟨0, hi⟩, h, p => by
    dsimp only [prefixFull]
    rw [DTree.castEq_ask]
    rfl
  | q + 1, order, drem, cont, ⟨i' + 1, hi⟩, h, p => by
    dsimp only [prefixFull]
    rw [DTree.castEq_ask]
    change (DTree.node {(order 0, (0, 1))} fun b0 =>
        prefixFull q (fun j => order j.succ) drem fun rest => cont (Fin.cons b0 rest)).ask
        (Fin.succ ⟨i', by omega⟩) p = {(order ⟨i' + 1, h⟩, (0, 1))}
    simp only [DTree.ask, Fin.cases_succ]
    have hi' : i' < q := by simp only [Fin.val_mk] at h; omega
    rw [prefixFull_ask_lt q (fun j => order j.succ) drem _ ⟨i', by omega⟩ hi' _]
    rfl

private lemma prefixFull_ask_ge {t : ℕ} : (q : ℕ) → (order : Fin q → Fin t) →
    (drem : ℕ) → (cont : (Fin q → Bool) → DTree t drem) →
    (∀ b, (cont b).AllWidthLe2) →
    ∀ (i : Fin (q + drem)), q ≤ i.val → ∀ (p : Fin i.val → Bool),
      (((prefixFull q order drem cont).ask i p).image Prod.fst).card ≤ 2
  | 0, _, drem, cont, hcont, i, _, p => by
    dsimp only [prefixFull]
    rw [DTree.castEq_ask]
    exact DTree.ask_width_le (cont Fin.elim0) (hcont Fin.elim0) _ _
  | q + 1, _, _, _, _, ⟨0, _⟩, hge, _ => by
    simp only [Fin.val_mk] at hge; omega
  | q + 1, order, drem, cont, hcont, ⟨i' + 1, hi⟩, hge, p => by
    dsimp only [prefixFull]
    rw [DTree.castEq_ask]
    change (((DTree.node {(order 0, (0, 1))} fun b0 =>
        prefixFull q (fun j => order j.succ) drem fun rest => cont (Fin.cons b0 rest)).ask
        (Fin.succ ⟨i', by omega⟩) p).image Prod.fst).card ≤ 2
    simp only [DTree.ask, Fin.cases_succ]
    have hge' : q ≤ i' := by simp only [Fin.val_mk] at hge; omega
    exact prefixFull_ask_ge q (fun j => order j.succ) drem _ (fun rest => hcont _)
      ⟨i', by omega⟩ hge' _

private lemma upper_bound_part (t d : ℕ) (H : Fin t → Finset BoardCell)
    (hbud : (if t = 0 then 0 else
      ((Finset.univ : Finset (Fin t)).filter (fun i => H i = Finset.univ)).card +
      (t - (Nat.digits 2 t).sum) + 1) ≤ d) :
    let full := (Finset.univ : Finset (Fin t)).filter (fun i => H i = Finset.univ)
    let q := full.card
    ∃ (order : Fin q → Fin t)
      (ask : (i : Fin d) → (Fin i.val → Bool) → Finset (Fin t × BoardCell))
      (out : (Fin d → Bool) → Bool),
      Function.Injective order ∧ (∀ j, order j ∈ full) ∧
      (∀ (π : Fin t → Perm3) (a : Fin d → Bool),
        (∀ i r, (r, π i r) ∈ H i) → (∀ i, a i = readE (ask i (pastFn a i)) π) →
        out a = decide (t < 2 * (Finset.univ.filter (fun i : Fin t => oddSign3 (π i) = true)).card)) ∧
      (∀ (i : Fin d) (h : i.val < q) a, ask i a = {(order ⟨i.val, h⟩, (0, 1))}) ∧
      (∀ (i : Fin d), q ≤ i.val → ∀ a, ((ask i a).image Prod.fst).card ≤ 2) := by
  dsimp only
  let full := (Finset.univ : Finset (Fin t)).filter (fun i => H i = Finset.univ)
  let q := full.card
  by_cases ht0 : t = 0
  · subst ht0
    have hq0 : ((Finset.univ : Finset (Fin 0)).filter (fun i => H i = Finset.univ)).card = 0 := by simp
    let order : Fin q → Fin 0 := fun j => Fin.elim0 (j.cast hq0)
    refine ⟨order, fun _ _ => ∅, fun _ => false, ?_, ?_, ?_, ?_, ?_⟩
    · intro j1; exact Fin.elim0 (j1.cast hq0)
    · intro j; exact Fin.elim0 (j.cast hq0)
    · intro _ _ _ _; simp
    · intro i h; omega
    · intro _ _ _; simp
  · rw [if_neg ht0] at hbud
    let eqv : Fin q ≃ full := (Fintype.equivFinOfCardEq (by simp [q, Fintype.card_coe])).symm
    let order : Fin q → Fin t := fun j => (eqv j).1
    have hord_inj : Function.Injective order := fun j1 j2 heq => eqv.injective (Subtype.ext heq)
    have hord_mem : ∀ j, order j ∈ full := fun j => (eqv j).2
    let bud := d - q - 1
    have hd_eq : q + (bud + 1) = d := by dsimp only [q, full, bud]; omega
    have hbud_ge : t - (Nat.digits 2 t).sum ≤ bud := by dsimp only [q, full, bud]; omega
    let mkM : (Fin q → Bool) → Fin t → Finset BoardCell := fun ans i =>
      if hfull : H i = Finset.univ then
        let j : Fin q := eqv.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hfull⟩⟩
        if ans j then {(1, 0)} else {(1, 2), (2, 0)}
      else
        have hex : ∃ p : BoardCell, p ∉ H i := by
          by_contra hall
          apply hfull; ext p
          simp only [Finset.mem_univ, iff_true]
          by_contra hnm; exact hall ⟨p, hnm⟩
        cellMaskOfMissing (Classical.choose hex)
    let cur0 : List (Fin t) := (Finset.univ : Finset (Fin t)).toList
    have hcur0_len : cur0.length = t := by simp [cur0]
    have hcur0_nd : cur0.Nodup := Finset.nodup_toList _
    have hbud_cur0 : cur0.length - (Nat.digits 2 cur0.length).sum ≤ bud := by
      rw [hcur0_len]; exact hbud_ge
    let T0 : DTree t (q + (bud + 1)) :=
      prefixFull q order (bud + 1) (fun ans => tournament (mkM ans) cur0 none bud hbud_cur0)
    let T : DTree t d := T0.castEq hd_eq
    refine ⟨order, T.ask, T.out, hord_inj, hord_mem, ?_, ?_, ?_⟩
    · intro π a hleg ha
      rw [DTree.out_eq_eval T π a ha, DTree.castEq_eval]
      dsimp only [T0]
      rw [prefixFull_eval]
      let ans : Fin q → Bool := fun j => decide (π (order j) 0 = 1)
      have hM_ok : ∀ i : Fin t, boardParity (mkM ans i) (π i) = oddSign3 (π i) := by
        intro i
        dsimp only [mkM]
        by_cases hfull : H i = Finset.univ
        · rw [dif_pos hfull]
          let j : Fin q := eqv.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hfull⟩⟩
          have hj_eq : order j = i := congrArg Subtype.val (eqv.apply_symm_apply _)
          by_cases h01 : π i 0 = 1
          · have hans : ans j = true := by simp [ans, hj_eq, h01]
            rw [if_pos hans]
            exact (oddSign3_of_zero_one_true (π i) h01).symm
          · have hans : ans j = false := by simp [ans, hj_eq, h01]
            rw [if_neg (by dsimp only [j] at hans; rw [hans]; decide)]
            exact (oddSign3_of_zero_one_false (π i) h01).symm
        · rw [dif_neg hfull]
          have hex : ∃ p : BoardCell, p ∉ H i := by
            by_contra hall; apply hfull; ext p; simp only [Finset.mem_univ, iff_true]
            by_contra hnm; exact hall ⟨p, hnm⟩
          have hnm : Classical.choose hex ∉ H i := Classical.choose_spec hex
          have hne : π i (Classical.choose hex).1 ≠ (Classical.choose hex).2 := by
            intro heq
            apply hnm
            have hmem' := hleg i (Classical.choose hex).1
            rw [heq] at hmem'
            exact hmem'
          exact (oddSign3_of_missing (Classical.choose hex) (π i) hne).symm
      rw [tournament_eval (mkM ans) π (fun i => oddSign3 (π i)) hM_ok cur0 hcur0_nd none 1
        (by omega) 0 (by simp) rfl bud hbud_cur0]
      congr 1
      have hbal_eq : (0 : ℤ) + (1 : ℤ) * listBal (fun i => oddSign3 (π i)) cur0 =
          2 * ((Finset.univ.filter (fun i : Fin t => oddSign3 (π i) = true)).card : ℤ) - (t : ℤ) := by
        simp only [zero_add, one_mul, listBal, cur0]
        have htoList : (Finset.univ.toList.map (fun i : Fin t => if oddSign3 (π i) then (1 : ℤ) else -1)).sum =
            ∑ i : Fin t, if oddSign3 (π i) then (1 : ℤ) else -1 := by
          rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
        rw [htoList]
        have hsplit : (Finset.univ : Finset (Fin t)) =
            (Finset.univ.filter (fun i : Fin t => oddSign3 (π i) = true)) ∪
            (Finset.univ.filter (fun i : Fin t => oddSign3 (π i) = false)) := by
          ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
          cases oddSign3 (π i) <;> simp
        have hdisj : Disjoint (Finset.univ.filter (fun i : Fin t => oddSign3 (π i) = true))
            (Finset.univ.filter (fun i : Fin t => oddSign3 (π i) = false)) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
          rw [e1] at e2; exact Bool.noConfusion e2
        have hcard_sum : (Finset.univ.filter (fun i : Fin t => oddSign3 (π i) = true)).card +
            (Finset.univ.filter (fun i : Fin t => oddSign3 (π i) = false)).card = t := by
          rw [← Finset.card_union_of_disjoint hdisj, ← hsplit, Finset.card_univ, Fintype.card_fin]
        conv_lhs => rw [hsplit, Finset.sum_union hdisj]
        have s1 : (∑ i ∈ Finset.univ.filter (fun i : Fin t => oddSign3 (π i) = true),
            if oddSign3 (π i) then (1 : ℤ) else -1) =
            ((Finset.univ.filter (fun i : Fin t => oddSign3 (π i) = true)).card : ℤ) := by
          rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2])]
          simp
        have s2 : (∑ i ∈ Finset.univ.filter (fun i : Fin t => oddSign3 (π i) = false),
            if oddSign3 (π i) then (1 : ℤ) else -1) =
            -((Finset.univ.filter (fun i : Fin t => oddSign3 (π i) = false)).card : ℤ) := by
          rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2])]
          simp
        rw [s1, s2]
        omega
      simp only [Nat.cast_one]
      rw [hbal_eq]
      exact propext (by omega)
    · intro i h p
      rw [DTree.castEq_ask]
      exact prefixFull_ask_lt q order (bud + 1) _ (i.cast hd_eq.symm) h p
    · intro i hge p
      rw [DTree.castEq_ask]
      exact prefixFull_ask_ge q order (bud + 1) _ (fun ans => tournament_width (mkM ans) cur0 none bud hbud_cur0)
        (i.cast hd_eq.symm) hge p

private lemma filter_card_congr_dec {α : Type} (s : Finset α) (p : α → Prop)
    {d1 d2 : DecidablePred p} :
    (@Finset.filter α p d1 s).card = (@Finset.filter α p d2 s).card := by
  rw [Subsingleton.elim d1 d2]

private lemma ite_congr_dec {α : Type} (P : Prop) {d1 d2 : Decidable P} (a b : α) :
    @ite α P d1 a b = @ite α P d2 a b := by
  rw [Subsingleton.elim d1 d2]

private lemma perm_sign_congr_dec {α : Type} [Fintype α] {d1 d2 : DecidableEq α} (σ : Equiv.Perm α) :
    @Equiv.Perm.sign α d1 _ σ = @Equiv.Perm.sign α d2 _ σ := by
  rw [Subsingleton.elim d1 d2]

private lemma decide_congr_dec (P : Prop) {d1 d2 : Decidable P} :
    @decide P d1 = @decide P d2 := by
  rw [Subsingleton.elim d1 d2]

private lemma image_card_congr_dec {α β : Type} (s : Finset α) (f : α → β) {d1 d2 : DecidableEq β} :
    (@Finset.image α β d1 f s).card = (@Finset.image α β d2 f s).card := by
  rw [Subsingleton.elim d1 d2]

end PEqualNP.Outside.L_pcx_607

theorem PEqualNP.Outside.L_pcx_607 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (t d : ℕ) (H : Fin t → Finset (Fin 3 × Fin 3)),
  let E := Fin t × (Fin 3 × Fin 3)
  let S := Fin t → Equiv.Perm (Fin 3)
  let legal := fun (i : Fin t) (σ : Equiv.Perm (Fin 3)) => ∀ r, (r, σ r) ∈ H i
  let oddSign := fun (σ : Equiv.Perm (Fin 3)) => decide ((Equiv.Perm.sign σ : ℤ) = -1)
  let full := (Finset.univ : Finset (Fin t)).filter (fun i => H i = Finset.univ)
  let q := full.card
  let budget := if t = 0 then 0 else q + (t - (Nat.digits 2 t).sum) + 1
  let read := fun (M : Finset E) (π : S) =>
    decide (((M.filter (fun e => π e.1 e.2.1 = e.2.2)).card % 2) = 1)
  let past := fun (a : Fin d → Bool) (i : Fin d) (j : Fin i.val) =>
    a ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩
  let works := fun (ask : (i : Fin d) → (Fin i.val → Bool) → Finset E)
    (out : (Fin d → Bool) → Bool) => ∀ (π : S) (a : Fin d → Bool),
    (∀ i, legal i (π i)) → (∀ i, a i = read (ask i (past a i)) π) →
    out a = decide (t < 2 * ((Finset.univ : Finset (Fin t)).filter (fun i => oddSign (π i) = true)).card)
  (∀ i b, ∃ σ, legal i σ ∧ oddSign σ = b) →
    ((∃ ask out, works ask out) → budget ≤ d) ∧
    (budget ≤ d → ∃ (order : Fin q → Fin t), ∃ ask out,
      Function.Injective order ∧ (∀ j, order j ∈ full) ∧ works ask out ∧
      (∀ (i : Fin d) (h : i.val < q) a, ask i a = {(order ⟨i.val, h⟩, (0, 1))}) ∧
      (∀ (i : Fin d), q ≤ i.val → ∀ a, ((ask i a).image Prod.fst).card ≤ 2))) := by
  dsimp only
  intro t d H hboth
  have hfull_eq :
      (@Finset.filter (Fin t) (fun i => H i = Finset.univ) (fun i => Classical.propDecidable _) Finset.univ).card =
      ((Finset.univ : Finset (Fin t)).filter (fun i => H i = Finset.univ)).card :=
    PEqualNP.Outside.L_pcx_607.filter_card_congr_dec Finset.univ _
  have hbud_eq :
      @ite ℕ (t = 0) (Classical.propDecidable _) 0
        ((@Finset.filter (Fin t) (fun i => H i = Finset.univ) (fun i => Classical.propDecidable _) Finset.univ).card +
          (t - (Nat.digits 2 t).sum) + 1) =
      (if t = 0 then 0 else
        ((Finset.univ : Finset (Fin t)).filter (fun i => H i = Finset.univ)).card +
        (t - (Nat.digits 2 t).sum) + 1) := by
    rw [hfull_eq]
    exact PEqualNP.Outside.L_pcx_607.ite_congr_dec (t = 0) _ _
  have hread_eq : ∀ (M : Finset (Fin t × (Fin 3 × Fin 3))) (π : Fin t → Equiv.Perm (Fin 3)),
      @decide ((@Finset.filter (Fin t × (Fin 3 × Fin 3)) (fun e => π e.1 e.2.1 = e.2.2)
        (fun e => Classical.propDecidable _) M).card % 2 = 1) (Classical.propDecidable _) =
      PEqualNP.Outside.L_pcx_607.readE M π := fun M π => by
    unfold PEqualNP.Outside.L_pcx_607.readE
    rw [PEqualNP.Outside.L_pcx_607.filter_card_congr_dec M (fun e => π e.1 e.2.1 = e.2.2)
      (d2 := fun e => instDecidableEqFin 3 (π e.1 e.2.1) e.2.2)]
    exact PEqualNP.Outside.L_pcx_607.decide_congr_dec _
  have hodd_eq : ∀ σ : Equiv.Perm (Fin 3),
      @decide (((@Equiv.Perm.sign (Fin 3) (fun a b => Classical.propDecidable (a = b)) _ σ) : ℤ) = -1)
        (Classical.propDecidable _) =
      PEqualNP.Outside.L_pcx_607.oddSign3 σ := fun σ => by
    unfold PEqualNP.Outside.L_pcx_607.oddSign3
    rw [PEqualNP.Outside.L_pcx_607.perm_sign_congr_dec (d2 := instDecidableEqFin 3) σ]
    exact PEqualNP.Outside.L_pcx_607.decide_congr_dec _
  have hmaj_eq : ∀ π : Fin t → Equiv.Perm (Fin 3),
      @decide (t < 2 * (@Finset.filter (Fin t)
        (fun i => @decide (((@Equiv.Perm.sign (Fin 3) (fun a b => Classical.propDecidable (a = b)) _ (π i)) : ℤ) = -1)
          (Classical.propDecidable _) = true)
        (fun i => Classical.propDecidable _) Finset.univ).card) (Classical.propDecidable _) =
      decide (t < 2 * (Finset.univ.filter (fun i : Fin t => PEqualNP.Outside.L_pcx_607.oddSign3 (π i) = true)).card) := fun π => by
    have hflt : (@Finset.filter (Fin t)
        (fun i => @decide (((@Equiv.Perm.sign (Fin 3) (fun a b => Classical.propDecidable (a = b)) _ (π i)) : ℤ) = -1)
          (Classical.propDecidable _) = true)
        (fun i => Classical.propDecidable _) Finset.univ).card =
        (Finset.univ.filter (fun i : Fin t => PEqualNP.Outside.L_pcx_607.oddSign3 (π i) = true)).card := by
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hodd_eq]
    rw [hflt]
    exact PEqualNP.Outside.L_pcx_607.decide_congr_dec _
  have hboth' : ∀ i b, ∃ σ : Equiv.Perm (Fin 3),
      (∀ r, (r, σ r) ∈ H i) ∧ PEqualNP.Outside.L_pcx_607.oddSign3 σ = b := by
    intro i b
    rcases hboth i b with ⟨σ, h1, h2⟩
    exact ⟨σ, h1, by rw [← hodd_eq]; exact h2⟩
  constructor
  · rintro ⟨ask, out, hworks⟩
    rw [hbud_eq]
    apply PEqualNP.Outside.L_pcx_607.lower_bound_part t d H hboth' ask out
    intro π a hleg ha
    rw [← hmaj_eq π]
    apply hworks π a hleg
    intro i; rw [hread_eq]; exact ha i
  · intro hbud
    rw [hbud_eq] at hbud
    rcases PEqualNP.Outside.L_pcx_607.upper_bound_part t d H hbud with
      ⟨order, ask, out, hinj, hmem, hworks, hlt, hge⟩
    refine ⟨fun j => order (j.cast hfull_eq), ask, out, ?_, ?_, ?_, ?_, ?_⟩
    · intro j1 j2 heq; exact Fin.ext (by simpa using congrArg Fin.val (hinj heq))
    · intro j
      have hm := hmem (j.cast hfull_eq)
      exact (@Finset.mem_filter _ _ (fun i => Classical.propDecidable _) _ _).mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2⟩
    · intro π a hleg ha
      rw [hmaj_eq π]
      apply hworks π a hleg
      intro i; rw [← hread_eq]; exact ha i
    · intro i h a
      have h' : i.val < ((Finset.univ : Finset (Fin t)).filter (fun i => H i = Finset.univ)).card := by
        omega
      simpa only [Fin.cast_mk] using hlt i h' a
    · intro i h a
      have h' : ((Finset.univ : Finset (Fin t)).filter (fun i => H i = Finset.univ)).card ≤ i.val := by
        omega
      have hc := hge i h' a
      rw [PEqualNP.Outside.L_pcx_607.image_card_congr_dec (ask i a) Prod.fst (d2 := instDecidableEqFin t)]
      exact hc
