import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2405

private def step (a c : Fin 3) : ℤ :=
  if (a.val + 1) % 3 = c.val then 1 else -1

private def hx (l : ℕ) (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ :=
  ∑ i ∈ Finset.range l, step (f (x + i) y) (f (x + i + 1) y)

private def vy (l : ℕ) (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ :=
  ∑ i ∈ Finset.range l, step (f x (y + i)) (f x (y + i + 1))

private def around (l : ℕ) (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ :=
  hx l f x y + vy l f (x + l) y - hx l f x (y + l) - vy l f x y

private def mesh (b l x y : ℕ) : Prop :=
  x % (b + l) ≤ b ∨ y % (b + l) ≤ b

private def legal (s b l : ℕ) (f : ℕ → ℕ → Fin 3) : Prop :=
  let D := s * (b + l) + b
  ∀ x ≤ D, ∀ y ≤ D, mesh b l x y →
    (x < D → mesh b l (x + 1) y → f x y ≠ f (x + 1) y) ∧
    (y < D → mesh b l x (y + 1) → f x y ≠ f x (y + 1))

private def rim (s b l : ℕ) (f : ℕ → ℕ → Fin 3) : Prop :=
  let D := s * (b + l) + b
  ∀ x ≤ D, ∀ y ≤ D, x = 0 ∨ x = D ∨ y = 0 ∨ y = D →
    (f x y).val = (x + y) % 3

private def fits (s b l : ℕ) (w : Fin s × Fin s → ℤ) : Prop :=
  ∃ f : ℕ → ℕ → Fin 3, legal s b l f ∧ rim s b l f ∧
    ∀ i : Fin s × Fin s, around l f (i.1.val * (b + l) + b) (i.2.val * (b + l) + b) = 6 * w i

private def good (m n : ℕ) (p : Option (Fin m × Fin n) → Fin (m + n) → Fin (m + n) × Fin (m + n)) : Prop :=
  ∀ d : Option (Fin m × Fin n),
    Function.Injective (fun i => (p d i).1) ∧ Function.Injective (fun i => (p d i).2) ∧
    ∀ i j : Fin (m + n), ((p d i).1 < (p d j).1 ∧ (p d j).2 < (p d i).2) ↔
      i.val < m ∧ m ≤ j.val ∧ ∀ e : Fin m × Fin n, d = some e →
        (i.val, j.val) ≠ (e.1.val, m + e.2.val)

private def profileOf {m n : ℕ}
    (p : Option (Fin m × Fin n) → Fin (m + n) → Fin (m + n) × Fin (m + n))
    (d : Option (Fin m × Fin n)) (z : Fin (m + n) → ℤ) (h : Fin (m + n) × Fin (m + n)) : ℤ :=
  ∑ i : Fin (m + n), if p d i = h then z i else 0

private def accepts {m n : ℕ} (b l : ℕ)
    (p : Option (Fin m × Fin n) → Fin (m + n) → Fin (m + n) × Fin (m + n))
    (d : Option (Fin m × Fin n)) (A : Fin (m + n) → Set ℤ) : Prop :=
  ∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ A i) ∧ fits (m + n) b l (profileOf p d z)

private def singleton {s : ℕ} (A : Fin s → Set ℤ) : Prop :=
  ∀ i, ∃ z : ℤ, A i = {z}

private lemma step_le_one (a c : Fin 3) : step a c ≤ 1 := by
  dsimp only [step]; split_ifs <;> omega

private lemma neg_one_le_step (a c : Fin 3) : -1 ≤ step a c := by
  dsimp only [step]; split_ifs <;> omega

private lemma step_add_one (a : Fin 3) : step a (a + 1) = 1 := by
  fin_cases a <;> rfl

private lemma step_add_two (a : Fin 3) : step a (a + 2) = -1 := by
  fin_cases a <;> rfl

private lemma fin3_ne_cases (a b : Fin 3) (h : a ≠ b) : b = a + 1 ∨ b = a + 2 := by
  fin_cases a <;> fin_cases b <;> simp_all

private lemma curl_unit (a b c d : Fin 3) (h1 : a ≠ b) (h2 : b ≠ c) (h3 : d ≠ c) (h4 : a ≠ d) :
    step a b + step b c - step d c - step a d = 0 := by
  rcases fin3_ne_cases a b h1 with rfl | rfl <;>
  rcases fin3_ne_cases _ c h2 with rfl | rfl <;>
  rcases fin3_ne_cases a d h4 with rfl | rfl <;>
  fin_cases a <;> simp_all [step]

private lemma step_of_mod3 {a c : Fin 3} {n : ℕ} (ha : a.val = n % 3) (hc : c.val = (n + 1) % 3) :
    step a c = 1 := by
  dsimp only [step]
  have h : (a.val + 1) % 3 = c.val := by rw [ha, hc]; omega
  rw [if_pos h]

private lemma around_abs_le (l : ℕ) (f : ℕ → ℕ → Fin 3) (x y : ℕ) :
    -(4 * (l : ℤ)) ≤ around l f x y ∧ around l f x y ≤ 4 * (l : ℤ) := by
  have hhx : ∀ u v, -(l : ℤ) ≤ hx l f u v ∧ hx l f u v ≤ (l : ℤ) := by
    intro u v
    dsimp only [hx]
    constructor
    · calc -(l : ℤ) = ∑ _i ∈ Finset.range l, (-1 : ℤ) := by simp
        _ ≤ _ := Finset.sum_le_sum (fun _ _ => neg_one_le_step _ _)
    · calc _ ≤ ∑ _i ∈ Finset.range l, (1 : ℤ) := Finset.sum_le_sum (fun _ _ => step_le_one _ _)
        _ = (l : ℤ) := by simp
  have hvy : ∀ u v, -(l : ℤ) ≤ vy l f u v ∧ vy l f u v ≤ (l : ℤ) := by
    intro u v
    dsimp only [vy]
    constructor
    · calc -(l : ℤ) = ∑ _i ∈ Finset.range l, (-1 : ℤ) := by simp
        _ ≤ _ := Finset.sum_le_sum (fun _ _ => neg_one_le_step _ _)
    · calc _ ≤ ∑ _i ∈ Finset.range l, (1 : ℤ) := Finset.sum_le_sum (fun _ _ => step_le_one _ _)
        _ = (l : ℤ) := by simp
  dsimp only [around]
  have h1 := hhx x y; have h2 := hvy (x + l) y; have h3 := hhx x (y + l); have h4 := hvy x y
  constructor <;> linarith

private def hspan (f : ℕ → ℕ → Fin 3) (x1 x2 y : ℕ) : ℤ :=
  ∑ t ∈ Finset.range (x2 - x1), step (f (x1 + t) y) (f (x1 + t + 1) y)

private def vspan (f : ℕ → ℕ → Fin 3) (x y1 y2 : ℕ) : ℤ :=
  ∑ t ∈ Finset.range (y2 - y1), step (f x (y1 + t)) (f x (y1 + t + 1))

private def rectCurl (f : ℕ → ℕ → Fin 3) (x1 x2 y1 y2 : ℕ) : ℤ :=
  hspan f x1 x2 y1 + vspan f x2 y1 y2 - hspan f x1 x2 y2 - vspan f x1 y1 y2

private lemma hspan_le (f : ℕ → ℕ → Fin 3) (x1 x2 y : ℕ) :
    hspan f x1 x2 y ≤ ((x2 - x1 : ℕ) : ℤ) := by
  dsimp only [hspan]
  calc _ ≤ ∑ _t ∈ Finset.range (x2 - x1), (1 : ℤ) := Finset.sum_le_sum (fun _ _ => step_le_one _ _)
    _ = ((x2 - x1 : ℕ) : ℤ) := by simp

private lemma vspan_le (f : ℕ → ℕ → Fin 3) (x y1 y2 : ℕ) :
    vspan f x y1 y2 ≤ ((y2 - y1 : ℕ) : ℤ) := by
  dsimp only [vspan]
  calc _ ≤ ∑ _t ∈ Finset.range (y2 - y1), (1 : ℤ) := Finset.sum_le_sum (fun _ _ => step_le_one _ _)
    _ = ((y2 - y1 : ℕ) : ℤ) := by simp

private lemma hspan_split (f : ℕ → ℕ → Fin 3) {x1 xm x2 : ℕ} (h1 : x1 ≤ xm) (h2 : xm ≤ x2) (y : ℕ) :
    hspan f x1 x2 y = hspan f x1 xm y + hspan f xm x2 y := by
  dsimp only [hspan]
  rw [show x2 - x1 = (xm - x1) + (x2 - xm) by omega, Finset.sum_range_add]
  congr 1; apply Finset.sum_congr rfl; intro t _
  rw [show x1 + (xm - x1 + t) = xm + t by omega]

private lemma vspan_split (f : ℕ → ℕ → Fin 3) (x : ℕ) {y1 ym y2 : ℕ} (h1 : y1 ≤ ym) (h2 : ym ≤ y2) :
    vspan f x y1 y2 = vspan f x y1 ym + vspan f x ym y2 := by
  dsimp only [vspan]
  rw [show y2 - y1 = (ym - y1) + (y2 - ym) by omega, Finset.sum_range_add]
  congr 1; apply Finset.sum_congr rfl; intro t _
  rw [show y1 + (ym - y1 + t) = ym + t by omega]

private lemma rectCurl_split_x (f : ℕ → ℕ → Fin 3) {x1 xm x2 : ℕ} (h1 : x1 ≤ xm) (h2 : xm ≤ x2)
    (y1 y2 : ℕ) :
    rectCurl f x1 x2 y1 y2 = rectCurl f x1 xm y1 y2 + rectCurl f xm x2 y1 y2 := by
  dsimp only [rectCurl]; rw [hspan_split f h1 h2 y1, hspan_split f h1 h2 y2]; ring

private lemma rectCurl_split_y (f : ℕ → ℕ → Fin 3) (x1 x2 : ℕ) {y1 ym y2 : ℕ} (h1 : y1 ≤ ym) (h2 : ym ≤ y2) :
    rectCurl f x1 x2 y1 y2 = rectCurl f x1 x2 y1 ym + rectCurl f x1 x2 ym y2 := by
  dsimp only [rectCurl]; rw [vspan_split f x2 h1 h2, vspan_split f x1 h1 h2]; ring

private lemma rectCurl_self_x (f : ℕ → ℕ → Fin 3) (x y1 y2 : ℕ) : rectCurl f x x y1 y2 = 0 := by
  dsimp only [rectCurl, hspan]; simp

private lemma rectCurl_self_y (f : ℕ → ℕ → Fin 3) (x1 x2 y : ℕ) : rectCurl f x1 x2 y y = 0 := by
  dsimp only [rectCurl, vspan]; simp

private lemma rectCurl_unit {s b l : ℕ} {f : ℕ → ℕ → Fin 3} (hleg : legal s b l f)
    {x y : ℕ} (hxD : x + 1 ≤ s * (b + l) + b) (hyD : y + 1 ≤ s * (b + l) + b)
    (hm00 : mesh b l x y) (hm10 : mesh b l (x + 1) y)
    (hm01 : mesh b l x (y + 1)) (hm11 : mesh b l (x + 1) (y + 1)) :
    rectCurl f x (x + 1) y (y + 1) = 0 := by
  dsimp only [rectCurl, hspan, vspan]
  simp only [Nat.add_sub_cancel_left, Finset.sum_range_one, Nat.add_zero]
  exact curl_unit (f x y) (f (x + 1) y) (f (x + 1) (y + 1)) (f x (y + 1))
    ((hleg x (by omega) y (by omega) hm00).1 (by omega) hm10)
    ((hleg (x + 1) (by omega) y (by omega) hm10).2 (by omega) hm11)
    ((hleg x (by omega) (y + 1) (by omega) hm01).1 (by omega) hm11)
    ((hleg x (by omega) y (by omega) hm00).2 (by omega) hm01)

private lemma rectCurl_zero_of_mesh {s b l : ℕ} {f : ℕ → ℕ → Fin 3} (hleg : legal s b l f)
    {x1 x2 y1 y2 : ℕ} (hx : x1 ≤ x2) (hy : y1 ≤ y2)
    (hxD : x2 ≤ s * (b + l) + b) (hyD : y2 ≤ s * (b + l) + b)
    (hm : ∀ x, x1 ≤ x → x ≤ x2 → ∀ y, y1 ≤ y → y ≤ y2 → mesh b l x y) :
    rectCurl f x1 x2 y1 y2 = 0 := by
  obtain ⟨dx, rfl⟩ := Nat.exists_eq_add_of_le hx
  induction dx generalizing x1 with
  | zero => simp [rectCurl_self_x]
  | succ dx ihx =>
    rw [show x1 + (dx + 1) = (x1 + dx) + 1 by omega]
    rw [rectCurl_split_x f (by omega : x1 ≤ x1 + dx) (by omega) y1 y2]
    rw [ihx (by omega) (by omega) (fun x hx1 hx2 y hy1 hy2 => hm x hx1 (by omega) y hy1 hy2), zero_add]
    obtain ⟨dy, rfl⟩ := Nat.exists_eq_add_of_le hy
    have hstrip : ∀ dy', y1 + dy' ≤ s * (b + l) + b →
        (∀ x, x1 ≤ x → x ≤ x1 + dx + 1 → ∀ y, y1 ≤ y → y ≤ y1 + dy' → mesh b l x y) →
        rectCurl f (x1 + dx) (x1 + dx + 1) y1 (y1 + dy') = 0 := by
      intro dy'
      induction dy' with
      | zero => intros; simp [rectCurl_self_y]
      | succ dy' ihy =>
        intro hyD' hm'
        rw [show y1 + (dy' + 1) = (y1 + dy') + 1 by omega]
        rw [rectCurl_split_y f (x1 + dx) (x1 + dx + 1) (by omega : y1 ≤ y1 + dy') (by omega)]
        rw [ihy (by omega) (fun x hx1 hx2 y hy1 hy2 => hm' x hx1 hx2 y hy1 (by omega)), zero_add]
        exact rectCurl_unit hleg (by omega) (by omega)
          (hm' (x1 + dx) (by omega) (by omega) (y1 + dy') (by omega) (by omega))
          (hm' (x1 + dx + 1) (by omega) (by omega) (y1 + dy') (by omega) (by omega))
          (hm' (x1 + dx) (by omega) (by omega) (y1 + dy' + 1) (by omega) (by omega))
          (hm' (x1 + dx + 1) (by omega) (by omega) (y1 + dy' + 1) (by omega) (by omega))
    exact hstrip dy hyD (fun x hx1 hx2 y hy1 hy2 => hm x hx1 (by omega) y hy1 hy2)

private lemma rectCurl_cell {s b l : ℕ} {f : ℕ → ℕ → Fin 3} (hleg : legal s b l f)
    (hl : 1 ≤ l) {i j : ℕ} (hi : i < s) (hj : j < s) :
    let p := b + l
    rectCurl f (i * p) ((i + 1) * p) (j * p) ((j + 1) * p) = around l f (i * p + b) (j * p + b) := by
  intro p
  have hp1 : (i + 1) * p = i * p + b + l := by dsimp only [p]; ring
  have hp2 : (j + 1) * p = j * p + b + l := by dsimp only [p]; ring
  have hD1 : (i + 1) * p ≤ s * p + b := by nlinarith
  have hD2 : (j + 1) * p ≤ s * p + b := by nlinarith
  rw [rectCurl_split_x f (by omega : i * p ≤ i * p + b) (by omega : i * p + b ≤ (i + 1) * p)]
  have hleft : rectCurl f (i * p) (i * p + b) (j * p) ((j + 1) * p) = 0 := by
    apply rectCurl_zero_of_mesh hleg (by omega) (by nlinarith) (by dsimp only [p] at *; omega) hD2
    intro x hx1 hx2 y _ _
    left
    dsimp only [p] at hx1 hx2
    have hmod : x % (b + l) = x - i * (b + l) := by
      have h1 : x = i * (b + l) + (x - i * (b + l)) := by omega
      have h2 : x - i * (b + l) < b + l := by omega
      conv_lhs => rw [h1]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h2]
    omega
  rw [hleft, zero_add]
  rw [rectCurl_split_y f (i * p + b) ((i + 1) * p) (by omega : j * p ≤ j * p + b) (by omega)]
  have hbot : rectCurl f (i * p + b) ((i + 1) * p) (j * p) (j * p + b) = 0 := by
    apply rectCurl_zero_of_mesh hleg (by omega) (by omega) hD1 (by dsimp only [p] at *; omega)
    intro x _ _ y hy1 hy2
    right
    dsimp only [p] at hy1 hy2
    have hmod : y % (b + l) = y - j * (b + l) := by
      have h1 : y = j * (b + l) + (y - j * (b + l)) := by omega
      have h2 : y - j * (b + l) < b + l := by omega
      conv_lhs => rw [h1]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h2]
    omega
  rw [hbot, zero_add]
  dsimp only [rectCurl, around, hspan, vspan, hx, vy]
  have hsub1 : (i + 1) * p - (i * p + b) = l := by omega
  have hsub2 : (j + 1) * p - (j * p + b) = l := by omega
  rw [hsub1, hsub2, hp1, hp2]

private lemma rectCurl_col {s b l : ℕ} {f : ℕ → ℕ → Fin 3} (hleg : legal s b l f)
    (hl : 1 ≤ l) {i m : ℕ} (hi : i < s) (hm : m ≤ s) :
    let p := b + l
    rectCurl f (i * p) ((i + 1) * p) 0 (m * p) =
      ∑ j ∈ Finset.range m, around l f (i * p + b) (j * p + b) := by
  intro p
  induction m with
  | zero => simp [rectCurl_self_y]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih (by omega)]
    rw [rectCurl_split_y f (i * p) ((i + 1) * p) (Nat.zero_le _) (Nat.mul_le_mul_right p (Nat.le_succ m))]
    rw [rectCurl_cell hleg hl hi (by omega)]

private lemma hspan_rim_bot {s b l : ℕ} {f : ℕ → ℕ → Fin 3} (hrim : rim s b l f)
    {x1 x2 : ℕ} (hx : x1 ≤ x2) (hxD : x2 ≤ s * (b + l) + b) :
    hspan f x1 x2 0 = ((x2 - x1 : ℕ) : ℤ) := by
  dsimp only [hspan]
  have h1 : ∀ t ∈ Finset.range (x2 - x1), step (f (x1 + t) 0) (f (x1 + t + 1) 0) = 1 := by
    intro t ht; rw [Finset.mem_range] at ht
    exact step_of_mod3
      (hrim (x1 + t) (by omega) 0 (Nat.zero_le _) (Or.inr (Or.inr (Or.inl rfl))))
      (hrim (x1 + t + 1) (by omega) 0 (Nat.zero_le _) (Or.inr (Or.inr (Or.inl rfl))))
  rw [Finset.sum_congr rfl h1]; simp

private lemma hspan_rim_top {s b l : ℕ} {f : ℕ → ℕ → Fin 3} (hrim : rim s b l f)
    {x1 x2 : ℕ} (hx : x1 ≤ x2) (hxD : x2 ≤ s * (b + l) + b) :
    hspan f x1 x2 (s * (b + l) + b) = ((x2 - x1 : ℕ) : ℤ) := by
  dsimp only [hspan]
  set D := s * (b + l) + b
  have h1 : ∀ t ∈ Finset.range (x2 - x1), step (f (x1 + t) D) (f (x1 + t + 1) D) = 1 := by
    intro t ht; rw [Finset.mem_range] at ht
    have hA := hrim (x1 + t) (by omega) D (le_refl D) (Or.inr (Or.inr (Or.inr rfl)))
    have hB := hrim (x1 + t + 1) (by omega) D (le_refl D) (Or.inr (Or.inr (Or.inr rfl)))
    rw [show (x1 + t + 1) + D = (x1 + t + D) + 1 by omega] at hB
    exact step_of_mod3 hA hB
  rw [Finset.sum_congr rfl h1]; simp

private lemma vspan_rim_left {s b l : ℕ} {f : ℕ → ℕ → Fin 3} (hrim : rim s b l f)
    {y1 y2 : ℕ} (hy : y1 ≤ y2) (hyD : y2 ≤ s * (b + l) + b) :
    vspan f 0 y1 y2 = ((y2 - y1 : ℕ) : ℤ) := by
  dsimp only [vspan]
  have h1 : ∀ t ∈ Finset.range (y2 - y1), step (f 0 (y1 + t)) (f 0 (y1 + t + 1)) = 1 := by
    intro t ht; rw [Finset.mem_range] at ht
    have hA := hrim 0 (Nat.zero_le _) (y1 + t) (by omega) (Or.inl rfl)
    have hB := hrim 0 (Nat.zero_le _) (y1 + t + 1) (by omega) (Or.inl rfl)
    rw [show 0 + (y1 + t + 1) = (0 + (y1 + t)) + 1 by omega] at hB
    exact step_of_mod3 hA hB
  rw [Finset.sum_congr rfl h1]; simp

private lemma vspan_rim_right {s b l : ℕ} {f : ℕ → ℕ → Fin 3} (hrim : rim s b l f)
    {y1 y2 : ℕ} (hy : y1 ≤ y2) (hyD : y2 ≤ s * (b + l) + b) :
    vspan f (s * (b + l) + b) y1 y2 = ((y2 - y1 : ℕ) : ℤ) := by
  dsimp only [vspan]
  set D := s * (b + l) + b
  have h1 : ∀ t ∈ Finset.range (y2 - y1), step (f D (y1 + t)) (f D (y1 + t + 1)) = 1 := by
    intro t ht; rw [Finset.mem_range] at ht
    have hA := hrim D (le_refl D) (y1 + t) (by omega) (Or.inr (Or.inl rfl))
    have hB := hrim D (le_refl D) (y1 + t + 1) (by omega) (Or.inr (Or.inl rfl))
    rw [show D + (y1 + t + 1) = (D + (y1 + t)) + 1 by omega] at hB
    exact step_of_mod3 hA hB
  rw [Finset.sum_congr rfl h1]; simp

private lemma total_around_eq_zero {s b l : ℕ} {f : ℕ → ℕ → Fin 3}
    (hl : 1 ≤ l) (hleg : legal s b l f) (hrim : rim s b l f) :
    (∑ i : Fin s × Fin s, around l f (i.1.val * (b + l) + b) (i.2.val * (b + l) + b)) = 0 := by
  set p := b + l
  set D := s * p + b
  have hwhole : rectCurl f 0 D 0 D = 0 := by
    dsimp only [rectCurl]
    rw [hspan_rim_bot hrim (Nat.zero_le D) (le_refl D),
        vspan_rim_right hrim (Nat.zero_le D) (le_refl D),
        hspan_rim_top hrim (Nat.zero_le D) (le_refl D),
        vspan_rim_left hrim (Nat.zero_le D) (le_refl D)]
    ring
  rw [rectCurl_split_x f (Nat.zero_le (s * p)) (by omega : s * p ≤ D) 0 D] at hwhole
  have hright : rectCurl f (s * p) D 0 D = 0 := by
    apply rectCurl_zero_of_mesh hleg (by omega) (Nat.zero_le D) (le_refl D) (le_refl D)
    intro x hx1 hx2 y _ _
    left
    have hmod : x % p = x - s * p := by
      have h1 : x = s * p + (x - s * p) := by omega
      have h2 : x - s * p < p := by dsimp only [D, p] at hx2 ⊢; omega
      conv_lhs => rw [h1]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h2]
    dsimp only [D, p] at hmod hx2 ⊢; omega
  rw [hright, add_zero] at hwhole
  rw [rectCurl_split_y f 0 (s * p) (Nat.zero_le (s * p)) (by omega : s * p ≤ D)] at hwhole
  have htop : rectCurl f 0 (s * p) (s * p) D = 0 := by
    apply rectCurl_zero_of_mesh hleg (Nat.zero_le (s * p)) (by omega) (by dsimp only [D, p]; omega) (le_refl D)
    intro x _ _ y hy1 hy2
    right
    have hmod : y % p = y - s * p := by
      have h1 : y = s * p + (y - s * p) := by omega
      have h2 : y - s * p < p := by dsimp only [D, p] at hy2 ⊢; omega
      conv_lhs => rw [h1]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h2]
    dsimp only [D, p] at hmod hy2 ⊢; omega
  rw [htop, add_zero] at hwhole
  have hgrid : rectCurl f 0 (s * p) 0 (s * p) =
      ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s, around l f (i * p + b) (j * p + b) := by
    have hsumx : ∀ m ≤ s, rectCurl f 0 (m * p) 0 (s * p) =
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range s, around l f (i * p + b) (j * p + b) := by
      intro m hm
      induction m with
      | zero => simp [rectCurl_self_x]
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih (by omega)]
        rw [rectCurl_split_x f (Nat.zero_le (m * p)) (Nat.mul_le_mul_right p (Nat.le_succ m)) 0 (s * p)]
        rw [rectCurl_col hleg hl (by omega) (le_refl s)]
    exact hsumx s (le_refl s)
  rw [hgrid] at hwhole
  rw [Fintype.sum_prod_type]
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin s, around l f (i * p + b) (j.val * p + b)) s]
  have hinner : ∀ i ∈ Finset.range s,
      (∑ j : Fin s, around l f (i * p + b) (j.val * p + b)) =
      ∑ j ∈ Finset.range s, around l f (i * p + b) (j * p + b) := by
    intro i _
    exact Fin.sum_univ_eq_sum_range (fun j => around l f (i * p + b) (j * p + b)) s
  rw [Finset.sum_congr rfl hinner]
  exact hwhole

private lemma staircase_sum_nonneg {s b l : ℕ} {f : ℕ → ℕ → Fin 3}
    (hl : 1 ≤ l) (hleg : legal s b l f) (hrim : rim s b l f)
    (H : ℕ → ℕ) (hHlast : H s = s) (hHmono : ∀ i < s, H i ≤ H (i + 1)) :
    0 ≤ ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range (H i),
      around l f (i * (b + l) + b) (j * (b + l) + b) := by
  set p := b + l
  set D := s * p + b
  have hHle : ∀ i ≤ s, H i ≤ s := by
    intro i hi
    have hrec : ∀ m, i + m ≤ s → H i ≤ H (i + m) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih => exact le_trans (ih (by omega)) (hHmono (i + m) (by omega))
    have := hrec (s - i) (by omega)
    rw [show i + (s - i) = s by omega, hHlast] at this
    exact this
  have hcol : ∀ i ∈ Finset.range s,
      (∑ j ∈ Finset.range (H i), around l f (i * p + b) (j * p + b)) =
        rectCurl f (i * p) ((i + 1) * p) 0 (H i * p) := by
    intro i hi; rw [Finset.mem_range] at hi
    exact (rectCurl_col hleg hl hi (hHle i (by omega))).symm
  rw [Finset.sum_congr rfl hcol]
  have hright : rectCurl f (s * p) D 0 (s * p) = 0 := by
    apply rectCurl_zero_of_mesh hleg (by omega) (Nat.zero_le _) (le_refl D) (by dsimp only [D, p]; omega)
    intro x hx1 hx2 y _ _
    left
    have hmod : x % p = x - s * p := by
      have h1 : x = s * p + (x - s * p) := by omega
      have h2 : x - s * p < p := by dsimp only [D, p] at hx2 ⊢; omega
      conv_lhs => rw [h1]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h2]
    dsimp only [D, p] at hmod hx2 ⊢; omega
  have htel : ∀ m ≤ s,
      (∑ i ∈ Finset.range m, rectCurl f (i * p) ((i + 1) * p) 0 (H i * p)) =
        (∑ i ∈ Finset.range m, (hspan f (i * p) ((i + 1) * p) 0 - hspan f (i * p) ((i + 1) * p) (H i * p))) +
        vspan f (m * p) 0 (H m * p) - vspan f 0 0 (H 0 * p) -
        ∑ i ∈ Finset.range m, vspan f ((i + 1) * p) (H i * p) (H (i + 1) * p) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (by omega), Finset.sum_range_succ, Finset.sum_range_succ]
      dsimp only [rectCurl]
      have hsp := vspan_split f ((m + 1) * p) (Nat.zero_le (H m * p))
        (Nat.mul_le_mul_right p (hHmono m (by omega)))
      linarith
  have hmain := htel s (le_refl s)
  rw [hHlast] at hmain
  rw [hmain]
  have hbot_eq : ∀ i ∈ Finset.range s, hspan f (i * p) ((i + 1) * p) 0 = (p : ℤ) := by
    intro i hi; rw [Finset.mem_range] at hi
    have hle1 : i * p ≤ (i + 1) * p := Nat.mul_le_mul_right p (Nat.le_succ i)
    have hle2 : (i + 1) * p ≤ s * (b + l) + b := by
      have : (i + 1) * p ≤ s * p := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hi)
      dsimp only [p] at this ⊢; omega
    have h := hspan_rim_bot hrim hle1 hle2
    have hsub : (i + 1) * p - i * p = p := by rw [Nat.succ_mul]; omega
    rw [hsub] at h; exact h
  have htop_le : ∀ i ∈ Finset.range s, hspan f (i * p) ((i + 1) * p) (H i * p) ≤ (p : ℤ) := by
    intro i _
    have h := hspan_le f (i * p) ((i + 1) * p) (H i * p)
    have hsub : (i + 1) * p - i * p = p := by rw [Nat.succ_mul]; omega
    rw [hsub] at h; exact h
  have hsum1 : 0 ≤ ∑ i ∈ Finset.range s,
      (hspan f (i * p) ((i + 1) * p) 0 - hspan f (i * p) ((i + 1) * p) (H i * p)) := by
    apply Finset.sum_nonneg; intro i hi; rw [hbot_eq i hi]; linarith [htop_le i hi]
  have hV_right : vspan f (s * p) 0 (s * p) =
      hspan f (s * p) D 0 + vspan f D 0 (s * p) - hspan f (s * p) D (s * p) := by
    dsimp only [rectCurl] at hright; linarith
  have hrb : hspan f (s * p) D 0 = (b : ℤ) := by
    have h := hspan_rim_bot hrim (by omega : s * p ≤ D) (le_refl D)
    have hsub : D - s * p = b := by omega
    rw [hsub] at h; exact h
  have hrr : vspan f D 0 (s * p) = ((s * p : ℕ) : ℤ) := by
    have h := vspan_rim_right hrim (Nat.zero_le (s * p)) (by dsimp only [p]; omega)
    simpa using h
  have hrt : hspan f (s * p) D (s * p) ≤ (b : ℤ) := by
    have h := hspan_le f (s * p) D (s * p)
    have hsub : D - s * p = b := by omega
    rw [hsub] at h; exact h
  have hV_left : vspan f 0 0 (H 0 * p) ≤ ((H 0 * p : ℕ) : ℤ) := by
    simpa using vspan_le f 0 0 (H 0 * p)
  have hV_step_le : (∑ i ∈ Finset.range s, vspan f ((i + 1) * p) (H i * p) (H (i + 1) * p)) ≤
      ((s * p : ℕ) : ℤ) - ((H 0 * p : ℕ) : ℤ) := by
    calc ∑ i ∈ Finset.range s, vspan f ((i + 1) * p) (H i * p) (H (i + 1) * p)
        ≤ ∑ i ∈ Finset.range s, ((H (i + 1) * p - H i * p : ℕ) : ℤ) :=
          Finset.sum_le_sum (fun i _ => vspan_le _ _ _ _)
      _ = ∑ i ∈ Finset.range s, (((H (i + 1) * p : ℕ) : ℤ) - ((H i * p : ℕ) : ℤ)) := by
          apply Finset.sum_congr rfl; intro i hi; rw [Finset.mem_range] at hi
          have hle : H i * p ≤ H (i + 1) * p := Nat.mul_le_mul_right p (hHmono i hi); omega
      _ = ((H s * p : ℕ) : ℤ) - ((H 0 * p : ℕ) : ℤ) :=
          Finset.sum_range_sub (fun i => ((H i * p : ℕ) : ℤ)) s
      _ = ((s * p : ℕ) : ℤ) - ((H 0 * p : ℕ) : ℤ) := by rw [hHlast]
  linarith

private lemma profileOf_at {m n : ℕ}
    {p : Option (Fin m × Fin n) → Fin (m + n) → Fin (m + n) × Fin (m + n)}
    (hp : good m n p) (d : Option (Fin m × Fin n)) (z : Fin (m + n) → ℤ) (i : Fin (m + n)) :
    profileOf p d z (p d i) = z i := by
  dsimp only [profileOf]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hne
    have hne' : p d j ≠ p d i := fun heq => hne ((hp d).1 (congrArg Prod.fst heq))
    rw [if_neg hne']
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma closed_set_sum_nonneg {m n b l : ℕ} (hl : 1 ≤ l)
    {p : Option (Fin m × Fin n) → Fin (m + n) → Fin (m + n) × Fin (m + n)}
    (hp : good m n p) (d : Option (Fin m × Fin n)) (z : Fin (m + n) → ℤ)
    (hfit : fits (m + n) b l (profileOf p d z))
    (T : Finset (Fin (m + n)))
    (hclosed : ∀ i ∈ T, ∀ j : Fin (m + n),
      (p d i).1 < (p d j).1 ∧ (p d j).2 < (p d i).2 → j ∈ T) :
    0 ≤ ∑ i ∈ T, z i := by
  rcases hfit with ⟨f, hleg, hrim, haround⟩
  let H : ℕ → ℕ := fun x =>
    if x < m + n then
      (T.filter (fun i => (p d i).1.val ≤ x)).sup (fun i => (p d i).2.val + 1)
    else m + n
  have hHlast : H (m + n) = m + n := by dsimp only [H]; rw [if_neg (lt_irrefl (m + n))]
  have hHle_s : ∀ x < m + n, H x ≤ m + n := by
    intro x hx; dsimp only [H]; rw [if_pos hx]
    rw [Finset.sup_le_iff]; intro i _; exact (p d i).2.isLt
  have hHmono : ∀ x < m + n, H x ≤ H (x + 1) := by
    intro x hx
    by_cases hx1 : x + 1 < m + n
    · dsimp only [H]; rw [if_pos hx, if_pos hx1]
      apply Finset.sup_mono; intro i hi; rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, by omega⟩
    · have : H (x + 1) = m + n := by dsimp only [H]; rw [if_neg hx1]
      rw [this]; exact hHle_s x hx
  have hge := staircase_sum_nonneg hl hleg hrim H hHlast hHmono

  have hmem_H : ∀ i : Fin (m + n), (p d i).2.val < H (p d i).1.val ↔ i ∈ T := by
    intro i
    dsimp only [H]; rw [if_pos (p d i).1.isLt]
    constructor
    · intro hlt
      by_contra hnot
      have hle : (T.filter (fun u => (p d u).1.val ≤ (p d i).1.val)).sup (fun u => (p d u).2.val + 1) ≤ (p d i).2.val := by
        rw [Finset.sup_le_iff]
        intro u hu
        rw [Finset.mem_filter] at hu
        have hne : u ≠ i := fun heq => hnot (heq ▸ hu.1)
        have hxlt : (p d u).1 < (p d i).1 :=
          Nat.lt_of_le_of_ne hu.2 (fun heq => hne ((hp d).1 (Fin.ext heq)))
        by_contra hgt
        have hyle : (p d i).2.val ≤ (p d u).2.val := by omega
        have hylt : (p d i).2 < (p d u).2 :=
          Nat.lt_of_le_of_ne hyle (fun heq => hne ((hp d).2.1 (Fin.ext heq.symm)))
        exact hnot (hclosed u hu.1 i ⟨hxlt, hylt⟩)
      omega
    · intro hiT
      have hmem : i ∈ T.filter (fun u => (p d u).1.val ≤ (p d i).1.val) :=
        Finset.mem_filter.mpr ⟨hiT, le_refl _⟩
      have hle := Finset.le_sup (f := fun u => (p d u).2.val + 1) hmem
      omega

  have hsum_eq : (∑ x ∈ Finset.range (m + n), ∑ y ∈ Finset.range (H x),
      around l f (x * (b + l) + b) (y * (b + l) + b)) = 6 * ∑ i ∈ T, z i := by
    have h1 : ∀ x ∈ Finset.range (m + n),
        (∑ y ∈ Finset.range (H x), around l f (x * (b + l) + b) (y * (b + l) + b)) =
        6 * (∑ i ∈ T, if (p d i).1.val = x then z i else 0) := by
      intro x hx; rw [Finset.mem_range] at hx
      rw [Finset.mul_sum]
      have har : ∀ y ∈ Finset.range (H x),
          around l f (x * (b + l) + b) (y * (b + l) + b) =
          6 * ∑ i : Fin (m + n), if (p d i).1.val = x ∧ (p d i).2.val = y then z i else 0 := by
        intro y hy; rw [Finset.mem_range] at hy
        have hy_s : y < m + n := lt_of_lt_of_le hy (hHle_s x hx)
        rw [haround (⟨x, hx⟩, ⟨y, hy_s⟩)]
        congr 1; dsimp only [profileOf]
        apply Finset.sum_congr rfl; intro i _
        have heq : (p d i = (⟨x, hx⟩, ⟨y, hy_s⟩)) ↔ ((p d i).1.val = x ∧ (p d i).2.val = y) := by
          constructor
          · intro h; rw [h]; exact ⟨rfl, rfl⟩
          · rintro ⟨h1, h2⟩; exact Prod.ext (Fin.ext h1) (Fin.ext h2)
        by_cases hc : p d i = (⟨x, hx⟩, ⟨y, hy_s⟩)
        · rw [if_pos hc, if_pos (heq.mp hc)]
        · rw [if_neg hc, if_neg (mt heq.mpr hc)]
      rw [Finset.sum_congr rfl har, ← Finset.mul_sum, Finset.sum_comm]
      rw [← Finset.mul_sum]; congr 1
      have hinner : ∀ i : Fin (m + n),
          (∑ y ∈ Finset.range (H x), if (p d i).1.val = x ∧ (p d i).2.val = y then z i else 0) =
          if i ∈ T then (if (p d i).1.val = x then z i else 0) else 0 := by
        intro i
        by_cases hix : (p d i).1.val = x
        · by_cases hiT : i ∈ T
          · rw [if_pos hiT, if_pos hix]
            have hylt : (p d i).2.val < H x := by rw [← hix]; exact (hmem_H i).mpr hiT
            rw [Finset.sum_eq_single (p d i).2.val]
            · rw [if_pos ⟨hix, rfl⟩]
            · intro y _ hne; rw [if_neg (by tauto)]
            · intro h; rw [Finset.mem_range] at h; omega
          · rw [if_neg hiT]
            apply Finset.sum_eq_zero; intro y hy; rw [Finset.mem_range] at hy
            have hyge : ¬ (p d i).2.val < H x := by
              rw [← hix]; intro hlt; exact hiT ((hmem_H i).mp hlt)
            rw [if_neg (by intro ⟨_, heq⟩; omega)]
        · split_ifs
          · apply Finset.sum_eq_zero; intro y _; rw [if_neg (by tauto)]
          · apply Finset.sum_eq_zero; intro y _; rw [if_neg (by tauto)]
      rw [Finset.sum_congr rfl (fun i _ => hinner i), Finset.sum_ite_mem, Finset.univ_inter]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm]
    congr 1; apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_eq_single (p d i).1.val]
    · simp
    · intro x _ hne; rw [if_neg (Ne.symm hne)]
    · intro h; rw [Finset.mem_range] at h; exact absurd (p d i).1.isLt h
  rw [hsum_eq] at hge; omega

private lemma fits_necessity {m n b l : ℕ} (hl : 2 ≤ l)
    {p : Option (Fin m × Fin n) → Fin (m + n) → Fin (m + n) × Fin (m + n)}
    (hp : good m n p) (d : Option (Fin m × Fin n)) (z : Fin (m + n) → ℤ)
    (hfit : fits (m + n) b l (profileOf p d z)) :
    (∀ i : Fin (m + n), -((2 * l / 3 : ℕ) : ℤ) ≤ z i ∧ z i ≤ ((2 * l / 3 : ℕ) : ℤ)) ∧
    (∑ i : Fin (m + n), z i = 0) ∧
    (∀ i : Fin (m + n), i.val < m → z i ≤ 0) ∧
    (∀ j : Fin (m + n), m ≤ j.val → 0 ≤ z j) ∧
    (∀ e : Fin m × Fin n, d = some e →
      -z ⟨e.1.val, by omega⟩ + z ⟨m + e.2.val, by omega⟩ ≤
        ∑ i : Fin m, -z ⟨i.val, by omega⟩) := by
  have hK : ∀ i : Fin (m + n), -((2 * l / 3 : ℕ) : ℤ) ≤ z i ∧ z i ≤ ((2 * l / 3 : ℕ) : ℤ) := by
    rcases hfit with ⟨f, _, _, haround⟩
    intro i
    have h1 := haround (p d i)
    rw [profileOf_at hp d z i] at h1
    have h2 := around_abs_le l f ((p d i).1.val * (b + l) + b) ((p d i).2.val * (b + l) + b)
    omega
  have htot : ∑ i : Fin (m + n), z i = 0 := by
    rcases hfit with ⟨f, hleg, hrim, haround⟩
    have h0 := total_around_eq_zero (by omega) hleg hrim
    have hrew : (∑ h : Fin (m + n) × Fin (m + n),
        around l f (h.1.val * (b + l) + b) (h.2.val * (b + l) + b)) =
        6 * ∑ i : Fin (m + n), z i := by
      have h1 : ∀ h : Fin (m + n) × Fin (m + n),
          around l f (h.1.val * (b + l) + b) (h.2.val * (b + l) + b) = 6 * profileOf p d z h := haround
      rw [Finset.sum_congr rfl (fun h _ => h1 h), ← Finset.mul_sum]
      congr 1; dsimp only [profileOf]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _; simp
    omega
  have hR_nn : ∀ j : Fin (m + n), m ≤ j.val → 0 ≤ z j := by
    intro j hj
    have hge := closed_set_sum_nonneg (by omega) hp d z hfit {j} (by
      intro u hu v huv
      rw [Finset.mem_singleton] at hu; rw [hu] at huv
      have := ((hp d).2.2 j v).mp huv; omega)
    simpa using hge
  have hL_np : ∀ i : Fin (m + n), i.val < m → z i ≤ 0 := by
    intro i hi
    have hge := closed_set_sum_nonneg (by omega) hp d z hfit (Finset.univ.erase i) (by
      intro u hu v huv
      rw [Finset.mem_erase] at hu ⊢
      have := ((hp d).2.2 u v).mp huv
      exact ⟨by intro heq; subst heq; omega, Finset.mem_univ _⟩)
    have hadd := Finset.add_sum_erase Finset.univ z (Finset.mem_univ i)
    omega
  refine ⟨hK, htot, hL_np, hR_nn, ?_⟩
  rintro ⟨r, c⟩ rfl
  let r' : Fin (m + n) := ⟨r.val, by omega⟩
  let c' : Fin (m + n) := ⟨m + c.val, by omega⟩
  let T : Finset (Fin (m + n)) :=
    insert r' ((Finset.univ.filter (fun j : Fin (m + n) => m ≤ j.val)).erase c')
  have hge := closed_set_sum_nonneg (by omega) hp (some (r, c)) z hfit T (by
    intro u hu v huv
    have hv := ((hp (some (r, c))).2.2 u v).mp huv
    dsimp only [T]
    rw [Finset.mem_insert, Finset.mem_erase, Finset.mem_filter]
    right
    refine ⟨?_, Finset.mem_univ _, hv.2.1⟩
    intro hvc
    have hu_cases : u = r' ∨ m ≤ u.val := by
      dsimp only [T] at hu
      rw [Finset.mem_insert, Finset.mem_erase, Finset.mem_filter] at hu
      rcases hu with h1 | ⟨_, _, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2
    rcases hu_cases with rfl | hum
    · exact hv.2.2 (r, c) rfl (by rw [hvc])
    · omega)
  have hr'_not : r' ∉ (Finset.univ.filter (fun j : Fin (m + n) => m ≤ j.val)).erase c' := by
    rw [Finset.mem_erase, Finset.mem_filter]; dsimp only [r']; omega
  have hc'_mem : c' ∈ Finset.univ.filter (fun j : Fin (m + n) => m ≤ j.val) := by
    rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp only [c']; omega⟩
  have hsumT : ∑ i ∈ T, z i =
      z r' + (∑ j ∈ Finset.univ.filter (fun j : Fin (m + n) => m ≤ j.val), z j) - z c' := by
    dsimp only [T]
    rw [Finset.sum_insert hr'_not]
    have h1 := Finset.add_sum_erase (Finset.univ.filter (fun j : Fin (m + n) => m ≤ j.val)) z hc'_mem
    linarith
  have hsumR : (∑ j ∈ Finset.univ.filter (fun j : Fin (m + n) => m ≤ j.val), z j) =
      ∑ i : Fin m, -z ⟨i.val, by omega⟩ := by
    have hsplit : (∑ i ∈ Finset.univ.filter (fun i : Fin (m + n) => i.val < m), z i) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin (m + n) => m ≤ j.val), z j) = 0 := by
      have hnot : Finset.univ.filter (fun j : Fin (m + n) => m ≤ j.val) =
          Finset.univ.filter (fun j : Fin (m + n) => ¬ j.val < m) := by
        ext j; simp
      rw [hnot, Finset.sum_filter_add_sum_filter_not]; exact htot
    have hL : (∑ i ∈ Finset.univ.filter (fun i : Fin (m + n) => i.val < m), z i) =
        ∑ i : Fin m, z ⟨i.val, by omega⟩ := by
      symm
      apply Finset.sum_bij (fun (i : Fin m) _ => (⟨i.val, by omega⟩ : Fin (m + n)))
      · intro i _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, i.isLt⟩
      · intro i1 _ i2 _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro j hj; rw [Finset.mem_filter] at hj
        exact ⟨⟨j.val, hj.2⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro i _; rfl
    rw [Finset.sum_neg_distrib]; linarith
  linarith

private lemma card_lt_of_bij_fin {s : ℕ} {f : Fin s → Fin s} (hf : Function.Injective f) (x : Fin s) :
    (Finset.univ.filter (fun i : Fin s => f i < x)).card = x.val := by
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hf
  let e : Fin s ≃ Fin s := Equiv.ofBijective f hbij
  have h1 : (Finset.univ.filter (fun i : Fin s => f i < x)).card =
      (Finset.univ.filter (fun y : Fin s => y < x)).card := by
    apply Finset.card_bij (fun i _ => e i)
    · intro i hi; rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩
    · intro i1 _ i2 _ heq; exact e.injective heq
    · intro y hy; rw [Finset.mem_filter] at hy
      refine ⟨e.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply y⟩
      change e (e.symm y) < x; rw [e.apply_symm_apply]; exact hy.2
  rw [h1]
  have h2 : (Finset.univ.filter (fun y : Fin s => y < x)).card = (Finset.range x.val).card := by
    apply Finset.card_bij (fun y _ => y.val)
    · intro y hy; rw [Finset.mem_filter] at hy; rw [Finset.mem_range]; exact hy.2
    · intro y1 _ y2 _ heq; exact Fin.ext heq
    · intro t ht; rw [Finset.mem_range] at ht
      exact ⟨⟨t, lt_trans ht x.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩
  rw [h2, Finset.card_range]

private lemma card_gt_of_bij_fin {s : ℕ} {f : Fin s → Fin s} (hf : Function.Injective f) (x : Fin s) :
    (Finset.univ.filter (fun i : Fin s => x < f i)).card = s - 1 - x.val := by
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hf
  have hlt := card_lt_of_bij_fin hf x
  have heq_card : (Finset.univ.filter (fun i : Fin s => f i = x)).card = 1 := by
    obtain ⟨i0, hi0⟩ := hbij.2 x
    have : Finset.univ.filter (fun i : Fin s => f i = x) = {i0} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => hf (h.trans hi0.symm), fun h => h ▸ hi0⟩
    rw [this, Finset.card_singleton]
  have hpart : (Finset.univ.filter (fun i : Fin s => f i < x)).card +
      (Finset.univ.filter (fun i : Fin s => f i = x)).card +
      (Finset.univ.filter (fun i : Fin s => x < f i)).card = s := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin s)))
      (p := fun i => f i < x)
    have h2 := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun i : Fin s => ¬ f i < x)) (p := fun i => f i = x)
    have he1 : (Finset.univ.filter (fun i : Fin s => ¬ f i < x)).filter (fun i => f i = x) =
        Finset.univ.filter (fun i : Fin s => f i = x) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor
      · exact fun h => h.2
      · intro h; exact ⟨by rw [h]; exact lt_irrefl _, h⟩
    have he2 : (Finset.univ.filter (fun i : Fin s => ¬ f i < x)).filter (fun i => ¬ f i = x) =
        Finset.univ.filter (fun i : Fin s => x < f i) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor
      · rintro ⟨h1, h2⟩; exact lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm h2)
      · intro h; exact ⟨not_lt.mpr (le_of_lt h), ne_of_gt h⟩
    rw [he1, he2] at h2
    have huniv : (Finset.univ : Finset (Fin s)).card = s := by simp
    omega
  omega

private lemma good_none_coords {m n : ℕ}
    {p : Option (Fin m × Fin n) → Fin (m + n) → Fin (m + n) × Fin (m + n)}
    (hp : good m n p) :
    (∀ i : Fin (m + n), i.val < m → (p none i).1.val < m ∧ (p none i).2.val = n + (p none i).1.val) ∧
    (∀ j : Fin (m + n), m ≤ j.val → (p none j).2.val < n ∧ (p none j).1.val = m + (p none j).2.val) := by
  have hx_inj := (hp none).1
  have hy_inj := (hp none).2.1
  have hrel := (hp none).2.2
  have hLR : ∀ i j : Fin (m + n), i.val < m → m ≤ j.val →
      (p none i).1 < (p none j).1 ∧ (p none j).2 < (p none i).2 := by
    intro i j hi hj; exact (hrel i j).mpr ⟨hi, hj, fun _ h => nomatch h⟩
  have hxL : ∀ i : Fin (m + n), i.val < m → (p none i).1.val < m := by
    intro i hi
    have hsub : Finset.univ.filter (fun j : Fin (m + n) => m ≤ j.val) ⊆
        Finset.univ.filter (fun j : Fin (m + n) => (p none i).1 < (p none j).1) := by
      intro j hj; rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ _, (hLR i j hi hj.2).1⟩
    have hcard_R : (Finset.univ.filter (fun j : Fin (m + n) => m ≤ j.val)).card = n := by
      have : (Finset.univ.filter (fun j : Fin (m + n) => m ≤ j.val)).card = (Finset.univ : Finset (Fin n)).card := by
        apply Finset.card_bij (fun j hj => ⟨j.val - m, by rw [Finset.mem_filter] at hj; omega⟩)
        · intro _ _; exact Finset.mem_univ _
        · intro j1 hj1 j2 hj2 heq
          rw [Finset.mem_filter] at hj1 hj2
          have := congrArg Fin.val heq; dsimp only at this; exact Fin.ext (by omega)
        · intro t _; exact ⟨⟨m + t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, Fin.ext (by simp)⟩
      simpa using this
    have hle := Finset.card_le_card hsub
    rw [hcard_R, card_gt_of_bij_fin hx_inj] at hle; omega
  have hyR : ∀ j : Fin (m + n), m ≤ j.val → (p none j).2.val < n := by
    intro j hj
    have hsub : Finset.univ.filter (fun i : Fin (m + n) => i.val < m) ⊆
        Finset.univ.filter (fun i : Fin (m + n) => (p none j).2 < (p none i).2) := by
      intro i hi; rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _, (hLR i j hi.2 hj).2⟩
    have hcard_L : (Finset.univ.filter (fun i : Fin (m + n) => i.val < m)).card = m := by
      have : (Finset.univ.filter (fun i : Fin (m + n) => i.val < m)).card = (Finset.univ : Finset (Fin m)).card := by
        apply Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        · intro _ _; exact Finset.mem_univ _
        · intro i1 _ i2 _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
        · intro t _; exact ⟨⟨t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, Fin.ext rfl⟩
      simpa using this
    have hle := Finset.card_le_card hsub
    rw [hcard_L, card_gt_of_bij_fin hy_inj] at hle; omega
  constructor
  · intro i hi
    refine ⟨hxL i hi, ?_⟩

    have heq_set : Finset.univ.filter (fun u : Fin (m + n) => (p none u).2 < (p none i).2) =
        Finset.univ.filter (fun u : Fin (m + n) => m ≤ u.val) ∪
        Finset.univ.filter (fun u : Fin (m + n) => (p none u).1 < (p none i).1) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases hum : u.val < m
      · have hnotR : ¬ m ≤ u.val := by omega
        simp only [hnotR, false_or]
        constructor
        · intro hylt
          by_contra hxge
          have hxgt : (p none i).1 < (p none u).1 :=
            lt_of_le_of_ne (le_of_not_gt hxge) (fun heq => by
              have := hx_inj heq; subst this; exact lt_irrefl _ hylt)
          have := ((hrel i u).mp ⟨hxgt, hylt⟩).2.1; omega
        · intro hxlt
          by_contra hyge
          have hygt : (p none i).2 < (p none u).2 :=
            lt_of_le_of_ne (le_of_not_gt hyge) (fun heq => by
              have := hy_inj heq; subst this; exact lt_irrefl _ hxlt)
          have := ((hrel u i).mp ⟨hxlt, hygt⟩).2.1; omega
      · have huR : m ≤ u.val := by omega
        simp only [huR, true_or, iff_true]
        exact (hLR i u hi huR).2
    have hdisj : Disjoint (Finset.univ.filter (fun u : Fin (m + n) => m ≤ u.val))
        (Finset.univ.filter (fun u : Fin (m + n) => (p none u).1 < (p none i).1)) := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      rw [Finset.mem_filter] at hu1 hu2
      have := (hLR i u hi hu1.2).1; exact lt_asymm hu2.2 this
    have hcard_R : (Finset.univ.filter (fun u : Fin (m + n) => m ≤ u.val)).card = n := by
      have : (Finset.univ.filter (fun u : Fin (m + n) => m ≤ u.val)).card = (Finset.univ : Finset (Fin n)).card := by
        apply Finset.card_bij (fun j hj => ⟨j.val - m, by rw [Finset.mem_filter] at hj; omega⟩)
        · intro _ _; exact Finset.mem_univ _
        · intro j1 hj1 j2 hj2 heq
          rw [Finset.mem_filter] at hj1 hj2
          have := congrArg Fin.val heq; dsimp only at this; exact Fin.ext (by omega)
        · intro t _; exact ⟨⟨m + t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, Fin.ext (by simp)⟩
      simpa using this
    have hcard := congrArg Finset.card heq_set
    rw [Finset.card_union_of_disjoint hdisj, card_lt_of_bij_fin hy_inj, card_lt_of_bij_fin hx_inj, hcard_R] at hcard
    exact hcard
  · intro j hj
    refine ⟨hyR j hj, ?_⟩
    have heq_set : Finset.univ.filter (fun u : Fin (m + n) => (p none u).1 < (p none j).1) =
        Finset.univ.filter (fun u : Fin (m + n) => u.val < m) ∪
        Finset.univ.filter (fun u : Fin (m + n) => (p none u).2 < (p none j).2) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases hum : u.val < m
      · simp only [hum, true_or, iff_true]; exact (hLR u j hum hj).1
      · simp only [hum, false_or]
        constructor
        · intro hxlt
          by_contra hyge
          have hygt : (p none j).2 < (p none u).2 :=
            lt_of_le_of_ne (le_of_not_gt hyge) (fun heq => by
              have := hy_inj heq; subst this; exact lt_irrefl _ hxlt)
          have := ((hrel u j).mp ⟨hxlt, hygt⟩).1; omega
        · intro hylt
          by_contra hxge
          have hxgt : (p none j).1 < (p none u).1 :=
            lt_of_le_of_ne (le_of_not_gt hxge) (fun heq => by
              have := hx_inj heq; subst this; exact lt_irrefl _ hylt)
          have := ((hrel j u).mp ⟨hxgt, hylt⟩).1; omega
    have hdisj : Disjoint (Finset.univ.filter (fun u : Fin (m + n) => u.val < m))
        (Finset.univ.filter (fun u : Fin (m + n) => (p none u).2 < (p none j).2)) := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      rw [Finset.mem_filter] at hu1 hu2
      have := (hLR u j hu1.2 hj).2; exact lt_asymm hu2.2 this
    have hcard_L : (Finset.univ.filter (fun u : Fin (m + n) => u.val < m)).card = m := by
      have : (Finset.univ.filter (fun u : Fin (m + n) => u.val < m)).card = (Finset.univ : Finset (Fin m)).card := by
        apply Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        · intro _ _; exact Finset.mem_univ _
        · intro i1 _ i2 _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
        · intro t _; exact ⟨⟨t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, Fin.ext rfl⟩
      simpa using this
    have hcard := congrArg Finset.card heq_set
    rw [Finset.card_union_of_disjoint hdisj, card_lt_of_bij_fin hx_inj, card_lt_of_bij_fin hy_inj, hcard_L] at hcard
    exact hcard

private lemma good_some_caseA_coords {m n : ℕ} (hmn : 3 ≤ m + n)
    {p : Option (Fin m × Fin n) → Fin (m + n) → Fin (m + n) × Fin (m + n)}
    (hp : good m n p) (r : Fin m) (c : Fin n)
    (hcase : (p (some (r, c)) ⟨m + c.val, by omega⟩).1 < (p (some (r, c)) ⟨r.val, by omega⟩).1) :
    let d := some (r, c)
    let r' : Fin (m + n) := ⟨r.val, by omega⟩
    let c' : Fin (m + n) := ⟨m + c.val, by omega⟩
    (p d r').1.val = m ∧ (p d r').2.val = m + n - 1 ∧
    (p d c').1.val = m - 1 ∧ (p d c').2.val = 0 ∧
    (∀ i : Fin (m + n), i.val < m → i ≠ r' → (p d i).1.val < m - 1 ∧ (p d i).2.val = n + (p d i).1.val) ∧
    (∀ j : Fin (m + n), m ≤ j.val → j ≠ c' →
      1 ≤ (p d j).2.val ∧ (p d j).2.val < n ∧ (p d j).1.val = m + (p d j).2.val) := by
  intro d r' c'
  have hx_inj := (hp d).1
  have hy_inj := (hp d).2.1
  have hrel := (hp d).2.2
  have hLR : ∀ i j : Fin (m + n), i.val < m → m ≤ j.val → (i ≠ r' ∨ j ≠ c') →
      (p d i).1 < (p d j).1 ∧ (p d j).2 < (p d i).2 := by
    intro i j hi hj hne
    refine (hrel i j).mpr ⟨hi, hj, fun e he => ?_⟩
    dsimp only [d] at he; injection he with he; subst he
    intro heq
    have h1 : i = r' := Fin.ext (congrArg Prod.fst heq)
    have h2 : j = c' := Fin.ext (congrArg Prod.snd heq)
    rcases hne with h | h <;> contradiction

  have hx_c'_eq : (p d c').1.val = m - 1 := by
    have hset : Finset.univ.filter (fun u : Fin (m + n) => (p d u).1 < (p d c').1) =
        (Finset.univ.filter (fun u : Fin (m + n) => u.val < m)).erase r' := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · intro hlt
        have hu_ne_c : u ≠ c' := fun heq => by subst heq; exact lt_irrefl _ hlt
        have hu_ne_r : u ≠ r' := fun heq => by subst heq; exact lt_asymm hlt hcase
        refine ⟨hu_ne_r, ?_⟩
        by_contra hum
        have huR : m ≤ u.val := by omega

        have hru := (hLR r' u r.isLt huR (Or.inr hu_ne_c)).1
        exact lt_asymm hlt (lt_trans hcase hru)
      · rintro ⟨hne, hum⟩
        exact (hLR u c' hum (by dsimp only [c']; omega) (Or.inl hne)).1
    have hcard := congrArg Finset.card hset
    rw [card_lt_of_bij_fin hx_inj] at hcard
    have hr_mem : r' ∈ Finset.univ.filter (fun u : Fin (m + n) => u.val < m) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩
    rw [Finset.card_erase_of_mem hr_mem] at hcard
    have hcard_L : (Finset.univ.filter (fun u : Fin (m + n) => u.val < m)).card = m := by
      have : (Finset.univ.filter (fun u : Fin (m + n) => u.val < m)).card = (Finset.univ : Finset (Fin m)).card := by
        apply Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        · intro _ _; exact Finset.mem_univ _
        · intro i1 _ i2 _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
        · intro t _; exact ⟨⟨t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, Fin.ext rfl⟩
      simpa using this
    rw [hcard_L] at hcard; exact hcard
  have hx_r'_eq : (p d r').1.val = m := by
    have hset : Finset.univ.filter (fun u : Fin (m + n) => (p d u).1 < (p d r').1) =
        insert c' ((Finset.univ.filter (fun u : Fin (m + n) => u.val < m)).erase r') := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
      constructor
      · intro hlt
        by_cases huc : u = c'
        · exact Or.inl huc
        · right
          have hur : u ≠ r' := fun heq => by subst heq; exact lt_irrefl _ hlt
          refine ⟨hur, ?_⟩
          by_contra hum
          have huR : m ≤ u.val := by omega
          exact lt_asymm hlt (hLR r' u r.isLt huR (Or.inr huc)).1
      · rintro (rfl | ⟨hne, hum⟩)
        · exact hcase
        · exact lt_trans (hLR u c' hum (by dsimp only [c']; omega) (Or.inl hne)).1 hcase
    have hcard := congrArg Finset.card hset
    rw [card_lt_of_bij_fin hx_inj] at hcard
    have hc_not : c' ∉ (Finset.univ.filter (fun u : Fin (m + n) => u.val < m)).erase r' := by
      rw [Finset.mem_erase, Finset.mem_filter]; dsimp only [c']; omega
    have hr_mem : r' ∈ Finset.univ.filter (fun u : Fin (m + n) => u.val < m) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩
    rw [Finset.card_insert_of_notMem hc_not, Finset.card_erase_of_mem hr_mem] at hcard
    have hcard_L : (Finset.univ.filter (fun u : Fin (m + n) => u.val < m)).card = m := by
      have : (Finset.univ.filter (fun u : Fin (m + n) => u.val < m)).card = (Finset.univ : Finset (Fin m)).card := by
        apply Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        · intro _ _; exact Finset.mem_univ _
        · intro i1 _ i2 _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
        · intro t _; exact ⟨⟨t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, Fin.ext rfl⟩
      simpa using this
    rw [hcard_L] at hcard
    have hm_pos : 0 < m := Nat.zero_lt_of_lt r.isLt
    omega

  have hy_lt_r' : ∀ u : Fin (m + n), u ≠ r' → u ≠ c' → (p d u).2 < (p d r').2 := by
    intro u hur huc
    by_cases hum : u.val < m
    · have hxlt : (p d u).1 < (p d r').1 :=
        lt_trans (hLR u c' hum (by dsimp only [c']; omega) (Or.inl hur)).1 hcase
      by_contra hge
      have hylt : (p d r').2 < (p d u).2 :=
        lt_of_le_of_ne (le_of_not_gt hge) (fun heq => hur (hy_inj heq.symm))
      have := ((hrel u r').mp ⟨hxlt, hylt⟩).2.1; dsimp only [r'] at this; omega
    · exact (hLR r' u r.isLt (by omega) (Or.inr huc)).2
  have hy_c'_lt : ∀ u : Fin (m + n), u ≠ r' → u ≠ c' → (p d c').2 < (p d u).2 := by
    intro u hur huc
    by_cases hum : u.val < m
    · exact (hLR u c' hum (by dsimp only [c']; omega) (Or.inl hur)).2
    · have hxlt : (p d c').1 < (p d u).1 :=
        lt_trans hcase (hLR r' u r.isLt (by omega) (Or.inr huc)).1
      by_contra hge
      have hylt : (p d u).2 < (p d c').2 :=
        lt_of_le_of_ne (le_of_not_gt hge) (fun heq => huc (hy_inj heq))
      have := ((hrel c' u).mp ⟨hxlt, hylt⟩).1; dsimp only [c'] at this; omega
  have hy_c'_lt_r' : (p d c').2 < (p d r').2 := by

    have hex : ∃ u : Fin (m + n), u ≠ r' ∧ u ≠ c' := by
      have hcard : ({r', c'} : Finset (Fin (m + n))).card ≤ 2 := Finset.card_le_two
      have hne : (Finset.univ \ ({r', c'} : Finset (Fin (m + n)))).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : (Finset.univ : Finset (Fin (m + n))) ⊆ {r', c'} := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := Finset.card_le_card hsub
        simp only [Finset.card_univ, Fintype.card_fin] at this
        omega
      obtain ⟨u, hu⟩ := hne
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hu
      exact ⟨u, by tauto, by tauto⟩
    rcases hex with ⟨u, hur, huc⟩
    exact lt_trans (hy_c'_lt u hur huc) (hy_lt_r' u hur huc)
  have hy_c'_eq : (p d c').2.val = 0 := by
    have hemp : Finset.univ.filter (fun u : Fin (m + n) => (p d u).2 < (p d c').2) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
      rw [Finset.mem_filter] at hu
      by_cases hur : u = r'
      · subst hur; exact lt_asymm hu.2 hy_c'_lt_r'
      · by_cases huc : u = c'
        · subst huc; exact lt_irrefl _ hu.2
        · exact lt_asymm hu.2 (hy_c'_lt u hur huc)
    have hcard := congrArg Finset.card hemp
    rw [card_lt_of_bij_fin hy_inj, Finset.card_empty] at hcard; exact hcard
  have hy_r'_eq : (p d r').2.val = m + n - 1 := by
    have hemp : Finset.univ.filter (fun u : Fin (m + n) => (p d r').2 < (p d u).2) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
      rw [Finset.mem_filter] at hu
      by_cases hur : u = r'
      · subst hur; exact lt_irrefl _ hu.2
      · by_cases huc : u = c'
        · subst huc; exact lt_asymm hu.2 hy_c'_lt_r'
        · exact lt_asymm hu.2 (hy_lt_r' u hur huc)
    have hcard := congrArg Finset.card hemp
    rw [card_gt_of_bij_fin hy_inj, Finset.card_empty] at hcard
    have := (p d r').2.isLt; omega
  refine ⟨hx_r'_eq, hy_r'_eq, hx_c'_eq, hy_c'_eq, ?_, ?_⟩
  · intro i hi hne
    have hxi : (p d i).1.val < m - 1 := by
      have := (hLR i c' hi (by dsimp only [c']; omega) (Or.inl hne)).1
      exact lt_of_lt_of_eq this hx_c'_eq
    refine ⟨hxi, ?_⟩
    have heq_set : Finset.univ.filter (fun u : Fin (m + n) => (p d u).2 < (p d i).2) =
        Finset.univ.filter (fun u : Fin (m + n) => m ≤ u.val) ∪
        Finset.univ.filter (fun u : Fin (m + n) => (p d u).1 < (p d i).1) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases hum : u.val < m
      · have hnotR : ¬ m ≤ u.val := by omega
        simp only [hnotR, false_or]
        by_cases hur : u = r'
        · subst hur
          have h1 : ¬ (p d r').2 < (p d i).2 := not_lt.mpr (le_of_lt (hy_lt_r' i hne (by intro h; have := congrArg Fin.val h; dsimp only [c'] at this; omega)))
          have h2 : ¬ (p d r').1 < (p d i).1 := by
            have : (p d i).1.val < (p d r').1.val := by omega
            exact not_lt.mpr (le_of_lt this)
          simp [h1, h2]
        · constructor
          · intro hylt
            by_contra hxge
            have hxgt : (p d i).1 < (p d u).1 :=
              lt_of_le_of_ne (le_of_not_gt hxge) (fun heq => by
                have := hx_inj heq; subst this; exact lt_irrefl _ hylt)
            have := ((hrel i u).mp ⟨hxgt, hylt⟩).2.1; omega
          · intro hxlt
            by_contra hyge
            have hygt : (p d i).2 < (p d u).2 :=
              lt_of_le_of_ne (le_of_not_gt hyge) (fun heq => by
                have := hy_inj heq; subst this; exact lt_irrefl _ hxlt)
            have := ((hrel u i).mp ⟨hxlt, hygt⟩).2.1; omega
      · have huR : m ≤ u.val := by omega
        simp only [huR, true_or, iff_true]
        exact (hLR i u hi huR (Or.inl hne)).2
    have hdisj : Disjoint (Finset.univ.filter (fun u : Fin (m + n) => m ≤ u.val))
        (Finset.univ.filter (fun u : Fin (m + n) => (p d u).1 < (p d i).1)) := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      rw [Finset.mem_filter] at hu1 hu2
      have := (hLR i u hi hu1.2 (Or.inl hne)).1; exact lt_asymm hu2.2 this
    have hcard_R : (Finset.univ.filter (fun u : Fin (m + n) => m ≤ u.val)).card = n := by
      have : (Finset.univ.filter (fun u : Fin (m + n) => m ≤ u.val)).card = (Finset.univ : Finset (Fin n)).card := by
        apply Finset.card_bij (fun j hj => ⟨j.val - m, by rw [Finset.mem_filter] at hj; omega⟩)
        · intro _ _; exact Finset.mem_univ _
        · intro j1 hj1 j2 hj2 heq
          rw [Finset.mem_filter] at hj1 hj2
          have := congrArg Fin.val heq; dsimp only at this; exact Fin.ext (by omega)
        · intro t _; exact ⟨⟨m + t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, Fin.ext (by simp)⟩
      simpa using this
    have hcard := congrArg Finset.card heq_set
    rw [Finset.card_union_of_disjoint hdisj, card_lt_of_bij_fin hy_inj, card_lt_of_bij_fin hx_inj, hcard_R] at hcard
    exact hcard
  · intro j hj hne
    have hj_ne_r : j ≠ r' := by intro h; rw [h] at hj; dsimp only [r'] at hj; omega
    have hyj_pos : 1 ≤ (p d j).2.val := by
      have := hy_c'_lt j hj_ne_r hne
      have : 0 < (p d j).2.val := by rw [← hy_c'_eq]; exact this
      omega
    have hyj_lt : (p d j).2.val < n := by
      have hsub : Finset.univ.filter (fun i : Fin (m + n) => i.val < m) ⊆
          Finset.univ.filter (fun i : Fin (m + n) => (p d j).2 < (p d i).2) := by
        intro i hi; rw [Finset.mem_filter] at hi ⊢
        exact ⟨Finset.mem_univ _, (hLR i j hi.2 hj (Or.inr hne)).2⟩
      have hcard_L : (Finset.univ.filter (fun i : Fin (m + n) => i.val < m)).card = m := by
        have : (Finset.univ.filter (fun i : Fin (m + n) => i.val < m)).card = (Finset.univ : Finset (Fin m)).card := by
          apply Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
          · intro _ _; exact Finset.mem_univ _
          · intro i1 _ i2 _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
          · intro t _; exact ⟨⟨t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, Fin.ext rfl⟩
        simpa using this
      have hle := Finset.card_le_card hsub
      rw [hcard_L, card_gt_of_bij_fin hy_inj] at hle; omega
    refine ⟨hyj_pos, hyj_lt, ?_⟩
    have heq_set : Finset.univ.filter (fun u : Fin (m + n) => (p d u).1 < (p d j).1) =
        Finset.univ.filter (fun u : Fin (m + n) => u.val < m) ∪
        Finset.univ.filter (fun u : Fin (m + n) => (p d u).2 < (p d j).2) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases hum : u.val < m
      · simp only [hum, true_or, iff_true]; exact (hLR u j hum hj (Or.inr hne)).1
      · simp only [hum, false_or]
        by_cases huc : u = c'
        · subst huc
          have h1 : (p d c').1 < (p d j).1 := lt_trans hcase (hLR r' j r.isLt hj (Or.inr hne)).1
          have h2 : (p d c').2 < (p d j).2 := hy_c'_lt j hj_ne_r hne
          simp [h1, h2]
        · constructor
          · intro hxlt
            by_contra hyge
            have hygt : (p d j).2 < (p d u).2 :=
              lt_of_le_of_ne (le_of_not_gt hyge) (fun heq => by
                have := hy_inj heq; subst this; exact lt_irrefl _ hxlt)
            have := ((hrel u j).mp ⟨hxlt, hygt⟩).1; omega
          · intro hylt
            by_contra hxge
            have hxgt : (p d j).1 < (p d u).1 :=
              lt_of_le_of_ne (le_of_not_gt hxge) (fun heq => by
                have := hx_inj heq; subst this; exact lt_irrefl _ hylt)
            have := ((hrel j u).mp ⟨hxgt, hylt⟩).1; omega
    have hdisj : Disjoint (Finset.univ.filter (fun u : Fin (m + n) => u.val < m))
        (Finset.univ.filter (fun u : Fin (m + n) => (p d u).2 < (p d j).2)) := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      rw [Finset.mem_filter] at hu1 hu2
      have := (hLR u j hu1.2 hj (Or.inr hne)).2; exact lt_asymm hu2.2 this
    have hcard_L : (Finset.univ.filter (fun u : Fin (m + n) => u.val < m)).card = m := by
      have : (Finset.univ.filter (fun u : Fin (m + n) => u.val < m)).card = (Finset.univ : Finset (Fin m)).card := by
        apply Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        · intro _ _; exact Finset.mem_univ _
        · intro i1 _ i2 _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
        · intro t _; exact ⟨⟨t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, Fin.ext rfl⟩
      simpa using this
    have hcard := congrArg Finset.card heq_set
    rw [Finset.card_union_of_disjoint hdisj, card_lt_of_bij_fin hx_inj, card_lt_of_bij_fin hy_inj, hcard_L] at hcard
    exact hcard

private def colorOf (c : ℕ → ℕ → Fin 3) (x y : ℕ) : Fin 3 :=
  Fin.ofNat 3 (x + y) + c x y

private lemma step_colorOf {c : ℕ → ℕ → Fin 3} {x y x' y' : ℕ}
    (hsum : x' + y' = x + y + 1)
    (hdc : c x' y' = c x y ∨ c x' y' = c x y + 1) :
    step (colorOf c x y) (colorOf c x' y') =
      if c x' y' = c x y then 1 else -1 := by
  dsimp only [colorOf]
  have hof : Fin.ofNat 3 (x' + y') = Fin.ofNat 3 (x + y) + 1 := by
    rw [hsum]; apply Fin.ext; simp [Fin.val_add]
  rw [hof]
  rcases hdc with h | h
  · rw [h, if_pos rfl]
    have : Fin.ofNat 3 (x + y) + 1 + c x y = (Fin.ofNat 3 (x + y) + c x y) + 1 := add_right_comm _ _ _
    rw [this]; exact step_add_one _
  · rw [h]
    have hne : c x y + 1 ≠ c x y := by generalize c x y = u; fin_cases u <;> decide
    rw [if_neg hne]
    have : Fin.ofNat 3 (x + y) + 1 + (c x y + 1) = (Fin.ofNat 3 (x + y) + c x y) + 2 := by
      generalize Fin.ofNat 3 (x + y) = a; generalize c x y = u
      fin_cases a <;> fin_cases u <;> rfl
    rw [this]; exact step_add_two _

private lemma ne_colorOf {c : ℕ → ℕ → Fin 3} {x y x' y' : ℕ}
    (hsum : x' + y' = x + y + 1)
    (hdc : c x' y' = c x y ∨ c x' y' = c x y + 1) :
    colorOf c x y ≠ colorOf c x' y' := by
  dsimp only [colorOf]
  have hof : Fin.ofNat 3 (x' + y') = Fin.ofNat 3 (x + y) + 1 := by
    rw [hsum]; apply Fin.ext; simp [Fin.val_add]
  rw [hof]
  rcases hdc with h | h <;> rw [h] <;>
    (generalize Fin.ofNat 3 (x + y) = a; generalize c x y = u; fin_cases a <;> fin_cases u <;> decide)

private lemma step_colorOf_ofNat {g : ℕ → ℕ → ℕ} {x y x' y' : ℕ}
    (hsum : x' + y' = x + y + 1)
    (hstep : g x' y' = g x y ∨ g x' y' = g x y + 1) :
    step (colorOf (fun u v => Fin.ofNat 3 (g u v)) x y)
         (colorOf (fun u v => Fin.ofNat 3 (g u v)) x' y') =
      1 - 2 * ((g x' y' : ℤ) - (g x y : ℤ)) := by
  have hdc : Fin.ofNat 3 (g x' y') = Fin.ofNat 3 (g x y) ∨
      Fin.ofNat 3 (g x' y') = Fin.ofNat 3 (g x y) + 1 := by
    rcases hstep with h | h
    · left; rw [h]
    · right; rw [h]; apply Fin.ext; simp [Fin.val_add]
  rw [step_colorOf hsum hdc]
  rcases hstep with h | h
  · rw [h, if_pos rfl]; omega
  · have hne : Fin.ofNat 3 (g x' y') ≠ Fin.ofNat 3 (g x y) := by
      rw [h]; intro heq; have := congrArg Fin.val heq; simp at this; omega
    rw [if_neg hne, h]; push_cast; ring

private lemma hx_of_step {c : ℕ → ℕ → Fin 3} {g : ℕ → ℕ → ℕ} {l x0 y0 : ℕ}
    (hc : ∀ t ≤ l, c (x0 + t) y0 = Fin.ofNat 3 (g (x0 + t) y0))
    (hstep : ∀ t < l, g (x0 + t + 1) y0 = g (x0 + t) y0 ∨ g (x0 + t + 1) y0 = g (x0 + t) y0 + 1) :
    hx l (colorOf c) x0 y0 = (l : ℤ) - 2 * ((g (x0 + l) y0 : ℤ) - (g x0 y0 : ℤ)) := by
  dsimp only [hx]
  have hterm : ∀ t ∈ Finset.range l,
      step (colorOf c (x0 + t) y0) (colorOf c (x0 + t + 1) y0) =
      1 - 2 * ((g (x0 + (t + 1)) y0 : ℤ) - (g (x0 + t) y0 : ℤ)) := by
    intro t ht; rw [Finset.mem_range] at ht
    have hassoc : x0 + t + 1 = x0 + (t + 1) := by omega
    have hc1 : colorOf c (x0 + t) y0 = colorOf (fun u v => Fin.ofNat 3 (g u v)) (x0 + t) y0 := by
      dsimp only [colorOf]; rw [hc t (by omega)]
    have hc2 : colorOf c (x0 + t + 1) y0 = colorOf (fun u v => Fin.ofNat 3 (g u v)) (x0 + t + 1) y0 := by
      dsimp only [colorOf]; rw [hassoc, hc (t + 1) (by omega)]
    rw [hc1, hc2, step_colorOf_ofNat (by omega) (hstep t ht), hassoc]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_range_sub (fun t => (g (x0 + t) y0 : ℤ)) l]
  simp

private lemma vy_of_step {c : ℕ → ℕ → Fin 3} {g : ℕ → ℕ → ℕ} {l x0 y0 : ℕ}
    (hc : ∀ t ≤ l, c x0 (y0 + t) = Fin.ofNat 3 (g x0 (y0 + t)))
    (hstep : ∀ t < l, g x0 (y0 + t + 1) = g x0 (y0 + t) ∨ g x0 (y0 + t + 1) = g x0 (y0 + t) + 1) :
    vy l (colorOf c) x0 y0 = (l : ℤ) - 2 * ((g x0 (y0 + l) : ℤ) - (g x0 y0 : ℤ)) := by
  dsimp only [vy]
  have hterm : ∀ t ∈ Finset.range l,
      step (colorOf c x0 (y0 + t)) (colorOf c x0 (y0 + t + 1)) =
      1 - 2 * ((g x0 (y0 + (t + 1)) : ℤ) - (g x0 (y0 + t) : ℤ)) := by
    intro t ht; rw [Finset.mem_range] at ht
    have hassoc : y0 + t + 1 = y0 + (t + 1) := by omega
    have hc1 : colorOf c x0 (y0 + t) = colorOf (fun u v => Fin.ofNat 3 (g u v)) x0 (y0 + t) := by
      dsimp only [colorOf]; rw [hc t (by omega)]
    have hc2 : colorOf c x0 (y0 + t + 1) = colorOf (fun u v => Fin.ofNat 3 (g u v)) x0 (y0 + t + 1) := by
      dsimp only [colorOf]; rw [hassoc, hc (t + 1) (by omega)]
    rw [hc1, hc2, step_colorOf_ofNat (by omega) (hstep t ht), hassoc]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_range_sub (fun t => (g x0 (y0 + t) : ℤ)) l]
  simp

private lemma hx_zero {c : ℕ → ℕ → Fin 3} {l x0 y0 : ℕ}
    (hc : ∀ t ≤ l, c (x0 + t) y0 = 0) : hx l (colorOf c) x0 y0 = (l : ℤ) := by
  have h := hx_of_step (g := fun _ _ => 0) (fun t ht => hc t ht) (fun _ _ => Or.inl rfl)
  simpa using h

private lemma vy_zero {c : ℕ → ℕ → Fin 3} {l x0 y0 : ℕ}
    (hc : ∀ t ≤ l, c x0 (y0 + t) = 0) : vy l (colorOf c) x0 y0 = (l : ℤ) := by
  have h := vy_of_step (g := fun _ _ => 0) (fun t ht => hc t ht) (fun _ _ => Or.inl rfl)
  simpa using h

private lemma mcshane_ext {B : Finset (ℕ × ℕ)} (hBne : B.Nonempty) (g0 : ℕ × ℕ → ℕ)
    (hlip : ∀ p1 ∈ B, ∀ p2 ∈ B, g0 p2 ≤ g0 p1 + (p2.1 - p1.1) + (p2.2 - p1.2)) :
    ∃ g : ℕ → ℕ → ℕ,
      (∀ p ∈ B, g p.1 p.2 = g0 p) ∧
      (∀ x y, g (x + 1) y = g x y ∨ g (x + 1) y = g x y + 1) ∧
      (∀ x y, g x (y + 1) = g x y ∨ g x (y + 1) = g x y + 1) := by
  let g : ℕ → ℕ → ℕ := fun x y =>
    (B.image (fun p => g0 p + (x - p.1) + (y - p.2))).min' (hBne.image _)
  have hg_le : ∀ x y, ∀ p ∈ B, g x y ≤ g0 p + (x - p.1) + (y - p.2) := by
    intro x y p hp
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  have hg_att : ∀ x y, ∃ p ∈ B, g x y = g0 p + (x - p.1) + (y - p.2) := by
    intro x y
    have hmem := Finset.min'_mem (B.image (fun p => g0 p + (x - p.1) + (y - p.2))) (hBne.image _)
    rcases Finset.mem_image.mp hmem with ⟨p, hp, heq⟩
    exact ⟨p, hp, heq.symm⟩
  refine ⟨g, ?_, ?_, ?_⟩
  · intro p hp
    apply le_antisymm
    · have := hg_le p.1 p.2 p hp; omega
    · obtain ⟨q, hq, heq⟩ := hg_att p.1 p.2
      rw [heq]; exact hlip q hq p hp
  · intro x y
    have h1 : g x y ≤ g (x + 1) y := by
      obtain ⟨p, hp, heq⟩ := hg_att (x + 1) y
      have := hg_le x y p hp; omega
    have h2 : g (x + 1) y ≤ g x y + 1 := by
      obtain ⟨p, hp, heq⟩ := hg_att x y
      have := hg_le (x + 1) y p hp; omega
    omega
  · intro x y
    have h1 : g x y ≤ g x (y + 1) := by
      obtain ⟨p, hp, heq⟩ := hg_att x (y + 1)
      have := hg_le x y p hp; omega
    have h2 : g x (y + 1) ≤ g x y + 1 := by
      obtain ⟨p, hp, heq⟩ := hg_att x y
      have := hg_le x (y + 1) p hp; omega
    omega

private def canXL (m : ℕ) (shifted : Bool) (i : Fin m) : ℕ :=
  if shifted ∧ i.val = m - 1 then m else i.val

private def canXR (m n : ℕ) (shifted : Bool) (j : Fin n) : ℕ :=
  if shifted ∧ j.val = 0 then m - 1 else m + j.val

private lemma canXL_mono {m : ℕ} (shifted : Bool) {i1 i2 : Fin m} (hlt : i1.val < i2.val) :
    canXL m shifted i1 < canXL m shifted i2 := by
  dsimp only [canXL]; split_ifs <;> omega

private lemma canXL_le_mono {m : ℕ} (shifted : Bool) {i1 i2 : Fin m} (hle : i1.val ≤ i2.val) :
    canXL m shifted i1 ≤ canXL m shifted i2 := by
  cases shifted <;> simp only [canXL, Bool.false_eq_true, false_and, true_and, ↓reduceIte] <;> (try split_ifs) <;> omega

private lemma canXR_mono {m n : ℕ} (shifted : Bool) {j1 j2 : Fin n} (hlt : j1.val < j2.val) :
    canXR m n shifted j1 < canXR m n shifted j2 := by
  dsimp only [canXR]; split_ifs <;> omega

private lemma canXR_le_mono {m n : ℕ} (shifted : Bool) {j1 j2 : Fin n} (hle : j1.val ≤ j2.val) :
    canXR m n shifted j1 ≤ canXR m n shifted j2 := by
  cases shifted <;> simp only [canXR, Bool.false_eq_true, false_and, true_and, ↓reduceIte] <;> (try split_ifs) <;> omega

private lemma canXL_lt_s {m n : ℕ} (hn : 0 < n) (shifted : Bool) (i : Fin m) :
    canXL m shifted i < m + n := by
  dsimp only [canXL]; split_ifs <;> omega

private lemma canXR_lt_s {m n : ℕ} (hm : 0 < m) (shifted : Bool) (j : Fin n) :
    canXR m n shifted j < m + n := by
  dsimp only [canXR]; split_ifs <;> omega

private lemma canXL_ge {m : ℕ} (shifted : Bool) (i : Fin m) : i.val ≤ canXL m shifted i := by
  dsimp only [canXL]; split_ifs <;> omega

private lemma canXR_le {m n : ℕ} (shifted : Bool) (j : Fin n) : canXR m n shifted j ≤ m + j.val := by
  dsimp only [canXR]; split_ifs <;> omega

private def canYTop (m n b l : ℕ) (hm : 0 < m) (shifted : Bool) (x : ℕ) : ℕ :=
  let pitch := b + l
  let D := (m + n) * pitch + b
  if (canXL m shifted ⟨m - 1, by omega⟩ + 1) * pitch ≤ x then D
  else
    max (n * pitch + b)
      (Finset.univ.sup (fun i : Fin m =>
        if (canXL m shifted i + 1) * pitch ≤ x then (n + i.val + 1) * pitch
        else if canXL m shifted i * pitch + b ≤ x then (n + i.val) * pitch + b
        else 0))

private def canYBot (m n b l : ℕ) (shifted : Bool) (x : ℕ) : ℕ :=
  let pitch := b + l
  Finset.univ.sup (fun j : Fin n =>
    if canXR m n shifted j * pitch + b < x then (j.val + 1) * pitch else 0)

private lemma canYTop_mono {m n b l : ℕ} (hm : 0 < m) (shifted : Bool) {x1 x2 : ℕ} (hle : x1 ≤ x2) :
    canYTop m n b l hm shifted x1 ≤ canYTop m n b l hm shifted x2 := by
  dsimp only [canYTop]
  by_cases h2 : (canXL m shifted ⟨m - 1, by omega⟩ + 1) * (b + l) ≤ x2
  · rw [if_pos h2]
    by_cases h1 : (canXL m shifted ⟨m - 1, by omega⟩ + 1) * (b + l) ≤ x1
    · rw [if_pos h1]
    · rw [if_neg h1]
      apply max_le
      · have : n * (b + l) ≤ (m + n) * (b + l) := Nat.mul_le_mul_right _ (by omega); omega
      · rw [Finset.sup_le_iff]; intro i _; split_ifs
        · have : (n + i.val + 1) * (b + l) ≤ (m + n) * (b + l) := Nat.mul_le_mul_right _ (by omega); omega
        · have : (n + i.val) * (b + l) ≤ (m + n) * (b + l) := Nat.mul_le_mul_right _ (by omega); omega
        · exact Nat.zero_le _
  · have h1 : ¬ (canXL m shifted ⟨m - 1, by omega⟩ + 1) * (b + l) ≤ x1 := fun h => h2 (le_trans h hle)
    rw [if_neg h1, if_neg h2]
    apply max_le_max (le_refl _)
    apply Finset.sup_mono_fun; intro i _; split_ifs <;> try omega
    rw [Nat.succ_mul]; omega

private lemma canYBot_mono {m n b l : ℕ} (shifted : Bool) {x1 x2 : ℕ} (hle : x1 ≤ x2) :
    canYBot m n b l shifted x1 ≤ canYBot m n b l shifted x2 := by
  dsimp only [canYBot]; apply Finset.sup_mono_fun; intro j _; split_ifs <;> omega

private lemma canYTop_ge {m n b l : ℕ} (hm : 0 < m) (shifted : Bool) (x : ℕ) :
    n * (b + l) + b ≤ canYTop m n b l hm shifted x := by
  dsimp only [canYTop]; split_ifs
  · have : n * (b + l) ≤ (m + n) * (b + l) := Nat.mul_le_mul_right _ (by omega); omega
  · exact le_max_left _ _

private lemma canYTop_le_D {m n b l : ℕ} (hm : 0 < m) (shifted : Bool) (x : ℕ) :
    canYTop m n b l hm shifted x ≤ (m + n) * (b + l) + b := by
  dsimp only [canYTop]; split_ifs
  · exact le_refl _
  · apply max_le
    · have : n * (b + l) ≤ (m + n) * (b + l) := Nat.mul_le_mul_right _ (by omega); omega
    · rw [Finset.sup_le_iff]; intro i _; split_ifs
      · have : (n + i.val + 1) * (b + l) ≤ (m + n) * (b + l) := Nat.mul_le_mul_right _ (by omega); omega
      · have : (n + i.val) * (b + l) ≤ (m + n) * (b + l) := Nat.mul_le_mul_right _ (by omega); omega
      · exact Nat.zero_le _

private lemma canYBot_le {m n b l : ℕ} (shifted : Bool) (x : ℕ) :
    canYBot m n b l shifted x ≤ n * (b + l) := by
  dsimp only [canYBot]; rw [Finset.sup_le_iff]; intro j _; split_ifs
  · exact Nat.mul_le_mul_right _ j.isLt
  · exact Nat.zero_le _

private lemma canYTop_eq_D {m n b l : ℕ} (hm : 0 < m) (shifted : Bool) {x : ℕ}
    (hx : (canXL m shifted ⟨m - 1, by omega⟩ + 1) * (b + l) ≤ x) :
    canYTop m n b l hm shifted x = (m + n) * (b + l) + b := by
  dsimp only [canYTop]; rw [if_pos hx]

private lemma canYTop_eq_zero {m n b l : ℕ} (hm : 0 < m) (hl : 1 ≤ l) (shifted : Bool) {x : ℕ}
    (hx : x < canXL m shifted ⟨0, hm⟩ * (b + l) + b) :
    canYTop m n b l hm shifted x = n * (b + l) + b := by
  have hlast : ¬ (canXL m shifted ⟨m - 1, by omega⟩ + 1) * (b + l) ≤ x := by
    have hle := canXL_le_mono shifted (i1 := (⟨0, hm⟩ : Fin m)) (i2 := ⟨m - 1, by omega⟩) (by simp)
    have h1 : canXL m shifted ⟨0, hm⟩ * (b + l) ≤ canXL m shifted ⟨m - 1, by omega⟩ * (b + l) := Nat.mul_le_mul_right _ hle
    have h2 : canXL m shifted ⟨m - 1, by omega⟩ * (b + l) + b < (canXL m shifted ⟨m - 1, by omega⟩ + 1) * (b + l) := by rw [Nat.succ_mul]; omega
    omega
  dsimp only [canYTop]; rw [if_neg hlast]
  have hzero : Finset.univ.sup (fun i : Fin m =>
      if (canXL m shifted i + 1) * (b + l) ≤ x then (n + i.val + 1) * (b + l)
      else if canXL m shifted i * (b + l) + b ≤ x then (n + i.val) * (b + l) + b else 0) = 0 := by
    apply Nat.eq_zero_of_le_zero; rw [Finset.sup_le_iff]; intro i _
    have hle := canXL_le_mono shifted (i1 := (⟨0, hm⟩ : Fin m)) (i2 := i) (Nat.zero_le _)
    have h1 : canXL m shifted ⟨0, hm⟩ * (b + l) ≤ canXL m shifted i * (b + l) := Nat.mul_le_mul_right _ hle
    have h2 : canXL m shifted i * (b + l) + b < (canXL m shifted i + 1) * (b + l) := by rw [Nat.succ_mul]; omega
    rw [if_neg (by omega), if_neg (by omega)]
  rw [hzero]; simp

private lemma canYTop_eq_box {m n b l : ℕ} (hm : 0 < m) (hl : 1 ≤ l) (shifted : Bool) (i : Fin m) {x : ℕ}
    (hx1 : canXL m shifted i * (b + l) + b ≤ x) (hx2 : x < (canXL m shifted i + 1) * (b + l)) :
    canYTop m n b l hm shifted x = (n + i.val) * (b + l) + b := by
  have hlast : ¬ (canXL m shifted ⟨m - 1, by omega⟩ + 1) * (b + l) ≤ x := by
    have hle := canXL_le_mono shifted (i1 := i) (i2 := ⟨m - 1, by omega⟩) (by dsimp only; omega)
    have := Nat.mul_le_mul_right (b + l) (show canXL m shifted i + 1 ≤ canXL m shifted ⟨m - 1, by omega⟩ + 1 by omega)
    omega
  dsimp only [canYTop]; rw [if_neg hlast]
  have hsup : Finset.univ.sup (fun u : Fin m =>
      if (canXL m shifted u + 1) * (b + l) ≤ x then (n + u.val + 1) * (b + l)
      else if canXL m shifted u * (b + l) + b ≤ x then (n + u.val) * (b + l) + b else 0) =
      (n + i.val) * (b + l) + b := by
    apply le_antisymm
    · rw [Finset.sup_le_iff]; intro u _
      by_cases h1 : (canXL m shifted u + 1) * (b + l) ≤ x
      · rw [if_pos h1]
        have hlt : u.val < i.val := by
          by_contra hge
          have := Nat.mul_le_mul_right (b + l) (show canXL m shifted i + 1 ≤ canXL m shifted u + 1 by
            have := canXL_le_mono shifted (i1 := i) (i2 := u) (by omega); omega)
          omega
        have := Nat.mul_le_mul_right (b + l) (show n + u.val + 1 ≤ n + i.val by omega); omega
      · rw [if_neg h1]
        by_cases h2 : canXL m shifted u * (b + l) + b ≤ x
        · rw [if_pos h2]
          have hle : u.val ≤ i.val := by
            by_contra hgt
            have := canXL_mono shifted (i1 := i) (i2 := u) (by omega)
            have := Nat.mul_le_mul_right (b + l) (show canXL m shifted i + 1 ≤ canXL m shifted u by omega)
            omega
          have := Nat.mul_le_mul_right (b + l) (show n + u.val ≤ n + i.val by omega); omega
        · rw [if_neg h2]; exact Nat.zero_le _
    · have hmem := Finset.le_sup (f := fun u : Fin m =>
        if (canXL m shifted u + 1) * (b + l) ≤ x then (n + u.val + 1) * (b + l)
        else if canXL m shifted u * (b + l) + b ≤ x then (n + u.val) * (b + l) + b else 0) (Finset.mem_univ i)
      rw [if_neg (by omega), if_pos hx1] at hmem; exact hmem
  rw [hsup]
  have : n * (b + l) ≤ (n + i.val) * (b + l) := Nat.mul_le_mul_right _ (by omega)
  omega

private lemma canYTop_eq_gap {m n b l : ℕ} (hm : 0 < m) (hl : 1 ≤ l) (shifted : Bool) (i : Fin m)
    (hi1 : i.val + 1 < m) {x : ℕ}
    (hx1 : (canXL m shifted i + 1) * (b + l) ≤ x)
    (hx2 : x < canXL m shifted ⟨i.val + 1, hi1⟩ * (b + l) + b) :
    canYTop m n b l hm shifted x = (n + i.val + 1) * (b + l) := by
  have hlast : ¬ (canXL m shifted ⟨m - 1, by omega⟩ + 1) * (b + l) ≤ x := by
    have hle := canXL_le_mono shifted (i1 := ⟨i.val + 1, hi1⟩) (i2 := ⟨m - 1, by omega⟩) (by dsimp only; omega)
    have h1 := Nat.mul_le_mul_right (b + l) hle
    have h2 : canXL m shifted ⟨m - 1, by omega⟩ * (b + l) + b < (canXL m shifted ⟨m - 1, by omega⟩ + 1) * (b + l) := by rw [Nat.succ_mul]; omega
    omega
  dsimp only [canYTop]; rw [if_neg hlast]
  have hsup : Finset.univ.sup (fun u : Fin m =>
      if (canXL m shifted u + 1) * (b + l) ≤ x then (n + u.val + 1) * (b + l)
      else if canXL m shifted u * (b + l) + b ≤ x then (n + u.val) * (b + l) + b else 0) =
      (n + i.val + 1) * (b + l) := by
    apply le_antisymm
    · rw [Finset.sup_le_iff]; intro u _
      by_cases h1 : (canXL m shifted u + 1) * (b + l) ≤ x
      · rw [if_pos h1]
        have hle : u.val ≤ i.val := by
          by_contra hgt
          have hle' := canXL_le_mono shifted (i1 := ⟨i.val + 1, hi1⟩) (i2 := u) (by dsimp only; omega)
          have := Nat.mul_le_mul_right (b + l) hle'
          have : canXL m shifted u * (b + l) + b < (canXL m shifted u + 1) * (b + l) := by rw [Nat.succ_mul]; omega
          omega
        exact Nat.mul_le_mul_right (b + l) (by omega)
      · rw [if_neg h1]
        by_cases h2 : canXL m shifted u * (b + l) + b ≤ x
        · rw [if_pos h2]
          have hle : u.val ≤ i.val := by
            by_contra hgt
            have hle' := canXL_le_mono shifted (i1 := ⟨i.val + 1, hi1⟩) (i2 := u) (by dsimp only; omega)
            have := Nat.mul_le_mul_right (b + l) hle'; omega
          have h1' := Nat.mul_le_mul_right (b + l) (show n + u.val ≤ n + i.val by omega)
          have h2' : (n + i.val) * (b + l) + b ≤ (n + i.val + 1) * (b + l) := by rw [Nat.succ_mul]; omega
          omega
        · rw [if_neg h2]; exact Nat.zero_le _
    · have hmem := Finset.le_sup (f := fun u : Fin m =>
        if (canXL m shifted u + 1) * (b + l) ≤ x then (n + u.val + 1) * (b + l)
        else if canXL m shifted u * (b + l) + b ≤ x then (n + u.val) * (b + l) + b else 0) (Finset.mem_univ i)
      rw [if_pos hx1] at hmem; exact hmem
  rw [hsup]
  have h1' : n * (b + l) ≤ (n + i.val) * (b + l) := Nat.mul_le_mul_right _ (by omega)
  have h2' : (n + i.val) * (b + l) + b ≤ (n + i.val + 1) * (b + l) := by rw [Nat.succ_mul]; omega
  omega

private lemma canYTop_eval {m n b l : ℕ} (hm : 0 < m) (hl : 1 ≤ l) (shifted : Bool) (x : ℕ) :
    ((canXL m shifted ⟨m - 1, by omega⟩ + 1) * (b + l) ≤ x ∧ canYTop m n b l hm shifted x = (m + n) * (b + l) + b) ∨
    (∃ i : Fin m, canXL m shifted i * (b + l) + b ≤ x ∧ x < (canXL m shifted i + 1) * (b + l) ∧
      canYTop m n b l hm shifted x = (n + i.val) * (b + l) + b) ∨
    (x < canXL m shifted ⟨0, hm⟩ * (b + l) + b ∧ canYTop m n b l hm shifted x = n * (b + l) + b) ∨
    (∃ i : Fin m, ∃ hi1 : i.val + 1 < m, (canXL m shifted i + 1) * (b + l) ≤ x ∧
      x < canXL m shifted ⟨i.val + 1, hi1⟩ * (b + l) + b ∧
      canYTop m n b l hm shifted x = (n + i.val + 1) * (b + l)) := by
  by_cases hlast : (canXL m shifted ⟨m - 1, by omega⟩ + 1) * (b + l) ≤ x
  · exact Or.inl ⟨hlast, canYTop_eq_D hm shifted hlast⟩
  · by_cases h0 : x < canXL m shifted ⟨0, hm⟩ * (b + l) + b
    · exact Or.inr (Or.inr (Or.inl ⟨h0, canYTop_eq_zero hm hl shifted h0⟩))
    · let Sx := Finset.univ.filter (fun i : Fin m => canXL m shifted i * (b + l) + b ≤ x)
      have hSxne : Sx.Nonempty := ⟨⟨0, hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
      let imax := Sx.max' hSxne
      have himax_mem : canXL m shifted imax * (b + l) + b ≤ x := (Finset.mem_filter.mp (Finset.max'_mem Sx hSxne)).2
      have himax_ge : ∀ i : Fin m, canXL m shifted i * (b + l) + b ≤ x → i.val ≤ imax.val :=
        fun i hi => Finset.le_max' Sx i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      by_cases hin : x < (canXL m shifted imax + 1) * (b + l)
      · exact Or.inr (Or.inl ⟨imax, himax_mem, hin, canYTop_eq_box hm hl shifted imax himax_mem hin⟩)
      · have hi1 : imax.val + 1 < m := by
          by_contra hge
          have heq : imax = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [heq] at hin; exact hlast (by omega)
        have hnext : x < canXL m shifted ⟨imax.val + 1, hi1⟩ * (b + l) + b := by
          by_contra hle; have := himax_ge ⟨imax.val + 1, hi1⟩ (by omega); dsimp only at this; omega
        exact Or.inr (Or.inr (Or.inr ⟨imax, hi1, by omega, hnext, canYTop_eq_gap hm hl shifted imax hi1 (by omega) hnext⟩))

private lemma canYBot_eq_zero {m n b l : ℕ} (hn : 0 < n) (shifted : Bool) {x : ℕ}
    (hx : x ≤ canXR m n shifted ⟨0, hn⟩ * (b + l) + b) :
    canYBot m n b l shifted x = 0 := by
  dsimp only [canYBot]; apply Nat.eq_zero_of_le_zero; rw [Finset.sup_le_iff]; intro j _
  have hle := canXR_le_mono (m := m) shifted (j1 := (⟨0, hn⟩ : Fin n)) (j2 := j) (Nat.zero_le _)
  have := Nat.mul_le_mul_right (b + l) hle; rw [if_neg (by omega)]

private lemma canYBot_eq_last {m n b l : ℕ} (hn : 0 < n) (shifted : Bool) {x : ℕ}
    (hx : canXR m n shifted ⟨n - 1, by omega⟩ * (b + l) + b < x) :
    canYBot m n b l shifted x = n * (b + l) := by
  apply le_antisymm (canYBot_le shifted x)
  dsimp only [canYBot]
  have hmem := Finset.le_sup (f := fun j : Fin n => if canXR m n shifted j * (b + l) + b < x then (j.val + 1) * (b + l) else 0)
    (Finset.mem_univ ⟨n - 1, by omega⟩)
  rw [if_pos hx] at hmem
  have : n - 1 + 1 = n := by omega
  dsimp only at hmem; rw [this] at hmem; exact hmem

private lemma canYBot_eq_gap {m n b l : ℕ} (shifted : Bool) (j : Fin n) (hj1 : j.val + 1 < n) {x : ℕ}
    (hx1 : canXR m n shifted j * (b + l) + b < x)
    (hx2 : x ≤ canXR m n shifted ⟨j.val + 1, hj1⟩ * (b + l) + b) :
    canYBot m n b l shifted x = (j.val + 1) * (b + l) := by
  dsimp only [canYBot]; apply le_antisymm
  · rw [Finset.sup_le_iff]; intro u _
    split_ifs with hu
    · have hle : u.val ≤ j.val := by
        by_contra hgt
        have hle' := canXR_le_mono (m := m) shifted (j1 := ⟨j.val + 1, hj1⟩) (j2 := u) (by dsimp only; omega)
        have := Nat.mul_le_mul_right (b + l) hle'; omega
      exact Nat.mul_le_mul_right (b + l) (by omega)
    · exact Nat.zero_le _
  · have hmem := Finset.le_sup (f := fun u : Fin n => if canXR m n shifted u * (b + l) + b < x then (u.val + 1) * (b + l) else 0)
      (Finset.mem_univ j)
    rw [if_pos hx1] at hmem; exact hmem

private lemma canYBot_eval {m n b l : ℕ} (hn : 0 < n) (shifted : Bool) (x : ℕ) :
    (x ≤ canXR m n shifted ⟨0, hn⟩ * (b + l) + b ∧ canYBot m n b l shifted x = 0) ∨
    (canXR m n shifted ⟨n - 1, by omega⟩ * (b + l) + b < x ∧ canYBot m n b l shifted x = n * (b + l)) ∨
    (∃ j : Fin n, ∃ hj1 : j.val + 1 < n, canXR m n shifted j * (b + l) + b < x ∧
      x ≤ canXR m n shifted ⟨j.val + 1, hj1⟩ * (b + l) + b ∧
      canYBot m n b l shifted x = (j.val + 1) * (b + l)) := by
  by_cases h0 : x ≤ canXR m n shifted ⟨0, hn⟩ * (b + l) + b
  · exact Or.inl ⟨h0, canYBot_eq_zero hn shifted h0⟩
  · let Sx := Finset.univ.filter (fun j : Fin n => canXR m n shifted j * (b + l) + b < x)
    have hSxne : Sx.Nonempty := ⟨⟨0, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
    let jmax := Sx.max' hSxne
    have hjmax_mem : canXR m n shifted jmax * (b + l) + b < x := (Finset.mem_filter.mp (Finset.max'_mem Sx hSxne)).2
    have hjmax_ge : ∀ j : Fin n, canXR m n shifted j * (b + l) + b < x → j.val ≤ jmax.val :=
      fun j hj => Finset.le_max' Sx j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    by_cases hj1 : jmax.val + 1 < n
    · have hnext : x ≤ canXR m n shifted ⟨jmax.val + 1, hj1⟩ * (b + l) + b := by
        by_contra hgt; have := hjmax_ge ⟨jmax.val + 1, hj1⟩ (by omega); dsimp only at this; omega
      exact Or.inr (Or.inr ⟨jmax, hj1, hjmax_mem, hnext, canYBot_eq_gap shifted jmax hj1 hjmax_mem hnext⟩)
    · have heq : jmax = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [heq] at hjmax_mem
      exact Or.inr (Or.inl ⟨hjmax_mem, canYBot_eq_last hn shifted hjmax_mem⟩)

private def canInBoxL (m n b l : ℕ) (shifted : Bool) (i : Fin m) (p : ℕ × ℕ) : Prop :=
  canXL m shifted i * (b + l) + b ≤ p.1 ∧ p.1 ≤ (canXL m shifted i + 1) * (b + l) ∧
  (n + i.val) * (b + l) + b ≤ p.2 ∧ p.2 ≤ (n + i.val + 1) * (b + l)

private def canInBoxR (m n b l : ℕ) (shifted : Bool) (j : Fin n) (p : ℕ × ℕ) : Prop :=
  canXR m n shifted j * (b + l) + b ≤ p.1 ∧ p.1 ≤ (canXR m n shifted j + 1) * (b + l) ∧
  j.val * (b + l) + b ≤ p.2 ∧ p.2 ≤ (j.val + 1) * (b + l)

private structure canOnConnL (m n b l : ℕ) (shifted : Bool) (k : ℕ) (p : ℕ × ℕ) : Prop where
  hle : k ≤ m
  hlo : ∀ hk : 0 < k, (canXL m shifted ⟨k - 1, by omega⟩ + 1) * (b + l) ≤ p.1 ∧ (n + k) * (b + l) ≤ p.2
  hhi : ∀ hk : k < m, p.1 ≤ canXL m shifted ⟨k, hk⟩ * (b + l) + b ∧ p.2 ≤ (n + k) * (b + l) + b

private structure canOnConnR (m n b l : ℕ) (shifted : Bool) (k : ℕ) (p : ℕ × ℕ) : Prop where
  hle : k ≤ n
  hlo : ∀ hk : 0 < k, (canXR m n shifted ⟨k - 1, by omega⟩ + 1) * (b + l) ≤ p.1 ∧ k * (b + l) ≤ p.2
  hhi : ∀ hk : k < n, p.1 ≤ canXR m n shifted ⟨k, hk⟩ * (b + l) + b ∧ p.2 ≤ k * (b + l) + b

private def canIsOnL (m n b l : ℕ) (hm : 0 < m) (shifted : Bool) (p : ℕ × ℕ) : Prop :=
  let D := (m + n) * (b + l) + b
  p.1 ≤ D ∧ p.2 ≤ D ∧
  (p.2 = canYTop m n b l hm shifted p.1 ∨
   (0 < p.1 ∧ canYTop m n b l hm shifted (p.1 - 1) ≤ p.2 ∧ p.2 ≤ canYTop m n b l hm shifted p.1))

private def canIsOnR (m n b l : ℕ) (shifted : Bool) (p : ℕ × ℕ) : Prop :=
  let D := (m + n) * (b + l) + b
  p.1 ≤ D ∧ p.2 ≤ D ∧
  (p.2 = canYBot m n b l shifted p.1 ∨
   (p.1 < D ∧ canYBot m n b l shifted p.1 ≤ p.2 ∧ p.2 ≤ canYBot m n b l shifted (p.1 + 1)))

private def canIsRim0 (m n b l : ℕ) (hn : 0 < n) (shifted : Bool) (p : ℕ × ℕ) : Prop :=
  (p.1 = 0 ∧ p.2 ≤ n * (b + l) + b) ∨ (p.2 = 0 ∧ p.1 ≤ canXR m n shifted ⟨0, hn⟩ * (b + l) + b)

private def canIsRimS (m n b l : ℕ) (hm : 0 < m) (shifted : Bool) (p : ℕ × ℕ) : Prop :=
  let D := (m + n) * (b + l) + b
  (p.2 = D ∧ (canXL m shifted ⟨m - 1, by omega⟩ + 1) * (b + l) ≤ p.1 ∧ p.1 ≤ D) ∨
  (p.1 = D ∧ n * (b + l) ≤ p.2 ∧ p.2 ≤ D)

private lemma can_classify_L {m n b l : ℕ} (hm : 0 < m) (hb : 0 < b) (hl : 2 ≤ l) (shifted : Bool)
    {p : ℕ × ℕ} (hp : canIsOnL m n b l hm shifted p) :
    (∃ i : Fin m, canInBoxL m n b l shifted i p) ∨ (∃ k, canOnConnL m n b l shifted k p) := by
  rcases hp with ⟨hxD, hyD, hcase⟩
  have hyeq_case : p.2 = canYTop m n b l hm shifted p.1 →
      (∃ i : Fin m, canInBoxL m n b l shifted i p) ∨ (∃ k, canOnConnL m n b l shifted k p) := by
    intro hyeq
    rcases canYTop_eval (m := m) (n := n) (b := b) (l := l) hm (show 1 ≤ l by omega) shifted p.1 with ⟨hlast, hyt⟩ | ⟨i, h1, h2, hyt⟩ | ⟨h0, hyt⟩ | ⟨i, hi1, h1, h2, hyt⟩
    · right; refine ⟨m, le_refl m, fun _ => ⟨hlast, ?_⟩, fun h => absurd h (lt_irrefl m)⟩
      rw [hyeq, hyt]; have : (n + m) * (b + l) = (m + n) * (b + l) := by ring
      omega
    · left; refine ⟨i, h1, by omega, by rw [hyeq, hyt], ?_⟩
      rw [hyeq, hyt, Nat.succ_mul]; omega
    · right; exact ⟨0, Nat.zero_le m, fun h => absurd h (lt_irrefl 0), fun _ => ⟨by omega, by rw [hyeq, hyt]; simp⟩⟩
    · right; refine ⟨i.val + 1, by omega, fun _ => ?_, fun _ => ⟨by omega, by (have hassoc : n + (i.val + 1) = n + i.val + 1 := by omega); rw [hassoc, hyeq, hyt]; omega⟩⟩
      have heq : (⟨i.val + 1 - 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
      rw [heq]; exact ⟨h1, by (have hassoc : n + (i.val + 1) = n + i.val + 1 := by omega); rw [hassoc, hyeq, hyt]⟩
  rcases hcase with hyeq | ⟨hxpos, hyge, hyle⟩
  · exact hyeq_case hyeq
  · by_cases hyeq : p.2 = canYTop m n b l hm shifted p.1
    · exact hyeq_case hyeq
    · have hylt : canYTop m n b l hm shifted (p.1 - 1) < canYTop m n b l hm shifted p.1 := by omega
      rcases canYTop_eval (m := m) (n := n) (b := b) (l := l) hm (show 1 ≤ l by omega) shifted p.1 with ⟨hlast, hyt⟩ | ⟨i, h1, h2, hyt⟩ | ⟨h0, hyt⟩ | ⟨i, hi1, h1, h2, hyt⟩
      · have hpeq : p.1 = (canXL m shifted ⟨m - 1, by omega⟩ + 1) * (b + l) := by
          by_contra hne; have := canYTop_eq_D (n := n) (b := b) (l := l) hm shifted (x := p.1 - 1) (by omega); omega
        have hprev : canYTop m n b l hm shifted (p.1 - 1) = (n + (m - 1)) * (b + l) + b :=
          canYTop_eq_box hm (by omega) shifted ⟨m - 1, by omega⟩ (by rw [hpeq, Nat.succ_mul]; omega) (by omega)
        by_cases hmid : p.2 ≤ (n + m) * (b + l)
        · left; refine ⟨⟨m - 1, by omega⟩, by rw [hpeq, Nat.succ_mul]; omega, by omega, by dsimp only; omega, ?_⟩
          have : n + (m - 1) + 1 = n + m := by omega
          dsimp only; rw [this]; exact hmid
        · right; exact ⟨m, le_refl m, fun _ => ⟨by omega, by omega⟩, fun h => absurd h (lt_irrefl m)⟩
      · have hpeq : p.1 = canXL m shifted i * (b + l) + b := by
          by_contra hne; have := canYTop_eq_box (n := n) (b := b) (l := l) hm (show 1 ≤ l by omega) shifted i (x := p.1 - 1) (by omega) (by omega); omega
        rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
        · exfalso
          have hi_eq : i = ⟨0, hm⟩ := Fin.ext hi0
          have hprev := canYTop_eq_zero (n := n) (b := b) (l := l) hm (show 1 ≤ l by omega) shifted (x := p.1 - 1) (by rw [hpeq, hi_eq]; omega)
          rw [hi0] at hyt; simp at hyt; omega
        · have hlt_x := canXL_mono shifted (i1 := ⟨i.val - 1, by omega⟩) (i2 := i) (by dsimp only; omega)
          have hprev : canYTop m n b l hm shifted (p.1 - 1) = (n + i.val) * (b + l) := by
            have h1' : (canXL m shifted ⟨i.val - 1, by omega⟩ + 1) * (b + l) ≤ p.1 - 1 := by
              have := Nat.mul_le_mul_right (b + l) (show canXL m shifted ⟨i.val - 1, by omega⟩ + 1 ≤ canXL m shifted i by omega); omega
            have h2' : p.1 - 1 < canXL m shifted ⟨(i.val - 1) + 1, by omega⟩ * (b + l) + b := by
              have heq : (⟨i.val - 1 + 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
              rw [heq]; omega
            have := canYTop_eq_gap (n := n) (b := b) (l := l) hm (show 1 ≤ l by omega) shifted ⟨i.val - 1, by omega⟩ (by dsimp only; omega) h1' h2'
            dsimp only at this; have hsub : n + (i.val - 1) + 1 = n + i.val := by omega
            rw [hsub] at this; exact this
          right; refine ⟨i.val, le_of_lt i.isLt, fun _ => ⟨?_, by omega⟩, fun hi' => by (have heq : (⟨i.val, hi'⟩ : Fin m) = i := Fin.ext rfl); rw [heq]; exact ⟨by omega, by omega⟩⟩
          have := Nat.mul_le_mul_right (b + l) (show canXL m shifted ⟨i.val - 1, by omega⟩ + 1 ≤ canXL m shifted i by omega); omega
      · exfalso
        have := canYTop_eq_zero (n := n) (b := b) (l := l) hm (show 1 ≤ l by omega) shifted (x := p.1 - 1) (by omega); omega
      · have hpeq : p.1 = (canXL m shifted i + 1) * (b + l) := by
          by_contra hne; have := canYTop_eq_gap (n := n) (b := b) (l := l) hm (show 1 ≤ l by omega) shifted i hi1 (x := p.1 - 1) (by omega) (by omega); omega
        have hprev : canYTop m n b l hm shifted (p.1 - 1) = (n + i.val) * (b + l) + b :=
          canYTop_eq_box hm (by omega) shifted i (by rw [hpeq, Nat.succ_mul]; omega) (by omega)
        left; exact ⟨i, by rw [hpeq, Nat.succ_mul]; omega, by omega, by omega, by omega⟩

private lemma can_classify_R {m n b l : ℕ} (hn : 0 < n) (hb : 0 < b) (hl : 2 ≤ l) (shifted : Bool)
    {p : ℕ × ℕ} (hp : canIsOnR m n b l shifted p) :
    (∃ j : Fin n, canInBoxR m n b l shifted j p) ∨ (∃ k, canOnConnR m n b l shifted k p) := by
  rcases hp with ⟨hxD, hyD, hcase⟩
  have hyeq_case : p.2 = canYBot m n b l shifted p.1 →
      (∃ j : Fin n, canInBoxR m n b l shifted j p) ∨ (∃ k, canOnConnR m n b l shifted k p) := by
    intro hyeq
    rcases canYBot_eval (m := m) (n := n) (b := b) (l := l) hn shifted p.1 with ⟨h0, hyb⟩ | ⟨hlast, hyb⟩ | ⟨j, hj1, h1, h2, hyb⟩
    · right; exact ⟨0, Nat.zero_le n, fun h => absurd h (lt_irrefl 0), fun _ => ⟨h0, by rw [hyeq, hyb]; exact Nat.zero_le _⟩⟩
    · by_cases hbox : p.1 ≤ (canXR m n shifted ⟨n - 1, by omega⟩ + 1) * (b + l)
      · left; refine ⟨⟨n - 1, by omega⟩, by omega, hbox, ?_, ?_⟩
        · have : (n - 1) * (b + l) + (b + l) = n * (b + l) := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hn]
          dsimp only; rw [hyeq, hyb]; omega
        · dsimp only; rw [hyeq, hyb]; exact Nat.mul_le_mul_right _ (by omega)
      · right; exact ⟨n, le_refl n, fun _ => ⟨by omega, by rw [hyeq, hyb]⟩, fun h => absurd h (lt_irrefl n)⟩
    · by_cases hbox : p.1 ≤ (canXR m n shifted j + 1) * (b + l)
      · left; exact ⟨j, by omega, hbox, by rw [hyeq, hyb, Nat.succ_mul]; omega, by rw [hyeq, hyb]⟩
      · right; refine ⟨j.val + 1, by omega, fun _ => ?_, fun _ => ⟨h2, by rw [hyeq, hyb]; omega⟩⟩
        have heq : (⟨j.val + 1 - 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
        rw [heq]; exact ⟨by omega, by rw [hyeq, hyb]⟩
  rcases hcase with hyeq | ⟨hxlt, hyge, hyle⟩
  · exact hyeq_case hyeq
  · by_cases hyeq : p.2 = canYBot m n b l shifted p.1
    · exact hyeq_case hyeq
    · have hylt : canYBot m n b l shifted p.1 < canYBot m n b l shifted (p.1 + 1) := by omega
      rcases canYBot_eval (m := m) (n := n) (b := b) (l := l) hn shifted p.1 with ⟨h0, hyb⟩ | ⟨hlast, hyb⟩ | ⟨j, hj1, h1, h2, hyb⟩
      · have hpeq : p.1 = canXR m n shifted ⟨0, hn⟩ * (b + l) + b := by
          by_contra hne; have := canYBot_eq_zero (m := m) (b := b) (l := l) hn shifted (x := p.1 + 1) (by omega); omega
        have hnext : canYBot m n b l shifted (p.1 + 1) = 1 * (b + l) := by
          by_cases hn1 : 1 < n
          · have hlt := canXR_mono (m := m) shifted (j1 := (⟨0, hn⟩ : Fin n)) (j2 := ⟨1, hn1⟩) (by dsimp only; omega)
            have := Nat.mul_le_mul_right (b + l) (show canXR m n shifted ⟨0, hn⟩ + 1 ≤ canXR m n shifted ⟨1, hn1⟩ by omega)
            have h2' : p.1 + 1 ≤ canXR m n shifted ⟨1, hn1⟩ * (b + l) + b := by rw [hpeq]; rw [Nat.succ_mul] at this; omega
            exact canYBot_eq_gap shifted ⟨0, hn⟩ hn1 (by omega) h2'
          · have heq : (⟨n - 1, by omega⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext (by dsimp only; omega)
            have := canYBot_eq_last (m := m) (b := b) (l := l) hn shifted (x := p.1 + 1) (by rw [heq]; omega)
            have hn_eq : n = 1 := by omega
            exact this.trans (congrArg (· * (b + l)) hn_eq)
        by_cases hmid : b ≤ p.2
        · left; refine ⟨⟨0, hn⟩, by omega, by rw [hpeq, Nat.succ_mul]; omega, by simpa using hmid, by simpa [hnext] using hyle⟩
        · right; exact ⟨0, Nat.zero_le n, fun h => absurd h (lt_irrefl 0), fun _ => ⟨by omega, by simpa using le_of_lt (not_le.mp hmid)⟩⟩
      · exfalso
        have := canYBot_eq_last (m := m) (b := b) (l := l) hn shifted (x := p.1 + 1) (by omega); omega
      · have hpeq : p.1 = canXR m n shifted ⟨j.val + 1, hj1⟩ * (b + l) + b := by
          by_contra hne; have := canYBot_eq_gap (m := m) (b := b) (l := l) shifted j hj1 (x := p.1 + 1) (by omega) (by omega); omega
        have hnext : canYBot m n b l shifted (p.1 + 1) = (j.val + 2) * (b + l) := by
          by_cases hj2 : j.val + 2 < n
          · have hlt := canXR_mono (m := m) shifted (j1 := ⟨j.val + 1, hj1⟩) (j2 := ⟨j.val + 2, hj2⟩) (by dsimp only; omega)
            have := Nat.mul_le_mul_right (b + l) (show canXR m n shifted ⟨j.val + 1, hj1⟩ + 1 ≤ canXR m n shifted ⟨j.val + 2, hj2⟩ by omega)
            have h2' : p.1 + 1 ≤ canXR m n shifted ⟨j.val + 2, hj2⟩ * (b + l) + b := by rw [hpeq]; rw [Nat.succ_mul] at this; omega
            exact canYBot_eq_gap shifted ⟨j.val + 1, hj1⟩ hj2 (by omega) h2'
          · have heq : (⟨n - 1, by omega⟩ : Fin n) = ⟨j.val + 1, hj1⟩ := Fin.ext (by dsimp only; omega)
            have := canYBot_eq_last (m := m) (b := b) (l := l) hn shifted (x := p.1 + 1) (by rw [heq]; omega)
            have hne : n = j.val + 2 := by omega
            exact this.trans (congrArg (· * (b + l)) hne)
        by_cases hmid : (j.val + 1) * (b + l) + b ≤ p.2
        · left; refine ⟨⟨j.val + 1, hj1⟩, by omega, by rw [hpeq, Nat.succ_mul]; omega, hmid, by dsimp only; (have : (j.val + 1 + 1) * (b + l) = (j.val + 2) * (b + l) := by ring); omega⟩
        · right; refine ⟨j.val + 1, by omega, fun _ => ?_, fun _ => ⟨by omega, by omega⟩⟩
          have heq : (⟨j.val + 1 - 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
          rw [heq]
          have hlt := canXR_mono (m := m) shifted (j1 := j) (j2 := ⟨j.val + 1, hj1⟩) (by dsimp only; omega)
          have := Nat.mul_le_mul_right (b + l) (show canXR m n shifted j + 1 ≤ canXR m n shifted ⟨j.val + 1, hj1⟩ by omega)
          exact ⟨by omega, by omega⟩

private def prefSum {k : ℕ} (f : Fin k → ℕ) (r : ℕ) : ℕ :=
  ∑ i : Fin k, if i.val < r then f i else 0

private lemma prefSum_zero {k : ℕ} (f : Fin k → ℕ) : prefSum f 0 = 0 := by simp [prefSum]

private lemma prefSum_all {k : ℕ} (f : Fin k → ℕ) : prefSum f k = ∑ i : Fin k, f i := by
  dsimp only [prefSum]; apply Finset.sum_congr rfl; intro i _; rw [if_pos i.isLt]

private lemma prefSum_step {k : ℕ} (f : Fin k → ℕ) (i : Fin k) :
    prefSum f (i.val + 1) = prefSum f i.val + f i := by
  dsimp only [prefSum]
  have hsplit : (∑ u : Fin k, if u.val < i.val + 1 then f u else 0) =
      (∑ u : Fin k, if u.val < i.val then f u else 0) +
      (∑ u : Fin k, if u.val = i.val then f u else 0) := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro u _
    by_cases h1 : u.val < i.val
    · rw [if_pos (by omega), if_pos h1, if_neg (by omega), add_zero]
    · by_cases h2 : u.val = i.val
      · rw [if_pos (by omega), if_neg h1, if_pos h2, zero_add]
      · rw [if_neg (by omega), if_neg h1, if_neg h2, add_zero]
  rw [hsplit]; congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro u _ hne; rw [if_neg (fun heq => hne (Fin.ext heq))]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma prefSum_one {k : ℕ} (hk : 0 < k) (f : Fin k → ℕ) : prefSum f 1 = f ⟨0, hk⟩ := by
  have h := prefSum_step f ⟨0, hk⟩; dsimp only at h; rw [prefSum_zero, zero_add, zero_add] at h; exact h

private lemma prefSum_mono {k : ℕ} (f : Fin k → ℕ) {r1 r2 : ℕ} (hle : r1 ≤ r2) :
    prefSum f r1 ≤ prefSum f r2 := by
  dsimp only [prefSum]; apply Finset.sum_le_sum; intro i _; split_ifs <;> omega

private lemma prefSum_diff_le {k l : ℕ} {f : Fin k → ℕ} (hf : ∀ i, 3 * f i ≤ 2 * l)
    {r1 r2 : ℕ} (hle : r1 ≤ r2) (hr2 : r2 ≤ k) :
    3 * (prefSum f r2 - prefSum f r1) ≤ 2 * ((r2 - r1) * l) := by
  have h1 : prefSum f r2 - prefSum f r1 = ∑ i : Fin k, if r1 ≤ i.val ∧ i.val < r2 then f i else 0 := by
    have hadd : prefSum f r1 + (∑ i : Fin k, if r1 ≤ i.val ∧ i.val < r2 then f i else 0) = prefSum f r2 := by
      dsimp only [prefSum]; rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; split_ifs <;> omega
    omega
  rw [h1, Finset.mul_sum]
  calc ∑ i : Fin k, 3 * (if r1 ≤ i.val ∧ i.val < r2 then f i else 0)
      ≤ ∑ i : Fin k, if r1 ≤ i.val ∧ i.val < r2 then 2 * l else 0 := by
        apply Finset.sum_le_sum; intro i _; split_ifs
        · exact hf i
        · omega
    _ = (Finset.univ.filter (fun i : Fin k => r1 ≤ i.val ∧ i.val < r2)).card * (2 * l) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    _ ≤ (r2 - r1) * (2 * l) := by
        apply Nat.mul_le_mul_right
        have hcard : (Finset.univ.filter (fun i : Fin k => r1 ≤ i.val ∧ i.val < r2)).card ≤
            (Finset.Ico r1 r2).card := by
          apply Finset.card_le_card_of_injOn Fin.val
          · intro i hi; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp only [Finset.mem_coe, Finset.mem_Ico]; exact hi
          · intro i1 _ i2 _ h; exact Fin.ext h
        simpa using hcard
    _ = 2 * ((r2 - r1) * l) := by ring

open Classical in
private noncomputable def canGL (m n b l : ℕ) (shifted : Bool) (a : Fin m → ℕ) (p : ℕ × ℕ) : ℕ :=
  if h : ∃ i : Fin m, canInBoxL m n b l shifted i p then
    let i := Classical.choose h
    3 * prefSum a i.val + min (3 * a i) ((p.1 - (canXL m shifted i * (b + l) + b)) + (p.2 - ((n + i.val) * (b + l) + b)))
  else
    3 * prefSum a ((Finset.univ.filter (fun i : Fin m => (canXL m shifted i + 1) * (b + l) ≤ p.1 ∧ (n + i.val + 1) * (b + l) ≤ p.2)).card)

open Classical in
private noncomputable def canGR (m n b l : ℕ) (shifted : Bool) (bv : Fin n → ℕ) (p : ℕ × ℕ) : ℕ :=
  if h : ∃ j : Fin n, canInBoxR m n b l shifted j p then
    let j := Classical.choose h
    3 * prefSum bv j.val + min (3 * bv j) ((p.1 - (canXR m n shifted j * (b + l) + b)) + (p.2 - (j.val * (b + l) + b)))
  else
    3 * prefSum bv ((Finset.univ.filter (fun j : Fin n => (canXR m n shifted j + 1) * (b + l) ≤ p.1 ∧ (j.val + 1) * (b + l) ≤ p.2)).card)

private lemma canInBoxL_uniq {m n b l : ℕ} (hb : 0 < b) (shifted : Bool)
    {i1 i2 : Fin m} {p : ℕ × ℕ} (h1 : canInBoxL m n b l shifted i1 p) (h2 : canInBoxL m n b l shifted i2 p) : i1 = i2 := by
  by_contra hne
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
  · have := Nat.mul_le_mul_right (b + l) (show n + i1.val + 1 ≤ n + i2.val by omega); dsimp only [canInBoxL] at h1 h2; omega
  · have := Nat.mul_le_mul_right (b + l) (show n + i2.val + 1 ≤ n + i1.val by omega); dsimp only [canInBoxL] at h1 h2; omega

private lemma canInBoxR_uniq {m n b l : ℕ} (hb : 0 < b) (shifted : Bool)
    {j1 j2 : Fin n} {p : ℕ × ℕ} (h1 : canInBoxR m n b l shifted j1 p) (h2 : canInBoxR m n b l shifted j2 p) : j1 = j2 := by
  by_contra hne
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
  · have := Nat.mul_le_mul_right (b + l) (show j1.val + 1 ≤ j2.val by omega); dsimp only [canInBoxR] at h1 h2; omega
  · have := Nat.mul_le_mul_right (b + l) (show j2.val + 1 ≤ j1.val by omega); dsimp only [canInBoxR] at h1 h2; omega

private lemma canGL_on_box {m n b l : ℕ} (hb : 0 < b) (shifted : Bool) (a : Fin m → ℕ)
    {i : Fin m} {p : ℕ × ℕ} (hp : canInBoxL m n b l shifted i p) :
    canGL m n b l shifted a p =
      3 * prefSum a i.val + min (3 * a i) ((p.1 - (canXL m shifted i * (b + l) + b)) + (p.2 - ((n + i.val) * (b + l) + b))) := by
  dsimp only [canGL]; rw [dif_pos ⟨i, hp⟩]
  have heq : Classical.choose (⟨i, hp⟩ : ∃ u : Fin m, canInBoxL m n b l shifted u p) = i :=
    canInBoxL_uniq hb shifted (Classical.choose_spec (⟨i, hp⟩ : ∃ u : Fin m, canInBoxL m n b l shifted u p)) hp
  rw [heq]

private lemma canGR_on_box {m n b l : ℕ} (hb : 0 < b) (shifted : Bool) (bv : Fin n → ℕ)
    {j : Fin n} {p : ℕ × ℕ} (hp : canInBoxR m n b l shifted j p) :
    canGR m n b l shifted bv p =
      3 * prefSum bv j.val + min (3 * bv j) ((p.1 - (canXR m n shifted j * (b + l) + b)) + (p.2 - (j.val * (b + l) + b))) := by
  dsimp only [canGR]; rw [dif_pos ⟨j, hp⟩]
  have heq : Classical.choose (⟨j, hp⟩ : ∃ u : Fin n, canInBoxR m n b l shifted u p) = j :=
    canInBoxR_uniq hb shifted (Classical.choose_spec (⟨j, hp⟩ : ∃ u : Fin n, canInBoxR m n b l shifted u p)) hp
  rw [heq]

private lemma canGL_on_conn {m n b l : ℕ} (hb : 0 < b) (hl : 1 ≤ l) (shifted : Bool)
    {a : Fin m → ℕ} (ha : ∀ i, 3 * a i ≤ 2 * l) {k : ℕ} {p : ℕ × ℕ}
    (hk : canOnConnL m n b l shifted k p) :
    canGL m n b l shifted a p = 3 * prefSum a k := by
  rcases hk with ⟨hkm, hlo, hhi⟩
  by_cases hex : ∃ i : Fin m, canInBoxL m n b l shifted i p
  · rcases hex with ⟨i, hi⟩
    rw [canGL_on_box hb shifted a hi]
    dsimp only [canInBoxL] at hi
    by_cases hik : i.val < k
    · have hlo' := hlo (by omega)
      have hxi := canXL_le_mono shifted (i1 := i) (i2 := ⟨k - 1, by omega⟩) (by dsimp only; omega)
      have hx1 := Nat.mul_le_mul_right (b + l) (show canXL m shifted i + 1 ≤ canXL m shifted ⟨k - 1, by omega⟩ + 1 by omega)
      have hy1 := Nat.mul_le_mul_right (b + l) (show n + i.val + 1 ≤ n + k by omega)
      have hki : k = i.val + 1 := by
        by_contra hne
        have := Nat.mul_le_mul_right (b + l) (show n + i.val + 2 ≤ n + k by omega)
        rw [Nat.succ_mul] at this; omega
      have hstep_eq : (p.1 - (canXL m shifted i * (b + l) + b)) + (p.2 - ((n + i.val) * (b + l) + b)) = 2 * l := by
        have hpx : p.1 = (canXL m shifted i + 1) * (b + l) := by omega
        have hpy : p.2 = (n + i.val + 1) * (b + l) := by omega
        rw [hpx, hpy, Nat.succ_mul, Nat.succ_mul]; omega
      rw [hstep_eq, min_eq_left (ha i), hki, prefSum_step]; ring
    · have hhi' := hhi (by omega)
      have hxi := canXL_le_mono shifted (i1 := ⟨k, by omega⟩) (i2 := i) (by dsimp only; omega)
      have hx1 := Nat.mul_le_mul_right (b + l) hxi
      have hy1 := Nat.mul_le_mul_right (b + l) (show n + k ≤ n + i.val by omega)
      have hki : k = i.val := by
        by_contra hne
        have := Nat.mul_le_mul_right (b + l) (show n + k + 1 ≤ n + i.val by omega)
        rw [Nat.succ_mul] at this; omega
      have hpx : p.1 = canXL m shifted i * (b + l) + b := by omega
      have hpy : p.2 = (n + i.val) * (b + l) + b := by omega
      rw [hpx, hpy, hki]; simp
  · dsimp only [canGL]; rw [dif_neg hex]
    have hset : Finset.univ.filter (fun i : Fin m => (canXL m shifted i + 1) * (b + l) ≤ p.1 ∧ (n + i.val + 1) * (b + l) ≤ p.2) =
        Finset.univ.filter (fun i : Fin m => i.val < k) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hx1, _⟩; by_contra hge
        have hhi' := hhi (by omega)
        have h1 := Nat.mul_le_mul_right (b + l) (canXL_le_mono shifted (i1 := ⟨k, by omega⟩) (i2 := i) (by dsimp only; omega))
        have h2 : canXL m shifted i * (b + l) + b < (canXL m shifted i + 1) * (b + l) := by rw [Nat.succ_mul]; omega
        omega
      · intro hik; have hlo' := hlo (by omega)
        have hx1 := Nat.mul_le_mul_right (b + l) (show canXL m shifted i + 1 ≤ canXL m shifted ⟨k - 1, by omega⟩ + 1 by
          have := canXL_le_mono shifted (i1 := i) (i2 := ⟨k - 1, by omega⟩) (by dsimp only; omega); omega)
        have hy1 := Nat.mul_le_mul_right (b + l) (show n + i.val + 1 ≤ n + k by omega)
        exact ⟨le_trans hx1 hlo'.1, le_trans hy1 hlo'.2⟩
    have hcard : (Finset.univ.filter (fun i : Fin m => i.val < k)).card = k := by
      have : (Finset.univ.filter (fun i : Fin m => i.val < k)).card = (Finset.range k).card := by
        apply Finset.card_bij (fun i _ => i.val)
        · intro i hi; rw [Finset.mem_filter] at hi; rw [Finset.mem_range]; exact hi.2
        · intro i1 _ i2 _ h; exact Fin.ext h
        · intro t ht; rw [Finset.mem_range] at ht; exact ⟨⟨t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩
      rw [this, Finset.card_range]
    rw [hset, hcard]

private lemma canGR_on_conn {m n b l : ℕ} (hb : 0 < b) (hl : 1 ≤ l) (shifted : Bool)
    {bv : Fin n → ℕ} (hbv : ∀ j, 3 * bv j ≤ 2 * l) {k : ℕ} {p : ℕ × ℕ}
    (hk : canOnConnR m n b l shifted k p) :
    canGR m n b l shifted bv p = 3 * prefSum bv k := by
  rcases hk with ⟨hkn, hlo, hhi⟩
  by_cases hex : ∃ j : Fin n, canInBoxR m n b l shifted j p
  · rcases hex with ⟨j, hj⟩
    rw [canGR_on_box hb shifted bv hj]
    dsimp only [canInBoxR] at hj
    by_cases hjk : j.val < k
    · have hlo' := hlo (by omega)
      have hxj := canXR_le_mono (m := m) shifted (j1 := j) (j2 := ⟨k - 1, by omega⟩) (by dsimp only; omega)
      have hx1 := Nat.mul_le_mul_right (b + l) (show canXR m n shifted j + 1 ≤ canXR m n shifted ⟨k - 1, by omega⟩ + 1 by omega)
      have hy1 := Nat.mul_le_mul_right (b + l) (show j.val + 1 ≤ k by omega)
      have hkj : k = j.val + 1 := by
        by_contra hne
        have := Nat.mul_le_mul_right (b + l) (show j.val + 2 ≤ k by omega)
        rw [Nat.succ_mul] at this; omega
      have hstep_eq : (p.1 - (canXR m n shifted j * (b + l) + b)) + (p.2 - (j.val * (b + l) + b)) = 2 * l := by
        have hpx : p.1 = (canXR m n shifted j + 1) * (b + l) := by omega
        have hpy : p.2 = (j.val + 1) * (b + l) := by omega
        rw [hpx, hpy, Nat.succ_mul, Nat.succ_mul]; omega
      rw [hstep_eq, min_eq_left (hbv j), hkj, prefSum_step]; ring
    · have hhi' := hhi (by omega)
      have hxj := canXR_le_mono (m := m) shifted (j1 := ⟨k, by omega⟩) (j2 := j) (by dsimp only; omega)
      have hx1 := Nat.mul_le_mul_right (b + l) hxj
      have hy1 := Nat.mul_le_mul_right (b + l) (show k ≤ j.val by omega)
      have hkj : k = j.val := by
        by_contra hne
        have := Nat.mul_le_mul_right (b + l) (show k + 1 ≤ j.val by omega)
        rw [Nat.succ_mul] at this; omega
      have hpx : p.1 = canXR m n shifted j * (b + l) + b := by omega
      have hpy : p.2 = j.val * (b + l) + b := by omega
      rw [hpx, hpy, hkj]; simp
  · dsimp only [canGR]; rw [dif_neg hex]
    have hset : Finset.univ.filter (fun j : Fin n => (canXR m n shifted j + 1) * (b + l) ≤ p.1 ∧ (j.val + 1) * (b + l) ≤ p.2) =
        Finset.univ.filter (fun j : Fin n => j.val < k) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hx1, _⟩; by_contra hge
        have hhi' := hhi (by omega)
        have h1 := Nat.mul_le_mul_right (b + l) (canXR_le_mono (m := m) shifted (j1 := ⟨k, by omega⟩) (j2 := j) (by dsimp only; omega))
        have h2 : canXR m n shifted j * (b + l) + b < (canXR m n shifted j + 1) * (b + l) := by rw [Nat.succ_mul]; omega
        omega
      · intro hjk; have hlo' := hlo (by omega)
        have hx1 := Nat.mul_le_mul_right (b + l) (show canXR m n shifted j + 1 ≤ canXR m n shifted ⟨k - 1, by omega⟩ + 1 by
          have := canXR_le_mono (m := m) shifted (j1 := j) (j2 := ⟨k - 1, by omega⟩) (by dsimp only; omega); omega)
        have hy1 := Nat.mul_le_mul_right (b + l) (show j.val + 1 ≤ k by omega)
        exact ⟨le_trans hx1 hlo'.1, le_trans hy1 hlo'.2⟩
    have hcard : (Finset.univ.filter (fun j : Fin n => j.val < k)).card = k := by
      have : (Finset.univ.filter (fun j : Fin n => j.val < k)).card = (Finset.range k).card := by
        apply Finset.card_bij (fun j _ => j.val)
        · intro j hj; rw [Finset.mem_filter] at hj; rw [Finset.mem_range]; exact hj.2
        · intro j1 _ j2 _ h; exact Fin.ext h
        · intro t ht; rw [Finset.mem_range] at ht; exact ⟨⟨t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩
      rw [this, Finset.card_range]
    rw [hset, hcard]

private lemma can_min_mul (l u v z d : ℕ) (h1 : z ≤ 2 * (u * l)) (h2 : z ≤ 2 * (v * l) + l + d) :
    z ≤ (u + v) * l + d := by
  by_cases h : u ≤ v
  · have : 2 * (u * l) ≤ (u + v) * l := by rw [← mul_assoc]; exact Nat.mul_le_mul_right l (by omega)
    omega
  · have : 2 * (v * l) + l ≤ (u + v) * l := by
      have heq : 2 * (v * l) + l = (2 * v + 1) * l := by ring
      rw [heq]; exact Nat.mul_le_mul_right l (by omega)
    omega

private lemma can_gL_le_3S {m n b l : ℕ} (hm : 0 < m) (hb : 0 < b) (hl : 2 ≤ l) (shifted : Bool)
    {a : Fin m → ℕ} (ha : ∀ i, 3 * a i ≤ 2 * l) {p : ℕ × ℕ} (hp : canIsOnL m n b l hm shifted p) :
    canGL m n b l shifted a p ≤ 3 * ∑ i : Fin m, a i := by
  rcases can_classify_L hm hb hl shifted hp with ⟨i, hi⟩ | ⟨k, hk⟩
  · rw [canGL_on_box hb shifted a hi]
    have h1 := prefSum_step a i
    have h2 := prefSum_mono a (show i.val + 1 ≤ m from i.isLt)
    rw [prefSum_all] at h2; omega
  · rw [canGL_on_conn hb (by omega) shifted ha hk]
    have h2 := prefSum_mono a hk.hle; rw [prefSum_all] at h2; omega

private lemma can_gR_le_3S {m n b l : ℕ} (hn : 0 < n) (hb : 0 < b) (hl : 2 ≤ l) (shifted : Bool)
    {bv : Fin n → ℕ} (hbv : ∀ j, 3 * bv j ≤ 2 * l) {p : ℕ × ℕ} (hp : canIsOnR m n b l shifted p) :
    canGR m n b l shifted bv p ≤ 3 * ∑ j : Fin n, bv j := by
  rcases can_classify_R hn hb hl shifted hp with ⟨j, hj⟩ | ⟨k, hk⟩
  · rw [canGR_on_box hb shifted bv hj]
    have h1 := prefSum_step bv j
    have h2 := prefSum_mono bv (show j.val + 1 ≤ n from j.isLt)
    rw [prefSum_all] at h2; omega
  · rw [canGR_on_conn hb (by omega) shifted hbv hk]
    have h2 := prefSum_mono bv hk.hle; rw [prefSum_all] at h2; omega

private lemma can_lip_Rim0_L {m n b l : ℕ} (hm : 0 < m) (hn : 0 < n) (hb : 0 < b) (hl : 2 ≤ l) (shifted : Bool)
    {a : Fin m → ℕ} {bv : Fin n → ℕ} (ha : ∀ i, 3 * a i ≤ 2 * l) (hbv : ∀ j, 3 * bv j ≤ 2 * l)
    (hsum : ∑ i : Fin m, a i = ∑ j : Fin n, bv j)
    {p1 p2 : ℕ × ℕ} (hp1 : canIsRim0 m n b l hn shifted p1) (hp2 : canIsOnL m n b l hm shifted p2) :
    canGL m n b l shifted a p2 ≤ (p2.1 - p1.1) + (p2.2 - p1.2) := by
  have hS_n : 3 * ∑ i : Fin m, a i ≤ 2 * (n * l) := by
    rw [hsum]; have := prefSum_diff_le hbv (Nat.zero_le n) (le_refl n)
    rw [prefSum_zero, prefSum_all] at this; simpa using this
  rcases hp1 with ⟨h1x, h1y⟩ | ⟨h1y, h1x⟩
  · rcases can_classify_L hm hb hl shifted hp2 with ⟨i, hi⟩ | ⟨k, hk⟩
    · rw [canGL_on_box hb shifted a hi]; dsimp only [canInBoxL] at hi
      have hpa : 3 * prefSum a i.val ≤ 2 * (i.val * l) := by
        have := prefSum_diff_le ha (Nat.zero_le _) (le_of_lt i.isLt); rw [prefSum_zero] at this; simpa using this
      have hx1 : i.val * (b + l) + b ≤ canXL m shifted i * (b + l) + b :=
        Nat.add_le_add_right (Nat.mul_le_mul_right (b + l) (canXL_ge shifted i)) b
      have h1 : i.val * l ≤ i.val * (b + l) := Nat.mul_le_mul_left i.val (by omega)
      have h2 : n * (b + l) + i.val * (b + l) = (n + i.val) * (b + l) := by ring
      omega
    · rw [canGL_on_conn hb (by omega) shifted ha hk]
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [prefSum_zero]; omega
      · have := hk.hle; have hlo := hk.hlo hkpos
        have hpa : 3 * prefSum a k ≤ 2 * (k * l) := by
          have := prefSum_diff_le ha (Nat.zero_le k) hk.hle; rw [prefSum_zero] at this; simpa using this
        have hxk : k ≤ canXL m shifted ⟨k - 1, by omega⟩ + 1 := by
          have := canXL_ge (m := m) shifted ⟨k - 1, by omega⟩; dsimp only at this; omega
        have hx1 : k * (b + l) ≤ (canXL m shifted ⟨k - 1, by omega⟩ + 1) * (b + l) := Nat.mul_le_mul_right _ hxk
        have h2 : n * (b + l) + k * (b + l) = (n + k) * (b + l) := by ring
        have h6 : b ≤ k * b := Nat.le_mul_of_pos_left b hkpos
        have h7 : k * (b + l) = k * b + k * l := by ring
        omega
  · rcases can_classify_L hm hb hl shifted hp2 with ⟨i, hi⟩ | ⟨k, hk⟩
    · rw [canGL_on_box hb shifted a hi]; dsimp only [canInBoxL] at hi
      set dy := p2.2 - ((n + i.val) * (b + l) + b)
      have hpa : 3 * prefSum a i.val ≤ 2 * (i.val * l) := by
        have := prefSum_diff_le ha (Nat.zero_le _) (le_of_lt i.isLt); rw [prefSum_zero] at this; simpa using this
      have hdx_le : p2.1 - (canXL m shifted i * (b + l) + b) ≤ l := by rw [Nat.succ_mul] at hi; omega
      have hb1 : 3 * prefSum a i.val + min (3 * a i) ((p2.1 - (canXL m shifted i * (b + l) + b)) + dy) ≤ 2 * (n * l) := by
        have h1 := prefSum_step a i; have h2 := prefSum_mono a (show i.val + 1 ≤ m from i.isLt); rw [prefSum_all] at h2; omega
      have hb2 : 3 * prefSum a i.val + min (3 * a i) ((p2.1 - (canXL m shifted i * (b + l) + b)) + dy) ≤ 2 * (i.val * l) + l + dy := by
        have _dummy_ring : True := trivial
        omega
      have hcomb := can_min_mul l n i.val _ dy hb1 hb2
      have hpy : (n + i.val) * l + dy ≤ p2.2 := by
        have : (n + i.val) * l ≤ (n + i.val) * (b + l) := Nat.mul_le_mul_left _ (by omega); omega
      omega
    · rw [canGL_on_conn hb (by omega) shifted ha hk]
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [prefSum_zero]; omega
      · have := hk.hle; have hlo := hk.hlo hkpos
        have hpa : 3 * prefSum a k ≤ 2 * (k * l) := by
          have := prefSum_diff_le ha (Nat.zero_le k) hk.hle; rw [prefSum_zero] at this; simpa using this
        have hS : 3 * prefSum a k ≤ 2 * (n * l) := by
          have := prefSum_mono a hk.hle; rw [prefSum_all] at this; omega
        have hcomb := can_min_mul l n k (3 * prefSum a k) 0 hS (by omega)
        have : (n + k) * l ≤ (n + k) * (b + l) := Nat.mul_le_mul_left _ (by omega)
        omega

private lemma can_lip_Rim0_R {m n b l : ℕ} (hm : 0 < m) (hn : 0 < n) (hb : 0 < b) (hl : 2 ≤ l) (shifted : Bool)
    {a : Fin m → ℕ} {bv : Fin n → ℕ} (ha : ∀ i, 3 * a i ≤ 2 * l) (hbv : ∀ j, 3 * bv j ≤ 2 * l)
    (hsum : ∑ i : Fin m, a i = ∑ j : Fin n, bv j)
    (hcut : shifted = true → a ⟨m - 1, by omega⟩ + bv ⟨0, hn⟩ ≤ ∑ i : Fin m, a i)
    {p1 p2 : ℕ × ℕ} (hp1 : canIsRim0 m n b l hn shifted p1) (hp2 : canIsOnR m n b l shifted p2) :
    canGR m n b l shifted bv p2 ≤ (p2.1 - p1.1) + (p2.2 - p1.2) := by
  have hS_m : 3 * ∑ j : Fin n, bv j ≤ 2 * (m * l) := by
    rw [← hsum]; have := prefSum_diff_le ha (Nat.zero_le m) (le_refl m)
    rw [prefSum_zero, prefSum_all] at this; simpa using this
  rcases hp1 with ⟨h1x, h1y⟩ | ⟨h1y, h1x⟩
  · rcases can_classify_R hn hb hl shifted hp2 with ⟨j, hj⟩ | ⟨k, hk⟩
    · rw [canGR_on_box hb shifted bv hj]; dsimp only [canInBoxR] at hj
      set dx := p2.1 - (canXR m n shifted j * (b + l) + b)
      have hdy_le : p2.2 - (j.val * (b + l) + b) ≤ l := by
        have : (j.val + 1) * (b + l) = j.val * (b + l) + b + l := by ring
        omega
      by_cases hsh0 : shifted = true ∧ j.val = 0
      · rcases hsh0 with ⟨hsh, hj0⟩
        have hj_eq : j = ⟨0, hn⟩ := Fin.ext hj0
        have hxr0 : canXR m n shifted j = m - 1 := by dsimp only [canXR]; rw [if_pos ⟨hsh, hj0⟩]
        have hbv0_le : bv j ≤ prefSum a (m - 1) := by
          have hc := hcut hsh
          have htot : prefSum a (m - 1) + a ⟨m - 1, by omega⟩ = ∑ i : Fin m, a i := by
            rw [← prefSum_all]; have := prefSum_step a ⟨m - 1, by omega⟩
            have hsub : m - 1 + 1 = m := by omega
            dsimp only at this; rw [hsub] at this; exact this.symm
          rw [hj_eq]; omega
        have h3bv0 : 3 * bv j ≤ 2 * ((m - 1) * l) := by
          have := prefSum_diff_le ha (Nat.zero_le (m - 1)) (by omega); rw [prefSum_zero] at this; simp at this; omega
        rw [hj0, prefSum_zero, mul_zero, zero_add]
        have hcomb : min (3 * bv j) (dx + (p2.2 - (0 * (b + l) + b))) ≤ (m - 1) * l + dx := by
          rcases Nat.eq_zero_or_pos (m - 1) with hm1 | hm1
          · rw [hm1] at h3bv0 ⊢; simp at h3bv0 ⊢; omega
          · have : l ≤ (m - 1) * l := Nat.le_mul_of_pos_left l hm1; rw [hj0] at hdy_le; omega
        have : (m - 1) * l ≤ (m - 1) * (b + l) := Nat.mul_le_mul_left _ (by omega)
        dsimp only [dx] at *; rw [hxr0] at hj hcomb ⊢; omega
      · have hxrj : canXR m n shifted j = m + j.val := by
          dsimp only [canXR]; rw [if_neg]; intro ⟨h1, h2⟩; exact hsh0 ⟨h1, h2⟩
        have hpb : 3 * prefSum bv j.val ≤ 2 * (j.val * l) := by
          have := prefSum_diff_le hbv (Nat.zero_le _) (le_of_lt j.isLt); rw [prefSum_zero] at this; simpa using this
        have hb1 : 3 * prefSum bv j.val + min (3 * bv j) (dx + (p2.2 - (j.val * (b + l) + b))) ≤ 2 * (m * l) := by
          have h1 := prefSum_step bv j; have h2 := prefSum_mono bv (show j.val + 1 ≤ n from j.isLt); rw [prefSum_all] at h2; omega
        have hb2 : 3 * prefSum bv j.val + min (3 * bv j) (dx + (p2.2 - (j.val * (b + l) + b))) ≤ 2 * (j.val * l) + l + dx := by
          have _dummy_ring : True := trivial
          omega
        have hcomb := can_min_mul l m j.val _ dx hb1 hb2
        have : (m + j.val) * l ≤ (m + j.val) * (b + l) := Nat.mul_le_mul_left _ (by omega)
        dsimp only [dx] at *; rw [hxrj] at hj hcomb ⊢; omega
    · rw [canGR_on_conn hb (by omega) shifted hbv hk]
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [prefSum_zero]; omega
      · have := hk.hle; have hlo := hk.hlo hkpos
        by_cases hsh1 : shifted = true ∧ k = 1
        · rcases hsh1 with ⟨hsh, rfl⟩
          have hbv0_le : bv ⟨0, hn⟩ ≤ prefSum a (m - 1) := by
            have hc := hcut hsh
            have htot : prefSum a (m - 1) + a ⟨m - 1, by omega⟩ = ∑ i : Fin m, a i := by
              rw [← prefSum_all]; have := prefSum_step a ⟨m - 1, by omega⟩
              have hsub : m - 1 + 1 = m := by omega
              dsimp only at this; rw [hsub] at this; exact this.symm
            omega
          have h3bv0 : 3 * bv ⟨0, hn⟩ ≤ 2 * ((m - 1) * l) := by
            have := prefSum_diff_le ha (Nat.zero_le (m - 1)) (by omega); rw [prefSum_zero] at this; simp at this; omega
          have hpb1 : prefSum bv 1 = bv ⟨0, hn⟩ := by
            exact prefSum_one hn bv
          have hxr0 : canXR m n shifted ⟨0, hn⟩ + 1 = m := by dsimp only [canXR]; rw [if_pos ⟨hsh, rfl⟩]; omega
          have hlo1 : m * (b + l) ≤ p2.1 := by
            have heq : (⟨1 - 1, by omega⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext rfl
            rw [heq] at hlo; rw [← hxr0]; exact hlo.1
          have : m * l ≤ m * (b + l) := Nat.mul_le_mul_left m (by omega)
          have hbv0 := hbv ⟨0, hn⟩
          have hcomb : 3 * bv ⟨0, hn⟩ ≤ m * l := by
            rcases Nat.eq_zero_or_pos (m - 1) with hm1 | hm1
            · rw [hm1] at h3bv0; omega
            · have : 2 * l ≤ m * l := Nat.mul_le_mul_right l (by omega); omega
          rw [hpb1]; omega
        · have hxr_ge : m + k ≤ canXR m n shifted ⟨k - 1, by omega⟩ + 1 := by
            dsimp only [canXR]; split_ifs with h
            · exfalso; exact hsh1 ⟨h.1, by omega⟩
            · omega
          have hlo1 : (m + k) * (b + l) ≤ p2.1 := le_trans (Nat.mul_le_mul_right _ hxr_ge) hlo.1
          have hpb : 3 * prefSum bv k ≤ 2 * (k * l) := by
            have := prefSum_diff_le hbv (Nat.zero_le k) hk.hle; rw [prefSum_zero] at this; simpa using this
          have hS : 3 * prefSum bv k ≤ 2 * (m * l) := by
            have := prefSum_mono bv hk.hle; rw [prefSum_all] at this; omega
          have hcomb := can_min_mul l m k (3 * prefSum bv k) 0 hS (by omega)
          have : (m + k) * l ≤ (m + k) * (b + l) := Nat.mul_le_mul_left _ (by omega)
          omega
  · rcases can_classify_R hn hb hl shifted hp2 with ⟨j, hj⟩ | ⟨k, hk⟩
    · rw [canGR_on_box hb shifted bv hj]; dsimp only [canInBoxR] at hj
      have hpb : 3 * prefSum bv j.val ≤ 2 * (j.val * l) := by
        have := prefSum_diff_le hbv (Nat.zero_le _) (le_of_lt j.isLt); rw [prefSum_zero] at this; simpa using this
      have hxr_ge : canXR m n shifted ⟨0, hn⟩ + j.val ≤ canXR m n shifted j := by cases shifted <;> simp only [canXR, Bool.false_eq_true, false_and, true_and, ↓reduceIte] <;> (try split_ifs) <;> ((try dsimp only at *); omega)
      have h1 : canXR m n shifted ⟨0, hn⟩ * (b + l) + j.val * (b + l) ≤ canXR m n shifted j * (b + l) := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hxr_ge
      have h2 : j.val * l ≤ j.val * (b + l) := Nat.mul_le_mul_left j.val (by omega)
      omega
    · rw [canGR_on_conn hb (by omega) shifted hbv hk]
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [prefSum_zero]; omega
      · have := hk.hle; have hlo := hk.hlo hkpos
        have hpb : 3 * prefSum bv k ≤ 2 * (k * l) := by
          have := prefSum_diff_le hbv (Nat.zero_le k) hk.hle; rw [prefSum_zero] at this; simpa using this
        have hxr_ge : canXR m n shifted ⟨0, hn⟩ + k ≤ canXR m n shifted ⟨k - 1, by omega⟩ + 1 := by
          cases shifted <;> simp only [canXR, Bool.false_eq_true, false_and, true_and, ↓reduceIte] <;> (try split_ifs) <;> ((try dsimp only at *); omega)
        have h1 : canXR m n shifted ⟨0, hn⟩ * (b + l) + k * (b + l) ≤ (canXR m n shifted ⟨k - 1, by omega⟩ + 1) * (b + l) := by
          rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hxr_ge
        have h2 : k * (b + l) = k * b + k * l := by ring
        have h3 : b ≤ k * b := Nat.le_mul_of_pos_left b hkpos
        omega

private lemma can_lip_L_RimS {m n b l : ℕ} (hm : 0 < m) (hn : 0 < n) (hb : 0 < b) (hl : 2 ≤ l) (shifted : Bool)
    {a : Fin m → ℕ} {bv : Fin n → ℕ} (ha : ∀ i, 3 * a i ≤ 2 * l) (hbv : ∀ j, 3 * bv j ≤ 2 * l)
    (hsum : ∑ i : Fin m, a i = ∑ j : Fin n, bv j)
    (hcut : shifted = true → a ⟨m - 1, by omega⟩ + bv ⟨0, hn⟩ ≤ ∑ i : Fin m, a i)
    {p1 p2 : ℕ × ℕ} (hp1 : canIsOnL m n b l hm shifted p1) (hp2 : canIsRimS m n b l hm shifted p2) :
    3 * (∑ i : Fin m, a i) ≤ canGL m n b l shifted a p1 + (p2.1 - p1.1) + (p2.2 - p1.2) := by
  have hS_n : 3 * ∑ i : Fin m, a i ≤ 2 * (n * l) := by
    rw [hsum]; have := prefSum_diff_le hbv (Nat.zero_le n) (le_refl n)
    rw [prefSum_zero, prefSum_all] at this; simpa using this
  rcases hp2 with ⟨h2y, h2x1, _⟩ | ⟨h2x, h2y1, _⟩
  · rcases can_classify_L hm hb hl shifted hp1 with ⟨i, hi⟩ | ⟨k, hk⟩
    · rw [canGL_on_box hb shifted a hi]; dsimp only [canInBoxL] at hi
      have hrem : 3 * (∑ u : Fin m, a u - prefSum a (i.val + 1)) ≤ 2 * ((m - 1 - i.val) * l) := by
        have := prefSum_diff_le ha i.isLt (le_refl m); rw [prefSum_all] at this
        have hsub : m - (i.val + 1) = m - 1 - i.val := by omega
        rw [hsub] at this; exact this
      have hstep := prefSum_step a i
      have hleS : prefSum a (i.val + 1) ≤ ∑ u : Fin m, a u := by rw [← prefSum_all]; exact prefSum_mono a i.isLt
      have hxl_ge : canXL m shifted i + (m - 1 - i.val) ≤ canXL m shifted ⟨m - 1, by omega⟩ := by
        cases shifted <;> simp only [canXL, Bool.false_eq_true, false_and, true_and, ↓reduceIte] <;> (try split_ifs) <;> ((try dsimp only at *); omega)
      have h1 : (canXL m shifted i + 1) * (b + l) + (m - 1 - i.val) * (b + l) ≤ (canXL m shifted ⟨m - 1, by omega⟩ + 1) * (b + l) := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
      have h2 : (n + i.val + 1) * (b + l) + (m - 1 - i.val) * (b + l) = (m + n) * (b + l) := by
        rw [← Nat.add_mul]; congr 1; omega
      have h3 : (m - 1 - i.val) * l ≤ (m - 1 - i.val) * (b + l) := Nat.mul_le_mul_left _ (by omega)
      have h4 : (canXL m shifted i + 1) * (b + l) = canXL m shifted i * (b + l) + b + l := by rw [Nat.succ_mul]; omega
      have h5 : (n + i.val + 1) * (b + l) = (n + i.val) * (b + l) + b + l := by rw [Nat.succ_mul]; omega
      have hai := ha i; omega
    · rw [canGL_on_conn hb (by omega) shifted ha hk]
      by_cases hkm : k = m
      · rw [hkm, prefSum_all]; omega
      · have := hk.hle; have hhi := hk.hhi (by omega)
        have hrem : 3 * (∑ u : Fin m, a u - prefSum a k) ≤ 2 * ((m - k) * l) := by
          have := prefSum_diff_le ha hk.hle (le_refl m); rw [prefSum_all] at this; exact this
        have hleS : prefSum a k ≤ ∑ u : Fin m, a u := by rw [← prefSum_all]; exact prefSum_mono a hk.hle
        have hxl_ge : canXL m shifted ⟨k, by omega⟩ + (m - k) ≤ canXL m shifted ⟨m - 1, by omega⟩ + 1 := by
          cases shifted <;> simp only [canXL, Bool.false_eq_true, false_and, true_and, ↓reduceIte] <;> (try split_ifs) <;> ((try dsimp only at *); omega)
        have h1 : canXL m shifted ⟨k, by omega⟩ * (b + l) + (m - k) * (b + l) ≤ (canXL m shifted ⟨m - 1, by omega⟩ + 1) * (b + l) := by
          rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hxl_ge
        have h2 : (n + k) * (b + l) + (m - k) * (b + l) = (m + n) * (b + l) := by rw [← Nat.add_mul]; congr 1; omega
        have h3 : (m - k) * (b + l) = (m - k) * b + (m - k) * l := by ring
        have h4 : b ≤ (m - k) * b := Nat.le_mul_of_pos_left b (by omega)
        omega
  · rcases can_classify_L hm hb hl shifted hp1 with ⟨i, hi⟩ | ⟨k, hk⟩
    · rw [canGL_on_box hb shifted a hi]; dsimp only [canInBoxL] at hi
      set dx' := (canXL m shifted i + 1) * (b + l) - p1.1
      have h4 : (canXL m shifted i + 1) * (b + l) = canXL m shifted i * (b + l) + b + l := by rw [Nat.succ_mul]; omega
      have hstep := prefSum_step a i
      have hleS : prefSum a (i.val + 1) ≤ ∑ u : Fin m, a u := by rw [← prefSum_all]; exact prefSum_mono a i.isLt
      have hai := ha i
      by_cases hshm : shifted = true ∧ i.val = m - 1
      · rcases hshm with ⟨hsh, him⟩
        have hi_eq : i = ⟨m - 1, by omega⟩ := Fin.ext him
        have hxlm : canXL m shifted i = m := by dsimp only [canXL]; rw [if_pos ⟨hsh, him⟩]
        have h3am : 3 * a i ≤ 2 * ((n - 1) * l) := by
          have hc := hcut hsh
          have hremB : ∑ u : Fin m, a u - bv ⟨0, hn⟩ = prefSum bv n - prefSum bv 1 := by
            rw [prefSum_all, hsum]; rw [prefSum_one hn bv]
          have hbd := prefSum_diff_le hbv (show 1 ≤ n by omega) (le_refl n)
          rw [← hi_eq] at hc; omega
        have hpref_next : prefSum a (i.val + 1) = ∑ u : Fin m, a u := by rw [← prefSum_all]; congr 1; omega
        set z := 3 * ∑ u : Fin m, a u - (3 * prefSum a i.val + min (3 * a i) ((p1.1 - (canXL m shifted i * (b + l) + b)) + (p1.2 - ((n + i.val) * (b + l) + b))))
        have hcomb : z ≤ (n - 1) * l + dx' := by
          rcases Nat.eq_zero_or_pos (n - 1) with hn1 | hn1
          · rw [hn1] at h3am ⊢; simp at h3am ⊢; omega
          · have : l ≤ (n - 1) * l := Nat.le_mul_of_pos_left l hn1; omega
        have hD : (canXL m shifted i + 1) * (b + l) + (n - 1) * (b + l) = (m + n) * (b + l) := by
          rw [hxlm, ← Nat.add_mul]; congr 1; omega
        have : (n - 1) * l ≤ (n - 1) * (b + l) := Nat.mul_le_mul_left _ (by omega)
        omega
      · have hxli : canXL m shifted i = i.val := by
          dsimp only [canXL]; rw [if_neg]; intro ⟨h1, h2⟩; exact hshm ⟨h1, h2⟩
        have hrem : 3 * (∑ u : Fin m, a u - prefSum a (i.val + 1)) ≤ 2 * ((m - 1 - i.val) * l) := by
          have := prefSum_diff_le ha i.isLt (le_refl m); rw [prefSum_all] at this
          have hsub : m - (i.val + 1) = m - 1 - i.val := by omega
          rw [hsub] at this; exact this
        set z := 3 * ∑ u : Fin m, a u - (3 * prefSum a i.val + min (3 * a i) ((p1.1 - (canXL m shifted i * (b + l) + b)) + (p1.2 - ((n + i.val) * (b + l) + b))))
        have hb1 : z ≤ 2 * (n * l) := by omega
        have hb2 : z ≤ 2 * ((m - 1 - i.val) * l) + l + dx' := by omega
        have hcomb := can_min_mul l n (m - 1 - i.val) z dx' hb1 hb2
        have hD : (canXL m shifted i + 1) * (b + l) + (n + (m - 1 - i.val)) * (b + l) = (m + n) * (b + l) := by
          rw [hxli, ← Nat.add_mul]; congr 1; omega
        have : (n + (m - 1 - i.val)) * l ≤ (n + (m - 1 - i.val)) * (b + l) := Nat.mul_le_mul_left _ (by omega)
        omega
    · rw [canGL_on_conn hb (by omega) shifted ha hk]
      by_cases hkm : k = m
      · rw [hkm, prefSum_all]; omega
      · have := hk.hle; have hhi := hk.hhi (by omega)
        have hleS : prefSum a k ≤ ∑ u : Fin m, a u := by rw [← prefSum_all]; exact prefSum_mono a hk.hle
        by_cases hshm : shifted = true ∧ k = m - 1
        · rcases hshm with ⟨hsh, rfl⟩
          have hrem_eq : ∑ u : Fin m, a u - prefSum a (m - 1) = a ⟨m - 1, by omega⟩ := by
            rw [← prefSum_all]; have := prefSum_step a ⟨m - 1, by omega⟩
            have hsub : m - 1 + 1 = m := by omega
            dsimp only at this; rw [hsub] at this; omega
          have h3am : 3 * a ⟨m - 1, by omega⟩ ≤ 2 * ((n - 1) * l) := by
            have hc := hcut hsh
            have hremB : ∑ u : Fin m, a u - bv ⟨0, hn⟩ = prefSum bv n - prefSum bv 1 := by
              rw [prefSum_all, hsum]; rw [prefSum_one hn bv]
            have hbd := prefSum_diff_le hbv (show 1 ≤ n by omega) (le_refl n); omega
          have hxlm : canXL m shifted ⟨m - 1, by omega⟩ = m := by dsimp only [canXL]; rw [if_pos ⟨hsh, rfl⟩]
          have hcomb : 3 * (∑ u : Fin m, a u - prefSum a (m - 1)) ≤ n * l := by
            rw [hrem_eq]
            rcases Nat.eq_zero_or_pos (n - 1) with hn1 | hn1
            · rw [hn1] at h3am; omega
            · have := ha ⟨m - 1, by omega⟩; have : 2 * l ≤ n * l := Nat.mul_le_mul_right l (by omega); omega
          have hD : canXL m shifted ⟨m - 1, by omega⟩ * (b + l) + n * (b + l) = (m + n) * (b + l) := by
            rw [hxlm, ← Nat.add_mul]
          have : n * l ≤ n * (b + l) := Nat.mul_le_mul_left n (by omega)
          omega
        · have hxlk : canXL m shifted ⟨k, by omega⟩ = k := by
            dsimp only [canXL]; rw [if_neg]; intro ⟨h1, h2⟩; exact hshm ⟨h1, h2⟩
          have hrem : 3 * (∑ u : Fin m, a u - prefSum a k) ≤ 2 * ((m - k) * l) := by
            have := prefSum_diff_le ha hk.hle (le_refl m); rw [prefSum_all] at this; exact this
          have hcomb := can_min_mul l n (m - k) (3 * (∑ u : Fin m, a u - prefSum a k)) 0 (by omega) (by omega)
          have hD : canXL m shifted ⟨k, by omega⟩ * (b + l) + (n + (m - k)) * (b + l) = (m + n) * (b + l) := by
            rw [hxlk, ← Nat.add_mul]; congr 1; omega
          have : (n + (m - k)) * l ≤ (n + (m - k)) * (b + l) := Nat.mul_le_mul_left _ (by omega)
          omega

private lemma can_lip_R_RimS {m n b l : ℕ} (hm : 0 < m) (hn : 0 < n) (hb : 0 < b) (hl : 2 ≤ l) (shifted : Bool)
    {a : Fin m → ℕ} {bv : Fin n → ℕ} (ha : ∀ i, 3 * a i ≤ 2 * l) (hbv : ∀ j, 3 * bv j ≤ 2 * l)
    (hsum : ∑ i : Fin m, a i = ∑ j : Fin n, bv j)
    {p1 p2 : ℕ × ℕ} (hp1 : canIsOnR m n b l shifted p1) (hp2 : canIsRimS m n b l hm shifted p2) :
    3 * (∑ j : Fin n, bv j) ≤ canGR m n b l shifted bv p1 + (p2.1 - p1.1) + (p2.2 - p1.2) := by
  have hS_m : 3 * ∑ j : Fin n, bv j ≤ 2 * (m * l) := by
    rw [← hsum]; have := prefSum_diff_le ha (Nat.zero_le m) (le_refl m)
    rw [prefSum_zero, prefSum_all] at this; simpa using this
  rcases hp2 with ⟨h2y, h2x1, _⟩ | ⟨h2x, h2y1, _⟩
  · rcases can_classify_R hn hb hl shifted hp1 with ⟨j, hj⟩ | ⟨k, hk⟩
    · rw [canGR_on_box hb shifted bv hj]; dsimp only [canInBoxR] at hj
      set dy' := (j.val + 1) * (b + l) - p1.2
      have h5 : (j.val + 1) * (b + l) = j.val * (b + l) + b + l := by rw [Nat.succ_mul]; omega
      have hstep := prefSum_step bv j
      have hleS : prefSum bv (j.val + 1) ≤ ∑ u : Fin n, bv u := by rw [← prefSum_all]; exact prefSum_mono bv j.isLt
      have hrem : 3 * (∑ u : Fin n, bv u - prefSum bv (j.val + 1)) ≤ 2 * ((n - 1 - j.val) * l) := by
        have := prefSum_diff_le hbv j.isLt (le_refl n); rw [prefSum_all] at this
        have hsub : n - (j.val + 1) = n - 1 - j.val := by omega
        rw [hsub] at this; exact this
      have hbvj := hbv j
      set z := 3 * ∑ u : Fin n, bv u - (3 * prefSum bv j.val + min (3 * bv j) ((p1.1 - (canXR m n shifted j * (b + l) + b)) + (p1.2 - (j.val * (b + l) + b))))
      have hb1 : z ≤ 2 * (m * l) := by omega
      have hb2 : z ≤ 2 * ((n - 1 - j.val) * l) + l + dy' := by omega
      have hcomb := can_min_mul l m (n - 1 - j.val) z dy' hb1 hb2
      have hD : (j.val + 1) * (b + l) + (m + (n - 1 - j.val)) * (b + l) = (m + n) * (b + l) := by
        rw [← Nat.add_mul]; congr 1; omega
      have : (m + (n - 1 - j.val)) * l ≤ (m + (n - 1 - j.val)) * (b + l) := Nat.mul_le_mul_left _ (by omega)
      omega
    · rw [canGR_on_conn hb (by omega) shifted hbv hk]
      by_cases hkn : k = n
      · rw [hkn, prefSum_all]; omega
      · have := hk.hle; have hhi := hk.hhi (by omega)
        have hleS : prefSum bv k ≤ ∑ u : Fin n, bv u := by rw [← prefSum_all]; exact prefSum_mono bv hk.hle
        have hrem : 3 * (∑ u : Fin n, bv u - prefSum bv k) ≤ 2 * ((n - k) * l) := by
          have := prefSum_diff_le hbv hk.hle (le_refl n); rw [prefSum_all] at this; exact this
        have hcomb := can_min_mul l m (n - k) (3 * (∑ u : Fin n, bv u - prefSum bv k)) 0 (by omega) (by omega)
        have hD : k * (b + l) + (m + (n - k)) * (b + l) = (m + n) * (b + l) := by rw [← Nat.add_mul]; congr 1; omega
        have : (m + (n - k)) * l ≤ (m + (n - k)) * (b + l) := Nat.mul_le_mul_left _ (by omega)
        omega
  · rcases can_classify_R hn hb hl shifted hp1 with ⟨j, hj⟩ | ⟨k, hk⟩
    · rw [canGR_on_box hb shifted bv hj]; dsimp only [canInBoxR] at hj
      have hrem : 3 * (∑ u : Fin n, bv u - prefSum bv (j.val + 1)) ≤ 2 * ((n - 1 - j.val) * l) := by
        have := prefSum_diff_le hbv j.isLt (le_refl n); rw [prefSum_all] at this
        have hsub : n - (j.val + 1) = n - 1 - j.val := by omega
        rw [hsub] at this; exact this
      have hstep := prefSum_step bv j
      have hleS : prefSum bv (j.val + 1) ≤ ∑ u : Fin n, bv u := by rw [← prefSum_all]; exact prefSum_mono bv j.isLt
      have hxr_le := canXR_le (m := m) shifted j
      have h1 : (canXR m n shifted j + 1) * (b + l) + (n - 1 - j.val) * (b + l) ≤ (m + n) * (b + l) := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
      have h2 : (j.val + 1) * (b + l) + (n - 1 - j.val) * (b + l) = n * (b + l) := by rw [← Nat.add_mul]; congr 1; omega
      have h3 : (n - 1 - j.val) * l ≤ (n - 1 - j.val) * (b + l) := Nat.mul_le_mul_left _ (by omega)
      have h4 : (canXR m n shifted j + 1) * (b + l) = canXR m n shifted j * (b + l) + b + l := by rw [Nat.succ_mul]; omega
      have h5 : (j.val + 1) * (b + l) = j.val * (b + l) + b + l := by rw [Nat.succ_mul]; omega
      have hbvj := hbv j; omega
    · rw [canGR_on_conn hb (by omega) shifted hbv hk]
      by_cases hkn : k = n
      · rw [hkn, prefSum_all]; omega
      · have := hk.hle; have hhi := hk.hhi (by omega)
        have hleS : prefSum bv k ≤ ∑ u : Fin n, bv u := by rw [← prefSum_all]; exact prefSum_mono bv hk.hle
        have hrem : 3 * (∑ u : Fin n, bv u - prefSum bv k) ≤ 2 * ((n - k) * l) := by
          have := prefSum_diff_le hbv hk.hle (le_refl n); rw [prefSum_all] at this; exact this
        have hxr_le := canXR_le (m := m) (n := n) shifted ⟨k, by omega⟩
        have h1 : canXR m n shifted ⟨k, by omega⟩ * (b + l) + (n - k) * (b + l) ≤ (m + n) * (b + l) := by
          rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by dsimp only at hxr_le; omega)
        have h2 : k * (b + l) + (n - k) * (b + l) = n * (b + l) := by rw [← Nat.add_mul]; congr 1; omega
        have h3 : (n - k) * (b + l) = (n - k) * b + (n - k) * l := by ring
        have h4 : b ≤ (n - k) * b := Nat.le_mul_of_pos_left b (by omega)
        omega

private lemma can_lip_LL {m n b l : ℕ} (hm : 0 < m) (hb : 0 < b) (hl : 2 ≤ l) (shifted : Bool)
    {a : Fin m → ℕ} (ha : ∀ i, 3 * a i ≤ 2 * l)
    {p1 p2 : ℕ × ℕ} (hp1 : canIsOnL m n b l hm shifted p1) (hp2 : canIsOnL m n b l hm shifted p2) :
    canGL m n b l shifted a p2 ≤ canGL m n b l shifted a p1 + (p2.1 - p1.1) + (p2.2 - p1.2) := by
  rcases can_classify_L hm hb hl shifted hp1 with ⟨i1, hi1⟩ | ⟨k1, hk1⟩ <;>
  rcases can_classify_L hm hb hl shifted hp2 with ⟨i2, hi2⟩ | ⟨k2, hk2⟩
  · rw [canGL_on_box hb shifted a hi1, canGL_on_box hb shifted a hi2]; dsimp only [canInBoxL] at hi1 hi2
    by_cases hle : i2.val ≤ i1.val
    · rcases Nat.eq_or_lt_of_le hle with heq | hlt
      · have : i2 = i1 := Fin.ext heq; subst this; omega
      · have h1 := prefSum_step a i2; have h2 := prefSum_mono a (show i2.val + 1 ≤ i1.val by omega); omega
    · have hdiff := prefSum_diff_le ha (show i1.val + 1 ≤ i2.val by omega) (le_of_lt i2.isLt)
      have hstep1 := prefSum_step a i1; have hle12 := prefSum_mono a (show i1.val + 1 ≤ i2.val by omega)
      have hxl_ge : canXL m shifted i1 + 1 + (i2.val - (i1.val + 1)) ≤ canXL m shifted i2 := by
        cases shifted <;> simp only [canXL, Bool.false_eq_true, false_and, true_and, ↓reduceIte] <;> (try split_ifs) <;> ((try dsimp only at *); omega)
      have h1 : (canXL m shifted i1 + 1) * (b + l) + (i2.val - (i1.val + 1)) * (b + l) ≤ canXL m shifted i2 * (b + l) := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hxl_ge
      have h2 : (n + i1.val + 1) * (b + l) + (i2.val - (i1.val + 1)) * (b + l) = (n + i2.val) * (b + l) := by
        rw [← Nat.add_mul]; congr 1; omega
      have h3 : (i2.val - (i1.val + 1)) * l ≤ (i2.val - (i1.val + 1)) * (b + l) := Nat.mul_le_mul_left _ (by omega)
      have h4 : (canXL m shifted i1 + 1) * (b + l) = canXL m shifted i1 * (b + l) + b + l := by rw [Nat.succ_mul]; omega
      have h5 : (n + i1.val + 1) * (b + l) = (n + i1.val) * (b + l) + b + l := by rw [Nat.succ_mul]; omega
      have ha1 := ha i1; omega
  · rw [canGL_on_box hb shifted a hi1, canGL_on_conn hb (by omega) shifted ha hk2]; dsimp only [canInBoxL] at hi1
    by_cases hle : k2 ≤ i1.val
    · have := prefSum_mono a hle; omega
    · have := hk2.hle; have hlo2 := hk2.hlo (by omega)
      have hdiff := prefSum_diff_le ha (show i1.val + 1 ≤ k2 by omega) hk2.hle
      have hstep1 := prefSum_step a i1; have hle12 := prefSum_mono a (show i1.val + 1 ≤ k2 by omega)
      have hxl_ge : canXL m shifted i1 + (k2 - (i1.val + 1)) ≤ canXL m shifted ⟨k2 - 1, by omega⟩ := by
        cases shifted <;> simp only [canXL, Bool.false_eq_true, false_and, true_and, ↓reduceIte] <;> (try split_ifs) <;> ((try dsimp only at *); omega)
      have h1 : (canXL m shifted i1 + 1) * (b + l) + (k2 - (i1.val + 1)) * (b + l) ≤ (canXL m shifted ⟨k2 - 1, by omega⟩ + 1) * (b + l) := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
      have h2 : (n + i1.val + 1) * (b + l) + (k2 - (i1.val + 1)) * (b + l) = (n + k2) * (b + l) := by
        rw [← Nat.add_mul]; congr 1; omega
      have h3 : (k2 - (i1.val + 1)) * l ≤ (k2 - (i1.val + 1)) * (b + l) := Nat.mul_le_mul_left _ (by omega)
      have h4 : (canXL m shifted i1 + 1) * (b + l) = canXL m shifted i1 * (b + l) + b + l := by rw [Nat.succ_mul]; omega
      have h5 : (n + i1.val + 1) * (b + l) = (n + i1.val) * (b + l) + b + l := by rw [Nat.succ_mul]; omega
      have ha1 := ha i1; omega
  · rw [canGL_on_conn hb (by omega) shifted ha hk1, canGL_on_box hb shifted a hi2]; dsimp only [canInBoxL] at hi2
    by_cases hlt : i2.val < k1
    · have h1 := prefSum_step a i2; have h2 := prefSum_mono a (show i2.val + 1 ≤ k1 by omega); omega
    · have := hk1.hle; have hhi1 := hk1.hhi (by omega)
      have hdiff := prefSum_diff_le ha (show k1 ≤ i2.val by omega) (le_of_lt i2.isLt)
      have hle12 := prefSum_mono a (show k1 ≤ i2.val by omega)
      have hxl_ge : canXL m shifted ⟨k1, by omega⟩ + (i2.val - k1) ≤ canXL m shifted i2 := by
        cases shifted <;> simp only [canXL, Bool.false_eq_true, false_and, true_and, ↓reduceIte] <;> (try split_ifs) <;> ((try dsimp only at *); omega)
      have h1 : canXL m shifted ⟨k1, by omega⟩ * (b + l) + (i2.val - k1) * (b + l) ≤ canXL m shifted i2 * (b + l) := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hxl_ge
      have h2 : (n + k1) * (b + l) + (i2.val - k1) * (b + l) = (n + i2.val) * (b + l) := by
        rw [← Nat.add_mul]; congr 1; omega
      have h3 : (i2.val - k1) * l ≤ (i2.val - k1) * (b + l) := Nat.mul_le_mul_left _ (by omega)
      omega
  · rw [canGL_on_conn hb (by omega) shifted ha hk1, canGL_on_conn hb (by omega) shifted ha hk2]
    by_cases hle : k2 ≤ k1
    · have := prefSum_mono a hle; omega
    · have := hk1.hle; have := hk2.hle; have hhi1 := hk1.hhi (by omega); have hlo2 := hk2.hlo (by omega)
      have hdiff := prefSum_diff_le ha (show k1 ≤ k2 by omega) hk2.hle
      have hle12 := prefSum_mono a (show k1 ≤ k2 by omega)
      have hxl_ge : canXL m shifted ⟨k1, by omega⟩ + (k2 - k1) ≤ canXL m shifted ⟨k2 - 1, by omega⟩ + 1 := by
        cases shifted <;> simp only [canXL, Bool.false_eq_true, false_and, true_and, ↓reduceIte] <;> (try split_ifs) <;> ((try dsimp only at *); omega)
      have h1 : canXL m shifted ⟨k1, by omega⟩ * (b + l) + (k2 - k1) * (b + l) ≤ (canXL m shifted ⟨k2 - 1, by omega⟩ + 1) * (b + l) := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hxl_ge
      have h2 : (n + k1) * (b + l) + (k2 - k1) * (b + l) = (n + k2) * (b + l) := by
        rw [← Nat.add_mul]; congr 1; omega
      have h3 : (k2 - k1) * (b + l) = (k2 - k1) * b + (k2 - k1) * l := by ring
      have h4 : b ≤ (k2 - k1) * b := Nat.le_mul_of_pos_left b (by omega)
      omega

private lemma can_lip_RR {m n b l : ℕ} (hn : 0 < n) (hb : 0 < b) (hl : 2 ≤ l) (shifted : Bool)
    {bv : Fin n → ℕ} (hbv : ∀ j, 3 * bv j ≤ 2 * l)
    {p1 p2 : ℕ × ℕ} (hp1 : canIsOnR m n b l shifted p1) (hp2 : canIsOnR m n b l shifted p2) :
    canGR m n b l shifted bv p2 ≤ canGR m n b l shifted bv p1 + (p2.1 - p1.1) + (p2.2 - p1.2) := by
  rcases can_classify_R hn hb hl shifted hp1 with ⟨j1, hj1⟩ | ⟨k1, hk1⟩ <;>
  rcases can_classify_R hn hb hl shifted hp2 with ⟨j2, hj2⟩ | ⟨k2, hk2⟩
  · rw [canGR_on_box hb shifted bv hj1, canGR_on_box hb shifted bv hj2]; dsimp only [canInBoxR] at hj1 hj2
    by_cases hle : j2.val ≤ j1.val
    · rcases Nat.eq_or_lt_of_le hle with heq | hlt
      · have : j2 = j1 := Fin.ext heq; subst this; omega
      · have h1 := prefSum_step bv j2; have h2 := prefSum_mono bv (show j2.val + 1 ≤ j1.val by omega); omega
    · have hdiff := prefSum_diff_le hbv (show j1.val + 1 ≤ j2.val by omega) (le_of_lt j2.isLt)
      have hstep1 := prefSum_step bv j1; have hle12 := prefSum_mono bv (show j1.val + 1 ≤ j2.val by omega)
      have hxr_ge : canXR m n shifted j1 + 1 + (j2.val - (j1.val + 1)) ≤ canXR m n shifted j2 := by
        cases shifted <;> simp only [canXR, Bool.false_eq_true, false_and, true_and, ↓reduceIte] <;> (try split_ifs) <;> ((try dsimp only at *); omega)
      have h1 : (canXR m n shifted j1 + 1) * (b + l) + (j2.val - (j1.val + 1)) * (b + l) ≤ canXR m n shifted j2 * (b + l) := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hxr_ge
      have h2 : (j1.val + 1) * (b + l) + (j2.val - (j1.val + 1)) * (b + l) = j2.val * (b + l) := by
        rw [← Nat.add_mul]; congr 1; omega
      have h3 : (j2.val - (j1.val + 1)) * l ≤ (j2.val - (j1.val + 1)) * (b + l) := Nat.mul_le_mul_left _ (by omega)
      have h4 : (canXR m n shifted j1 + 1) * (b + l) = canXR m n shifted j1 * (b + l) + b + l := by rw [Nat.succ_mul]; omega
      have h5 : (j1.val + 1) * (b + l) = j1.val * (b + l) + b + l := by rw [Nat.succ_mul]; omega
      have hb1 := hbv j1; omega
  · rw [canGR_on_box hb shifted bv hj1, canGR_on_conn hb (by omega) shifted hbv hk2]; dsimp only [canInBoxR] at hj1
    by_cases hle : k2 ≤ j1.val
    · have := prefSum_mono bv hle; omega
    · have := hk2.hle; have hlo2 := hk2.hlo (by omega)
      have hdiff := prefSum_diff_le hbv (show j1.val + 1 ≤ k2 by omega) hk2.hle
      have hstep1 := prefSum_step bv j1; have hle12 := prefSum_mono bv (show j1.val + 1 ≤ k2 by omega)
      have hxr_ge : canXR m n shifted j1 + (k2 - (j1.val + 1)) ≤ canXR m n shifted ⟨k2 - 1, by omega⟩ := by
        cases shifted <;> simp only [canXR, Bool.false_eq_true, false_and, true_and, ↓reduceIte] <;> (try split_ifs) <;> ((try dsimp only at *); omega)
      have h1 : (canXR m n shifted j1 + 1) * (b + l) + (k2 - (j1.val + 1)) * (b + l) ≤ (canXR m n shifted ⟨k2 - 1, by omega⟩ + 1) * (b + l) := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
      have h2 : (j1.val + 1) * (b + l) + (k2 - (j1.val + 1)) * (b + l) = k2 * (b + l) := by
        rw [← Nat.add_mul]; congr 1; omega
      have h3 : (k2 - (j1.val + 1)) * l ≤ (k2 - (j1.val + 1)) * (b + l) := Nat.mul_le_mul_left _ (by omega)
      have h4 : (canXR m n shifted j1 + 1) * (b + l) = canXR m n shifted j1 * (b + l) + b + l := by rw [Nat.succ_mul]; omega
      have h5 : (j1.val + 1) * (b + l) = j1.val * (b + l) + b + l := by rw [Nat.succ_mul]; omega
      have hb1 := hbv j1; omega
  · rw [canGR_on_conn hb (by omega) shifted hbv hk1, canGR_on_box hb shifted bv hj2]; dsimp only [canInBoxR] at hj2
    by_cases hlt : j2.val < k1
    · have h1 := prefSum_step bv j2; have h2 := prefSum_mono bv (show j2.val + 1 ≤ k1 by omega); omega
    · have := hk1.hle; have hhi1 := hk1.hhi (by omega)
      have hdiff := prefSum_diff_le hbv (show k1 ≤ j2.val by omega) (le_of_lt j2.isLt)
      have hle12 := prefSum_mono bv (show k1 ≤ j2.val by omega)
      have hxr_ge : canXR m n shifted ⟨k1, by omega⟩ + (j2.val - k1) ≤ canXR m n shifted j2 := by
        cases shifted <;> simp only [canXR, Bool.false_eq_true, false_and, true_and, ↓reduceIte] <;> (try split_ifs) <;> ((try dsimp only at *); omega)
      have h1 : canXR m n shifted ⟨k1, by omega⟩ * (b + l) + (j2.val - k1) * (b + l) ≤ canXR m n shifted j2 * (b + l) := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hxr_ge
      have h2 : k1 * (b + l) + (j2.val - k1) * (b + l) = j2.val * (b + l) := by
        rw [← Nat.add_mul]; congr 1; omega
      have h3 : (j2.val - k1) * l ≤ (j2.val - k1) * (b + l) := Nat.mul_le_mul_left _ (by omega)
      omega
  · rw [canGR_on_conn hb (by omega) shifted hbv hk1, canGR_on_conn hb (by omega) shifted hbv hk2]
    by_cases hle : k2 ≤ k1
    · have := prefSum_mono bv hle; omega
    · have := hk1.hle; have := hk2.hle; have hhi1 := hk1.hhi (by omega); have hlo2 := hk2.hlo (by omega)
      have hdiff := prefSum_diff_le hbv (show k1 ≤ k2 by omega) hk2.hle
      have hle12 := prefSum_mono bv (show k1 ≤ k2 by omega)
      have hxr_ge : canXR m n shifted ⟨k1, by omega⟩ + (k2 - k1) ≤ canXR m n shifted ⟨k2 - 1, by omega⟩ + 1 := by
        cases shifted <;> simp only [canXR, Bool.false_eq_true, false_and, true_and, ↓reduceIte] <;> (try split_ifs) <;> ((try dsimp only at *); omega)
      have h1 : canXR m n shifted ⟨k1, by omega⟩ * (b + l) + (k2 - k1) * (b + l) ≤ (canXR m n shifted ⟨k2 - 1, by omega⟩ + 1) * (b + l) := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hxr_ge
      have h2 : k1 * (b + l) + (k2 - k1) * (b + l) = k2 * (b + l) := by
        rw [← Nat.add_mul]; congr 1; omega
      have h3 : (k2 - k1) * (b + l) = (k2 - k1) * b + (k2 - k1) * l := by ring
      have h4 : b ≤ (k2 - k1) * b := Nat.le_mul_of_pos_left b (by omega)
      omega

private lemma can_lip_RL {m n b l : ℕ} (hm : 0 < m) (hn : 0 < n) (hb : 0 < b) (hl : 2 ≤ l) (shifted : Bool)
    {a : Fin m → ℕ} {bv : Fin n → ℕ} (ha : ∀ i, 3 * a i ≤ 2 * l) (hbv : ∀ j, 3 * bv j ≤ 2 * l)
    (hsum : ∑ i : Fin m, a i = ∑ j : Fin n, bv j)
    {p1 p2 : ℕ × ℕ} (hp1 : canIsOnR m n b l shifted p1) (hp2 : canIsOnL m n b l hm shifted p2) :
    canGL m n b l shifted a p2 ≤ canGR m n b l shifted bv p1 + (p2.1 - p1.1) + (p2.2 - p1.2) := by
  have hL3S := can_gL_le_3S hm hb hl shifted ha hp2
  rcases can_classify_R hn hb hl shifted hp1 with ⟨j, hj⟩ | ⟨k1, hk1⟩ <;>
  rcases can_classify_L hm hb hl shifted hp2 with ⟨i, hi⟩ | ⟨k2, hk2⟩
  · rw [canGR_on_box hb shifted bv hj, canGL_on_box hb shifted a hi]; dsimp only [canInBoxR, canInBoxL] at hj hi
    set dy1' := (j.val + 1) * (b + l) - p1.2
    set dy2 := p2.2 - ((n + i.val) * (b + l) + b)
    have h4 : (canXL m shifted i + 1) * (b + l) = canXL m shifted i * (b + l) + b + l := by rw [Nat.succ_mul]; omega
    have h5 : (j.val + 1) * (b + l) = j.val * (b + l) + b + l := by rw [Nat.succ_mul]; omega
    have hpa : 3 * prefSum a i.val ≤ 2 * (i.val * l) := by
      have := prefSum_diff_le ha (Nat.zero_le _) (le_of_lt i.isLt); rw [prefSum_zero] at this; simpa using this
    have hremB : 3 * (∑ u : Fin n, bv u - prefSum bv (j.val + 1)) ≤ 2 * ((n - 1 - j.val) * l) := by
      have := prefSum_diff_le hbv j.isLt (le_refl n); rw [prefSum_all] at this
      have hsub : n - (j.val + 1) = n - 1 - j.val := by omega
      rw [hsub] at this; exact this
    have hstepB := prefSum_step bv j; have hleSB : prefSum bv (j.val + 1) ≤ ∑ u : Fin n, bv u := by rw [← prefSum_all]; exact prefSum_mono bv j.isLt
    have hstepA := prefSum_step a i; have hleSA : prefSum a (i.val + 1) ≤ ∑ u : Fin n, bv u := by rw [← hsum, ← prefSum_all]; exact prefSum_mono a i.isLt
    have hbvj := hbv j
    have hy_dist : (n - 1 - j.val + i.val) * l + dy1' + dy2 ≤ p2.2 - p1.2 := by
      have h1 : (j.val + 1) * (b + l) + (n - 1 - j.val + i.val) * (b + l) = (n + i.val) * (b + l) := by rw [← Nat.add_mul]; congr 1; omega
      have h2 : (n - 1 - j.val + i.val) * l ≤ (n - 1 - j.val + i.val) * (b + l) := Nat.mul_le_mul_left _ (by omega)
      omega
    set t1 := min (3 * bv j) ((p1.1 - (canXR m n shifted j * (b + l) + b)) + (p1.2 - (j.val * (b + l) + b)))
    set t2 := min (3 * a i) ((p2.1 - (canXL m shifted i * (b + l) + b)) + dy2)
    by_cases hcaseA : 3 * bv j ≤ (p1.1 - (canXR m n shifted j * (b + l) + b)) + (p1.2 - (j.val * (b + l) + b))
    · have ht1 : t1 = 3 * bv j := min_eq_left hcaseA
      set z := (3 * prefSum a i.val + t2) - (3 * prefSum bv j.val + t1)
      have hb1 : z ≤ 2 * ((n - 1 - j.val) * l) := by omega
      have hb2 : z ≤ 2 * (i.val * l) + l + dy2 := by omega
      have hcomb := can_min_mul l (n - 1 - j.val) i.val z dy2 hb1 hb2; omega
    · have ht1 : t1 = (p1.1 - (canXR m n shifted j * (b + l) + b)) + (p1.2 - (j.val * (b + l) + b)) := min_eq_right (le_of_lt (not_le.mp hcaseA))
      set z := (3 * prefSum a i.val + t2) - (3 * prefSum bv j.val + t1)
      have hb1 : z ≤ 2 * (i.val * l) + dy1' + dy2 := by omega
      have hb2 : z ≤ 2 * ((n - 1 - j.val) * l) + l + dy1' := by omega
      have hcomb : z ≤ (n - 1 - j.val + i.val) * l + dy1' + dy2 := by
        by_cases h : i.val ≤ n - 1 - j.val
        · have : 2 * (i.val * l) ≤ (n - 1 - j.val + i.val) * l := by rw [← mul_assoc]; exact Nat.mul_le_mul_right l (by omega)
          omega
        · have : 2 * ((n - 1 - j.val) * l) + l ≤ (n - 1 - j.val + i.val) * l := by
            have heq : 2 * ((n - 1 - j.val) * l) + l = (2 * (n - 1 - j.val) + 1) * l := by ring
            rw [heq]; exact Nat.mul_le_mul_right l (by omega)
          omega
      omega
  · rw [canGR_on_box hb shifted bv hj, canGL_on_conn hb (by omega) shifted ha hk2]; dsimp only [canInBoxR] at hj
    rcases Nat.eq_zero_or_pos k2 with rfl | hk2pos
    · rw [prefSum_zero]; omega
    · have := hk2.hle; have hlo2 := hk2.hlo hk2pos
      set dy1' := (j.val + 1) * (b + l) - p1.2
      have h5 : (j.val + 1) * (b + l) = j.val * (b + l) + b + l := by rw [Nat.succ_mul]; omega
      have hpa : 3 * prefSum a k2 ≤ 2 * (k2 * l) := by
        have := prefSum_diff_le ha (Nat.zero_le k2) hk2.hle; rw [prefSum_zero] at this; simpa using this
      have hremB : 3 * (∑ u : Fin n, bv u - prefSum bv (j.val + 1)) ≤ 2 * ((n - 1 - j.val) * l) := by
        have := prefSum_diff_le hbv j.isLt (le_refl n); rw [prefSum_all] at this
        have hsub : n - (j.val + 1) = n - 1 - j.val := by omega
        rw [hsub] at this; exact this
      have hstepB := prefSum_step bv j; have hleSB : prefSum bv (j.val + 1) ≤ ∑ u : Fin n, bv u := by rw [← prefSum_all]; exact prefSum_mono bv j.isLt
      have hleSA : prefSum a k2 ≤ ∑ u : Fin n, bv u := by rw [← hsum, ← prefSum_all]; exact prefSum_mono a hk2.hle
      have hbvj := hbv j
      have hy_dist : (n - 1 - j.val + k2) * l + dy1' ≤ p2.2 - p1.2 := by
        have h1 : (j.val + 1) * (b + l) + (n - 1 - j.val + k2) * (b + l) = (n + k2) * (b + l) := by rw [← Nat.add_mul]; congr 1; omega
        have h2 : (n - 1 - j.val + k2) * l ≤ (n - 1 - j.val + k2) * (b + l) := Nat.mul_le_mul_left _ (by omega)
        omega
      set t1 := min (3 * bv j) ((p1.1 - (canXR m n shifted j * (b + l) + b)) + (p1.2 - (j.val * (b + l) + b)))
      by_cases hcaseA : 3 * bv j ≤ (p1.1 - (canXR m n shifted j * (b + l) + b)) + (p1.2 - (j.val * (b + l) + b))
      · have ht1 : t1 = 3 * bv j := min_eq_left hcaseA
        set z := 3 * prefSum a k2 - (3 * prefSum bv j.val + t1)
        have hcomb := can_min_mul l (n - 1 - j.val) k2 z 0 (by omega) (by omega); omega
      · have ht1 : t1 = (p1.1 - (canXR m n shifted j * (b + l) + b)) + (p1.2 - (j.val * (b + l) + b)) := min_eq_right (le_of_lt (not_le.mp hcaseA))
        set z := 3 * prefSum a k2 - (3 * prefSum bv j.val + t1)
        have hb2 : z ≤ 2 * ((n - 1 - j.val) * l) + l + dy1' := by omega
        have hcomb := can_min_mul l k2 (n - 1 - j.val) z dy1' (by omega) hb2
        have : k2 + (n - 1 - j.val) = n - 1 - j.val + k2 := by omega
        rw [this] at hcomb; omega
  · rw [canGR_on_conn hb (by omega) shifted hbv hk1, canGL_on_box hb shifted a hi]; dsimp only [canInBoxL] at hi
    by_cases hk1n : k1 = n
    · rw [hk1n, prefSum_all, ← hsum]; rw [canGL_on_box hb shifted a hi] at hL3S; omega
    · have := hk1.hle; have hhi1 := hk1.hhi (by omega)
      set dy2 := p2.2 - ((n + i.val) * (b + l) + b)
      have h4 : (canXL m shifted i + 1) * (b + l) = canXL m shifted i * (b + l) + b + l := by rw [Nat.succ_mul]; omega
      have hpa : 3 * prefSum a i.val ≤ 2 * (i.val * l) := by
        have := prefSum_diff_le ha (Nat.zero_le _) (le_of_lt i.isLt); rw [prefSum_zero] at this; simpa using this
      have hremB : 3 * (∑ u : Fin n, bv u - prefSum bv k1) ≤ 2 * ((n - k1) * l) := by
        have := prefSum_diff_le hbv hk1.hle (le_refl n); rw [prefSum_all] at this; exact this
      have hleSB : prefSum bv k1 ≤ ∑ u : Fin n, bv u := by rw [← prefSum_all]; exact prefSum_mono bv hk1.hle
      have hstepA := prefSum_step a i; have hleSA : prefSum a (i.val + 1) ≤ ∑ u : Fin n, bv u := by rw [← hsum, ← prefSum_all]; exact prefSum_mono a i.isLt
      have hy_dist : (n - k1 + i.val) * l + dy2 ≤ p2.2 - p1.2 := by
        have h1 : k1 * (b + l) + (n - k1 + i.val) * (b + l) = (n + i.val) * (b + l) := by rw [← Nat.add_mul]; congr 1; omega
        have h2 : (n - k1 + i.val) * l ≤ (n - k1 + i.val) * (b + l) := Nat.mul_le_mul_left _ (by omega)
        omega
      set t2 := min (3 * a i) ((p2.1 - (canXL m shifted i * (b + l) + b)) + dy2)
      set z := (3 * prefSum a i.val + t2) - 3 * prefSum bv k1
      have hb2 : z ≤ 2 * (i.val * l) + l + dy2 := by omega
      have hcomb := can_min_mul l (n - k1) i.val z dy2 (by omega) hb2; omega
  · rw [canGR_on_conn hb (by omega) shifted hbv hk1, canGL_on_conn hb (by omega) shifted ha hk2]
    by_cases hk1n : k1 = n
    · rw [hk1n, prefSum_all, ← hsum]; rw [canGL_on_conn hb (by omega) shifted ha hk2] at hL3S; omega
    · rcases Nat.eq_zero_or_pos k2 with rfl | hk2pos
      · rw [prefSum_zero]; omega
      · have := hk1.hle; have := hk2.hle; have hhi1 := hk1.hhi (by omega); have hlo2 := hk2.hlo hk2pos
        have hpa : 3 * prefSum a k2 ≤ 2 * (k2 * l) := by
          have := prefSum_diff_le ha (Nat.zero_le k2) hk2.hle; rw [prefSum_zero] at this; simpa using this
        have hremB : 3 * (∑ u : Fin n, bv u - prefSum bv k1) ≤ 2 * ((n - k1) * l) := by
          have := prefSum_diff_le hbv hk1.hle (le_refl n); rw [prefSum_all] at this; exact this
        have hleSB : prefSum bv k1 ≤ ∑ u : Fin n, bv u := by rw [← prefSum_all]; exact prefSum_mono bv hk1.hle
        have hleSA : prefSum a k2 ≤ ∑ u : Fin n, bv u := by rw [← hsum, ← prefSum_all]; exact prefSum_mono a hk2.hle
        set z := 3 * prefSum a k2 - 3 * prefSum bv k1
        have hcomb := can_min_mul l (n - k1) k2 z 0 (by omega) (by omega)
        have h1 : k1 * (b + l) + (n - k1 + k2) * (b + l) = (n + k2) * (b + l) := by rw [← Nat.add_mul]; congr 1; omega
        have h2 : (n - k1 + k2) * (b + l) = (n - k1 + k2) * b + (n - k1 + k2) * l := by ring
        have h3 : b ≤ (n - k1 + k2) * b := Nat.le_mul_of_pos_left b (by omega)
        omega

private lemma can_lip_LR_box {m n b l : ℕ} (hm : 0 < m) (hn : 0 < n) (hb : 0 < b) (hl : 2 ≤ l) (shifted : Bool)
    {a : Fin m → ℕ} {bv : Fin n → ℕ} (ha : ∀ i, 3 * a i ≤ 2 * l) (hbv : ∀ j, 3 * bv j ≤ 2 * l)
    (hsum : ∑ i : Fin m, a i = ∑ j : Fin n, bv j)
    (hcut : shifted = true → a ⟨m - 1, by omega⟩ + bv ⟨0, hn⟩ ≤ ∑ i : Fin m, a i)
    {p1 p2 : ℕ × ℕ} {i : Fin m} {j : Fin n}
    (hi : canInBoxL m n b l shifted i p1) (hj : canInBoxR m n b l shifted j p2) :
    canGR m n b l shifted bv p2 ≤ canGL m n b l shifted a p1 + (p2.1 - p1.1) + (p2.2 - p1.2) := by
  rw [canGL_on_box hb shifted a hi, canGR_on_box hb shifted bv hj]; dsimp only [canInBoxL, canInBoxR] at hi hj
  set dx1' := (canXL m shifted i + 1) * (b + l) - p1.1
  set dx2 := p2.1 - (canXR m n shifted j * (b + l) + b)
  have h4 : (canXL m shifted i + 1) * (b + l) = canXL m shifted i * (b + l) + b + l := by rw [Nat.succ_mul]; omega
  have h5 : (j.val + 1) * (b + l) = j.val * (b + l) + b + l := by rw [Nat.succ_mul]; omega
  have hstepA := prefSum_step a i; have hleSA : prefSum a (i.val + 1) ≤ ∑ u : Fin m, a u := by rw [← prefSum_all]; exact prefSum_mono a i.isLt
  have hstepB := prefSum_step bv j; have hleSB : prefSum bv (j.val + 1) ≤ ∑ u : Fin m, a u := by rw [hsum, ← prefSum_all]; exact prefSum_mono bv j.isLt
  have hai := ha i
  set t1 := min (3 * a i) ((p1.1 - (canXL m shifted i * (b + l) + b)) + (p1.2 - ((n + i.val) * (b + l) + b)))
  set t2 := min (3 * bv j) (dx2 + (p2.2 - (j.val * (b + l) + b)))
  by_cases hsh : shifted = true ∧ (i.val = m - 1 ∨ j.val = 0)
  · rcases hsh with ⟨hsh_eq, him | hj0⟩
    · have hc := hcut hsh_eq
      have htotA : prefSum a (m - 1) + a ⟨m - 1, by omega⟩ = ∑ u : Fin m, a u := by
        rw [← prefSum_all]; have := prefSum_step a ⟨m - 1, by omega⟩; have hsub : m - 1 + 1 = m := by omega
        dsimp only at this; rw [hsub] at this; exact this.symm
      have hpb1 : prefSum bv 1 = bv ⟨0, hn⟩ := by exact prefSum_one hn bv
      have hi_eq : i = ⟨m - 1, by omega⟩ := Fin.ext him
      have hpa_ge : bv ⟨0, hn⟩ ≤ prefSum a i.val := by rw [him]; omega
      rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
      · have hj_eq : j = ⟨0, hn⟩ := Fin.ext hj0
        rw [hj0, prefSum_zero, mul_zero, zero_add]; dsimp only [t2] at *; rw [hj_eq]; omega
      · have hxli : canXL m shifted i = m := by dsimp only [canXL]; rw [if_pos ⟨hsh_eq, him⟩]
        have hxrj : canXR m n shifted j = m + j.val := by dsimp only [canXR]; rw [if_neg (by omega)]
        have hpb_diff := prefSum_diff_le hbv (show 1 ≤ j.val by omega) (le_of_lt j.isLt)
        have hpb_le := prefSum_mono bv (show 1 ≤ j.val by omega)
        have hpref_next : prefSum a (i.val + 1) = ∑ u : Fin m, a u := by rw [← prefSum_all]; congr 1; omega
        have hx_dist : (j.val - 1) * l + dx1' + dx2 ≤ p2.1 - p1.1 := by
          have h1 : (canXL m shifted i + 1) * (b + l) + (j.val - 1) * (b + l) = canXR m n shifted j * (b + l) := by
            rw [hxli, hxrj, ← Nat.add_mul]; congr 1; omega
          have h2 : (j.val - 1) * l ≤ (j.val - 1) * (b + l) := Nat.mul_le_mul_left _ (by omega)
          omega
        by_cases hcaseA : 3 * a i ≤ (p1.1 - (canXL m shifted i * (b + l) + b)) + (p1.2 - ((n + i.val) * (b + l) + b))
        · have ht1 : t1 = 3 * a i := min_eq_left hcaseA; omega
        · have ht1 : t1 = (p1.1 - (canXL m shifted i * (b + l) + b)) + (p1.2 - ((n + i.val) * (b + l) + b)) := min_eq_right (le_of_lt (not_le.mp hcaseA))
          set z := (3 * prefSum bv j.val + t2) - (3 * prefSum a i.val + t1)
          have hb1 : z ≤ l + dx1' := by omega
          have hb2 : z ≤ 2 * ((j.val - 1) * l) + dx1' + dx2 := by rw [hpb1] at hpb_diff hpb_le; omega
          rcases Nat.eq_zero_or_pos (j.val - 1) with hj1 | hj1
          · rw [hj1] at hb2 hx_dist; simp at hb2 hx_dist; omega
          · have : l ≤ (j.val - 1) * l := Nat.le_mul_of_pos_left l hj1; omega
    · by_cases him : i.val = m - 1
      · have hc := hcut hsh_eq
        have htotA : prefSum a (m - 1) + a ⟨m - 1, by omega⟩ = ∑ u : Fin m, a u := by
          rw [← prefSum_all]; have := prefSum_step a ⟨m - 1, by omega⟩; have hsub : m - 1 + 1 = m := by omega
          dsimp only at this; rw [hsub] at this; exact this.symm
        have hi_eq : i = ⟨m - 1, by omega⟩ := Fin.ext him
        have hj_eq : j = ⟨0, hn⟩ := Fin.ext hj0
        rw [hj0, prefSum_zero, mul_zero, zero_add]; rw [hi_eq]; dsimp only [t2] at *; rw [hj_eq]; omega
      · have hc := hcut hsh_eq
        have htotA : prefSum a (m - 1) + a ⟨m - 1, by omega⟩ = ∑ u : Fin m, a u := by
          rw [← prefSum_all]; have := prefSum_step a ⟨m - 1, by omega⟩; have hsub : m - 1 + 1 = m := by omega
          dsimp only at this; rw [hsub] at this; exact this.symm
        have hj_eq : j = ⟨0, hn⟩ := Fin.ext hj0
        have hbv0_le : bv j ≤ prefSum a (m - 1) := by rw [hj_eq]; omega
        have hxli : canXL m shifted i = i.val := by dsimp only [canXL]; rw [if_neg (by omega)]
        have hxrj : canXR m n shifted j = m - 1 := by dsimp only [canXR]; rw [if_pos ⟨hsh_eq, hj0⟩]
        have hremA : 3 * (prefSum a (m - 1) - prefSum a (i.val + 1)) ≤ 2 * ((m - 2 - i.val) * l) := by
          have := prefSum_diff_le ha (show i.val + 1 ≤ m - 1 by omega) (by omega)
          have hsub : m - 1 - (i.val + 1) = m - 2 - i.val := by omega
          rw [hsub] at this; exact this
        have hle_m1 := prefSum_mono a (show i.val + 1 ≤ m - 1 by omega)
        have hx_dist : (m - 2 - i.val) * l + dx1' + dx2 ≤ p2.1 - p1.1 := by
          have h1 : (canXL m shifted i + 1) * (b + l) + (m - 2 - i.val) * (b + l) = canXR m n shifted j * (b + l) := by
            rw [hxli, hxrj, ← Nat.add_mul]; congr 1; omega
          have h2 : (m - 2 - i.val) * l ≤ (m - 2 - i.val) * (b + l) := Nat.mul_le_mul_left _ (by omega)
          omega
        rw [hj0, prefSum_zero, mul_zero, zero_add]
        by_cases hcaseA : 3 * a i ≤ (p1.1 - (canXL m shifted i * (b + l) + b)) + (p1.2 - ((n + i.val) * (b + l) + b))
        · have ht1 : t1 = 3 * a i := min_eq_left hcaseA
          set z := t2 - (3 * prefSum a i.val + t1)
          have hb1 : z ≤ 2 * ((m - 2 - i.val) * l) := by omega
          rcases Nat.eq_zero_or_pos (m - 2 - i.val) with hm2 | hm2
          · rw [hm2] at hb1; simp at hb1; omega
          · have : l ≤ (m - 2 - i.val) * l := Nat.le_mul_of_pos_left l hm2; omega
        · have ht1 : t1 = (p1.1 - (canXL m shifted i * (b + l) + b)) + (p1.2 - ((n + i.val) * (b + l) + b)) := min_eq_right (le_of_lt (not_le.mp hcaseA))
          omega
  · have hxli : canXL m shifted i = i.val := by dsimp only [canXL]; rw [if_neg]; intro ⟨h1, h2⟩; exact hsh ⟨h1, Or.inl h2⟩
    have hxrj : canXR m n shifted j = m + j.val := by dsimp only [canXR]; rw [if_neg]; intro ⟨h1, h2⟩; exact hsh ⟨h1, Or.inr h2⟩
    have hpb : 3 * prefSum bv j.val ≤ 2 * (j.val * l) := by
      have := prefSum_diff_le hbv (Nat.zero_le _) (le_of_lt j.isLt); rw [prefSum_zero] at this; simpa using this
    have hremA : 3 * (∑ u : Fin m, a u - prefSum a (i.val + 1)) ≤ 2 * ((m - 1 - i.val) * l) := by
      have := prefSum_diff_le ha i.isLt (le_refl m); rw [prefSum_all] at this
      have hsub : m - (i.val + 1) = m - 1 - i.val := by omega
      rw [hsub] at this; exact this
    have hx_dist : (m - 1 - i.val + j.val) * l + dx1' + dx2 ≤ p2.1 - p1.1 := by
      have h1 : (canXL m shifted i + 1) * (b + l) + (m - 1 - i.val + j.val) * (b + l) = canXR m n shifted j * (b + l) := by
        rw [hxli, hxrj, ← Nat.add_mul]; congr 1; omega
      have h2 : (m - 1 - i.val + j.val) * l ≤ (m - 1 - i.val + j.val) * (b + l) := Nat.mul_le_mul_left _ (by omega)
      omega
    by_cases hcaseA : 3 * a i ≤ (p1.1 - (canXL m shifted i * (b + l) + b)) + (p1.2 - ((n + i.val) * (b + l) + b))
    · have ht1 : t1 = 3 * a i := min_eq_left hcaseA
      set z := (3 * prefSum bv j.val + t2) - (3 * prefSum a i.val + t1)
      have hb2 : z ≤ 2 * (j.val * l) + l + dx2 := by omega
      have hcomb := can_min_mul l (m - 1 - i.val) j.val z dx2 (by omega) hb2; omega
    · have ht1 : t1 = (p1.1 - (canXL m shifted i * (b + l) + b)) + (p1.2 - ((n + i.val) * (b + l) + b)) := min_eq_right (le_of_lt (not_le.mp hcaseA))
      set z := (3 * prefSum bv j.val + t2) - (3 * prefSum a i.val + t1)
      have hb1 : z ≤ 2 * (j.val * l) + dx1' + dx2 := by omega
      have hb2 : z ≤ 2 * ((m - 1 - i.val) * l) + l + dx1' := by omega
      have hcomb : z ≤ (m - 1 - i.val + j.val) * l + dx1' + dx2 := by
        by_cases h : j.val ≤ m - 1 - i.val
        · have : 2 * (j.val * l) ≤ (m - 1 - i.val + j.val) * l := by rw [← mul_assoc]; exact Nat.mul_le_mul_right l (by omega)
          omega
        · have : 2 * ((m - 1 - i.val) * l) + l ≤ (m - 1 - i.val + j.val) * l := by
            have heq : 2 * ((m - 1 - i.val) * l) + l = (2 * (m - 1 - i.val) + 1) * l := by ring
            rw [heq]; exact Nat.mul_le_mul_right l (by omega)
          omega
      omega

private lemma can_lip_LR_conn {m n b l : ℕ} (hm : 0 < m) (hn : 0 < n) (hb : 0 < b) (hl : 2 ≤ l) (shifted : Bool)
    {a : Fin m → ℕ} {bv : Fin n → ℕ} (ha : ∀ i, 3 * a i ≤ 2 * l) (hbv : ∀ j, 3 * bv j ≤ 2 * l)
    (hsum : ∑ i : Fin m, a i = ∑ j : Fin n, bv j)
    (hcut : shifted = true → a ⟨m - 1, by omega⟩ + bv ⟨0, hn⟩ ≤ ∑ i : Fin m, a i)
    {p1 p2 : ℕ × ℕ} (hp1 : canIsOnL m n b l hm shifted p1) (hp2 : canIsOnR m n b l shifted p2) :
    canGR m n b l shifted bv p2 ≤ canGL m n b l shifted a p1 + (p2.1 - p1.1) + (p2.2 - p1.2) := by
  have hR3S := can_gR_le_3S hn hb hl shifted hbv hp2
  rcases can_classify_L hm hb hl shifted hp1 with ⟨i, hi⟩ | ⟨k1, hk1⟩ <;>
  rcases can_classify_R hn hb hl shifted hp2 with ⟨j, hj⟩ | ⟨k2, hk2⟩
  · exact can_lip_LR_box hm hn hb hl shifted ha hbv hsum hcut hi hj
  · rw [canGL_on_box hb shifted a hi, canGR_on_conn hb (by omega) shifted hbv hk2]; dsimp only [canInBoxL] at hi
    rcases Nat.eq_zero_or_pos k2 with rfl | hk2pos
    · rw [prefSum_zero]; omega
    · have := hk2.hle; have hlo2 := hk2.hlo hk2pos
      set dx1' := (canXL m shifted i + 1) * (b + l) - p1.1
      have h4 : (canXL m shifted i + 1) * (b + l) = canXL m shifted i * (b + l) + b + l := by rw [Nat.succ_mul]; omega
      have hstepA := prefSum_step a i; have hleSA : prefSum a (i.val + 1) ≤ ∑ u : Fin m, a u := by rw [← prefSum_all]; exact prefSum_mono a i.isLt
      have hleSB : prefSum bv k2 ≤ ∑ u : Fin m, a u := by rw [hsum, ← prefSum_all]; exact prefSum_mono bv hk2.hle
      have hai := ha i
      set t1 := min (3 * a i) ((p1.1 - (canXL m shifted i * (b + l) + b)) + (p1.2 - ((n + i.val) * (b + l) + b)))
      by_cases hshm : shifted = true ∧ i.val = m - 1
      · rcases hshm with ⟨hsh_eq, him⟩
        have hc := hcut hsh_eq
        have htotA : prefSum a (m - 1) + a ⟨m - 1, by omega⟩ = ∑ u : Fin m, a u := by
          rw [← prefSum_all]; have := prefSum_step a ⟨m - 1, by omega⟩; have hsub : m - 1 + 1 = m := by omega
          dsimp only at this; rw [hsub] at this; exact this.symm
        have hpb1 : prefSum bv 1 = bv ⟨0, hn⟩ := by exact prefSum_one hn bv
        have hi_eq : i = ⟨m - 1, by omega⟩ := Fin.ext him
        have hpa_ge : prefSum bv 1 ≤ prefSum a i.val := by rw [him, hpb1]; omega
        have hpref_next : prefSum a (i.val + 1) = ∑ u : Fin m, a u := by rw [← prefSum_all]; congr 1; omega
        by_cases hk2_1 : k2 = 1
        · rw [hk2_1]; omega
        · have hxli : canXL m shifted i = m := by dsimp only [canXL]; rw [if_pos ⟨hsh_eq, him⟩]
          have hxr_ge : m + k2 ≤ canXR m n shifted ⟨k2 - 1, by omega⟩ + 1 := by cases shifted <;> simp only [canXR, Bool.false_eq_true, false_and, true_and, ↓reduceIte] <;> (try split_ifs) <;> ((try dsimp only at *); omega)
          have hx_dist : (k2 - 1) * l + dx1' ≤ p2.1 - p1.1 := by
            have h1 : (canXL m shifted i + 1) * (b + l) + (k2 - 1) * (b + l) ≤ (canXR m n shifted ⟨k2 - 1, by omega⟩ + 1) * (b + l) := by
              rw [hxli, ← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
            have h2 : (k2 - 1) * l ≤ (k2 - 1) * (b + l) := Nat.mul_le_mul_left _ (by omega)
            omega
          by_cases hcaseA : 3 * a i ≤ (p1.1 - (canXL m shifted i * (b + l) + b)) + (p1.2 - ((n + i.val) * (b + l) + b))
          · have ht1 : t1 = 3 * a i := min_eq_left hcaseA; omega
          · have ht1 : t1 = (p1.1 - (canXL m shifted i * (b + l) + b)) + (p1.2 - ((n + i.val) * (b + l) + b)) := min_eq_right (le_of_lt (not_le.mp hcaseA))
            have : l ≤ (k2 - 1) * l := Nat.le_mul_of_pos_left l (by omega); omega
      · have hxli : canXL m shifted i = i.val := by dsimp only [canXL]; rw [if_neg]; intro ⟨h1, h2⟩; exact hshm ⟨h1, h2⟩
        have hremA : 3 * (∑ u : Fin m, a u - prefSum a (i.val + 1)) ≤ 2 * ((m - 1 - i.val) * l) := by
          have := prefSum_diff_le ha i.isLt (le_refl m); rw [prefSum_all] at this
          have hsub : m - (i.val + 1) = m - 1 - i.val := by omega
          rw [hsub] at this; exact this
        have hpb : 3 * prefSum bv k2 ≤ 2 * (k2 * l) := by
          have := prefSum_diff_le hbv (Nat.zero_le k2) hk2.hle; rw [prefSum_zero] at this; simpa using this
        by_cases hsh1 : shifted = true ∧ k2 = 1
        · rcases hsh1 with ⟨hsh_eq, rfl⟩
          have him : i.val ≠ m - 1 := fun h => hshm ⟨hsh_eq, h⟩
          have hc := hcut hsh_eq
          have htotA : prefSum a (m - 1) + a ⟨m - 1, by omega⟩ = ∑ u : Fin m, a u := by
            rw [← prefSum_all]; have := prefSum_step a ⟨m - 1, by omega⟩; have hsub : m - 1 + 1 = m := by omega
            dsimp only at this; rw [hsub] at this; exact this.symm
          have hpb1 : prefSum bv 1 = bv ⟨0, hn⟩ := by exact prefSum_one hn bv
          have hrem_m1 : 3 * (prefSum a (m - 1) - prefSum a (i.val + 1)) ≤ 2 * ((m - 2 - i.val) * l) := by
            have := prefSum_diff_le ha (show i.val + 1 ≤ m - 1 by omega) (by omega)
            have hsub : m - 1 - (i.val + 1) = m - 2 - i.val := by omega
            rw [hsub] at this; exact this
          have hle_m1 := prefSum_mono a (show i.val + 1 ≤ m - 1 by omega)
          have hxr0 : canXR m n shifted ⟨0, hn⟩ = m - 1 := by dsimp only [canXR]; rw [if_pos ⟨hsh_eq, rfl⟩]
          have hlo1 : m * (b + l) ≤ p2.1 := by
            have heq : (⟨1 - 1, by omega⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext rfl
            rw [heq, hxr0] at hlo2; have hm_eq : m - 1 + 1 = m := by omega
            rw [hm_eq] at hlo2; exact hlo2.1
          have hx_dist : (m - 1 - i.val) * l + dx1' ≤ p2.1 - p1.1 := by
            have h1 : (canXL m shifted i + 1) * (b + l) + (m - 1 - i.val) * (b + l) = m * (b + l) := by rw [hxli, ← Nat.add_mul]; congr 1; omega
            have h2 : (m - 1 - i.val) * l ≤ (m - 1 - i.val) * (b + l) := Nat.mul_le_mul_left _ (by omega)
            omega
          have hbv0_2l := hbv ⟨0, hn⟩
          by_cases hcaseA : 3 * a i ≤ (p1.1 - (canXL m shifted i * (b + l) + b)) + (p1.2 - ((n + i.val) * (b + l) + b))
          · have ht1 : t1 = 3 * a i := min_eq_left hcaseA
            set z := 3 * prefSum bv 1 - (3 * prefSum a i.val + t1)
            have hb1 : z ≤ 2 * ((m - 2 - i.val) * l) := by dsimp only [z]; rw [hpb1]; omega
            rcases Nat.eq_zero_or_pos (m - 2 - i.val) with hm2 | hm2
            · rw [hm2] at hb1; simp at hb1; omega
            · have : 2 * l ≤ (m - 1 - i.val) * l := Nat.mul_le_mul_right l (by omega); dsimp only [z] at *; rw [hpb1] at *; omega
          · have ht1 : t1 = (p1.1 - (canXL m shifted i * (b + l) + b)) + (p1.2 - ((n + i.val) * (b + l) + b)) := min_eq_right (le_of_lt (not_le.mp hcaseA))
            have : l ≤ (m - 1 - i.val) * l := Nat.le_mul_of_pos_left l (by omega); dsimp only [t1] at *; rw [hpb1]; omega
        · have hxr_ge : m + k2 ≤ canXR m n shifted ⟨k2 - 1, by omega⟩ + 1 := by
            dsimp only [canXR]; split_ifs with h
            · exfalso; exact hsh1 ⟨h.1, by omega⟩
            · omega
          have hx_dist : (m - 1 - i.val + k2) * l + dx1' ≤ p2.1 - p1.1 := by
            have h1 : (canXL m shifted i + 1) * (b + l) + (m - 1 - i.val + k2) * (b + l) ≤ (canXR m n shifted ⟨k2 - 1, by omega⟩ + 1) * (b + l) := by
              rw [hxli, ← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
            have h2 : (m - 1 - i.val + k2) * l ≤ (m - 1 - i.val + k2) * (b + l) := Nat.mul_le_mul_left _ (by omega)
            omega
          by_cases hcaseA : 3 * a i ≤ (p1.1 - (canXL m shifted i * (b + l) + b)) + (p1.2 - ((n + i.val) * (b + l) + b))
          · have ht1 : t1 = 3 * a i := min_eq_left hcaseA
            set z := 3 * prefSum bv k2 - (3 * prefSum a i.val + t1)
            have hcomb := can_min_mul l (m - 1 - i.val) k2 z 0 (by omega) (by omega); omega
          · have ht1 : t1 = (p1.1 - (canXL m shifted i * (b + l) + b)) + (p1.2 - ((n + i.val) * (b + l) + b)) := min_eq_right (le_of_lt (not_le.mp hcaseA))
            set z := 3 * prefSum bv k2 - (3 * prefSum a i.val + t1)
            have hb2 : z ≤ 2 * ((m - 1 - i.val) * l) + l + dx1' := by omega
            have hcomb := can_min_mul l k2 (m - 1 - i.val) z dx1' (by omega) hb2
            have : k2 + (m - 1 - i.val) = m - 1 - i.val + k2 := by omega
            rw [this] at hcomb; omega
  · rw [canGL_on_conn hb (by omega) shifted ha hk1, canGR_on_box hb shifted bv hj]; dsimp only [canInBoxR] at hj
    by_cases hk1m : k1 = m
    · rw [hk1m, prefSum_all, hsum]; rw [canGR_on_box hb shifted bv hj] at hR3S; omega
    · have := hk1.hle; have hhi1 := hk1.hhi (by omega)
      set dx2 := p2.1 - (canXR m n shifted j * (b + l) + b)
      have h5 : (j.val + 1) * (b + l) = j.val * (b + l) + b + l := by rw [Nat.succ_mul]; omega
      have hleSA : prefSum a k1 ≤ ∑ u : Fin m, a u := by rw [← prefSum_all]; exact prefSum_mono a hk1.hle
      have hstepB := prefSum_step bv j; have hleSB : prefSum bv (j.val + 1) ≤ ∑ u : Fin m, a u := by rw [hsum, ← prefSum_all]; exact prefSum_mono bv j.isLt
      set t2 := min (3 * bv j) (dx2 + (p2.2 - (j.val * (b + l) + b)))
      by_cases hsh : shifted = true ∧ (k1 = m - 1 ∨ j.val = 0)
      · rcases hsh with ⟨hsh_eq, hk1m1 | hj0⟩
        · have hc := hcut hsh_eq
          have htotA : prefSum a (m - 1) + a ⟨m - 1, by omega⟩ = ∑ u : Fin m, a u := by
            rw [← prefSum_all]; have := prefSum_step a ⟨m - 1, by omega⟩; have hsub : m - 1 + 1 = m := by omega
            dsimp only at this; rw [hsub] at this; exact this.symm
          have hpb1 : prefSum bv 1 = bv ⟨0, hn⟩ := by exact prefSum_one hn bv
          have hpa_ge : bv ⟨0, hn⟩ ≤ prefSum a k1 := by rw [hk1m1]; omega
          rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
          · have hj_eq : j = ⟨0, hn⟩ := Fin.ext hj0
            rw [hj0, prefSum_zero, mul_zero, zero_add]; dsimp only [t2] at *; rw [hj_eq]; omega
          · have hxlk : canXL m shifted ⟨k1, by omega⟩ = m := by dsimp only [canXL]; rw [if_pos ⟨hsh_eq, hk1m1⟩]
            have hxrj : canXR m n shifted j = m + j.val := by dsimp only [canXR]; rw [if_neg (by omega)]
            have hremA : ∑ u : Fin m, a u - prefSum a k1 = a ⟨m - 1, by omega⟩ := by have hpeq : prefSum a k1 = prefSum a (m - 1) := congrArg (prefSum a) hk1m1; omega
            have h3am := ha ⟨m - 1, by omega⟩
            have hpb_diff := prefSum_diff_le hbv (show 1 ≤ j.val by omega) (le_of_lt j.isLt)
            have hpb_le := prefSum_mono bv (show 1 ≤ j.val by omega)
            have hx_dist : j.val * l + dx2 ≤ p2.1 - p1.1 := by
              have h1 : canXL m shifted ⟨k1, by omega⟩ * (b + l) + j.val * (b + l) = canXR m n shifted j * (b + l) := by rw [hxlk, hxrj, ← Nat.add_mul]
              have h2 : j.val * l ≤ j.val * (b + l) := Nat.mul_le_mul_left _ (by omega)
              omega
            set z := (3 * prefSum bv j.val + t2) - 3 * prefSum a k1
            have hb2 : z ≤ 2 * ((j.val - 1) * l) + l + dx2 := by
              rw [hpb1] at hpb_diff hpb_le; omega
            by_cases hj1 : j.val = 1
            · rw [hj1] at hb2 hx_dist; simp at hb2 hx_dist; omega
            · have : 2 * l ≤ j.val * l := Nat.mul_le_mul_right l (by omega); omega
        · by_cases hk1m1 : k1 = m - 1
          · have hc := hcut hsh_eq
            have htotA : prefSum a (m - 1) + a ⟨m - 1, by omega⟩ = ∑ u : Fin m, a u := by
              rw [← prefSum_all]; have := prefSum_step a ⟨m - 1, by omega⟩; have hsub : m - 1 + 1 = m := by omega
              dsimp only at this; rw [hsub] at this; exact this.symm
            have hj_eq : j = ⟨0, hn⟩ := Fin.ext hj0
            rw [hj0, prefSum_zero, mul_zero, zero_add, hk1m1]; dsimp only [t2] at *; rw [hj_eq]; omega
          · have hxlk : canXL m shifted ⟨k1, by omega⟩ = k1 := by dsimp only [canXL]; rw [if_neg (by omega)]
            have hxrj : canXR m n shifted j = m - 1 := by dsimp only [canXR]; rw [if_pos ⟨hsh_eq, hj0⟩]
            have hx_dist : (m - 1 - k1) * l + dx2 ≤ p2.1 - p1.1 := by
              have h1 : canXL m shifted ⟨k1, by omega⟩ * (b + l) + (m - 1 - k1) * (b + l) = canXR m n shifted j * (b + l) := by
                rw [hxlk, hxrj, ← Nat.add_mul]; congr 1; omega
              have h2 : (m - 1 - k1) * l ≤ (m - 1 - k1) * (b + l) := Nat.mul_le_mul_left _ (by omega)
              omega
            have : l ≤ (m - 1 - k1) * l := Nat.le_mul_of_pos_left l (by omega)
            rw [hj0, prefSum_zero, mul_zero, zero_add]; omega
      · have hxlk : canXL m shifted ⟨k1, by omega⟩ = k1 := by dsimp only [canXL]; rw [if_neg]; intro ⟨h1, h2⟩; exact hsh ⟨h1, Or.inl h2⟩
        have hxrj : canXR m n shifted j = m + j.val := by dsimp only [canXR]; rw [if_neg]; intro ⟨h1, h2⟩; exact hsh ⟨h1, Or.inr h2⟩
        have hremA : 3 * (∑ u : Fin m, a u - prefSum a k1) ≤ 2 * ((m - k1) * l) := by
          have := prefSum_diff_le ha hk1.hle (le_refl m); rw [prefSum_all] at this; exact this
        have hpb : 3 * prefSum bv j.val ≤ 2 * (j.val * l) := by
          have := prefSum_diff_le hbv (Nat.zero_le _) (le_of_lt j.isLt); rw [prefSum_zero] at this; simpa using this
        have hx_dist : (m - k1 + j.val) * l + dx2 ≤ p2.1 - p1.1 := by
          have h1 : canXL m shifted ⟨k1, by omega⟩ * (b + l) + (m - k1 + j.val) * (b + l) = canXR m n shifted j * (b + l) := by
            rw [hxlk, hxrj, ← Nat.add_mul]; congr 1; omega
          have h2 : (m - k1 + j.val) * l ≤ (m - k1 + j.val) * (b + l) := Nat.mul_le_mul_left _ (by omega)
          omega
        set z := (3 * prefSum bv j.val + t2) - 3 * prefSum a k1
        have hb2 : z ≤ 2 * (j.val * l) + l + dx2 := by omega
        have hcomb := can_min_mul l (m - k1) j.val z dx2 (by omega) hb2; omega
  · rw [canGL_on_conn hb (by omega) shifted ha hk1, canGR_on_conn hb (by omega) shifted hbv hk2]
    by_cases hk1m : k1 = m
    · rw [hk1m, prefSum_all, hsum]; rw [canGR_on_conn hb (by omega) shifted hbv hk2] at hR3S; omega
    · rcases Nat.eq_zero_or_pos k2 with rfl | hk2pos
      · rw [prefSum_zero]; omega
      · have := hk1.hle; have := hk2.hle; have hhi1 := hk1.hhi (by omega); have hlo2 := hk2.hlo hk2pos
        have hleSA : prefSum a k1 ≤ ∑ u : Fin m, a u := by rw [← prefSum_all]; exact prefSum_mono a hk1.hle
        have hleSB : prefSum bv k2 ≤ ∑ u : Fin m, a u := by rw [hsum, ← prefSum_all]; exact prefSum_mono bv hk2.hle
        by_cases hsh : shifted = true ∧ (k1 = m - 1 ∨ k2 = 1)
        · rcases hsh with ⟨hsh_eq, hk1m1 | hk2_1⟩
          · have hc := hcut hsh_eq
            have htotA : prefSum a (m - 1) + a ⟨m - 1, by omega⟩ = ∑ u : Fin m, a u := by
              rw [← prefSum_all]; have := prefSum_step a ⟨m - 1, by omega⟩; have hsub : m - 1 + 1 = m := by omega
              dsimp only at this; rw [hsub] at this; exact this.symm
            have hpb1 : prefSum bv 1 = bv ⟨0, hn⟩ := by exact prefSum_one hn bv
            have hpa_ge : prefSum bv 1 ≤ prefSum a k1 := by rw [hk1m1, hpb1]; omega
            by_cases hk2_1 : k2 = 1
            · rw [hk2_1]; omega
            · have hxlk : canXL m shifted ⟨k1, by omega⟩ = m := by dsimp only [canXL]; rw [if_pos ⟨hsh_eq, hk1m1⟩]
              have hxr_ge : m + k2 ≤ canXR m n shifted ⟨k2 - 1, by omega⟩ + 1 := by cases shifted <;> simp only [canXR, Bool.false_eq_true, false_and, true_and, ↓reduceIte] <;> (try split_ifs) <;> ((try dsimp only at *); omega)
              have hremA : ∑ u : Fin m, a u - prefSum a k1 = a ⟨m - 1, by omega⟩ := by have hpeq : prefSum a k1 = prefSum a (m - 1) := congrArg (prefSum a) hk1m1; omega
              have h3am := ha ⟨m - 1, by omega⟩
              have h1 : canXL m shifted ⟨k1, by omega⟩ * (b + l) + k2 * (b + l) ≤ (canXR m n shifted ⟨k2 - 1, by omega⟩ + 1) * (b + l) := by
                rw [hxlk, ← Nat.add_mul]; exact Nat.mul_le_mul_right _ hxr_ge
              have h2 : k2 * (b + l) = k2 * b + k2 * l := by ring
              have h3 : b ≤ k2 * b := Nat.le_mul_of_pos_left b hk2pos
              have h4 : 2 * l ≤ k2 * l := Nat.mul_le_mul_right l (by omega)
              omega
          · by_cases hk1m1 : k1 = m - 1
            · have hc := hcut hsh_eq
              have htotA : prefSum a (m - 1) + a ⟨m - 1, by omega⟩ = ∑ u : Fin m, a u := by
                rw [← prefSum_all]; have := prefSum_step a ⟨m - 1, by omega⟩; have hsub : m - 1 + 1 = m := by omega
                dsimp only at this; rw [hsub] at this; exact this.symm
              have hpb1 : prefSum bv 1 = bv ⟨0, hn⟩ := by exact prefSum_one hn bv
              rw [hk1m1, hk2_1, hpb1]; omega
            · have hpb1 : prefSum bv 1 = bv ⟨0, hn⟩ := by exact prefSum_one hn bv
              have hxlk : canXL m shifted ⟨k1, by omega⟩ = k1 := by dsimp only [canXL]; rw [if_neg (by omega)]
              have hxr0 : canXR m n shifted ⟨0, hn⟩ = m - 1 := by dsimp only [canXR]; rw [if_pos ⟨hsh_eq, rfl⟩]
              have hlo1 : m * (b + l) ≤ p2.1 := by
                have heq : (⟨k2 - 1, by omega⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext (by dsimp only; omega)
                rw [heq, hxr0] at hlo2; have hm_eq : m - 1 + 1 = m := by omega
                rw [hm_eq] at hlo2; exact hlo2.1
              have h1 : canXL m shifted ⟨k1, by omega⟩ * (b + l) + (m - k1) * (b + l) = m * (b + l) := by
                rw [hxlk, ← Nat.add_mul]; congr 1; omega
              have h2 : (m - k1) * (b + l) = (m - k1) * b + (m - k1) * l := by ring
              have h3 : b ≤ (m - k1) * b := Nat.le_mul_of_pos_left b (by omega)
              have h4 : 2 * l ≤ (m - k1) * l := Nat.mul_le_mul_right l (by omega)
              have hbv0 := hbv ⟨0, hn⟩; rw [hk2_1, hpb1]; omega
        · have hxlk : canXL m shifted ⟨k1, by omega⟩ = k1 := by dsimp only [canXL]; rw [if_neg]; intro ⟨h1, h2⟩; exact hsh ⟨h1, Or.inl h2⟩
          have hxr_ge : m + k2 ≤ canXR m n shifted ⟨k2 - 1, by omega⟩ + 1 := by
            dsimp only [canXR]; split_ifs with h
            · exfalso; exact hsh ⟨h.1, Or.inr (by omega)⟩
            · omega
          have hremA : 3 * (∑ u : Fin m, a u - prefSum a k1) ≤ 2 * ((m - k1) * l) := by
            have := prefSum_diff_le ha hk1.hle (le_refl m); rw [prefSum_all] at this; exact this
          have hpb : 3 * prefSum bv k2 ≤ 2 * (k2 * l) := by
            have := prefSum_diff_le hbv (Nat.zero_le k2) hk2.hle; rw [prefSum_zero] at this; simpa using this
          set z := 3 * prefSum bv k2 - 3 * prefSum a k1
          have hcomb := can_min_mul l (m - k1) k2 z 0 (by omega) (by omega)
          have h1 : canXL m shifted ⟨k1, by omega⟩ * (b + l) + (m - k1 + k2) * (b + l) ≤ (canXR m n shifted ⟨k2 - 1, by omega⟩ + 1) * (b + l) := by
            rw [hxlk, ← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
          have h2 : (m - k1 + k2) * (b + l) = (m - k1 + k2) * b + (m - k1 + k2) * l := by ring
          have h3 : b ≤ (m - k1 + k2) * b := Nat.le_mul_of_pos_left b (by omega)
          omega

private lemma can_not_mesh {b l : ℕ} (ix iy x y : ℕ)
    (hx1 : ix * (b + l) + b < x) (hx2 : x < (ix + 1) * (b + l))
    (hy1 : iy * (b + l) + b < y) (hy2 : y < (iy + 1) * (b + l)) : ¬ mesh b l x y := by
  intro hmsh
  have hpx : x % (b + l) = x - ix * (b + l) := by
    have : x = ix * (b + l) + (x - ix * (b + l)) := by omega
    have hlt : x - ix * (b + l) < b + l := by rw [Nat.succ_mul] at hx2; omega
    conv_lhs => rw [this]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  have hpy : y % (b + l) = y - iy * (b + l) := by
    have : y = iy * (b + l) + (y - iy * (b + l)) := by omega
    have hlt : y - iy * (b + l) < b + l := by rw [Nat.succ_mul] at hy2; omega
    conv_lhs => rw [this]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  dsimp only [mesh] at hmsh; omega

private lemma can_legal {m n b l : ℕ} (hm : 0 < m) (hn : 0 < n) (hb : 0 < b) (hl : 2 ≤ l) (shifted : Bool)
    {a : Fin m → ℕ} {bv : Fin n → ℕ} (ha : ∀ i, 3 * a i ≤ 2 * l) (hbv : ∀ j, 3 * bv j ≤ 2 * l)
    {g : ℕ → ℕ → ℕ}
    (hgL : ∀ p, canIsOnL m n b l hm shifted p → g p.1 p.2 = canGL m n b l shifted a p)
    (hgR : ∀ p, canIsOnR m n b l shifted p → g p.1 p.2 = canGR m n b l shifted bv p)
    (hgx : ∀ x y, g (x + 1) y = g x y ∨ g (x + 1) y = g x y + 1)
    (hgy : ∀ x y, g x (y + 1) = g x y ∨ g x (y + 1) = g x y + 1) :
    legal (m + n) b l (colorOf (fun x y => if canYBot m n b l shifted x ≤ y ∧ y ≤ canYTop m n b l hm shifted x then Fin.ofNat 3 (g x y) else 0)) := by
  let c : ℕ → ℕ → Fin 3 := fun x y =>
    if canYBot m n b l shifted x ≤ y ∧ y ≤ canYTop m n b l hm shifted x then Fin.ofNat 3 (g x y) else 0
  have hof3 : ∀ k : ℕ, Fin.ofNat 3 (3 * k) = 0 := fun k => by apply Fin.ext; simp
  intro x hxD y hyD hmesh
  constructor
  · intro hxlt hmesh1
    apply ne_colorOf (by omega)
    by_cases h0 : canYBot m n b l shifted x ≤ y ∧ y ≤ canYTop m n b l hm shifted x
    · by_cases h1 : canYBot m n b l shifted (x + 1) ≤ y ∧ y ≤ canYTop m n b l hm shifted (x + 1)
      · rw [if_pos h0, if_pos h1]
        rcases hgx x y with heq | heq
        · left; rw [heq]
        · right; rw [heq]; apply Fin.ext; simp [Fin.val_add]
      · have hyt_le := le_trans h0.2 (canYTop_mono hm shifted (by omega : x ≤ x + 1))
        have hyb_lt : y < canYBot m n b l shifted (x + 1) := by omega
        have honR : canIsOnR m n b l shifted (x, y) := ⟨hxD, hyD, Or.inr ⟨hxlt, h0.1, le_of_lt hyb_lt⟩⟩
        have hc0 : c x y = 0 := by
          dsimp only [c]; rw [if_pos h0, hgR (x, y) honR]
          rcases can_classify_R hn hb hl shifted honR with ⟨j, hj⟩ | ⟨k, hk⟩
          · have hj_box := hj; dsimp only [canInBoxR] at hj
            have hxe : x = canXR m n shifted j * (b + l) + b := by
              by_contra hne
              have hge : (j.val + 1) * (b + l) ≤ canYBot m n b l shifted x := by
                dsimp only [canYBot]
                have := Finset.le_sup (f := fun u : Fin n => if canXR m n shifted u * (b + l) + b < x then (u.val + 1) * (b + l) else 0) (Finset.mem_univ j)
                rw [if_pos (by omega)] at this; exact this
              have hyb1 : canYBot m n b l shifted (x + 1) ≤ (j.val + 1) * (b + l) := by
                dsimp only [canYBot]; rw [Finset.sup_le_iff]; intro u _
                split_ifs with hu
                · by_cases huj : u.val ≤ j.val
                  · exact Nat.mul_le_mul_right _ (by omega)
                  · have := canXR_mono (m := m) shifted (j1 := j) (j2 := u) (by omega)
                    have := Nat.mul_le_mul_right (b + l) (show canXR m n shifted j + 1 ≤ canXR m n shifted u by omega)
                    omega
                · exact Nat.zero_le _
              omega
            by_cases hy_eq : y = j.val * (b + l) + b
            · rw [canGR_on_box hb shifted bv hj_box, hxe, hy_eq]; simp [hof3]
            · by_cases hy_top : y = (j.val + 1) * (b + l)
              · have hyb1 : canYBot m n b l shifted (x + 1) ≤ (j.val + 1) * (b + l) := by
                  dsimp only [canYBot]; rw [Finset.sup_le_iff]; intro u _
                  split_ifs with hu
                  · by_cases huj : u.val ≤ j.val
                    · exact Nat.mul_le_mul_right _ (by omega)
                    · have := canXR_mono (m := m) shifted (j1 := j) (j2 := u) (by omega)
                      have := Nat.mul_le_mul_right (b + l) (show canXR m n shifted j + 1 ≤ canXR m n shifted u by omega)
                      have : canXR m n shifted j * (b + l) + b < (canXR m n shifted j + 1) * (b + l) := by rw [Nat.succ_mul]; omega
                      omega
                  · exact Nat.zero_le _
                omega
              · exfalso
                have hlt1 : x + 1 < (canXR m n shifted j + 1) * (b + l) := by rw [hxe, Nat.succ_mul]; omega
                exact can_not_mesh (canXR m n shifted j) j.val (x + 1) y (by omega) hlt1 (by omega) (by omega) hmesh1
          · rw [canGR_on_conn hb (by omega) shifted hbv hk]; exact hof3 _
        left; dsimp only [c] at hc0; rw [if_neg h1]; exact hc0.symm
    · by_cases h1 : canYBot m n b l shifted (x + 1) ≤ y ∧ y ≤ canYTop m n b l hm shifted (x + 1)
      · have hyb_le := le_trans (canYBot_mono shifted (by omega : x ≤ x + 1)) h1.1
        have hyt_lt : canYTop m n b l hm shifted x < y := by omega
        have honL : canIsOnL m n b l hm shifted (x + 1, y) := ⟨by omega, hyD, Or.inr ⟨by omega, by simpa using le_of_lt hyt_lt, h1.2⟩⟩
        have hc1 : c (x + 1) y = 0 := by
          dsimp only [c]; rw [if_pos h1, hgL (x + 1, y) honL]
          rcases can_classify_L hm hb hl shifted honL with ⟨i, hi⟩ | ⟨k, hk⟩
          · have hi_box := hi; dsimp only [canInBoxL] at hi
            by_cases hx_lo : x + 1 = canXL m shifted i * (b + l) + b
            · by_cases hy_lo : y = (n + i.val) * (b + l) + b
              · rw [canGL_on_box hb shifted a hi_box, hx_lo, hy_lo]; simp [hof3]
              · have hyt1 := canYTop_eq_box (n := n) (b := b) (l := l) hm (show 1 ≤ l by omega) shifted i (x := x + 1) (by omega) (by rw [hx_lo, Nat.succ_mul]; omega)
                omega
            · by_cases hx_hi : x + 1 = (canXL m shifted i + 1) * (b + l)
              · by_cases hy_hi : y = (n + i.val + 1) * (b + l)
                · rw [canGL_on_box hb shifted a hi_box, hx_hi, hy_hi]
                  have hstep : ((canXL m shifted i + 1) * (b + l) - (canXL m shifted i * (b + l) + b)) +
                      ((n + i.val + 1) * (b + l) - ((n + i.val) * (b + l) + b)) = 2 * l := by rw [Nat.succ_mul, Nat.succ_mul]; omega
                  rw [hstep, min_eq_left (ha i), show 3 * prefSum a i.val + 3 * a i = 3 * (prefSum a i.val + a i) by ring]; exact hof3 _
                · by_cases hy_lo : y = (n + i.val) * (b + l) + b
                  · have hytx := canYTop_eq_box (n := n) (b := b) (l := l) hm (show 1 ≤ l by omega) shifted i (x := x) (by rw [Nat.succ_mul] at hx_hi; omega) (by omega); omega
                  · exfalso
                    have hgt1 : canXL m shifted i * (b + l) + b < x := by rw [Nat.succ_mul] at hx_hi; omega
                    exact can_not_mesh (canXL m shifted i) (n + i.val) x y hgt1 (by omega) (by omega) (by omega) hmesh
              · have hytx := canYTop_eq_box (n := n) (b := b) (l := l) hm (show 1 ≤ l by omega) shifted i (x := x) (by omega) (by omega)
                have hyt1 := canYTop_eq_box (n := n) (b := b) (l := l) hm (show 1 ≤ l by omega) shifted i (x := x + 1) (by omega) (by omega)
                omega
          · rw [canGL_on_conn hb (by omega) shifted ha hk]; exact hof3 _
        left; dsimp only [c] at hc1; rw [if_neg h0]; exact hc1
      · left; rw [if_neg h0, if_neg h1]
  · intro hylt hmesh1
    apply ne_colorOf (by omega)
    by_cases h0 : canYBot m n b l shifted x ≤ y ∧ y ≤ canYTop m n b l hm shifted x
    · by_cases h1 : canYBot m n b l shifted x ≤ y + 1 ∧ y + 1 ≤ canYTop m n b l hm shifted x
      · rw [if_pos h0, if_pos h1]
        rcases hgy x y with heq | heq
        · left; rw [heq]
        · right; rw [heq]; apply Fin.ext; simp [Fin.val_add]
      · have hyeq : y = canYTop m n b l hm shifted x := by omega
        have honL : canIsOnL m n b l hm shifted (x, y) := ⟨hxD, hyD, Or.inl hyeq⟩
        have hc0 : c x y = 0 := by
          dsimp only [c]; rw [if_pos h0, hgL (x, y) honL]
          rcases canYTop_eval (m := m) (n := n) (b := b) (l := l) hm (show 1 ≤ l by omega) shifted x with ⟨_, hyt⟩ | ⟨i, h1', h2', hyt⟩ | ⟨h0', hyt⟩ | ⟨i, hi1, h1', h2', hyt⟩
          · omega
          · by_cases hx_lo : x = canXL m shifted i * (b + l) + b
            · have hbox : canInBoxL m n b l shifted i (x, y) := ⟨by omega, by omega, by omega, by rw [hyeq, hyt, Nat.succ_mul]; omega⟩
              rw [canGL_on_box hb shifted a hbox, hx_lo, hyeq, hyt]; simp [hof3]
            · exfalso
              have hy1_lt : y + 1 < (n + i.val + 1) * (b + l) := by rw [hyeq, hyt, Nat.succ_mul]; omega
              exact can_not_mesh (canXL m shifted i) (n + i.val) x (y + 1) (by omega) h2' (by omega) hy1_lt hmesh1
          · have hconn : canOnConnL m n b l shifted 0 (x, y) := ⟨Nat.zero_le m, fun h => absurd h (lt_irrefl 0), fun _ => ⟨by omega, by (have : (n + 0) * (b + l) = n * (b + l) := by ring); omega⟩⟩
            rw [canGL_on_conn hb (by omega) shifted ha hconn]; exact hof3 _
          · have hconn : canOnConnL m n b l shifted (i.val + 1) (x, y) := by
              have hassoc : n + (i.val + 1) = n + i.val + 1 := by omega
              refine ⟨by omega, fun _ => ?_, fun _ => ⟨by omega, by rw [hassoc]; omega⟩⟩
              have heq : (⟨i.val + 1 - 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
              rw [heq]; exact ⟨h1', by rw [hassoc]; omega⟩
            rw [canGL_on_conn hb (by omega) shifted ha hconn]; exact hof3 _
        left; dsimp only [c] at hc0; rw [if_neg h1]; exact hc0.symm
    · by_cases h1 : canYBot m n b l shifted x ≤ y + 1 ∧ y + 1 ≤ canYTop m n b l hm shifted x
      · have hyeq : y + 1 = canYBot m n b l shifted x := by omega
        have honR : canIsOnR m n b l shifted (x, y + 1) := ⟨hxD, by omega, Or.inl hyeq⟩
        have hc1 : c x (y + 1) = 0 := by
          dsimp only [c]; rw [if_pos h1, hgR (x, y + 1) honR]
          rcases canYBot_eval (m := m) (n := n) (b := b) (l := l) hn shifted x with ⟨_, hyb⟩ | ⟨hlast, hyb⟩ | ⟨j, hj1, h1', h2', hyb⟩
          · omega
          · by_cases hx_hi : x < (canXR m n shifted ⟨n - 1, by omega⟩ + 1) * (b + l)
            · exfalso
              have hsub : n - 1 + 1 = n := by omega
              have hy_gt : (n - 1) * (b + l) + b < y := by
                have : (n - 1) * (b + l) + (b + l) = n * (b + l) := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hn]
                omega
              exact can_not_mesh (canXR m n shifted ⟨n - 1, by omega⟩) (n - 1) x y hlast hx_hi hy_gt (by rw [hsub]; omega) hmesh
            · have hconn : canOnConnR m n b l shifted n (x, y + 1) := ⟨le_refl n, fun _ => ⟨by omega, by omega⟩, fun h => absurd h (lt_irrefl n)⟩
              rw [canGR_on_conn hb (by omega) shifted hbv hconn]; exact hof3 _
          · by_cases hx_hi : x < (canXR m n shifted j + 1) * (b + l)
            · exfalso
              have hy_gt : j.val * (b + l) + b < y := by (have : (j.val + 1) * (b + l) = j.val * (b + l) + b + l := by ring); omega
              exact can_not_mesh (canXR m n shifted j) j.val x y h1' hx_hi hy_gt (by omega) hmesh
            · have hconn : canOnConnR m n b l shifted (j.val + 1) (x, y + 1) := by
                refine ⟨by omega, fun _ => ?_, fun _ => ⟨h2', by omega⟩⟩
                have heq : (⟨j.val + 1 - 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
                rw [heq]; exact ⟨by omega, by omega⟩
              rw [canGR_on_conn hb (by omega) shifted hbv hconn]; exact hof3 _
        left; dsimp only [c] at hc1; rw [if_neg h0]; exact hc1
      · left; rw [if_neg h0, if_neg h1]

private lemma can_rim {m n b l : ℕ} (hm : 0 < m) (hn : 0 < n) (hb : 0 < b) (hl : 2 ≤ l) (shifted : Bool)
    {S : ℕ} {g : ℕ → ℕ → ℕ}
    (hg0 : ∀ p, canIsRim0 m n b l hn shifted p → g p.1 p.2 = 0)
    (hgS : ∀ p, canIsRimS m n b l hm shifted p → g p.1 p.2 = 3 * S) :
    rim (m + n) b l (colorOf (fun x y => if canYBot m n b l shifted x ≤ y ∧ y ≤ canYTop m n b l hm shifted x then Fin.ofNat 3 (g x y) else 0)) := by
  have hof3 : ∀ k : ℕ, Fin.ofNat 3 (3 * k) = 0 := fun k => by apply Fin.ext; simp
  intro x hxD y hyD hrim
  have hc0 : (if canYBot m n b l shifted x ≤ y ∧ y ≤ canYTop m n b l hm shifted x then Fin.ofNat 3 (g x y) else 0) = 0 := by
    split_ifs with hmem
    · rcases hrim with rfl | rfl | rfl | rfl
      · have hyt0 := canYTop_eq_zero (n := n) (b := b) (l := l) hm (show 1 ≤ l by omega) shifted (x := 0) (by omega)
        rw [hg0 (0, y) (Or.inl ⟨rfl, by omega⟩)]; rfl
      · have hxr := Nat.mul_lt_mul_of_pos_right (canXR_lt_s (n := n) hm shifted ⟨n - 1, by omega⟩) (show 0 < b + l by omega)
        have hybD := canYBot_eq_last (m := m) (b := b) (l := l) hn shifted (x := (m + n) * (b + l) + b) (by omega)
        rw [hgS ((m + n) * (b + l) + b, y) (Or.inr ⟨rfl, by omega, hyD⟩)]; exact hof3 _
      · have hx0 : x ≤ canXR m n shifted ⟨0, hn⟩ * (b + l) + b := by
          rcases canYBot_eval (m := m) (n := n) (b := b) (l := l) hn shifted x with ⟨h0, _⟩ | ⟨_, hyb⟩ | ⟨j, _, _, _, hyb⟩
          · exact h0
          · have : 0 < n * (b + l) := Nat.mul_pos hn (by omega); omega
          · have : 0 < (j.val + 1) * (b + l) := Nat.mul_pos (by omega) (by omega); omega
        rw [hg0 (x, 0) (Or.inr ⟨rfl, hx0⟩)]; rfl
      · have hxlast : (canXL m shifted ⟨m - 1, by omega⟩ + 1) * (b + l) ≤ x := by
          rcases canYTop_eval (m := m) (n := n) (b := b) (l := l) hm (show 1 ≤ l by omega) shifted x with ⟨h1, _⟩ | ⟨i, _, _, hyt⟩ | ⟨_, hyt⟩ | ⟨i, _, _, _, hyt⟩
          · exact h1
          · have : (n + i.val) * (b + l) < (m + n) * (b + l) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega); omega
          · have : n * (b + l) < (m + n) * (b + l) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega); omega
          · have : (n + i.val + 1) * (b + l) ≤ (m + n) * (b + l) := Nat.mul_le_mul_right _ (by omega); omega
        rw [hgS (x, (m + n) * (b + l) + b) (Or.inl ⟨rfl, hxlast, hxD⟩)]; exact hof3 _
    · rfl
  dsimp only [colorOf]; rw [hc0, add_zero]; simp

private lemma can_around {m n b l : ℕ} (hm : 0 < m) (hn : 0 < n) (hb : 0 < b) (hl : 2 ≤ l) (shifted : Bool)
    {a : Fin m → ℕ} {bv : Fin n → ℕ} (ha : ∀ i, 3 * a i ≤ 2 * l) (hbv : ∀ j, 3 * bv j ≤ 2 * l)
    {g : ℕ → ℕ → ℕ}
    (hgL : ∀ p, canIsOnL m n b l hm shifted p → g p.1 p.2 = canGL m n b l shifted a p)
    (hgR : ∀ p, canIsOnR m n b l shifted p → g p.1 p.2 = canGR m n b l shifted bv p)
    (hgx : ∀ x y, g (x + 1) y = g x y ∨ g (x + 1) y = g x y + 1)
    (hgy : ∀ x y, g x (y + 1) = g x y ∨ g x (y + 1) = g x y + 1)
    (h : Fin (m + n) × Fin (m + n)) :
    around l (colorOf (fun x y => if canYBot m n b l shifted x ≤ y ∧ y ≤ canYTop m n b l hm shifted x then Fin.ofNat 3 (g x y) else 0))
      (h.1.val * (b + l) + b) (h.2.val * (b + l) + b) =
    6 * ((∑ i : Fin m, if h.1.val = canXL m shifted i ∧ h.2.val = n + i.val then -(a i : ℤ) else 0) +
         (∑ j : Fin n, if h.1.val = canXR m n shifted j ∧ h.2.val = j.val then (bv j : ℤ) else 0)) := by
  let c : ℕ → ℕ → Fin 3 := fun x y =>
    if canYBot m n b l shifted x ≤ y ∧ y ≤ canYTop m n b l hm shifted x then Fin.ofNat 3 (g x y) else 0
  have hof3 : ∀ k : ℕ, Fin.ofNat 3 (3 * k) = 0 := fun k => by apply Fin.ext; simp
  rcases h with ⟨ix, iy⟩
  set x0 := ix.val * (b + l) + b
  set y0 := iy.val * (b + l) + b
  have hx1_eq : x0 + l = (ix.val + 1) * (b + l) := by dsimp only [x0]; rw [Nat.succ_mul]; omega
  have hy1_eq : y0 + l = (iy.val + 1) * (b + l) := by dsimp only [y0]; rw [Nat.succ_mul]; omega
  have hx1_leD : x0 + l ≤ (m + n) * (b + l) + b := by have := Nat.mul_le_mul_right (b + l) (show ix.val + 1 ≤ m + n by omega); omega
  have hy1_leD : y0 + l ≤ (m + n) * (b + l) + b := by have := Nat.mul_le_mul_right (b + l) (show iy.val + 1 ≤ m + n by omega); omega
  by_cases hLhole : ∃ i : Fin m, ix.val = canXL m shifted i ∧ iy.val = n + i.val
  · rcases hLhole with ⟨i, hix, hiy⟩
    have hw : (∑ u : Fin m, if ix.val = canXL m shifted u ∧ iy.val = n + u.val then -(a u : ℤ) else 0) +
        (∑ j : Fin n, if ix.val = canXR m n shifted j ∧ iy.val = j.val then (bv j : ℤ) else 0) = -(a i : ℤ) := by
      have s1 : (∑ u : Fin m, if ix.val = canXL m shifted u ∧ iy.val = n + u.val then -(a u : ℤ) else 0) = -(a i : ℤ) := by
        rw [Finset.sum_eq_single i]
        · rw [if_pos ⟨hix, hiy⟩]
        · intro u _ hne; rw [if_neg]; intro ⟨_, hy'⟩; exact hne (Fin.ext (by omega))
        · intro h'; exact absurd (Finset.mem_univ i) h'
      have s2 : (∑ j : Fin n, if ix.val = canXR m n shifted j ∧ iy.val = j.val then (bv j : ℤ) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro j _; rw [if_neg]; intro ⟨_, hy'⟩; omega
      rw [s1, s2, add_zero]
    rw [hw]
    have hyt_bot : ∀ t < l, canYTop m n b l hm shifted (x0 + t) = y0 := by
      intro t ht; rw [canYTop_eq_box hm (by omega) shifted i (by dsimp only [x0]; rw [hix]; omega) (by rw [← hix, ← hx1_eq]; omega)]
      dsimp only [y0]; rw [hiy]
    have hyt_right : y0 + l ≤ canYTop m n b l hm shifted (x0 + l) := by
      dsimp only [canYTop]; split_ifs
      · exact hy1_leD
      · apply le_trans _ (le_max_right _ _)
        have hmem := Finset.le_sup (f := fun u : Fin m =>
          if (canXL m shifted u + 1) * (b + l) ≤ x0 + l then (n + u.val + 1) * (b + l)
          else if canXL m shifted u * (b + l) + b ≤ x0 + l then (n + u.val) * (b + l) + b else 0) (Finset.mem_univ i)
        have hcond : (canXL m shifted i + 1) * (b + l) ≤ x0 + l := by rw [hx1_eq, hix]
        rw [if_pos hcond] at hmem; rw [hy1_eq, hiy]; exact hmem
    have hyb_lt : ∀ x, canYBot m n b l shifted x < y0 := fun x => by
      have := canYBot_le (m := m) (n := n) (b := b) (l := l) shifted x
      have := Nat.mul_le_mul_right (b + l) (show n ≤ iy.val by omega); dsimp only [y0]; omega
    have hbot_in : ∀ t ≤ l, c (x0 + t) y0 = Fin.ofNat 3 (g (x0 + t) y0) := fun t ht => by
      dsimp only [c]; refine if_pos ⟨le_of_lt (hyb_lt _), ?_⟩
      rcases Nat.lt_or_eq_of_le ht with h | rfl
      · rw [hyt_bot t h]
      · omega
    have hright_in : ∀ t ≤ l, c (x0 + l) (y0 + t) = Fin.ofNat 3 (g (x0 + l) (y0 + t)) := fun t ht => by
      dsimp only [c]; rw [if_pos ⟨by have := hyb_lt (x0 + l); omega, by omega⟩]
    have hg_bl : g x0 y0 = 3 * prefSum a i.val := by
      have honL : canIsOnL m n b l hm shifted (x0, y0) := ⟨by omega, by omega, Or.inl (hyt_bot 0 (by omega)).symm⟩
      have hbox : canInBoxL m n b l shifted i (x0, y0) :=
        ⟨by dsimp only [x0]; rw [hix], by rw [← hix, ← hx1_eq]; omega, by dsimp only [y0]; rw [hiy], by rw [← hiy, ← hy1_eq]; omega⟩
      rw [hgL _ honL, canGL_on_box hb shifted a hbox]; dsimp only [x0, y0]; rw [hix, hiy]; simp
    have hg_tr : g (x0 + l) (y0 + l) = 3 * prefSum a i.val + 3 * a i := by
      have hyt_prev : canYTop m n b l hm shifted (x0 + l - 1) = y0 := by
        have hprev := hyt_bot (l - 1) (by omega)
        have heq : x0 + (l - 1) = x0 + l - 1 := by omega
        rw [heq] at hprev; exact hprev
      have honL : canIsOnL m n b l hm shifted (x0 + l, y0 + l) := ⟨hx1_leD, hy1_leD, Or.inr ⟨by omega, by dsimp only; rw [hyt_prev]; omega, hyt_right⟩⟩
      have hbox : canInBoxL m n b l shifted i (x0 + l, y0 + l) :=
        ⟨by dsimp only [x0]; rw [hix]; omega, by rw [hx1_eq, hix], by dsimp only [y0]; rw [hiy]; omega, by rw [hy1_eq, hiy]⟩
      rw [hgL _ honL, canGL_on_box hb shifted a hbox]; dsimp only [x0, y0]; rw [hix, hiy]
      have hstep : (canXL m shifted i * (b + l) + b + l - (canXL m shifted i * (b + l) + b)) +
          ((n + i.val) * (b + l) + b + l - ((n + i.val) * (b + l) + b)) = 2 * l := by omega
      rw [hstep, min_eq_left (ha i)]
    have hleft_0 : ∀ t ≤ l, c x0 (y0 + t) = 0 := fun t ht => by
      rcases Nat.eq_zero_or_pos t with rfl | htpos
      · have := hbot_in 0 (Nat.zero_le l); simp only [add_zero] at this ⊢; rw [this, hg_bl]; exact hof3 _
      · dsimp only [c]; rw [if_neg]; intro ⟨_, hle⟩; have := hyt_bot 0 (by omega); simp at this; omega
    have htop_0 : ∀ t ≤ l, c (x0 + t) (y0 + l) = 0 := fun t ht => by
      rcases Nat.lt_or_eq_of_le ht with hlt | heq
      · dsimp only [c]; rw [if_neg]; intro ⟨_, hle⟩; have := hyt_bot t hlt; omega
      · rw [heq, hright_in l (le_refl l), hg_tr, show 3 * prefSum a i.val + 3 * a i = 3 * (prefSum a i.val + a i) by ring]; exact hof3 _
    dsimp only [around]
    rw [hx_of_step hbot_in (fun t _ => hgx (x0 + t) y0), vy_of_step hright_in (fun t _ => hgy (x0 + l) (y0 + t)),
        hx_zero htop_0, vy_zero hleft_0, hg_bl, hg_tr]; push_cast; ring
  · by_cases hRhole : ∃ j : Fin n, ix.val = canXR m n shifted j ∧ iy.val = j.val
    · rcases hRhole with ⟨j, hix, hiy⟩
      have hw : (∑ u : Fin m, if ix.val = canXL m shifted u ∧ iy.val = n + u.val then -(a u : ℤ) else 0) +
          (∑ u : Fin n, if ix.val = canXR m n shifted u ∧ iy.val = u.val then (bv u : ℤ) else 0) = (bv j : ℤ) := by
        have s1 : (∑ u : Fin m, if ix.val = canXL m shifted u ∧ iy.val = n + u.val then -(a u : ℤ) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro u _; rw [if_neg]; intro ⟨_, hy'⟩; omega
        have s2 : (∑ u : Fin n, if ix.val = canXR m n shifted u ∧ iy.val = u.val then (bv u : ℤ) else 0) = (bv j : ℤ) := by
          rw [Finset.sum_eq_single j]
          · rw [if_pos ⟨hix, hiy⟩]
          · intro u _ hne; rw [if_neg]; intro ⟨_, hy'⟩; exact hne (Fin.ext (by omega))
          · intro h'; exact absurd (Finset.mem_univ j) h'
        rw [s1, s2, zero_add]
      rw [hw]
      have hyb_top : ∀ t, 0 < t → t ≤ l → canYBot m n b l shifted (x0 + t) = y0 + l := by
        intro t htpos htle
        by_cases hj1 : j.val + 1 < n
        · have hlt := canXR_mono (m := m) shifted (j1 := j) (j2 := ⟨j.val + 1, hj1⟩) (by dsimp only; omega)
          have hle := Nat.mul_le_mul_right (b + l) (show canXR m n shifted j + 1 ≤ canXR m n shifted ⟨j.val + 1, hj1⟩ by omega)
          rw [canYBot_eq_gap shifted j hj1 (by dsimp only [x0]; rw [hix]; omega) (by rw [← hix, ← hx1_eq] at hle; omega), hy1_eq, hiy]
        · have heq : (⟨n - 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
          rw [canYBot_eq_last hn shifted (by rw [heq]; dsimp only [x0]; rw [hix]; omega), hy1_eq, hiy]; congr 1; omega
      have hyb_left : canYBot m n b l shifted x0 ≤ y0 := by
        dsimp only [canYBot]; rw [Finset.sup_le_iff]; intro u _
        split_ifs with hu
        · have hlt : u.val < j.val := by
            by_contra hge
            have := Nat.mul_le_mul_right (b + l) (canXR_le_mono (m := m) shifted (j1 := j) (j2 := u) (by omega))
            dsimp only [x0] at hu; rw [hix] at hu; omega
          have := Nat.mul_le_mul_right (b + l) (show u.val + 1 ≤ j.val by omega); dsimp only [y0]; rw [hiy]; omega
        · exact Nat.zero_le _
      have hyt_gt : ∀ x, y0 + l < canYTop m n b l hm shifted x := fun x => by
        have := canYTop_ge (n := n) (b := b) (l := l) hm shifted x
        have := Nat.mul_le_mul_right (b + l) (show iy.val + 1 ≤ n by omega); rw [hy1_eq]; omega
      have hleft_in : ∀ t ≤ l, c x0 (y0 + t) = Fin.ofNat 3 (g x0 (y0 + t)) := fun t ht => by
        dsimp only [c]; rw [if_pos ⟨by omega, by have := hyt_gt x0; omega⟩]
      have htop_in : ∀ t ≤ l, c (x0 + t) (y0 + l) = Fin.ofNat 3 (g (x0 + t) (y0 + l)) := fun t ht => by
        dsimp only [c]; refine if_pos ⟨?_, le_of_lt (hyt_gt _)⟩
        rcases Nat.eq_zero_or_pos t with rfl | htpos
        · simp; omega
        · rw [hyb_top t htpos ht]
      have hg_bl : g x0 y0 = 3 * prefSum bv j.val := by
        have honR : canIsOnR m n b l shifted (x0, y0) := ⟨by omega, by omega, Or.inr ⟨by omega, hyb_left, by dsimp only; (have := hyb_top 1 (by omega) (by omega)); omega⟩⟩
        have hbox : canInBoxR m n b l shifted j (x0, y0) :=
          ⟨by dsimp only [x0]; rw [hix], by rw [← hix, ← hx1_eq]; omega, by dsimp only [y0]; rw [hiy], by rw [← hiy, ← hy1_eq]; omega⟩
        rw [hgR _ honR, canGR_on_box hb shifted bv hbox]; dsimp only [x0, y0]; rw [hix, hiy]; simp
      have hg_tr : g (x0 + l) (y0 + l) = 3 * prefSum bv j.val + 3 * bv j := by
        have honR : canIsOnR m n b l shifted (x0 + l, y0 + l) := ⟨hx1_leD, hy1_leD, Or.inl (hyb_top l (by omega) (le_refl l)).symm⟩
        have hbox : canInBoxR m n b l shifted j (x0 + l, y0 + l) :=
          ⟨by dsimp only [x0]; rw [hix]; omega, by rw [hx1_eq, hix], by dsimp only [y0]; rw [hiy]; omega, by rw [hy1_eq, hiy]⟩
        rw [hgR _ honR, canGR_on_box hb shifted bv hbox]; dsimp only [x0, y0]; rw [hix, hiy]
        have hstep : (canXR m n shifted j * (b + l) + b + l - (canXR m n shifted j * (b + l) + b)) +
            (j.val * (b + l) + b + l - (j.val * (b + l) + b)) = 2 * l := by omega
        rw [hstep, min_eq_left (hbv j)]
      have hbot_0 : ∀ t ≤ l, c (x0 + t) y0 = 0 := fun t ht => by
        rcases Nat.eq_zero_or_pos t with rfl | htpos
        · have := hleft_in 0 (Nat.zero_le l); simp only [add_zero] at this ⊢; rw [this, hg_bl]; exact hof3 _
        · dsimp only [c]; rw [if_neg]; intro ⟨hle, _⟩; have := hyb_top t htpos ht; omega
      have hright_0 : ∀ t ≤ l, c (x0 + l) (y0 + t) = 0 := fun t ht => by
        rcases Nat.lt_or_eq_of_le ht with hlt | heq
        · dsimp only [c]; rw [if_neg]; intro ⟨hle, _⟩; have := hyb_top l (by omega) (le_refl l); omega
        · rw [heq, htop_in l (le_refl l), hg_tr, show 3 * prefSum bv j.val + 3 * bv j = 3 * (prefSum bv j.val + bv j) by ring]; exact hof3 _
      dsimp only [around]
      rw [hx_zero hbot_0, vy_zero hright_0,
          hx_of_step htop_in (fun t _ => hgx (x0 + t) (y0 + l)),
          vy_of_step hleft_in (fun t _ => hgy x0 (y0 + t)), hg_bl, hg_tr]; push_cast; ring
    ·
      have hw : (∑ u : Fin m, if ix.val = canXL m shifted u ∧ iy.val = n + u.val then -(a u : ℤ) else 0) +
          (∑ u : Fin n, if ix.val = canXR m n shifted u ∧ iy.val = u.val then (bv u : ℤ) else 0) = 0 := by
        have s1 : (∑ u : Fin m, if ix.val = canXL m shifted u ∧ iy.val = n + u.val then -(a u : ℤ) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro u _; rw [if_neg]; intro h'; exact hLhole ⟨u, h'⟩
        have s2 : (∑ u : Fin n, if ix.val = canXR m n shifted u ∧ iy.val = u.val then (bv u : ℤ) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro u _; rw [if_neg]; intro h'; exact hRhole ⟨u, h'⟩
        rw [s1, s2, add_zero]
      rw [hw, mul_zero]
      by_cases hall : canYBot m n b l shifted (x0 + l) ≤ y0 ∧ y0 + l ≤ canYTop m n b l hm shifted x0
      · have hbot_in : ∀ t ≤ l, c (x0 + t) y0 = Fin.ofNat 3 (g (x0 + t) y0) := fun t ht => by
          dsimp only [c]; rw [if_pos ⟨le_trans (canYBot_mono shifted (by omega)) hall.1, le_trans (by omega) (le_trans hall.2 (canYTop_mono hm shifted (by omega)))⟩]
        have htop_in : ∀ t ≤ l, c (x0 + t) (y0 + l) = Fin.ofNat 3 (g (x0 + t) (y0 + l)) := fun t ht => by
          dsimp only [c]; rw [if_pos ⟨le_trans (canYBot_mono (m := m) (n := n) (b := b) (l := l) shifted (show x0 + t ≤ x0 + l by omega)) (by omega), le_trans hall.2 (canYTop_mono hm shifted (by omega))⟩]
        have hleft_in : ∀ t ≤ l, c x0 (y0 + t) = Fin.ofNat 3 (g x0 (y0 + t)) := fun t ht => by
          dsimp only [c]; rw [if_pos ⟨le_trans (canYBot_mono (m := m) (n := n) (b := b) (l := l) shifted (show x0 ≤ x0 + l by omega)) (by omega), by omega⟩]
        have hright_in : ∀ t ≤ l, c (x0 + l) (y0 + t) = Fin.ofNat 3 (g (x0 + l) (y0 + t)) := fun t ht => by
          dsimp only [c]; rw [if_pos ⟨by omega, le_trans (by omega) (le_trans hall.2 (canYTop_mono hm shifted (by omega)))⟩]
        dsimp only [around]
        rw [hx_of_step hbot_in (fun t _ => hgx (x0 + t) y0), vy_of_step hright_in (fun t _ => hgy (x0 + l) (y0 + t)),
            hx_of_step htop_in (fun t _ => hgx (x0 + t) (y0 + l)), vy_of_step hleft_in (fun t _ => hgy x0 (y0 + t))]; ring
      · have hall_zero : ∀ x y, x0 ≤ x → x ≤ x0 + l → y0 ≤ y → y ≤ y0 + l → c x y = 0 := by
          intro x y hx1 hx2 hy1 hy2
          dsimp only [c]; split_ifs with hmem
          · have hcases : canYTop m n b l hm shifted x0 < y0 + l ∨ y0 < canYBot m n b l shifted (x0 + l) := by omega
            rcases hcases with habove | hbelow
            · rcases canYTop_eval (m := m) (n := n) (b := b) (l := l) hm (show 1 ≤ l by omega) shifted x0 with ⟨_, hyt⟩ | ⟨i, h1', h2', hyt⟩ | ⟨h0', hyt⟩ | ⟨i, hi1, h1', h2', hyt⟩
              · omega
              · have hix : ix.val = canXL m shifted i := by
                  have hp : 0 < b + l := by omega
                  have hle1 : canXL m shifted i ≤ ix.val := (Nat.mul_le_mul_right_iff hp).mp (by dsimp only [x0] at h1'; omega)
                  have hlt2 : ix.val < canXL m shifted i + 1 := (Nat.mul_lt_mul_right hp).mp (by dsimp only [x0] at h2'; omega)
                  omega
                have hiy_gt : n + i.val < iy.val := by
                  have hge : n + i.val ≤ iy.val := by
                    by_contra hlt; have := Nat.mul_le_mul_right (b + l) (show iy.val + 1 ≤ n + i.val by omega); rw [hy1_eq] at habove; omega
                  have hne : iy.val ≠ n + i.val := fun heq => hLhole ⟨i, hix, heq⟩; omega
                have hi1 : i.val + 1 < m := by omega
                have hlt_x := canXL_mono shifted (i1 := i) (i2 := ⟨i.val + 1, hi1⟩) (by dsimp only; omega)
                have hyt_hi := canYTop_eq_gap (n := n) (b := b) (l := l) hm (show 1 ≤ l by omega) shifted i hi1 (x := x0 + l) (by rw [hx1_eq, hix])
                  (by rw [hx1_eq, hix]; have := Nat.mul_le_mul_right (b + l) (show canXL m shifted i + 1 ≤ canXL m shifted ⟨i.val + 1, hi1⟩ by omega); omega)
                have := Nat.mul_le_mul_right (b + l) (show n + i.val + 1 ≤ iy.val by omega)
                have := le_trans hmem.2 (canYTop_mono hm shifted hx2); dsimp only [y0] at hy1; omega
              · have hix_lt : ix.val < canXL m shifted ⟨0, hm⟩ := by
                  by_contra hge; have := Nat.mul_le_mul_right (b + l) (show canXL m shifted ⟨0, hm⟩ ≤ ix.val by omega); dsimp only [x0] at h0'; omega
                have hx1_lt : x0 + l < canXL m shifted ⟨0, hm⟩ * (b + l) + b := by
                  have := Nat.mul_le_mul_right (b + l) (show ix.val + 1 ≤ canXL m shifted ⟨0, hm⟩ by omega); rw [hx1_eq]; omega
                have hyt_hi := canYTop_eq_zero (n := n) (b := b) (l := l) hm (show 1 ≤ l by omega) shifted (x := x0 + l) hx1_lt
                have hiy_ge : n ≤ iy.val := by
                  by_contra hlt; have := Nat.mul_le_mul_right (b + l) (show iy.val + 1 ≤ n by omega); rw [hy1_eq] at habove; omega
                have hy_ge : n * (b + l) + b ≤ y := by
                  have := Nat.mul_le_mul_right (b + l) hiy_ge; dsimp only [y0] at hy1; omega
                have hyt_le : canYTop m n b l hm shifted x ≤ n * (b + l) + b := by
                  have := canYTop_mono (n := n) (b := b) (l := l) hm shifted hx2; omega
                have hyeq : y = canYTop m n b l hm shifted x := by
                  have := canYTop_ge (n := n) (b := b) (l := l) hm shifted x; omega
                have honL : canIsOnL m n b l hm shifted (x, y) := ⟨by omega, by omega, Or.inl hyeq⟩
                have hconn : canOnConnL m n b l shifted 0 (x, y) := ⟨Nat.zero_le m, fun h => absurd h (lt_irrefl 0), fun _ => ⟨by omega, by (have : (n + 0) * (b + l) = n * (b + l) := by ring); omega⟩⟩
                rw [hgL _ honL, canGL_on_conn hb (by omega) shifted ha hconn]; exact hof3 _
              · have hix_lt : ix.val < canXL m shifted ⟨i.val + 1, hi1⟩ := by
                  by_contra hge; have := Nat.mul_le_mul_right (b + l) (show canXL m shifted ⟨i.val + 1, hi1⟩ ≤ ix.val by omega); dsimp only [x0] at h2'; omega
                have hx1_lt : x0 + l < canXL m shifted ⟨i.val + 1, hi1⟩ * (b + l) + b := by
                  have := Nat.mul_le_mul_right (b + l) (show ix.val + 1 ≤ canXL m shifted ⟨i.val + 1, hi1⟩ by omega); rw [hx1_eq]; omega
                have hyt_hi := canYTop_eq_gap (n := n) (b := b) (l := l) hm (show 1 ≤ l by omega) shifted i hi1 (x := x0 + l) (by omega) hx1_lt
                have hiy_ge : n + i.val + 1 ≤ iy.val := by
                  by_contra hlt; have := Nat.mul_le_mul_right (b + l) (show iy.val + 1 ≤ n + i.val + 1 by omega); rw [hy1_eq] at habove; omega
                have := Nat.mul_le_mul_right (b + l) hiy_ge
                have := le_trans hmem.2 (canYTop_mono hm shifted hx2); dsimp only [y0] at hy1; omega
            · rcases canYBot_eval (m := m) (n := n) (b := b) (l := l) hn shifted (x0 + l) with ⟨_, hyb⟩ | ⟨hlast, hyb⟩ | ⟨j, hj1, h1', h2', hyb⟩
              · omega
              · have hiy_lt : iy.val < n := by
                  by_contra hge; have := Nat.mul_le_mul_right (b + l) (show n ≤ iy.val by omega); dsimp only [y0] at hbelow; omega
                by_cases hix_eq : ix.val = canXR m n shifted ⟨n - 1, by omega⟩
                · have hiy_lt' : iy.val < n - 1 := by have hne : iy.val ≠ n - 1 := fun heq => hRhole ⟨⟨n - 1, by omega⟩, hix_eq, heq⟩; omega
                  have hy1_le : y0 + l ≤ (n - 1) * (b + l) := by rw [hy1_eq]; exact Nat.mul_le_mul_right _ (by omega)
                  by_cases hxp : x = x0
                  · have hn_gt : 1 < n := by omega
                    have hlt := canXR_mono (m := m) (n := n) shifted (j1 := ⟨n - 2, by omega⟩) (j2 := ⟨n - 1, by omega⟩) (by dsimp only; omega)
                    have hle := Nat.mul_le_mul_right (b + l) (show canXR m n shifted ⟨n - 2, by omega⟩ + 1 ≤ canXR m n shifted ⟨n - 1, by omega⟩ by omega)
                    have hyb0 : canYBot m n b l shifted x0 = (n - 1) * (b + l) := by
                      have := canYBot_eq_gap (m := m) (n := n) (b := b) (l := l) shifted ⟨n - 2, by omega⟩ (by dsimp only; omega) (x := x0)
                        (by dsimp only [x0]; rw [hix_eq]; (have : (canXR m n shifted ⟨n - 2, by omega⟩ + 1) * (b + l) = canXR m n shifted ⟨n - 2, by omega⟩ * (b + l) + b + l := by ring); omega)
                        (by (have heq : (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)); rw [heq]; dsimp only [x0]; rw [hix_eq])
                      dsimp only at this
                      have hsub : n - 2 + 1 = n - 1 := by omega
                      rw [hsub] at this; exact this
                    have hyeq : y = canYBot m n b l shifted x := by rw [hxp, hyb0] at hmem ⊢; omega
                    have honR : canIsOnR m n b l shifted (x, y) := ⟨by omega, by omega, Or.inl hyeq⟩
                    have hconn : canOnConnR m n b l shifted (n - 1) (x, y) := by
                      refine ⟨by omega, fun _ => ?_, fun _ => ⟨by dsimp only [x0] at hxp; rw [hix_eq] at hxp; omega, by omega⟩⟩
                      have heq : (⟨n - 1 - 1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
                      rw [heq]; exact ⟨by dsimp only [x0] at hxp; rw [hix_eq] at hxp; omega, by rw [hyeq, hxp, hyb0]⟩
                    rw [hgR _ honR, canGR_on_conn hb (by omega) shifted hbv hconn]; exact hof3 _
                  · have hybx := canYBot_eq_last (m := m) (b := b) (l := l) hn shifted (x := x) (by dsimp only [x0] at hx1 hxp; rw [hix_eq] at hx1 hxp; omega)
                    have : (n - 1) * (b + l) < n * (b + l) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega); omega
                · have hix_gt : canXR m n shifted ⟨n - 1, by omega⟩ < ix.val := by
                    have hge : canXR m n shifted ⟨n - 1, by omega⟩ ≤ ix.val := by
                      by_contra hlt; have := Nat.mul_le_mul_right (b + l) (show ix.val + 1 ≤ canXR m n shifted ⟨n - 1, by omega⟩ by omega); rw [hx1_eq] at hlast; omega
                    omega
                  have hle := Nat.mul_le_mul_right (b + l) (show canXR m n shifted ⟨n - 1, by omega⟩ + 1 ≤ ix.val by omega)
                  have hybx := canYBot_eq_last (m := m) (b := b) (l := l) hn shifted (x := x) (by rw [Nat.succ_mul] at hle; dsimp only [x0] at hx1; omega)
                  have hy1_le : y0 + l ≤ n * (b + l) := by rw [hy1_eq]; exact Nat.mul_le_mul_right _ hiy_lt
                  have hyeq : y = canYBot m n b l shifted x := by omega
                  have honR : canIsOnR m n b l shifted (x, y) := ⟨by omega, by omega, Or.inl hyeq⟩
                  have hconn : canOnConnR m n b l shifted n (x, y) := ⟨le_refl n, fun _ => ⟨by dsimp only [x0] at hx1; omega, by omega⟩, fun h => absurd h (lt_irrefl n)⟩
                  rw [hgR _ honR, canGR_on_conn hb (by omega) shifted hbv hconn]; exact hof3 _
              · have hiy_le : iy.val ≤ j.val := by
                  by_contra hgt; have := Nat.mul_le_mul_right (b + l) (show j.val + 1 ≤ iy.val by omega); dsimp only [y0] at hbelow; omega
                by_cases hix_eq : ix.val = canXR m n shifted j
                · have hiy_lt : iy.val < j.val := by have hne : iy.val ≠ j.val := fun heq => hRhole ⟨j, hix_eq, heq⟩; omega
                  have hy1_le : y0 + l ≤ j.val * (b + l) := by rw [hy1_eq]; exact Nat.mul_le_mul_right _ hiy_lt
                  by_cases hxp : x = x0
                  · have hlt := canXR_mono (m := m) (n := n) shifted (j1 := ⟨j.val - 1, by omega⟩) (j2 := j) (by dsimp only; omega)
                    have hle := Nat.mul_le_mul_right (b + l) (show canXR m n shifted ⟨j.val - 1, by omega⟩ + 1 ≤ canXR m n shifted j by omega)
                    have hyb0 : canYBot m n b l shifted x0 = j.val * (b + l) := by
                      have := canYBot_eq_gap (m := m) (n := n) (b := b) (l := l) shifted ⟨j.val - 1, by omega⟩ (by dsimp only; omega) (x := x0)
                        (by dsimp only [x0]; rw [hix_eq]; (have : (canXR m n shifted ⟨j.val - 1, by omega⟩ + 1) * (b + l) = canXR m n shifted ⟨j.val - 1, by omega⟩ * (b + l) + b + l := by ring); omega)
                        (by (have heq : (⟨j.val - 1 + 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)); rw [heq]; dsimp only [x0]; rw [hix_eq])
                      dsimp only at this
                      have hsub : j.val - 1 + 1 = j.val := by omega
                      rw [hsub] at this; exact this
                    have hyeq : y = canYBot m n b l shifted x := by rw [hxp, hyb0] at hmem ⊢; omega
                    have honR : canIsOnR m n b l shifted (x, y) := ⟨by omega, by omega, Or.inl hyeq⟩
                    have hconn : canOnConnR m n b l shifted j.val (x, y) := by
                      refine ⟨le_of_lt j.isLt, fun _ => ⟨by dsimp only [x0] at hxp; rw [hix_eq] at hxp; omega, by rw [hyeq, hxp, hyb0]⟩, fun hk' => ?_⟩
                      have heq : (⟨j.val, hk'⟩ : Fin n) = j := Fin.ext rfl
                      rw [heq]; exact ⟨by dsimp only [x0] at hxp; rw [hix_eq] at hxp; omega, by rw [hyeq, hxp, hyb0]; omega⟩
                    rw [hgR _ honR, canGR_on_conn hb (by omega) shifted hbv hconn]; exact hof3 _
                  · have hybx := canYBot_eq_gap (m := m) (b := b) (l := l) shifted j hj1 (x := x) (by dsimp only [x0] at hx1 hxp; rw [hix_eq] at hx1 hxp; omega) (by omega)
                    have : j.val * (b + l) < (j.val + 1) * (b + l) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega); omega
                · have hix_gt : canXR m n shifted j < ix.val := by
                    have hge : canXR m n shifted j ≤ ix.val := by
                      by_contra hlt; have := Nat.mul_le_mul_right (b + l) (show ix.val + 1 ≤ canXR m n shifted j by omega); rw [hx1_eq] at h1'; omega
                    omega
                  have hle := Nat.mul_le_mul_right (b + l) (show canXR m n shifted j + 1 ≤ ix.val by omega)
                  have hybx := canYBot_eq_gap (m := m) (b := b) (l := l) shifted j hj1 (x := x) (by rw [Nat.succ_mul] at hle; dsimp only [x0] at hx1; omega) (by omega)
                  have hy1_le : y0 + l ≤ (j.val + 1) * (b + l) := by rw [hy1_eq]; exact Nat.mul_le_mul_right _ (by omega)
                  have hyeq : y = canYBot m n b l shifted x := by omega
                  have honR : canIsOnR m n b l shifted (x, y) := ⟨by omega, by omega, Or.inl hyeq⟩
                  have hconn : canOnConnR m n b l shifted (j.val + 1) (x, y) := by
                    refine ⟨by omega, fun _ => ?_, fun _ => ⟨by omega, by omega⟩⟩
                    have heq : (⟨j.val + 1 - 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
                    rw [heq]; exact ⟨by dsimp only [x0] at hx1; omega, by omega⟩
                  rw [hgR _ honR, canGR_on_conn hb (by omega) shifted hbv hconn]; exact hof3 _
          · rfl
        dsimp only [around]
        rw [hx_zero (fun t ht => hall_zero (x0 + t) y0 (by omega) (by omega) (le_refl _) (by omega)),
            vy_zero (fun t ht => hall_zero (x0 + l) (y0 + t) (by omega) (le_refl _) (by omega) (by omega)),
            hx_zero (fun t ht => hall_zero (x0 + t) (y0 + l) (by omega) (by omega) (by omega) (le_refl _)),
            vy_zero (fun t ht => hall_zero x0 (y0 + t) (le_refl _) (by omega) (by omega) (by omega))]; ring

private lemma fits_canonical {m n b l : ℕ} (hm : 0 < m) (hn : 0 < n) (hb : 0 < b) (hl : 2 ≤ l)
    (shifted : Bool) (a : Fin m → ℕ) (bv : Fin n → ℕ)
    (ha : ∀ i, 3 * a i ≤ 2 * l) (hbv : ∀ j, 3 * bv j ≤ 2 * l)
    (hsum : ∑ i : Fin m, a i = ∑ j : Fin n, bv j)
    (hcut : shifted = true → a ⟨m - 1, by omega⟩ + bv ⟨0, hn⟩ ≤ ∑ i : Fin m, a i) :
    fits (m + n) b l (fun h =>
      (∑ i : Fin m, if h.1.val = canXL m shifted i ∧ h.2.val = n + i.val then -(a i : ℤ) else 0) +
      (∑ j : Fin n, if h.1.val = canXR m n shifted j ∧ h.2.val = j.val then (bv j : ℤ) else 0)) := by
  classical
  let D := (m + n) * (b + l) + b
  let S := ∑ i : Fin m, a i
  let Grid := (Finset.range (D + 1)) ×ˢ (Finset.range (D + 1))
  let B : Finset (ℕ × ℕ) := Grid.filter (fun p =>
    canIsOnL m n b l hm shifted p ∨ canIsOnR m n b l shifted p ∨
    canIsRim0 m n b l hn shifted p ∨ canIsRimS m n b l hm shifted p)
  let g0 : ℕ × ℕ → ℕ := fun p =>
    if canIsRim0 m n b l hn shifted p then 0
    else if canIsRimS m n b l hm shifted p then 3 * S
    else if canIsOnL m n b l hm shifted p then canGL m n b l shifted a p
    else canGR m n b l shifted bv p
  have hBne : B.Nonempty := ⟨(0, 0), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
    Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, by omega⟩)))⟩⟩
  have hrim0_not_rimS : ∀ p, canIsRim0 m n b l hn shifted p → ¬ canIsRimS m n b l hm shifted p := by
    rintro p (⟨h1, h2⟩ | ⟨h1, h2⟩) (⟨h3, _, _⟩ | ⟨h3, _, _⟩)
    · have : n * (b + l) < (m + n) * (b + l) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega); omega
    · omega
    · omega
    · have := Nat.mul_lt_mul_of_pos_right (canXR_lt_s hm shifted ⟨0, hn⟩) (show 0 < b + l by omega); omega
  have honL_not_onR : ∀ p, canIsOnL m n b l hm shifted p → ¬ canIsOnR m n b l shifted p := by
    intro p hpL hpR
    have hge : n * (b + l) + b ≤ p.2 := by
      rcases hpL.2.2 with h | ⟨_, h, _⟩
      · rw [h]; exact canYTop_ge hm shifted p.1
      · exact le_trans (canYTop_ge hm shifted _) h
    have hle : p.2 ≤ n * (b + l) := by
      rcases hpR.2.2 with h | ⟨_, _, h⟩
      · rw [h]; exact canYBot_le shifted p.1
      · exact le_trans h (canYBot_le shifted _)
    omega
  have hg0_rim0 : ∀ p, canIsRim0 m n b l hn shifted p → g0 p = 0 := fun p hp => by dsimp only [g0]; rw [if_pos hp]
  have hg0_rimS : ∀ p, canIsRimS m n b l hm shifted p → g0 p = 3 * S := fun p hp => by
    dsimp only [g0]; rw [if_neg (fun h0 => hrim0_not_rimS p h0 hp), if_pos hp]
  have hg0_onL : ∀ p, canIsOnL m n b l hm shifted p → g0 p = canGL m n b l shifted a p := by
    intro p hp; dsimp only [g0]
    by_cases h0 : canIsRim0 m n b l hn shifted p
    · rw [if_pos h0]
      have hge : n * (b + l) + b ≤ p.2 := by
        rcases hp.2.2 with h | ⟨_, h, _⟩
        · rw [h]; exact canYTop_ge hm shifted p.1
        · exact le_trans (canYTop_ge hm shifted _) h
      have hconn : canOnConnL m n b l shifted 0 p := by
        refine ⟨Nat.zero_le m, fun h => absurd h (lt_irrefl 0), fun _ => ?_⟩
        rcases h0 with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact ⟨by omega, h2⟩
        · omega
      rw [canGL_on_conn hb (by omega) shifted ha hconn, prefSum_zero]
    · rw [if_neg h0]
      by_cases hS : canIsRimS m n b l hm shifted p
      · rw [if_pos hS]
        have hconn : canOnConnL m n b l shifted m p := by
          refine ⟨le_refl m, fun _ => ?_, fun h => absurd h (lt_irrefl m)⟩
          rcases hS with ⟨h1, h2, _⟩ | ⟨h1, _, _⟩
          · exact ⟨h2, by (have : (n + m) * (b + l) = (m + n) * (b + l) := by ring); omega⟩
          · have hxl : (canXL m shifted ⟨m - 1, by omega⟩ + 1) * (b + l) ≤ (m + n) * (b + l) :=
              Nat.mul_le_mul_right _ (canXL_lt_s hn shifted _)
            have hytD := canYTop_eq_D (n := n) (b := b) (l := l) hm shifted (x := D) (by dsimp only [D]; omega)
            have hytD1 := canYTop_eq_D (n := n) (b := b) (l := l) hm shifted (x := D - 1) (by dsimp only [D]; omega)
            have hp2_eq : p.2 = D := by rcases hp.2.2 with h | ⟨_, h, _⟩ <;> (rw [h1] at h; try dsimp only [D] at *) <;> omega
            exact ⟨by (try dsimp only [D] at h1); omega, by (have : (n + m) * (b + l) = (m + n) * (b + l) := by ring); (try dsimp only [D] at hp2_eq); omega⟩
        rw [canGL_on_conn hb (by omega) shifted ha hconn, prefSum_all]
      · rw [if_neg hS, if_pos hp]
  have hg0_onR : ∀ p, canIsOnR m n b l shifted p → g0 p = canGR m n b l shifted bv p := by
    intro p hp; dsimp only [g0]
    by_cases h0 : canIsRim0 m n b l hn shifted p
    · rw [if_pos h0]
      have hconn : canOnConnR m n b l shifted 0 p := by
        refine ⟨Nat.zero_le n, fun h => absurd h (lt_irrefl 0), fun _ => ?_⟩
        rcases h0 with ⟨h1, _⟩ | ⟨h1, h2⟩
        · have hyb0 := canYBot_eq_zero (m := m) (b := b) (l := l) hn shifted (x := 0) (by omega)
          have hyb1 := canYBot_eq_zero (m := m) (b := b) (l := l) hn shifted (x := 1) (by omega)
          have hp2_0 : p.2 = 0 := by rcases hp.2.2 with h | ⟨_, _, h⟩ <;> (rw [h1] at h; try simp only [zero_add] at h) <;> omega
          exact ⟨by omega, by omega⟩
        · exact ⟨h2, by omega⟩
      rw [canGR_on_conn hb (by omega) shifted hbv hconn, prefSum_zero]
    · rw [if_neg h0]
      by_cases hS : canIsRimS m n b l hm shifted p
      · rw [if_pos hS]
        have hconn : canOnConnR m n b l shifted n p := by
          refine ⟨le_refl n, fun _ => ?_, fun h => absurd h (lt_irrefl n)⟩
          have hle : p.2 ≤ n * (b + l) := by
            rcases hp.2.2 with h | ⟨_, _, h⟩
            · rw [h]; exact canYBot_le shifted p.1
            · exact le_trans h (canYBot_le shifted _)
          rcases hS with ⟨h1, _, _⟩ | ⟨h1, h2, _⟩
          · have : n * (b + l) < (m + n) * (b + l) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega); omega
          · have hxr : (canXR m n shifted ⟨n - 1, by omega⟩ + 1) * (b + l) ≤ (m + n) * (b + l) :=
              Nat.mul_le_mul_right _ (canXR_lt_s hm shifted _)
            exact ⟨by omega, h2⟩
        rw [canGR_on_conn hb (by omega) shifted hbv hconn, prefSum_all, ← hsum]
      · rw [if_neg hS, if_neg (fun hL => honL_not_onR p hL hp)]
  have hg0_le_3S : ∀ p ∈ B, g0 p ≤ 3 * S := by
    intro p hp; rcases (Finset.mem_filter.mp hp).2 with hL | hR | h0 | hS
    · rw [hg0_onL p hL]; exact can_gL_le_3S hm hb hl shifted ha hL
    · rw [hg0_onR p hR, show S = ∑ j : Fin n, bv j from hsum]; exact can_gR_le_3S hn hb hl shifted hbv hR
    · rw [hg0_rim0 p h0]; exact Nat.zero_le _
    · rw [hg0_rimS p hS]
  have hlip : ∀ p1 ∈ B, ∀ p2 ∈ B, g0 p2 ≤ g0 p1 + (p2.1 - p1.1) + (p2.2 - p1.2) := by
    intro p1 hp1 p2 hp2
    rcases (Finset.mem_filter.mp hp1).2 with h1L | h1R | h1_0 | h1_S
    · rw [hg0_onL p1 h1L]
      rcases (Finset.mem_filter.mp hp2).2 with h2L | h2R | h2_0 | h2_S
      · rw [hg0_onL p2 h2L]; exact can_lip_LL hm hb hl shifted ha h1L h2L
      · rw [hg0_onR p2 h2R]; exact can_lip_LR_conn hm hn hb hl shifted ha hbv hsum hcut h1L h2R
      · rw [hg0_rim0 p2 h2_0]; exact Nat.zero_le _
      · rw [hg0_rimS p2 h2_S]; exact can_lip_L_RimS hm hn hb hl shifted ha hbv hsum hcut h1L h2_S
    · rw [hg0_onR p1 h1R]
      rcases (Finset.mem_filter.mp hp2).2 with h2L | h2R | h2_0 | h2_S
      · rw [hg0_onL p2 h2L]; exact can_lip_RL hm hn hb hl shifted ha hbv hsum h1R h2L
      · rw [hg0_onR p2 h2R]; exact can_lip_RR hn hb hl shifted hbv h1R h2R
      · rw [hg0_rim0 p2 h2_0]; exact Nat.zero_le _
      · rw [hg0_rimS p2 h2_S, show S = ∑ j : Fin n, bv j from hsum]; exact can_lip_R_RimS hm hn hb hl shifted ha hbv hsum h1R h2_S
    · rw [hg0_rim0 p1 h1_0, zero_add]
      rcases (Finset.mem_filter.mp hp2).2 with h2L | h2R | h2_0 | h2_S
      · rw [hg0_onL p2 h2L]; exact can_lip_Rim0_L hm hn hb hl shifted ha hbv hsum h1_0 h2L
      · rw [hg0_onR p2 h2R]; exact can_lip_Rim0_R hm hn hb hl shifted ha hbv hsum hcut h1_0 h2R
      · rw [hg0_rim0 p2 h2_0]; exact Nat.zero_le _
      · rw [hg0_rimS p2 h2_S]
        have hSm : 3 * S ≤ 2 * (m * l) := by have := prefSum_diff_le ha (Nat.zero_le m) (le_refl m); rw [prefSum_zero, prefSum_all] at this; simpa using this
        have hSn : 3 * S ≤ 2 * (n * l) := by dsimp only [S]; rw [hsum]; have := prefSum_diff_le hbv (Nat.zero_le n) (le_refl n); rw [prefSum_zero, prefSum_all] at this; simpa using this
        rcases h1_0 with ⟨h1x, h1y⟩ | ⟨h1y, h1x⟩ <;> rcases h2_S with ⟨h2y, h2x1, _⟩ | ⟨h2x, h2y1, _⟩
        · have hxl : m ≤ canXL m shifted ⟨m - 1, by omega⟩ + 1 := by have := canXL_ge (m := m) shifted ⟨m - 1, by omega⟩; dsimp only at this; omega
          have h1' := Nat.mul_le_mul_right (b + l) hxl
          have h2' : n * (b + l) + m * (b + l) = (m + n) * (b + l) := by rw [← Nat.add_mul]; congr 1; omega
          have h3' : m * l ≤ m * (b + l) := Nat.mul_le_mul_left m (by omega); omega
        · have hcomb := can_min_mul l m n (3 * S) 0 hSm (by omega)
          have : (m + n) * l ≤ (m + n) * (b + l) := Nat.mul_le_mul_left _ (by omega); omega
        · have hcomb := can_min_mul l m n (3 * S) 0 hSm (by omega)
          have : (m + n) * l ≤ (m + n) * (b + l) := Nat.mul_le_mul_left _ (by omega); omega
        · have hxr := canXR_le (m := m) shifted ⟨0, hn⟩
          have h1' : canXR m n shifted ⟨0, hn⟩ * (b + l) + n * (b + l) ≤ (m + n) * (b + l) := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by dsimp only at hxr; omega)
          have h2' : n * l ≤ n * (b + l) := Nat.mul_le_mul_left n (by omega); omega
    · rw [hg0_rimS p1 h1_S]; have := hg0_le_3S p2 hp2; omega
  obtain ⟨g, hgB, hgx, hgy⟩ := mcshane_ext hBne g0 hlip
  have hmemB : ∀ p : ℕ × ℕ, p.1 ≤ D → p.2 ≤ D → (canIsOnL m n b l hm shifted p ∨ canIsOnR m n b l shifted p ∨
      canIsRim0 m n b l hn shifted p ∨ canIsRimS m n b l hm shifted p) → p ∈ B := fun p hx hy hor =>
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, hor⟩
  have hgL_eq : ∀ p, canIsOnL m n b l hm shifted p → g p.1 p.2 = canGL m n b l shifted a p := fun p hp => by
    rw [hgB p (hmemB p hp.1 hp.2.1 (Or.inl hp)), hg0_onL p hp]
  have hgR_eq : ∀ p, canIsOnR m n b l shifted p → g p.1 p.2 = canGR m n b l shifted bv p := fun p hp => by
    rw [hgB p (hmemB p hp.1 hp.2.1 (Or.inr (Or.inl hp))), hg0_onR p hp]
  have hg0_eq : ∀ p, canIsRim0 m n b l hn shifted p → g p.1 p.2 = 0 := fun p hp => by
    have hbd : p.1 ≤ D ∧ p.2 ≤ D := by
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : n * (b + l) ≤ (m + n) * (b + l) := Nat.mul_le_mul_right _ (by omega); dsimp only [D]; omega
      · have := Nat.mul_le_mul_right (b + l) (le_of_lt (canXR_lt_s hm shifted ⟨0, hn⟩)); dsimp only [D]; omega
    rw [hgB p (hmemB p hbd.1 hbd.2 (Or.inr (Or.inr (Or.inl hp)))), hg0_rim0 p hp]
  have hgS_eq : ∀ p, canIsRimS m n b l hm shifted p → g p.1 p.2 = 3 * S := fun p hp => by
    have hbd : p.1 ≤ D ∧ p.2 ≤ D := by rcases hp with ⟨h1, _, h2⟩ | ⟨h1, _, h2⟩ <;> exact ⟨by dsimp only [D]; omega, by dsimp only [D]; omega⟩
    rw [hgB p (hmemB p hbd.1 hbd.2 (Or.inr (Or.inr (Or.inr hp)))), hg0_rimS p hp]
  exact ⟨_, can_legal hm hn hb hl shifted ha hbv hgL_eq hgR_eq hgx hgy,
            can_rim hm hn hb hl shifted hg0_eq hgS_eq,
            fun h => can_around hm hn hb hl shifted ha hbv hgL_eq hgR_eq hgx hgy h⟩

private lemma fits_transpose {s b l : ℕ} {w : Fin s × Fin s → ℤ}
    (hfit : fits s b l w) :
    fits s b l (fun h => -w (h.2, h.1)) := by
  rcases hfit with ⟨f, hleg, hrim, haround⟩
  refine ⟨fun x y => f y x, ?_, ?_, ?_⟩
  · intro x hxD y hyD hmesh
    have hmesh' : mesh b l y x := by dsimp only [mesh] at hmesh ⊢; exact hmesh.symm
    have hl' := hleg y hyD x hxD hmesh'
    exact ⟨fun hxlt hmesh1 => hl'.2 hxlt (by dsimp only [mesh] at hmesh1 ⊢; exact hmesh1.symm),
           fun hylt hmesh1 => hl'.1 hylt (by dsimp only [mesh] at hmesh1 ⊢; exact hmesh1.symm)⟩
  · intro x hxD y hyD hrm
    have := hrim y hyD x hxD (by tauto)
    rw [this, Nat.add_comm]
  · rintro ⟨ix, iy⟩
    have h1 := haround (iy, ix)
    have hhx_eq : ∀ u v, hx l (fun x y => f y x) u v = vy l f v u := fun _ _ => rfl
    have hvy_eq : ∀ u v, vy l (fun x y => f y x) u v = hx l f v u := fun _ _ => rfl
    dsimp only [around] at h1 ⊢
    rw [hhx_eq, hvy_eq, hhx_eq, hvy_eq]
    linarith

private lemma fits_sufficiency {m n b l : ℕ} (hm : 0 < m) (hn : 0 < n) (hb : 0 < b) (hl : 2 ≤ l)
    {p : Option (Fin m × Fin n) → Fin (m + n) → Fin (m + n) × Fin (m + n)}
    (hp : good m n p) (d : Option (Fin m × Fin n)) (z : Fin (m + n) → ℤ)
    (hK : ∀ i : Fin (m + n), -((2 * l / 3 : ℕ) : ℤ) ≤ z i ∧ z i ≤ ((2 * l / 3 : ℕ) : ℤ))
    (htot : ∑ i : Fin (m + n), z i = 0)
    (hL : ∀ i : Fin (m + n), i.val < m → z i ≤ 0)
    (hR : ∀ j : Fin (m + n), m ≤ j.val → 0 ≤ z j)
    (hcut : ∀ e : Fin m × Fin n, d = some e →
      -z ⟨e.1.val, by omega⟩ + z ⟨m + e.2.val, by omega⟩ ≤ ∑ i : Fin m, -z ⟨i.val, by omega⟩) :
    fits (m + n) b l (profileOf p d z) := by
  have hsplit_sum : ∀ (g : Fin (m + n) → ℤ),
      (∑ i : Fin (m + n), g i) =
      (∑ i : Fin m, g ⟨i.val, by omega⟩) + (∑ j : Fin n, g ⟨m + j.val, by omega⟩) := by
    intro g
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i : Fin (m + n) => i.val < m)]
    congr 1
    · symm; apply Finset.sum_bij (fun (i : Fin m) _ => (⟨i.val, by omega⟩ : Fin (m + n)))
      · intro i _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, i.isLt⟩
      · intro i1 _ i2 _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro u hu; rw [Finset.mem_filter] at hu; exact ⟨⟨u.val, hu.2⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro _ _; rfl
    · symm; apply Finset.sum_bij (fun (j : Fin n) _ => (⟨m + j.val, by omega⟩ : Fin (m + n)))
      · intro j _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
      · intro j1 _ j2 _ heq; have := congrArg Fin.val heq; dsimp only at this; exact Fin.ext (by omega)
      · intro u hu; rw [Finset.mem_filter] at hu
        exact ⟨⟨u.val - m, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
      · intro _ _; rfl
  have hsum_LR : (∑ i : Fin m, (-z ⟨i.val, by omega⟩).toNat) = ∑ j : Fin n, (z ⟨m + j.val, by omega⟩).toNat := by
    have hzL : ∑ i : Fin m, -z ⟨i.val, by omega⟩ = ∑ j : Fin n, z ⟨m + j.val, by omega⟩ := by
      have hsp := hsplit_sum z; rw [htot] at hsp; rw [Finset.sum_neg_distrib]; linarith
    have hLcast : ((∑ i : Fin m, (-z ⟨i.val, by omega⟩).toNat : ℕ) : ℤ) = ∑ i : Fin m, -z ⟨i.val, by omega⟩ := by
      push_cast; apply Finset.sum_congr rfl; intro i _
      have := hL ⟨i.val, by omega⟩ i.isLt; omega
    have hRcast : ((∑ j : Fin n, (z ⟨m + j.val, by omega⟩).toNat : ℕ) : ℤ) = ∑ j : Fin n, z ⟨m + j.val, by omega⟩ := by
      push_cast; apply Finset.sum_congr rfl; intro j _
      have := hR ⟨m + j.val, by omega⟩ (by dsimp only; omega); omega
    omega
  have hfit_zero : (∀ i : Fin (m + n), z i = 0) → fits (m + n) b l (profileOf p d z) := by
    intro hz0
    refine ⟨colorOf (fun _ _ => 0), ?_, ?_, ?_⟩
    · intro x _ y _ _
      exact ⟨fun _ _ => ne_colorOf (by omega) (Or.inl rfl), fun _ _ => ne_colorOf (by omega) (Or.inl rfl)⟩
    · intro x _ y _ _; dsimp only [colorOf]; simp
    · intro h
      have hp0 : profileOf p d z h = 0 := by dsimp only [profileOf]; apply Finset.sum_eq_zero; intro i _; rw [hz0 i]; simp
      rw [hp0, mul_zero]; dsimp only [around]
      rw [hx_zero (fun _ _ => rfl), vy_zero (fun _ _ => rfl), hx_zero (fun _ _ => rfl), vy_zero (fun _ _ => rfl)]; ring
  cases d with
  | none =>
    obtain ⟨hLcoords, hRcoords⟩ := good_none_coords hp
    have hxL_inj : Function.Injective (fun i : Fin m => (⟨(p none ⟨i.val, by omega⟩).1.val, (hLcoords ⟨i.val, by omega⟩ i.isLt).1⟩ : Fin m)) := by
      intro i1 i2 heq
      have h1 : (p none ⟨i1.val, by omega⟩).1 = (p none ⟨i2.val, by omega⟩).1 := Fin.ext (by simpa using congrArg Fin.val heq)
      exact Fin.ext (by simpa using congrArg Fin.val ((hp none).1 h1))
    have hyR_inj : Function.Injective (fun j : Fin n => (⟨(p none ⟨m + j.val, by omega⟩).2.val, (hRcoords ⟨m + j.val, by omega⟩ (by dsimp only; omega)).1⟩ : Fin n)) := by
      intro j1 j2 heq
      have h1 : (p none ⟨m + j1.val, by omega⟩).2 = (p none ⟨m + j2.val, by omega⟩).2 := Fin.ext (by simpa using congrArg Fin.val heq)
      have := congrArg Fin.val ((hp none).2.1 h1); dsimp only at this; exact Fin.ext (by omega)
    let eL : Fin m ≃ Fin m := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hxL_inj)
    let eR : Fin n ≃ Fin n := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hyR_inj)
    let a : Fin m → ℕ := fun u => (-z ⟨(eL.symm u).val, by omega⟩).toNat
    let bv : Fin n → ℕ := fun v => (z ⟨m + (eR.symm v).val, by omega⟩).toNat
    have ha : ∀ u, 3 * a u ≤ 2 * l := fun u => by
      have h1 := hK ⟨(eL.symm u).val, by omega⟩; have h2 := hL ⟨(eL.symm u).val, by omega⟩ (eL.symm u).isLt; dsimp only [a]; omega
    have hbv : ∀ v, 3 * bv v ≤ 2 * l := fun v => by
      have h1 := hK ⟨m + (eR.symm v).val, by omega⟩; have h2 := hR ⟨m + (eR.symm v).val, by omega⟩ (by dsimp only; omega); dsimp only [bv]; omega
    have hsum : ∑ u : Fin m, a u = ∑ v : Fin n, bv v := by
      rw [Fintype.sum_equiv eL.symm _ (fun i : Fin m => (-z ⟨i.val, by omega⟩).toNat) (fun _ => rfl),
          Fintype.sum_equiv eR.symm _ (fun j : Fin n => (z ⟨m + j.val, by omega⟩).toNat) (fun _ => rfl), hsum_LR]
    have hcan := fits_canonical hm hn hb hl false a bv ha hbv hsum (fun h => nomatch h)
    convert hcan using 1
    funext h; dsimp only [profileOf]; rw [hsplit_sum]
    congr 1
    · rw [← Fintype.sum_equiv eL.symm
        (fun u : Fin m => if h.1.val = canXL m false u ∧ h.2.val = n + u.val then -(a u : ℤ) else 0)
        (fun i : Fin m => if p none ⟨i.val, by omega⟩ = h then z ⟨i.val, by omega⟩ else 0)]
      intro u
      have hu_x : (p none ⟨(eL.symm u).val, by omega⟩).1.val = u.val := congrArg Fin.val (eL.apply_symm_apply u)
      have hu_y : (p none ⟨(eL.symm u).val, by omega⟩).2.val = n + u.val := by rw [(hLcoords ⟨(eL.symm u).val, by omega⟩ (eL.symm u).isLt).2, hu_x]
      have hxl_eq : canXL m false u = u.val := by simp [canXL]
      have hiff : (p none ⟨(eL.symm u).val, by omega⟩ = h) ↔ (h.1.val = canXL m false u ∧ h.2.val = n + u.val) := by
        rw [hxl_eq]; constructor
        · intro heq; rw [← heq]; exact ⟨hu_x, hu_y⟩
        · rintro ⟨h1, h2⟩; exact Prod.ext (Fin.ext (hu_x.trans h1.symm)) (Fin.ext (hu_y.trans h2.symm))
      have hz_eq : -(a u : ℤ) = z ⟨(eL.symm u).val, by omega⟩ := by dsimp only [a]; have := hL ⟨(eL.symm u).val, by omega⟩ (eL.symm u).isLt; omega
      by_cases hc : h.1.val = canXL m false u ∧ h.2.val = n + u.val
      · rw [if_pos hc, if_pos (hiff.mpr hc), hz_eq]
      · rw [if_neg hc, if_neg (mt hiff.mp hc)]
    · rw [← Fintype.sum_equiv eR.symm
        (fun v : Fin n => if h.1.val = canXR m n false v ∧ h.2.val = v.val then (bv v : ℤ) else 0)
        (fun j : Fin n => if p none ⟨m + j.val, by omega⟩ = h then z ⟨m + j.val, by omega⟩ else 0)]
      intro v
      have hv_y : (p none ⟨m + (eR.symm v).val, by omega⟩).2.val = v.val := congrArg Fin.val (eR.apply_symm_apply v)
      have hv_x : (p none ⟨m + (eR.symm v).val, by omega⟩).1.val = m + v.val := by rw [(hRcoords ⟨m + (eR.symm v).val, by omega⟩ (by dsimp only; omega)).2, hv_y]
      have hxr_eq : canXR m n false v = m + v.val := by simp [canXR]
      have hiff : (p none ⟨m + (eR.symm v).val, by omega⟩ = h) ↔ (h.1.val = canXR m n false v ∧ h.2.val = v.val) := by
        rw [hxr_eq]; constructor
        · intro heq; rw [← heq]; exact ⟨hv_x, hv_y⟩
        · rintro ⟨h1, h2⟩; exact Prod.ext (Fin.ext (hv_x.trans h1.symm)) (Fin.ext (hv_y.trans h2.symm))
      have hz_eq : (bv v : ℤ) = z ⟨m + (eR.symm v).val, by omega⟩ := by dsimp only [bv]; have := hR ⟨m + (eR.symm v).val, by omega⟩ (by dsimp only; omega); omega
      by_cases hc : h.1.val = canXR m n false v ∧ h.2.val = v.val
      · rw [if_pos hc, if_pos (hiff.mpr hc), hz_eq]
      · rw [if_neg hc, if_neg (mt hiff.mp hc)]
  | some e =>
    rcases e with ⟨r, c⟩
    by_cases hmn : 3 ≤ m + n
    · let r' : Fin (m + n) := ⟨r.val, by omega⟩
      let c' : Fin (m + n) := ⟨m + c.val, by omega⟩
      have hcases : (p (some (r, c)) c').1 < (p (some (r, c)) r').1 ∨
          (p (some (r, c)) r').2 < (p (some (r, c)) c').2 := by
        by_contra hnot; push_neg at hnot
        have hne_rc : r' ≠ c' := by intro h; have := congrArg Fin.val h; dsimp only [r', c'] at this; omega
        have hxlt : (p (some (r, c)) r').1 < (p (some (r, c)) c').1 :=
          lt_of_le_of_ne hnot.1 (fun heq => hne_rc ((hp (some (r, c))).1 heq))
        have hylt : (p (some (r, c)) c').2 < (p (some (r, c)) r').2 :=
          lt_of_le_of_ne hnot.2 (fun heq => hne_rc ((hp (some (r, c))).2.1 heq.symm))
        exact (((hp (some (r, c))).2.2 r' c').mp ⟨hxlt, hylt⟩).2.2 (r, c) rfl rfl

      have hcaseA_aux : ∀ {m' n' : ℕ} (hm' : 0 < m') (hn' : 0 < n') (hmn' : 3 ≤ m' + n')
          (p' : Option (Fin m' × Fin n') → Fin (m' + n') → Fin (m' + n') × Fin (m' + n'))
          (hp' : good m' n' p') (r0 : Fin m') (c0 : Fin n')
          (_ : (p' (some (r0, c0)) ⟨m' + c0.val, by omega⟩).1 < (p' (some (r0, c0)) ⟨r0.val, by omega⟩).1)
          (z' : Fin (m' + n') → ℤ)
          (_ : ∀ i : Fin (m' + n'), -((2 * l / 3 : ℕ) : ℤ) ≤ z' i ∧ z' i ≤ ((2 * l / 3 : ℕ) : ℤ))
          (_ : (∑ i : Fin m', (-z' ⟨i.val, by omega⟩).toNat) = ∑ j : Fin n', (z' ⟨m' + j.val, by omega⟩).toNat)
          (_ : ∀ i : Fin (m' + n'), i.val < m' → z' i ≤ 0)
          (_ : ∀ j : Fin (m' + n'), m' ≤ j.val → 0 ≤ z' j)
          (_ : -z' ⟨r0.val, by omega⟩ + z' ⟨m' + c0.val, by omega⟩ ≤ ∑ i : Fin m', -z' ⟨i.val, by omega⟩),
          fits (m' + n') b l (profileOf p' (some (r0, c0)) z') := by
        intro m' n' hm' hn' hmn' p' hp' r0 c0 hcaseA' z' hK' hsum_LR' hL' hR' hcut'
        obtain ⟨hxr, hyr, hxc, hyc, hLother, hRother⟩ := good_some_caseA_coords hmn' hp' r0 c0 hcaseA'
        let idxL : Fin m' → Fin m' := fun i =>
          if hi : i = r0 then ⟨m' - 1, by omega⟩
          else ⟨(p' (some (r0, c0)) ⟨i.val, by omega⟩).1.val, by
            have := (hLother ⟨i.val, by omega⟩ i.isLt (fun h => hi (Fin.ext (by simpa using congrArg Fin.val h)))).1; omega⟩
        let idxR : Fin n' → Fin n' := fun j =>
          if hj : j = c0 then ⟨0, hn'⟩
          else ⟨(p' (some (r0, c0)) ⟨m' + j.val, by omega⟩).2.val,
            (hRother ⟨m' + j.val, by omega⟩ (by dsimp only; omega) (fun h => hj (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))).2.1⟩
        have hidxL_inj : Function.Injective idxL := by
          intro i1 i2 heq; dsimp only [idxL] at heq
          split_ifs at heq with h1 h2 h2
          · rw [h1, h2]
          · exfalso; have hval := congrArg Fin.val heq; dsimp only at hval
            have := (hLother ⟨i2.val, by omega⟩ i2.isLt (fun h => h2 (Fin.ext (by simpa using congrArg Fin.val h)))).1; omega
          · exfalso; have hval := congrArg Fin.val heq; dsimp only at hval
            have := (hLother ⟨i1.val, by omega⟩ i1.isLt (fun h => h1 (Fin.ext (by simpa using congrArg Fin.val h)))).1; omega
          · have h1' : (p' (some (r0, c0)) ⟨i1.val, by omega⟩).1 = (p' (some (r0, c0)) ⟨i2.val, by omega⟩).1 :=
              Fin.ext (by simpa using congrArg Fin.val heq)
            exact Fin.ext (by simpa using congrArg Fin.val ((hp' (some (r0, c0))).1 h1'))
        have hidxR_inj : Function.Injective idxR := by
          intro j1 j2 heq; dsimp only [idxR] at heq
          split_ifs at heq with h1 h2 h2
          · rw [h1, h2]
          · exfalso; have hval := congrArg Fin.val heq; dsimp only at hval
            have := (hRother ⟨m' + j2.val, by omega⟩ (by dsimp only; omega) (fun h => h2 (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))).1; omega
          · exfalso; have hval := congrArg Fin.val heq; dsimp only at hval
            have := (hRother ⟨m' + j1.val, by omega⟩ (by dsimp only; omega) (fun h => h1 (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))).1; omega
          · have h1' : (p' (some (r0, c0)) ⟨m' + j1.val, by omega⟩).2 = (p' (some (r0, c0)) ⟨m' + j2.val, by omega⟩).2 :=
              Fin.ext (by simpa using congrArg Fin.val heq)
            have := congrArg Fin.val ((hp' (some (r0, c0))).2.1 h1'); dsimp only at this; exact Fin.ext (by omega)
        let eL : Fin m' ≃ Fin m' := Equiv.ofBijective idxL (Finite.injective_iff_bijective.mp hidxL_inj)
        let eR : Fin n' ≃ Fin n' := Equiv.ofBijective idxR (Finite.injective_iff_bijective.mp hidxR_inj)
        have heL_r : eL.symm ⟨m' - 1, by omega⟩ = r0 := by
          apply eL.injective; rw [eL.apply_symm_apply]; change _ = idxL r0; dsimp only [idxL]; rw [dif_pos rfl]
        have heR_c : eR.symm ⟨0, hn'⟩ = c0 := by
          apply eR.injective; rw [eR.apply_symm_apply]; change _ = idxR c0; dsimp only [idxR]; rw [dif_pos rfl]
        let a : Fin m' → ℕ := fun u => (-z' ⟨(eL.symm u).val, by omega⟩).toNat
        let bv : Fin n' → ℕ := fun v => (z' ⟨m' + (eR.symm v).val, by omega⟩).toNat
        have ha : ∀ u, 3 * a u ≤ 2 * l := fun u => by
          have h1 := hK' ⟨(eL.symm u).val, by omega⟩; have h2 := hL' ⟨(eL.symm u).val, by omega⟩ (eL.symm u).isLt; dsimp only [a]; omega
        have hbv : ∀ v, 3 * bv v ≤ 2 * l := fun v => by
          have h1 := hK' ⟨m' + (eR.symm v).val, by omega⟩; have h2 := hR' ⟨m' + (eR.symm v).val, by omega⟩ (by dsimp only; omega); dsimp only [bv]; omega
        have hsum : ∑ u : Fin m', a u = ∑ v : Fin n', bv v := by
          rw [Fintype.sum_equiv eL.symm _ (fun i : Fin m' => (-z' ⟨i.val, by omega⟩).toNat) (fun _ => rfl),
              Fintype.sum_equiv eR.symm _ (fun j : Fin n' => (z' ⟨m' + j.val, by omega⟩).toNat) (fun _ => rfl), hsum_LR']
        have hcut_nat : true = true → a ⟨m' - 1, by omega⟩ + bv ⟨0, hn'⟩ ≤ ∑ u : Fin m', a u := by
          intro _
          have hsum_eq : ((∑ u : Fin m', a u : ℕ) : ℤ) = ∑ i : Fin m', -z' ⟨i.val, by omega⟩ := by
            rw [Fintype.sum_equiv eL.symm _ (fun i : Fin m' => (-z' ⟨i.val, by omega⟩).toNat) (fun _ => rfl)]
            push_cast; apply Finset.sum_congr rfl; intro i _; have := hL' ⟨i.val, by omega⟩ i.isLt; omega
          have h1 : (a ⟨m' - 1, by omega⟩ : ℤ) = -z' ⟨r0.val, by omega⟩ := by
            dsimp only [a]
            have hidx : (⟨(eL.symm ⟨m' - 1, by omega⟩).val, by omega⟩ : Fin (m' + n')) = ⟨r0.val, by omega⟩ := Fin.ext (by dsimp only; exact congrArg Fin.val heL_r)
            rw [hidx]; have := hL' ⟨r0.val, by omega⟩ r0.isLt; omega
          have h2 : (bv ⟨0, hn'⟩ : ℤ) = z' ⟨m' + c0.val, by omega⟩ := by
            dsimp only [bv]
            have hidx : (⟨m' + (eR.symm ⟨0, hn'⟩).val, by omega⟩ : Fin (m' + n')) = ⟨m' + c0.val, by omega⟩ := Fin.ext (by dsimp only; rw [congrArg Fin.val heR_c])
            rw [hidx]; have := hR' ⟨m' + c0.val, by omega⟩ (by dsimp only; omega); omega
          omega
        have hcan := fits_canonical hm' hn' hb hl true a bv ha hbv hsum hcut_nat
        convert hcan using 1
        funext h; dsimp only [profileOf]
        have hsp : (∑ i : Fin (m' + n'), if p' (some (r0, c0)) i = h then z' i else 0) =
            (∑ i : Fin m', if p' (some (r0, c0)) ⟨i.val, by omega⟩ = h then z' ⟨i.val, by omega⟩ else 0) +
            (∑ j : Fin n', if p' (some (r0, c0)) ⟨m' + j.val, by omega⟩ = h then z' ⟨m' + j.val, by omega⟩ else 0) := by
          rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i : Fin (m' + n') => i.val < m')]
          congr 1
          · symm; apply Finset.sum_bij (fun (i : Fin m') _ => (⟨i.val, by omega⟩ : Fin (m' + n')))
            · intro i _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, i.isLt⟩
            · intro i1 _ i2 _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
            · intro u hu; rw [Finset.mem_filter] at hu; exact ⟨⟨u.val, hu.2⟩, Finset.mem_univ _, Fin.ext rfl⟩
            · intro _ _; rfl
          · symm; apply Finset.sum_bij (fun (j : Fin n') _ => (⟨m' + j.val, by omega⟩ : Fin (m' + n')))
            · intro j _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
            · intro j1 _ j2 _ heq; have := congrArg Fin.val heq; dsimp only at this; exact Fin.ext (by omega)
            · intro u hu; rw [Finset.mem_filter] at hu
              exact ⟨⟨u.val - m', by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
            · intro _ _; rfl
        rw [hsp]; congr 1
        · rw [← Fintype.sum_equiv eL.symm
            (fun u : Fin m' => if h.1.val = canXL m' true u ∧ h.2.val = n' + u.val then -(a u : ℤ) else 0)
            (fun i : Fin m' => if p' (some (r0, c0)) ⟨i.val, by omega⟩ = h then z' ⟨i.val, by omega⟩ else 0)]
          intro u
          have hcoords : (p' (some (r0, c0)) ⟨(eL.symm u).val, by omega⟩).1.val = canXL m' true u ∧
              (p' (some (r0, c0)) ⟨(eL.symm u).val, by omega⟩).2.val = n' + u.val := by
            dsimp only [canXL]
            by_cases hum : u.val = m' - 1
            · have hueq : u = ⟨m' - 1, by omega⟩ := Fin.ext hum
              have hidx : (⟨(eL.symm u).val, by omega⟩ : Fin (m' + n')) = ⟨r0.val, by omega⟩ := Fin.ext (by dsimp only; exact congrArg Fin.val (by rw [hueq, heL_r]))
              rw [hidx, if_pos ⟨rfl, hum⟩]; exact ⟨hxr, by omega⟩
            · rw [if_neg (by tauto)]
              have hne : eL.symm u ≠ r0 := fun heq => hum (by
                have h1 : u = eL r0 := by rw [← eL.apply_symm_apply u, heq]
                have h2 : eL r0 = ⟨m' - 1, by omega⟩ := by change idxL r0 = _; dsimp only [idxL]; exact dif_pos rfl
                exact congrArg Fin.val (h1.trans h2))
              have hu_val : (p' (some (r0, c0)) ⟨(eL.symm u).val, by omega⟩).1.val = u.val := by
                have := congrArg Fin.val (eL.apply_symm_apply u)
                change (idxL (eL.symm u)).val = u.val at this; dsimp only [idxL] at this; rw [dif_neg hne] at this; exact this
              have hy_val := (hLother ⟨(eL.symm u).val, by omega⟩ (eL.symm u).isLt (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))).2
              exact ⟨hu_val, by rw [hy_val, hu_val]⟩
          have hiff : (p' (some (r0, c0)) ⟨(eL.symm u).val, by omega⟩ = h) ↔ (h.1.val = canXL m' true u ∧ h.2.val = n' + u.val) := by
            constructor
            · intro heq; rw [← heq]; exact hcoords
            · rintro ⟨h1, h2⟩; exact Prod.ext (Fin.ext (hcoords.1.trans h1.symm)) (Fin.ext (hcoords.2.trans h2.symm))
          have hz_eq : -(a u : ℤ) = z' ⟨(eL.symm u).val, by omega⟩ := by dsimp only [a]; have := hL' ⟨(eL.symm u).val, by omega⟩ (eL.symm u).isLt; omega
          by_cases hc : h.1.val = canXL m' true u ∧ h.2.val = n' + u.val
          · rw [if_pos hc, if_pos (hiff.mpr hc), hz_eq]
          · rw [if_neg hc, if_neg (mt hiff.mp hc)]
        · rw [← Fintype.sum_equiv eR.symm
            (fun v : Fin n' => if h.1.val = canXR m' n' true v ∧ h.2.val = v.val then (bv v : ℤ) else 0)
            (fun j : Fin n' => if p' (some (r0, c0)) ⟨m' + j.val, by omega⟩ = h then z' ⟨m' + j.val, by omega⟩ else 0)]
          intro v
          have hcoords : (p' (some (r0, c0)) ⟨m' + (eR.symm v).val, by omega⟩).1.val = canXR m' n' true v ∧
              (p' (some (r0, c0)) ⟨m' + (eR.symm v).val, by omega⟩).2.val = v.val := by
            dsimp only [canXR]
            by_cases hv0 : v.val = 0
            · have hveq : v = ⟨0, hn'⟩ := Fin.ext hv0
              have hidx : (⟨m' + (eR.symm v).val, by omega⟩ : Fin (m' + n')) = ⟨m' + c0.val, by omega⟩ := Fin.ext (by dsimp only; rw [congrArg Fin.val (by rw [hveq, heR_c] : eR.symm v = c0)])
              rw [hidx, if_pos ⟨rfl, hv0⟩]; exact ⟨hxc, by omega⟩
            · rw [if_neg (by tauto)]
              have hne : eR.symm v ≠ c0 := fun heq => hv0 (by
                have h1 : v = eR c0 := by rw [← eR.apply_symm_apply v, heq]
                have h2 : eR c0 = ⟨0, hn'⟩ := by change idxR c0 = _; dsimp only [idxR]; exact dif_pos rfl
                exact congrArg Fin.val (h1.trans h2))
              have hv_val : (p' (some (r0, c0)) ⟨m' + (eR.symm v).val, by omega⟩).2.val = v.val := by
                have := congrArg Fin.val (eR.apply_symm_apply v)
                change (idxR (eR.symm v)).val = v.val at this; dsimp only [idxR] at this; rw [dif_neg hne] at this; exact this
              have hx_val := (hRother ⟨m' + (eR.symm v).val, by omega⟩ (by dsimp only; omega)
                (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))).2.2
              exact ⟨by rw [hx_val, hv_val], hv_val⟩
          have hiff : (p' (some (r0, c0)) ⟨m' + (eR.symm v).val, by omega⟩ = h) ↔ (h.1.val = canXR m' n' true v ∧ h.2.val = v.val) := by
            constructor
            · intro heq; rw [← heq]; exact hcoords
            · rintro ⟨h1, h2⟩; exact Prod.ext (Fin.ext (hcoords.1.trans h1.symm)) (Fin.ext (hcoords.2.trans h2.symm))
          have hz_eq : (bv v : ℤ) = z' ⟨m' + (eR.symm v).val, by omega⟩ := by dsimp only [bv]; have := hR' ⟨m' + (eR.symm v).val, by omega⟩ (by dsimp only; omega); omega
          by_cases hc : h.1.val = canXR m' n' true v ∧ h.2.val = v.val
          · rw [if_pos hc, if_pos (hiff.mpr hc), hz_eq]
          · rw [if_neg hc, if_neg (mt hiff.mp hc)]
      rcases hcases with hcaseA | hcaseB
      · exact hcaseA_aux hm hn hmn p hp r c hcaseA z hK hsum_LR hL hR (hcut (r, c) rfl)
      ·
        let swapIdx : Fin (n + m) → Fin (m + n) := fun u =>
          if hu : u.val < n then ⟨m + u.val, by omega⟩ else ⟨u.val - n, by omega⟩
        let unswapFin : Fin (m + n) → Fin (n + m) := fun x => ⟨x.val, by omega⟩
        let pT : Option (Fin n × Fin m) → Fin (n + m) → Fin (n + m) × Fin (n + m) :=
          fun d' u => let q := p (d'.map (fun e => (e.2, e.1))) (swapIdx u); (unswapFin q.2, unswapFin q.1)
        have hswap_inj : Function.Injective swapIdx := by
          intro u1 u2 heq; dsimp only [swapIdx] at heq
          split_ifs at heq with h1 h2 h2
          · have := congrArg Fin.val heq; dsimp only at this; exact Fin.ext (by omega)
          · have := congrArg Fin.val heq; dsimp only at this; omega
          · have := congrArg Fin.val heq; dsimp only at this; omega
          · have := congrArg Fin.val heq; dsimp only at this; exact Fin.ext (by omega)
        have hpT : good n m pT := by
          intro d'; let d0 := d'.map (fun e => (e.2, e.1))
          refine ⟨fun u1 u2 heq => hswap_inj ((hp d0).2.1 (Fin.ext (by simpa using congrArg Fin.val heq))),
                  fun u1 u2 heq => hswap_inj ((hp d0).1 (Fin.ext (by simpa using congrArg Fin.val heq))), ?_⟩
          intro u v
          have hrel := (hp d0).2.2 (swapIdx v) (swapIdx u)
          have hlhs : ((pT d' u).1 < (pT d' v).1 ∧ (pT d' v).2 < (pT d' u).2) ↔
              ((p d0 (swapIdx v)).1 < (p d0 (swapIdx u)).1 ∧ (p d0 (swapIdx u)).2 < (p d0 (swapIdx v)).2) := by
            dsimp only [pT, unswapFin]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h2, h1⟩
          rw [hlhs, hrel]; dsimp only [swapIdx, d0]
          split_ifs with hv hu hu
          · exact ⟨fun ⟨h1, _⟩ => by (try dsimp only at h1); omega, fun ⟨_, h2, _⟩ => by (try dsimp only at h2); omega⟩
          · exact ⟨fun ⟨h1, _⟩ => by (try dsimp only at h1); omega, fun ⟨h1, _⟩ => by (try dsimp only at h1); omega⟩
          · constructor
            · rintro ⟨_, _, hne⟩; refine ⟨hu, by omega, ?_⟩
              rintro ⟨c1, r1⟩ rfl heq; apply hne (r1, c1) rfl
              have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp only at h1 h2
              exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
            · rintro ⟨_, _, hne⟩; refine ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩
              rintro ⟨r1, c1⟩ hd0 heq
              cases d' with
              | none => simp at hd0
              | some e' =>
                simp only [Option.map_some, Option.some.injEq] at hd0
                rcases e' with ⟨c2, r2⟩
                have hr : r2 = r1 := congrArg Prod.fst hd0; have hc : c2 = c1 := congrArg Prod.snd hd0
                subst hr; subst hc; apply hne (c2, r2) rfl
                have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp only at h1 h2
                exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
          · exact ⟨fun ⟨_, h2, _⟩ => by (try dsimp only at h2); omega, fun ⟨h1, _⟩ => by (try dsimp only at h1); omega⟩
        have hcaseA_T : (pT (some (c, r)) ⟨n + r.val, by omega⟩).1 < (pT (some (c, r)) ⟨c.val, by omega⟩).1 := by
          dsimp only [pT, unswapFin, swapIdx]; rw [dif_neg (by omega), dif_pos c.isLt]
          have hsub : n + r.val - n = r.val := by omega
          simpa [hsub] using hcaseB
        let zT : Fin (n + m) → ℤ := fun u => -z (swapIdx u)
        have hKT : ∀ u : Fin (n + m), -((2 * l / 3 : ℕ) : ℤ) ≤ zT u ∧ zT u ≤ ((2 * l / 3 : ℕ) : ℤ) := fun u => by
          have := hK (swapIdx u); dsimp only [zT]; omega
        have hLT : ∀ u : Fin (n + m), u.val < n → zT u ≤ 0 := fun u hu => by
          dsimp only [zT, swapIdx]; rw [dif_pos hu]; have := hR ⟨m + u.val, by omega⟩ (by dsimp only; omega); omega
        have hRT : ∀ u : Fin (n + m), n ≤ u.val → 0 ≤ zT u := fun u hu => by
          dsimp only [zT, swapIdx]; rw [dif_neg (by omega)]; have := hL ⟨u.val - n, by omega⟩ (by dsimp only; omega); omega
        have hsumT : (∑ j : Fin n, (-zT ⟨j.val, by omega⟩).toNat) = ∑ i : Fin m, (zT ⟨n + i.val, by omega⟩).toNat := by
          have h1 : (∑ j : Fin n, (-zT ⟨j.val, by omega⟩).toNat) = ∑ j : Fin n, (z ⟨m + j.val, by omega⟩).toNat := by
            apply Finset.sum_congr rfl; intro j _; dsimp only [zT, swapIdx]; rw [dif_pos j.isLt]; simp
          have h2 : (∑ i : Fin m, (zT ⟨n + i.val, by omega⟩).toNat) = ∑ i : Fin m, (-z ⟨i.val, by omega⟩).toNat := by
            apply Finset.sum_congr rfl; intro i _; dsimp only [zT, swapIdx]; rw [dif_neg (by omega)]
            have hsub : n + i.val - n = i.val := by omega
            simp [hsub]
          rw [h1, h2, hsum_LR]
        have hcutT : -zT ⟨c.val, by omega⟩ + zT ⟨n + r.val, by omega⟩ ≤ ∑ j : Fin n, -zT ⟨j.val, by omega⟩ := by
          have hc := hcut (r, c) rfl
          have h1 : -zT ⟨c.val, by omega⟩ = z ⟨m + c.val, by omega⟩ := by dsimp only [zT, swapIdx]; rw [dif_pos c.isLt]; ring
          have h2 : zT ⟨n + r.val, by omega⟩ = -z ⟨r.val, by omega⟩ := by
            dsimp only [zT, swapIdx]; rw [dif_neg (by omega)]
            have hsub : n + r.val - n = r.val := by omega
            simp [hsub]
          have h3 : ∑ j : Fin n, -zT ⟨j.val, by omega⟩ = ∑ i : Fin m, -z ⟨i.val, by omega⟩ := by
            have h3a : ∑ j : Fin n, -zT ⟨j.val, by omega⟩ = ∑ j : Fin n, z ⟨m + j.val, by omega⟩ := by
              apply Finset.sum_congr rfl; intro j _; dsimp only [zT, swapIdx]; rw [dif_pos j.isLt]; ring
            have hsp := hsplit_sum z; rw [htot] at hsp; rw [h3a, Finset.sum_neg_distrib]; linarith
          linarith
        have hfitT := fits_transpose (hcaseA_aux hn hm (by omega) pT hpT c r hcaseA_T zT hKT hsumT hLT hRT hcutT)
        have hnm : n + m = m + n := Nat.add_comm n m
        rcases hfitT with ⟨f, hleg, hrim, haround⟩
        refine ⟨f, by simpa [legal, hnm] using hleg, by simpa [rim, hnm] using hrim, ?_⟩
        intro h
        have h1 := haround (⟨h.1.val, by omega⟩, ⟨h.2.val, by omega⟩)
        dsimp only at h1; rw [h1]; congr 1
        dsimp only [profileOf]
        let swapIdxInv : Fin (m + n) → Fin (n + m) := fun i =>
          if hi : i.val < m then ⟨n + i.val, by omega⟩ else ⟨i.val - m, by omega⟩
        let eSwap : Fin (n + m) ≃ Fin (m + n) :=
          ⟨swapIdx, swapIdxInv,
           fun u => by
             by_cases hu : u.val < n
             · dsimp only [swapIdx, swapIdxInv]; rw [dif_pos hu, dif_neg (by dsimp only; omega)]; exact Fin.ext (by dsimp only; omega)
             · dsimp only [swapIdx, swapIdxInv]; rw [dif_neg hu, dif_pos (by dsimp only; omega)]; exact Fin.ext (by dsimp only; omega),
           fun i => by
             by_cases hi : i.val < m
             · dsimp only [swapIdx, swapIdxInv]; rw [dif_pos hi, dif_neg (by dsimp only; omega)]; exact Fin.ext (by dsimp only; omega)
             · dsimp only [swapIdx, swapIdxInv]; rw [dif_neg hi, dif_pos (by dsimp only; omega)]; exact Fin.ext (by dsimp only; omega)⟩
        rw [← Finset.sum_neg_distrib, ← Fintype.sum_equiv eSwap
          (fun u : Fin (n + m) => -(if pT (some (c, r)) u = (⟨h.2.val, by omega⟩, ⟨h.1.val, by omega⟩) then zT u else 0))
          (fun i : Fin (m + n) => if p (some (r, c)) i = h then z i else 0)]
        intro u
        have hiff : (pT (some (c, r)) u = (⟨h.2.val, by omega⟩, ⟨h.1.val, by omega⟩)) ↔ (p (some (r, c)) (swapIdx u) = h) := by
          dsimp only [pT, unswapFin]; constructor
          · intro heq; have hfst := congrArg Fin.val (congrArg Prod.fst heq); have hsnd := congrArg Fin.val (congrArg Prod.snd heq)
            exact Prod.ext (Fin.ext hsnd) (Fin.ext hfst)
          · intro heq; simp only [Option.map_some]; exact Prod.ext (Fin.ext (by dsimp only; exact congrArg Fin.val (congrArg Prod.snd heq))) (Fin.ext (by dsimp only; exact congrArg Fin.val (congrArg Prod.fst heq)))
        change -(if pT (some (c, r)) u = (⟨h.2.val, by omega⟩, ⟨h.1.val, by omega⟩) then -z (swapIdx u) else 0) =
          if p (some (r, c)) (swapIdx u) = h then z (swapIdx u) else 0
        by_cases hc : p (some (r, c)) (swapIdx u) = h
        · rw [if_pos hc, if_pos (hiff.mpr hc), neg_neg]
        · rw [if_neg hc, if_neg (mt hiff.mp hc), neg_zero]
    ·
      apply hfit_zero
      have hc := hcut (r, c) rfl
      have hsum1 : ∑ i : Fin m, -z ⟨i.val, by omega⟩ = -z ⟨r.val, by omega⟩ := by
        rw [Finset.sum_eq_single r]
        · intro i _ hne; exfalso; exact hne (Fin.ext (by omega))
        · intro h; exact absurd (Finset.mem_univ r) h
      have hzc0 : z ⟨m + c.val, by omega⟩ = 0 := by have := hR ⟨m + c.val, by omega⟩ (by dsimp only; omega); linarith
      have htot2 : z ⟨r.val, by omega⟩ + z ⟨m + c.val, by omega⟩ = 0 := by
        have hpair : (Finset.univ : Finset (Fin (m + n))) = {⟨r.val, by omega⟩, ⟨m + c.val, by omega⟩} := by
          ext u; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          by_cases hu : u.val = 0
          · left; exact Fin.ext (by dsimp only; omega)
          · right; exact Fin.ext (by dsimp only; omega)
        have hne : (⟨r.val, by omega⟩ : Fin (m + n)) ≠ ⟨m + c.val, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        rw [hpair, Finset.sum_pair hne] at htot; exact htot
      intro i
      by_cases hi : i.val = 0
      · have : i = ⟨r.val, by omega⟩ := Fin.ext (by dsimp only; omega); rw [this]; linarith
      · have : i = ⟨m + c.val, by omega⟩ := Fin.ext (by dsimp only; omega); rw [this]; exact hzc0

private lemma fits_iff_valid {m n b l : ℕ} (hm : 0 < m) (hn : 0 < n) (hb : 0 < b) (hl : 2 ≤ l)
    {p : Option (Fin m × Fin n) → Fin (m + n) → Fin (m + n) × Fin (m + n)}
    (hp : good m n p) (d : Option (Fin m × Fin n)) (z : Fin (m + n) → ℤ) :
    fits (m + n) b l (profileOf p d z) ↔
    (∀ i : Fin (m + n), -((2 * l / 3 : ℕ) : ℤ) ≤ z i ∧ z i ≤ ((2 * l / 3 : ℕ) : ℤ)) ∧
    (∑ i : Fin (m + n), z i = 0) ∧
    (∀ i : Fin (m + n), i.val < m → z i ≤ 0) ∧
    (∀ j : Fin (m + n), m ≤ j.val → 0 ≤ z j) ∧
    (∀ e : Fin m × Fin n, d = some e →
      -z ⟨e.1.val, by omega⟩ + z ⟨m + e.2.val, by omega⟩ ≤ ∑ i : Fin m, -z ⟨i.val, by omega⟩) :=
  ⟨fits_necessity hl hp d z, fun ⟨h1, h2, h3, h4, h5⟩ => fits_sufficiency hm hn hb hl hp d z h1 h2 h3 h4 h5⟩

private lemma accepts_some_imp_none {m n b l : ℕ} (hm : 0 < m) (hn : 0 < n) (hb : 0 < b) (hl : 2 ≤ l)
    {p : Option (Fin m × Fin n) → Fin (m + n) → Fin (m + n) × Fin (m + n)}
    (hp : good m n p) {e : Fin m × Fin n} {A : Fin (m + n) → Set ℤ}
    (hacc : accepts b l p (some e) A) : accepts b l p none A := by
  rcases hacc with ⟨z, hzA, hfit⟩
  obtain ⟨h1, h2, h3, h4, _⟩ := (fits_iff_valid hm hn hb hl hp (some e) z).mp hfit
  exact ⟨z, hzA, (fits_iff_valid hm hn hb hl hp none z).mpr ⟨h1, h2, h3, h4, fun _ h => nomatch h⟩⟩

open Classical in
private lemma star_of_menu {m n b l : ℕ} (hm : 0 < m) (hn : 0 < n) (hb : 0 < b) (hl : 2 ≤ l)
    {p : Option (Fin m × Fin n) → Fin (m + n) → Fin (m + n) × Fin (m + n)}
    (hp : good m n p) (A : Fin (m + n) → Set ℤ) (hnone : accepts b l p none A) :
    let H : Finset (Fin m × Fin n) := Finset.univ.filter (fun e => ¬ accepts b l p (some e) A)
    (∃ r0 : Fin m, (∀ e ∈ H, e.1 = r0) ∧ H.card ≤ min (2 * l / 3) n) ∨
    (∃ c0 : Fin n, (∀ e ∈ H, e.2 = c0) ∧ H.card ≤ min (2 * l / 3) m) := by
  intro H
  rcases hnone with ⟨z0, hz0A, hfit0⟩
  obtain ⟨hK, htot, hL, hR, _⟩ := (fits_iff_valid hm hn hb hl hp none z0).mp hfit0
  let a : Fin m → ℤ := fun i => -z0 ⟨i.val, by omega⟩
  let bv : Fin n → ℤ := fun j => z0 ⟨m + j.val, by omega⟩
  have ha_nn : ∀ i, 0 ≤ a i := fun i => by dsimp only [a]; have := hL ⟨i.val, by omega⟩ i.isLt; omega
  have hbv_nn : ∀ j, 0 ≤ bv j := fun j => by dsimp only [bv]; exact hR ⟨m + j.val, by omega⟩ (by dsimp only; omega)
  have ha_le : ∀ i, a i ≤ ((2 * l / 3 : ℕ) : ℤ) := fun i => by dsimp only [a]; have := hK ⟨i.val, by omega⟩; omega
  have hbv_le : ∀ j, bv j ≤ ((2 * l / 3 : ℕ) : ℤ) := fun j => by dsimp only [bv]; exact (hK ⟨m + j.val, by omega⟩).2
  set S : ℤ := ∑ i : Fin m, a i
  have hS_eq : ∑ j : Fin n, bv j = S := by
    have hsp : (∑ u ∈ Finset.univ.filter (fun u : Fin (m + n) => u.val < m), z0 u) +
        (∑ u ∈ Finset.univ.filter (fun u : Fin (m + n) => ¬ u.val < m), z0 u) = 0 := by
      rw [Finset.sum_filter_add_sum_filter_not]; exact htot
    have h1 : (∑ u ∈ Finset.univ.filter (fun u : Fin (m + n) => u.val < m), z0 u) = ∑ i : Fin m, z0 ⟨i.val, by omega⟩ := by
      symm; apply Finset.sum_bij (fun (i : Fin m) _ => (⟨i.val, by omega⟩ : Fin (m + n)))
      · intro i _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, i.isLt⟩
      · intro i1 _ i2 _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro u hu; rw [Finset.mem_filter] at hu; exact ⟨⟨u.val, hu.2⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro _ _; rfl
    have h2 : (∑ u ∈ Finset.univ.filter (fun u : Fin (m + n) => ¬ u.val < m), z0 u) = ∑ j : Fin n, bv j := by
      symm; apply Finset.sum_bij (fun (j : Fin n) _ => (⟨m + j.val, by omega⟩ : Fin (m + n)))
      · intro j _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
      · intro j1 _ j2 _ heq; have := congrArg Fin.val heq; dsimp only at this; exact Fin.ext (by omega)
      · intro u hu; rw [Finset.mem_filter] at hu; exact ⟨⟨u.val - m, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
      · intro _ _; rfl
    rw [h1, h2] at hsp; dsimp only [S, a]; rw [Finset.sum_neg_distrib]; linarith
  have hH_viol : ∀ e ∈ H, S < a e.1 + bv e.2 := by
    intro e he; rw [Finset.mem_filter] at he
    by_contra hle; push_neg at hle
    apply he.2
    refine ⟨z0, hz0A, (fits_iff_valid hm hn hb hl hp (some e) z0).mpr ⟨hK, htot, hL, hR, ?_⟩⟩
    rintro e' heq; injection heq with heq; subst heq; exact hle
  have hno_match : ∀ e1 ∈ H, ∀ e2 ∈ H, e1.1 = e2.1 ∨ e1.2 = e2.2 := by
    intro e1 he1 e2 he2
    by_contra hnot; push_neg at hnot
    have hv1 := hH_viol e1 he1; have hv2 := hH_viol e2 he2
    have hsum_a : a e1.1 + a e2.1 ≤ S := by
      have hsub : ({e1.1, e2.1} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => ha_nn i)
      rw [Finset.sum_pair hnot.1] at this; exact this
    have hsum_b : bv e1.2 + bv e2.2 ≤ S := by
      have hsub : ({e1.2, e2.2} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hbv_nn j)
      rw [Finset.sum_pair hnot.2, hS_eq] at this; exact this
    linarith
  rcases H.eq_empty_or_nonempty with hemp | ⟨e0, he0⟩
  · left; exact ⟨⟨0, hm⟩, fun e he => by rw [hemp] at he; exact absurd he (Finset.notMem_empty e), by rw [hemp]; simp⟩
  · by_cases hrow : ∀ e ∈ H, e.1 = e0.1
    · left; refine ⟨e0.1, hrow, le_min ?_ ?_⟩
      · have hle_S : a e0.1 ≤ S := Finset.single_le_sum (fun i _ => ha_nn i) (Finset.mem_univ e0.1)
        have hsum_H : (H.card : ℤ) * (S - a e0.1 + 1) ≤ S := by
          calc (H.card : ℤ) * (S - a e0.1 + 1)
              = ∑ _e ∈ H, (S - a e0.1 + 1) := by simp
            _ ≤ ∑ e ∈ H, bv e.2 := by
                apply Finset.sum_le_sum; intro e he
                have hv := hH_viol e he; rw [hrow e he] at hv; omega
            _ = ∑ c ∈ H.image Prod.snd, bv c := by
                symm; apply Finset.sum_image
                intro x hx y hy hxy; exact Prod.ext ((hrow x hx).trans (hrow y hy).symm) hxy
            _ ≤ ∑ j : Fin n, bv j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hbv_nn j)
            _ = S := hS_eq
        have ha_pos : 0 ≤ a e0.1 := ha_nn e0.1
        have hlt : (H.card : ℤ) ≤ a e0.1 := by nlinarith
        have := ha_le e0.1; omega
      · calc H.card = (H.image Prod.snd).card := by
              symm; apply Finset.card_image_of_injOn
              intro x hx y hy hxy; exact Prod.ext ((hrow x hx).trans (hrow y hy).symm) hxy
          _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = n := by simp
    · push_neg at hrow; rcases hrow with ⟨e1, he1, hne1⟩
      have he1_c : e1.2 = e0.2 := (hno_match e1 he1 e0 he0).resolve_left hne1
      have hcol : ∀ e ∈ H, e.2 = e0.2 := by
        intro e he
        by_contra hnec
        have hr0 : e.1 = e0.1 := (hno_match e he e0 he0).resolve_right hnec
        have hr1 : e.1 = e1.1 := (hno_match e he e1 he1).resolve_right (by rw [he1_c]; exact hnec)
        exact hne1 (hr1.symm.trans hr0)
      right; refine ⟨e0.2, hcol, le_min ?_ ?_⟩
      · have hle_S : bv e0.2 ≤ S := by rw [← hS_eq]; exact Finset.single_le_sum (fun j _ => hbv_nn j) (Finset.mem_univ e0.2)
        have hsum_H : (H.card : ℤ) * (S - bv e0.2 + 1) ≤ S := by
          calc (H.card : ℤ) * (S - bv e0.2 + 1)
              = ∑ _e ∈ H, (S - bv e0.2 + 1) := by simp
            _ ≤ ∑ e ∈ H, a e.1 := by
                apply Finset.sum_le_sum; intro e he
                have hv := hH_viol e he; rw [hcol e he] at hv; omega
            _ = ∑ r ∈ H.image Prod.fst, a r := by
                symm; apply Finset.sum_image
                intro x hx y hy hxy; exact Prod.ext hxy ((hcol x hx).trans (hcol y hy).symm)
            _ ≤ ∑ i : Fin m, a i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => ha_nn i)
        have hb_pos : 0 ≤ bv e0.2 := hbv_nn e0.2
        have hlt : (H.card : ℤ) ≤ bv e0.2 := by nlinarith
        have := hbv_le e0.2; omega
      · calc H.card = (H.image Prod.fst).card := by
              symm; apply Finset.card_image_of_injOn
              intro x hx y hy hxy; exact Prod.ext hxy ((hcol x hx).trans (hcol y hy).symm)
          _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = m := by simp

private lemma two_point_concentrate (M : ℕ) (X : Fin (M + 1) → ℚ) (hX : ∀ i, 0 ≤ X i) :
    ∃ (x : Fin (M + 1) → ℚ) (a : ℕ),
      (∀ i, 0 ≤ x i ∧ (x i ≠ 0 → a ≤ i.val ∧ i.val ≤ a + 1)) ∧
      (∑ i, x i = ∑ i, X i) ∧
      (∑ i, x i * (i.val : ℚ) = ∑ i, X i * (i.val : ℚ)) ∧
      (∑ i, x i * (i.val : ℚ) * (i.val : ℚ) ≤ ∑ i, X i * (i.val : ℚ) * (i.val : ℚ)) := by
  set W : ℚ := ∑ i : Fin (M + 1), X i
  set A : ℚ := ∑ i : Fin (M + 1), X i * (i.val : ℚ)
  have hW_nn : 0 ≤ W := Finset.sum_nonneg (fun i _ => hX i)
  have hA_nn : 0 ≤ A := Finset.sum_nonneg (fun i _ => mul_nonneg (hX i) (Nat.cast_nonneg _))
  have hA_le : A ≤ W * (M : ℚ) := by
    calc A = ∑ i : Fin (M + 1), X i * (i.val : ℚ) := rfl
      _ ≤ ∑ i : Fin (M + 1), X i * (M : ℚ) :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_of_lt_succ i.isLt) (hX i))
      _ = W * (M : ℚ) := by rw [← Finset.sum_mul]
  rcases eq_or_lt_of_le hW_nn with hW0 | hWpos
  · have hX0 : ∀ i, X i = 0 := fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hX u)).mp hW0.symm i (Finset.mem_univ i)
    refine ⟨fun _ => 0, 0, fun _ => ⟨le_refl _, fun h => absurd rfl h⟩, ?_, ?_, ?_⟩ <;> simp [W, A, hX0]
  · rcases eq_or_lt_of_le hA_le with hAM | hAlt
    ·
      let x : Fin (M + 1) → ℚ := fun i => if i.val = M then W else 0
      refine ⟨x, M, ?_, ?_, ?_, ?_⟩
      · intro i; dsimp only [x]; split_ifs with hi
        · exact ⟨hW_nn, fun _ => ⟨by omega, by omega⟩⟩
        · exact ⟨le_refl _, fun h => absurd rfl h⟩
      · dsimp only [x]; rw [Finset.sum_eq_single (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1))]
        · simp
        · intro i _ hne; rw [if_neg (fun h => hne (Fin.ext h))]
        · intro h; exact absurd (Finset.mem_univ _) h
      · dsimp only [x]; rw [Finset.sum_eq_single (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1))]
        · simp [hAM]
        · intro i _ hne; rw [if_neg (fun h => hne (Fin.ext h)), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      ·
        have hX_lt0 : ∀ i : Fin (M + 1), i.val < M → X i = 0 := by
          intro i hi
          have hdiff0 : ∑ u : Fin (M + 1), X u * ((M : ℚ) - (u.val : ℚ)) = 0 := by
            have : (∑ u : Fin (M + 1), X u * ((M : ℚ) - (u.val : ℚ))) = W * (M : ℚ) - A := by
              simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; rfl
            linarith
          have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ =>
            mul_nonneg (hX u) (sub_nonneg.mpr (by exact_mod_cast Nat.le_of_lt_succ u.isLt)))).mp hdiff0 i (Finset.mem_univ i)
          have hpos : (0 : ℚ) < (M : ℚ) - (i.val : ℚ) := sub_pos.mpr (by exact_mod_cast hi)
          exact (mul_eq_zero.mp hterm0).resolve_right (ne_of_gt hpos)
        dsimp only [x]
        rw [Finset.sum_eq_single (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1))]
        · simp only [ite_true]
          have hXeq : ∑ i : Fin (M + 1), X i * (i.val : ℚ) * (i.val : ℚ) =
              X ⟨M, Nat.lt_succ_self M⟩ * (M : ℚ) * (M : ℚ) := by
            rw [Finset.sum_eq_single (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1))]
            · intro i _ hne; rw [hX_lt0 i (by have := i.isLt; have : i.val ≠ M := fun h => hne (Fin.ext h); omega)]; ring
            · intro h; exact absurd (Finset.mem_univ _) h
          have hWeq : W = X ⟨M, Nat.lt_succ_self M⟩ := by
            dsimp only [W]; rw [Finset.sum_eq_single (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1))]
            · intro i _ hne; exact hX_lt0 i (by have := i.isLt; have : i.val ≠ M := fun h => hne (Fin.ext h); omega)
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hXeq, hWeq]
        · intro i _ hne; rw [if_neg (fun h => hne (Fin.ext h))]; ring
        · intro h; exact absurd (Finset.mem_univ _) h
    ·
      let μ : ℚ := A / W
      have hμ_nn : 0 ≤ μ := div_nonneg hA_nn (le_of_lt hWpos)
      have hμ_lt : μ < (M : ℚ) := (div_lt_iff₀ hWpos).mpr (by linarith)
      have hμ_num_nn : 0 ≤ μ.num := Rat.num_nonneg.mpr hμ_nn
      have hμ_den_pos : 0 < μ.den := μ.pos
      let a : ℕ := μ.num.toNat / μ.den
      have hμ_eq : μ = (μ.num.toNat : ℚ) / (μ.den : ℚ) := by
        have h1 : (μ.num.toNat : ℤ) = μ.num := Int.toNat_of_nonneg hμ_num_nn
        have h2 : μ = (μ.num : ℚ) / (μ.den : ℚ) := (Rat.num_div_den μ).symm
        conv_lhs => rw [h2, ← h1]; simp only [Int.cast_natCast]
      have ha_le_μ : (a : ℚ) ≤ μ := by
        rw [hμ_eq, le_div_iff₀ (by exact_mod_cast hμ_den_pos : (0 : ℚ) < (μ.den : ℚ))]
        exact_mod_cast Nat.div_mul_le_self μ.num.toNat μ.den
      have hμ_lt_a1 : μ < ((a + 1 : ℕ) : ℚ) := by
        rw [hμ_eq, div_lt_iff₀ (by exact_mod_cast hμ_den_pos : (0 : ℚ) < (μ.den : ℚ))]
        have := Nat.lt_mul_div_succ μ.num.toNat hμ_den_pos
        rw [mul_comm] at this; exact_mod_cast this
      have ha_lt_M : a < M := by
        have : (a : ℚ) < (M : ℚ) := lt_of_le_of_lt ha_le_μ hμ_lt
        exact_mod_cast this
      have haW_le : (a : ℚ) * W ≤ A := by
        have := mul_le_mul_of_nonneg_right ha_le_μ (le_of_lt hWpos)
        dsimp only [μ] at this; rwa [div_mul_cancel₀ _ (ne_of_gt hWpos)] at this
      have hA_lt_a1W : A < ((a : ℚ) + 1) * W := by
        have := mul_lt_mul_of_pos_right hμ_lt_a1 hWpos
        dsimp only [μ] at this; rw [div_mul_cancel₀ _ (ne_of_gt hWpos)] at this; push_cast at this; exact this
      let i0 : Fin (M + 1) := ⟨a, by omega⟩
      let i1 : Fin (M + 1) := ⟨a + 1, by omega⟩
      have hne01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp only [i0, i1] at this; omega
      let x : Fin (M + 1) → ℚ := fun i =>
        if i = i0 then ((a : ℚ) + 1) * W - A
        else if i = i1 then A - (a : ℚ) * W
        else 0
      refine ⟨x, a, ?_, ?_, ?_, ?_⟩
      · intro i; dsimp only [x]; split_ifs with h0 h1
        · subst h0; exact ⟨by linarith, fun _ => ⟨by dsimp only [i0]; omega, by dsimp only [i0]; omega⟩⟩
        · subst h1; exact ⟨by linarith, fun _ => ⟨by dsimp only [i1]; omega, by dsimp only [i1]; omega⟩⟩
        · exact ⟨le_refl _, fun h => absurd rfl h⟩
      · have hpair : ∑ i : Fin (M + 1), x i = x i0 + x i1 := by
          rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin (M + 1))))]
          · exact Finset.sum_pair hne01
          · intro i _ hi; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            dsimp only [x]; rw [if_neg hi.1, if_neg hi.2]
        rw [hpair]; dsimp only [x]; rw [if_pos rfl, if_neg hne01.symm, if_pos rfl]; ring
      · have hpair : ∑ i : Fin (M + 1), x i * (i.val : ℚ) = x i0 * (i0.val : ℚ) + x i1 * (i1.val : ℚ) := by
          rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin (M + 1))))]
          · exact Finset.sum_pair hne01
          · intro i _ hi; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            dsimp only [x]; rw [if_neg hi.1, if_neg hi.2, zero_mul]
        rw [hpair]; dsimp only [x, i0, i1]; rw [if_pos rfl, if_neg hne01.symm, if_pos rfl]; push_cast; ring
      · have hpair : ∑ i : Fin (M + 1), x i * (i.val : ℚ) * (i.val : ℚ) =
            x i0 * (i0.val : ℚ) * (i0.val : ℚ) + x i1 * (i1.val : ℚ) * (i1.val : ℚ) := by
          rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin (M + 1))))]
          · exact Finset.sum_pair hne01
          · intro i _ hi; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            dsimp only [x]; rw [if_neg hi.1, if_neg hi.2]; ring
        have hlhs : ∑ i : Fin (M + 1), x i * (i.val : ℚ) * (i.val : ℚ) =
            (2 * (a : ℚ) + 1) * A - (a : ℚ) * ((a : ℚ) + 1) * W := by
          rw [hpair]; dsimp only [x, i0, i1]; rw [if_pos rfl, if_neg hne01.symm, if_pos rfl]; push_cast; ring
        rw [hlhs]
        have hquad : ∀ i : Fin (M + 1), 0 ≤ X i * (((i.val : ℚ) - (a : ℚ)) * ((i.val : ℚ) - ((a : ℚ) + 1))) := by
          intro i; apply mul_nonneg (hX i)
          by_cases hle : i.val ≤ a
          · have h1 : (i.val : ℚ) ≤ (a : ℚ) := by exact_mod_cast hle
            exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
          · have h1 : (a : ℚ) + 1 ≤ (i.val : ℚ) := by exact_mod_cast (show a + 1 ≤ i.val by omega)
            exact mul_nonneg (by linarith) (by linarith)
        have hsum_nn : 0 ≤ ∑ i : Fin (M + 1), X i * (((i.val : ℚ) - (a : ℚ)) * ((i.val : ℚ) - ((a : ℚ) + 1))) :=
          Finset.sum_nonneg (fun i _ => hquad i)
        have hexpand : (∑ i : Fin (M + 1), X i * (((i.val : ℚ) - (a : ℚ)) * ((i.val : ℚ) - ((a : ℚ) + 1)))) =
            (∑ i : Fin (M + 1), X i * (i.val : ℚ) * (i.val : ℚ)) -
            ((2 * (a : ℚ) + 1) * A - (a : ℚ) * ((a : ℚ) + 1) * W) := by
          have hterm : ∀ i : Fin (M + 1),
              X i * (((i.val : ℚ) - (a : ℚ)) * ((i.val : ℚ) - ((a : ℚ) + 1))) =
              X i * (i.val : ℚ) * (i.val : ℚ) - (2 * (a : ℚ) + 1) * (X i * (i.val : ℚ)) + (a : ℚ) * ((a : ℚ) + 1) * X i :=
            fun i => by ring
          simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; dsimp only [A, W]; ring
        linarith

private def inRegion (m n l q d : ℕ) : Prop :=
  let K := 2 * l / 3
  let L := min K n
  let Cmax := min K m
  ∃ (x : Fin (L + 1) → ℚ) (y : Fin (Cmax + 1) → ℚ) (a b' : ℕ),
    (∀ i, 0 ≤ x i ∧ (x i ≠ 0 → a ≤ i.val ∧ i.val ≤ a + 1)) ∧
    (∀ i, 0 ≤ y i ∧ (y i ≠ 0 → b' ≤ i.val ∧ i.val ≤ b' + 1)) ∧
    (∑ i, x i) + (∑ i, y i) ≤ (q : ℚ) ∧
    let A := ∑ i, x i * (i.val : ℚ)
    let B := ∑ i, y i * (i.val : ℚ)
    let T := ((m * n * d : ℕ) : ℚ)
    let nr := ((n - 1 : ℕ) : ℚ)
    let mr := ((m - 1 : ℕ) : ℚ)
    T ≤ A + B ∧
    nr * T ≤ 2 * (∑ i, x i * (i.val : ℚ) * ((n - i.val : ℕ) : ℚ)) + 2 * nr * B ∧
    mr * T ≤ 2 * (∑ i, y i * (i.val : ℚ) * ((m - i.val : ℕ) : ℚ)) + 2 * mr * A

private lemma reachable_imp_region {m n b l q d : ℕ} (hm : 0 < m) (hn : 0 < n) (hb : 0 < b) (hl : 2 ≤ l)
    {p : Option (Fin m × Fin n) → Fin (m + n) → Fin (m + n) × Fin (m + n)}
    (hp : good m n p) {a_sc : ℕ} (ha_pos : 0 < a_sc)
    (ask : Fin (a_sc * q) → (Fin (m + n) → Set ℤ))
    (hsep : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
      ∀ u v : Option (Fin m × Fin n), u ≠ v → a_sc * d ≤
        (Finset.univ.filter (fun j : Fin (a_sc * q) =>
          decide (accepts b l p u (ask j)) ≠ decide (accepts b l p v (ask j)))).card) :
    inRegion m n l q d := by
  classical
  have hsep' : ∀ u v : Option (Fin m × Fin n), u ≠ v → a_sc * d ≤
      (Finset.univ.filter (fun j : Fin (a_sc * q) =>
        decide (accepts b l p u (ask j)) ≠ decide (accepts b l p v (ask j)))).card := by
    intro u v huv; convert hsep u v huv
  let K := 2 * l / 3
  let L := min K n
  let Cmax := min K m
  let H : Fin (a_sc * q) → Finset (Fin m × Fin n) :=
    fun j => Finset.univ.filter (fun e => ¬ accepts b l p (some e) (ask j))
  let isRow : Fin (a_sc * q) → Prop :=
    fun j => accepts b l p none (ask j) ∧ ∃ r0 : Fin m, (∀ e ∈ H j, e.1 = r0) ∧ (H j).card ≤ L
  let isCol : Fin (a_sc * q) → Prop :=
    fun j => accepts b l p none (ask j) ∧ ¬ isRow j
  have hcol_star : ∀ j, isCol j → ∃ c0 : Fin n, (∀ e ∈ H j, e.2 = c0) ∧ (H j).card ≤ Cmax := by
    intro j ⟨hnone, hnotrow⟩
    rcases star_of_menu hm hn hb hl hp (ask j) hnone with h1 | h2
    · exact absurd ⟨hnone, h1⟩ hnotrow
    · exact h2

  let X : Fin (L + 1) → ℚ := fun s =>
    ((Finset.univ.filter (fun j : Fin (a_sc * q) => isRow j ∧ (H j).card = s.val)).card : ℚ) / (a_sc : ℚ)
  let Y : Fin (Cmax + 1) → ℚ := fun s =>
    ((Finset.univ.filter (fun j : Fin (a_sc * q) => isCol j ∧ (H j).card = s.val)).card : ℚ) / (a_sc : ℚ)
  have ha_q : (0 : ℚ) < (a_sc : ℚ) := by exact_mod_cast ha_pos
  have hX_nn : ∀ s, 0 ≤ X s := fun s => div_nonneg (Nat.cast_nonneg _) (le_of_lt ha_q)
  have hY_nn : ∀ s, 0 ≤ Y s := fun s => div_nonneg (Nat.cast_nonneg _) (le_of_lt ha_q)

  have hsum_row : ∀ f : ℕ → ℚ,
      (∑ j ∈ Finset.univ.filter isRow, f (H j).card) = (a_sc : ℚ) * ∑ s : Fin (L + 1), X s * f s.val := by
    intro f
    rw [Finset.mul_sum]
    have hterm : ∀ s : Fin (L + 1), (a_sc : ℚ) * (X s * f s.val) =
        ∑ j ∈ (Finset.univ.filter isRow).filter (fun j => (H j).card = s.val), f (H j).card := by
      intro s
      have heq_f : (Finset.univ.filter isRow).filter (fun j => (H j).card = s.val) =
          Finset.univ.filter (fun j : Fin (a_sc * q) => isRow j ∧ (H j).card = s.val) := by
        ext j; simp
      rw [heq_f]
      have hcongr : (∑ j ∈ Finset.univ.filter (fun j : Fin (a_sc * q) => isRow j ∧ (H j).card = s.val), f (H j).card) =
          ((Finset.univ.filter (fun j : Fin (a_sc * q) => isRow j ∧ (H j).card = s.val)).card : ℚ) * f s.val := by
        rw [Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2.2]), Finset.sum_const, nsmul_eq_mul]
      rw [hcongr]; dsimp only [X]; field_simp
    rw [Finset.sum_congr rfl (fun s _ => hterm s)]
    symm
    have hpart := Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter isRow) (t := (Finset.univ : Finset (Fin (L + 1))))
      (g := fun j => (⟨min (H j).card L, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (L + 1)))
      (f := fun j => f (H j).card) (fun _ _ => Finset.mem_univ _)
    rw [← hpart]; apply Finset.sum_congr rfl; intro s _
    congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hr, heq⟩; refine ⟨hr, Fin.ext ?_⟩
      have hle : (H j).card ≤ L := by rcases hr.2 with ⟨_, _, h⟩; exact h
      dsimp only; rw [min_eq_left hle, heq]
    · rintro ⟨hr, heq⟩; refine ⟨hr, ?_⟩
      have hle : (H j).card ≤ L := by rcases hr.2 with ⟨_, _, h⟩; exact h
      have := congrArg Fin.val heq; dsimp only at this; rw [min_eq_left hle] at this; exact this
  have hsum_col : ∀ f : ℕ → ℚ,
      (∑ j ∈ Finset.univ.filter isCol, f (H j).card) = (a_sc : ℚ) * ∑ s : Fin (Cmax + 1), Y s * f s.val := by
    intro f
    rw [Finset.mul_sum]
    have hterm : ∀ s : Fin (Cmax + 1), (a_sc : ℚ) * (Y s * f s.val) =
        ∑ j ∈ (Finset.univ.filter isCol).filter (fun j => (H j).card = s.val), f (H j).card := by
      intro s
      have heq_f : (Finset.univ.filter isCol).filter (fun j => (H j).card = s.val) =
          Finset.univ.filter (fun j : Fin (a_sc * q) => isCol j ∧ (H j).card = s.val) := by
        ext j; simp
      rw [heq_f]
      have hcongr : (∑ j ∈ Finset.univ.filter (fun j : Fin (a_sc * q) => isCol j ∧ (H j).card = s.val), f (H j).card) =
          ((Finset.univ.filter (fun j : Fin (a_sc * q) => isCol j ∧ (H j).card = s.val)).card : ℚ) * f s.val := by
        rw [Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2.2]), Finset.sum_const, nsmul_eq_mul]
      rw [hcongr]; dsimp only [Y]; field_simp
    rw [Finset.sum_congr rfl (fun s _ => hterm s)]
    symm
    have hpart := Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter isCol) (t := (Finset.univ : Finset (Fin (Cmax + 1))))
      (g := fun j => (⟨min (H j).card Cmax, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (Cmax + 1)))
      (f := fun j => f (H j).card) (fun _ _ => Finset.mem_univ _)
    rw [← hpart]; apply Finset.sum_congr rfl; intro s _
    congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hc, heq⟩; refine ⟨hc, Fin.ext ?_⟩
      have hle : (H j).card ≤ Cmax := by rcases hcol_star j hc with ⟨_, _, h⟩; exact h
      dsimp only; rw [min_eq_left hle, heq]
    · rintro ⟨hc, heq⟩; refine ⟨hc, ?_⟩
      have hle : (H j).card ≤ Cmax := by rcases hcol_star j hc with ⟨_, _, h⟩; exact h
      have := congrArg Fin.val heq; dsimp only at this; rw [min_eq_left hle] at this; exact this
  have hdisj_rc : Disjoint (Finset.univ.filter isRow) (Finset.univ.filter isCol) := by
    rw [Finset.disjoint_left]; intro j h1 h2; rw [Finset.mem_filter] at h1 h2; exact h2.2.2 h1.2
  have hunion_rc : Finset.univ.filter isRow ∪ Finset.univ.filter isCol =
      Finset.univ.filter (fun j : Fin (a_sc * q) => accepts b l p none (ask j)) := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h); exact h.1; exact h.1
    · intro h; by_cases hr : isRow j; exact Or.inl hr; exact Or.inr ⟨h, hr⟩

  have hsum_XY : (∑ s, X s) + (∑ s, Y s) ≤ (q : ℚ) := by
    have h1 := hsum_row (fun _ => 1); have h2 := hsum_col (fun _ => 1)
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h1 h2
    have hcard_le : (Finset.univ.filter isRow).card + (Finset.univ.filter isCol).card ≤ a_sc * q := by
      rw [← Finset.card_union_of_disjoint hdisj_rc]
      calc (Finset.univ.filter isRow ∪ Finset.univ.filter isCol).card ≤ (Finset.univ : Finset (Fin (a_sc * q))).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = a_sc * q := by simp
    have hq_cast : ((Finset.univ.filter isRow).card : ℚ) + ((Finset.univ.filter isCol).card : ℚ) ≤ (a_sc : ℚ) * (q : ℚ) := by
      exact_mod_cast hcard_le
    nlinarith

  have hsep_none_zero : ∀ (j : Fin (a_sc * q)) (u v : Option (Fin m × Fin n)),
      ¬ accepts b l p none (ask j) → decide (accepts b l p u (ask j)) = decide (accepts b l p v (ask j)) := by
    intro j u v hnot
    have hfalse : ∀ w : Option (Fin m × Fin n), ¬ accepts b l p w (ask j) := by
      intro w hw; cases w with
      | none => exact hnot hw
      | some e => exact hnot (accepts_some_imp_none hm hn hb hl hp hw)
    rw [decide_eq_false (hfalse u), decide_eq_false (hfalse v)]

  have hineq1 : ((m * n * d : ℕ) : ℚ) ≤ (∑ s, X s * (s.val : ℚ)) + (∑ s, Y s * (s.val : ℚ)) := by
    have hlb : m * n * (a_sc * d) ≤ ∑ e : Fin m × Fin n,
        (Finset.univ.filter (fun j : Fin (a_sc * q) =>
          decide (accepts b l p none (ask j)) ≠ decide (accepts b l p (some e) (ask j)))).card := by
      calc m * n * (a_sc * d) = ∑ _e : Fin m × Fin n, (a_sc * d) := by simp [mul_assoc]
        _ ≤ _ := Finset.sum_le_sum (fun e _ => hsep' none (some e) (by simp))
    have hswap : (∑ e : Fin m × Fin n,
        (Finset.univ.filter (fun j : Fin (a_sc * q) =>
          decide (accepts b l p none (ask j)) ≠ decide (accepts b l p (some e) (ask j)))).card) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (a_sc * q) => accepts b l p none (ask j)), (H j).card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun j : Fin (a_sc * q) => accepts b l p none (ask j))))]
      · apply Finset.sum_congr rfl; intro j hj; rw [Finset.mem_filter] at hj
        dsimp only [H]; rw [Finset.card_filter]; apply Finset.sum_congr rfl; intro e _
        have hiff : (decide (accepts b l p none (ask j)) ≠ decide (accepts b l p (some e) (ask j))) ↔ ¬ accepts b l p (some e) (ask j) := by
          rw [decide_eq_true hj.2]; by_cases ha : accepts b l p (some e) (ask j) <;> simp [ha]
        by_cases hc : ¬ accepts b l p (some e) (ask j)
        · rw [if_pos hc, if_pos (hiff.mpr hc)]
        · rw [if_neg hc, if_neg (mt hiff.mp hc)]
      · intro j _ hj; rw [Finset.mem_filter] at hj; push_neg at hj
        apply Finset.sum_eq_zero; intro e _; rw [if_neg (not_not.mpr (hsep_none_zero j none (some e) (hj (Finset.mem_univ _))))]
    rw [← hunion_rc, Finset.sum_union hdisj_rc] at hswap
    have hq_lb : ((m * n * d : ℕ) : ℚ) * (a_sc : ℚ) ≤
        (∑ j ∈ Finset.univ.filter isRow, ((H j).card : ℚ)) + (∑ j ∈ Finset.univ.filter isCol, ((H j).card : ℚ)) := by
      have h1 : ((m * n * (a_sc * d) : ℕ) : ℚ) ≤
          (((∑ j ∈ Finset.univ.filter isRow, (H j).card) + (∑ j ∈ Finset.univ.filter isCol, (H j).card) : ℕ) : ℚ) := by
        exact_mod_cast (hswap ▸ hlb)
      push_cast at h1 ⊢; linarith
    rw [hsum_row (fun k => (k : ℚ)), hsum_col (fun k => (k : ℚ))] at hq_lb
    nlinarith

  have hineq2 : ((n - 1 : ℕ) : ℚ) * ((m * n * d : ℕ) : ℚ) ≤
      2 * (∑ s : Fin (L + 1), X s * (s.val : ℚ) * ((n - s.val : ℕ) : ℚ)) +
      2 * ((n - 1 : ℕ) : ℚ) * (∑ s : Fin (Cmax + 1), Y s * (s.val : ℚ)) := by
    let P_row : Finset (Fin m × Fin n × Fin n) := Finset.univ.filter (fun t => t.2.1 ≠ t.2.2)
    have hcard_Prow : P_row.card = m * n * (n - 1) := by
      have h1 : P_row.card = ∑ _r : Fin m, ∑ c1 : Fin n, (Finset.univ.erase c1).card := by
        dsimp only [P_row]
        have : P_row.card = ∑ t : Fin m × Fin n × Fin n, if t.2.1 ≠ t.2.2 then 1 else 0 := Finset.card_filter _ _
        rw [this]; simp_rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro r _
        apply Finset.sum_congr rfl; intro c1 _
        rw [Finset.card_erase_of_mem (Finset.mem_univ c1), Finset.card_univ, Fintype.card_fin]
        have h2 : (∑ c2 : Fin n, if c1 ≠ c2 then (1 : ℕ) else 0) = (Finset.univ.filter (fun c2 : Fin n => c1 ≠ c2)).card :=
          (Finset.card_filter _ _).symm
        rw [h2]
        have h3 : Finset.univ.filter (fun c2 : Fin n => c1 ≠ c2) = Finset.univ.erase c1 := by
          ext c2; simp [ne_comm]
        rw [h3, Finset.card_erase_of_mem (Finset.mem_univ c1), Finset.card_univ, Fintype.card_fin]
      rw [h1]; simp [Finset.card_erase_of_mem, mul_assoc]
    have hlb : m * n * (n - 1) * (a_sc * d) ≤ ∑ t ∈ P_row,
        (Finset.univ.filter (fun j : Fin (a_sc * q) =>
          decide (accepts b l p (some (t.1, t.2.1)) (ask j)) ≠ decide (accepts b l p (some (t.1, t.2.2)) (ask j)))).card := by
      calc m * n * (n - 1) * (a_sc * d) = ∑ _t ∈ P_row, (a_sc * d) := by rw [Finset.sum_const, hcard_Prow, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum (fun t ht => hsep' (some (t.1, t.2.1)) (some (t.1, t.2.2)) (by
            rw [Finset.mem_filter] at ht; intro heq; injection heq with heq; exact ht.2 (congrArg Prod.snd heq)))
    have hswap : (∑ t ∈ P_row,
        (Finset.univ.filter (fun j : Fin (a_sc * q) =>
          decide (accepts b l p (some (t.1, t.2.1)) (ask j)) ≠ decide (accepts b l p (some (t.1, t.2.2)) (ask j)))).card) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (a_sc * q) => accepts b l p none (ask j)),
          (P_row.filter (fun t => ((t.1, t.2.1) ∈ H j) ≠ ((t.1, t.2.2) ∈ H j))).card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun j : Fin (a_sc * q) => accepts b l p none (ask j))))]
      · apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro t _
        have hiff : (decide (accepts b l p (some (t.1, t.2.1)) (ask j)) ≠ decide (accepts b l p (some (t.1, t.2.2)) (ask j))) ↔
            (((t.1, t.2.1) ∈ H j) ≠ ((t.1, t.2.2) ∈ H j)) := by
          dsimp only [H]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h1 : accepts b l p (some (t.1, t.2.1)) (ask j) <;> by_cases h2 : accepts b l p (some (t.1, t.2.2)) (ask j) <;> simp [h1, h2]
        by_cases hc : ((t.1, t.2.1) ∈ H j) ≠ ((t.1, t.2.2) ∈ H j)
        · rw [if_pos hc, if_pos (hiff.mpr hc)]
        · rw [if_neg hc, if_neg (mt hiff.mp hc)]
      · intro j _ hj; rw [Finset.mem_filter] at hj; push_neg at hj
        apply Finset.sum_eq_zero; intro t _
        rw [if_neg (not_not.mpr (hsep_none_zero j (some (t.1, t.2.1)) (some (t.1, t.2.2)) (hj (Finset.mem_univ _))))]
    rw [← hunion_rc, Finset.sum_union hdisj_rc] at hswap
    have hrow_cnt : ∀ j ∈ Finset.univ.filter isRow,
        (P_row.filter (fun t => ((t.1, t.2.1) ∈ H j) ≠ ((t.1, t.2.2) ∈ H j))).card = 2 * (H j).card * (n - (H j).card) := by
      intro j hj; rw [Finset.mem_filter] at hj
      rcases hj.2.2 with ⟨r0, hr0, _⟩
      let C : Finset (Fin n) := (H j).image Prod.snd
      have hC_card : C.card = (H j).card := Finset.card_image_of_injOn (fun x hx y hy hxy => Prod.ext ((hr0 x hx).trans (hr0 y hy).symm) hxy)
      have hmem_iff : ∀ r c, (r, c) ∈ H j ↔ r = r0 ∧ c ∈ C := by
        intro r c; constructor
        · intro h; exact ⟨hr0 _ h, Finset.mem_image.mpr ⟨(r, c), h, rfl⟩⟩
        · rintro ⟨hr_eq, hc⟩; rcases Finset.mem_image.mp hc with ⟨⟨r', c'⟩, h', hc'⟩
          dsimp only at hc'; subst hc'; have hr' : r' = r0 := hr0 _ h'; rw [hr_eq, ← hr']; exact h'
      have hpart : P_row.filter (fun t => ((t.1, t.2.1) ∈ H j) ≠ ((t.1, t.2.2) ∈ H j)) =
          (C ×ˢ (Finset.univ \ C)).image (fun p => (r0, p.1, p.2)) ∪
          ((Finset.univ \ C) ×ˢ C).image (fun p => (r0, p.1, p.2)) := by
        ext ⟨r, c1, c2⟩
        simp only [P_row, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_sdiff, hmem_iff]
        constructor
        · rintro ⟨hne, hdiff⟩
          by_cases hr : r = r0
          · subst hr; by_cases h1 : c1 ∈ C
            · left; refine ⟨(c1, c2), ⟨h1, ?_⟩, rfl⟩; intro h2; exact hdiff (by simp [h1, h2])
            · right; refine ⟨(c1, c2), ⟨h1, ?_⟩, rfl⟩; by_contra h2; exact hdiff (by simp [h1, h2])
          · exfalso; exact hdiff (by simp [hr])
        · rintro (⟨⟨a1, a2⟩, ⟨h1, h2⟩, heq⟩ | ⟨⟨a1, a2⟩, ⟨h1, h2⟩, heq⟩)
          · injection heq with hr heq2; injection heq2 with h1' h2'; subst hr; subst h1'; subst h2'
            exact ⟨fun h => h2 (h ▸ h1), by simp [h1, h2]⟩
          · injection heq with hr heq2; injection heq2 with h1' h2'; subst hr; subst h1'; subst h2'
            exact ⟨fun h => h1 (h ▸ h2), by simp [h1, h2]⟩
      have hdisj_lr : Disjoint ((C ×ˢ (Finset.univ \ C)).image (fun p => (r0, p.1, p.2)))
          (((Finset.univ \ C) ×ˢ C).image (fun p => (r0, p.1, p.2))) := by
        rw [Finset.disjoint_left]; intro t ht1 ht2
        rcases Finset.mem_image.mp ht1 with ⟨⟨a1, a2⟩, ha, heq1⟩
        rcases Finset.mem_image.mp ht2 with ⟨⟨b1, b2⟩, hb, heq2⟩
        rw [← heq1] at heq2; injection heq2 with _ heq3; injection heq3 with h1 _; subst h1
        rw [Finset.mem_product, Finset.mem_sdiff] at ha hb; exact hb.1.2 ha.1
      have hinj : Function.Injective (fun p : Fin n × Fin n => (r0, p.1, p.2)) := fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl
      rw [hpart, Finset.card_union_of_disjoint hdisj_lr, Finset.card_image_of_injective _ hinj,
          Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_product,
          Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hC_card]
      ring
    have hcol_cnt : ∀ j ∈ Finset.univ.filter isCol,
        (P_row.filter (fun t => ((t.1, t.2.1) ∈ H j) ≠ ((t.1, t.2.2) ∈ H j))).card = 2 * (n - 1) * (H j).card := by
      intro j hj; rw [Finset.mem_filter] at hj
      rcases hcol_star j hj.2 with ⟨c0, hc0, _⟩
      let R : Finset (Fin m) := (H j).image Prod.fst
      have hR_card : R.card = (H j).card := Finset.card_image_of_injOn (fun x hx y hy hxy => Prod.ext hxy ((hc0 x hx).trans (hc0 y hy).symm))
      have hmem_iff : ∀ r c, (r, c) ∈ H j ↔ r ∈ R ∧ c = c0 := by
        intro r c; constructor
        · intro h; exact ⟨Finset.mem_image.mpr ⟨(r, c), h, rfl⟩, hc0 _ h⟩
        · rintro ⟨hr, hc_eq⟩; rcases Finset.mem_image.mp hr with ⟨⟨r', c'⟩, h', hr'⟩
          dsimp only at hr'; subst hr'; have hc' : c' = c0 := hc0 _ h'; rw [hc_eq, ← hc']; exact h'
      have hpart : P_row.filter (fun t => ((t.1, t.2.1) ∈ H j) ≠ ((t.1, t.2.2) ∈ H j)) =
          (R ×ˢ (Finset.univ.erase c0)).image (fun p => (p.1, c0, p.2)) ∪
          (R ×ˢ (Finset.univ.erase c0)).image (fun p => (p.1, p.2, c0)) := by
        ext ⟨r, c1, c2⟩
        simp only [P_row, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_erase, hmem_iff]
        constructor
        · rintro ⟨hne, hdiff⟩
          by_cases hr : r ∈ R
          · by_cases h1 : c1 = c0
            · left; refine ⟨(r, c2), ⟨hr, fun h => hne (h1.trans h.symm)⟩, by rw [h1]⟩
            · right; have h2 : c2 = c0 := by by_contra h2; exact hdiff (by simp [hr, h1, h2])
              exact ⟨(r, c1), ⟨hr, h1⟩, by rw [h2]⟩
          · exfalso; exact hdiff (by simp [hr])
        · rintro (⟨⟨r', c'⟩, ⟨hr', hne'⟩, heq⟩ | ⟨⟨r', c'⟩, ⟨hr', hne'⟩, heq⟩)
          · injection heq with h1 heq2; injection heq2 with h2 h3; subst h1; subst h2; subst h3
            exact ⟨Ne.symm hne', by simp [hr', hne']⟩
          · injection heq with h1 heq2; injection heq2 with h2 h3; subst h1; subst h2; subst h3
            exact ⟨hne', by simp [hr', hne']⟩
      have hdisj_lr : Disjoint ((R ×ˢ (Finset.univ.erase c0)).image (fun p => (p.1, c0, p.2)))
          ((R ×ˢ (Finset.univ.erase c0)).image (fun p => (p.1, p.2, c0))) := by
        rw [Finset.disjoint_left]; intro t ht1 ht2
        rcases Finset.mem_image.mp ht1 with ⟨⟨r1, c1⟩, h1, heq1⟩
        rcases Finset.mem_image.mp ht2 with ⟨⟨r2, c2⟩, h2, heq2⟩
        rw [← heq1] at heq2; injection heq2 with _ heq3; injection heq3 with hc _; subst hc
        rw [Finset.mem_product, Finset.mem_erase] at h2; exact h2.2.1 rfl
      have hinj1 : Function.Injective (fun p : Fin m × Fin n => (p.1, c0, p.2)) := fun _ _ h => by
        injection h with h1 h2; injection h2 with _ h3; exact Prod.ext h1 h3
      have hinj2 : Function.Injective (fun p : Fin m × Fin n => (p.1, p.2, c0)) := fun _ _ h => by
        injection h with h1 h2; injection h2 with h3 _; exact Prod.ext h1 h3
      rw [hpart, Finset.card_union_of_disjoint hdisj_lr, Finset.card_image_of_injective _ hinj1,
          Finset.card_image_of_injective _ hinj2, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ c0),
          Finset.card_univ, Fintype.card_fin, hR_card]
      ring
    rw [Finset.sum_congr rfl hrow_cnt, Finset.sum_congr rfl hcol_cnt] at hswap
    have hq_lb : ((n - 1 : ℕ) : ℚ) * ((m * n * d : ℕ) : ℚ) * (a_sc : ℚ) ≤
        (∑ j ∈ Finset.univ.filter isRow, (2 * ((H j).card : ℚ) * ((n - (H j).card : ℕ) : ℚ))) +
        (∑ j ∈ Finset.univ.filter isCol, (2 * ((n - 1 : ℕ) : ℚ) * ((H j).card : ℚ))) := by
      have h1 : ((m * n * (n - 1) * (a_sc * d) : ℕ) : ℚ) ≤
          (((∑ j ∈ Finset.univ.filter isRow, 2 * (H j).card * (n - (H j).card)) +
            (∑ j ∈ Finset.univ.filter isCol, 2 * (n - 1) * (H j).card) : ℕ) : ℚ) := by
        exact_mod_cast (hswap ▸ hlb)
      push_cast at h1 ⊢; linarith
    have hr_rew := hsum_row (fun k => 2 * (k : ℚ) * ((n - k : ℕ) : ℚ))
    have hc_rew := hsum_col (fun k => 2 * ((n - 1 : ℕ) : ℚ) * (k : ℚ))
    rw [hr_rew, hc_rew] at hq_lb
    have h1 : (∑ s : Fin (L + 1), X s * (2 * (s.val : ℚ) * ((n - s.val : ℕ) : ℚ))) =
        2 * (∑ s : Fin (L + 1), X s * (s.val : ℚ) * ((n - s.val : ℕ) : ℚ)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; ring
    have h2 : (∑ s : Fin (Cmax + 1), Y s * (2 * ((n - 1 : ℕ) : ℚ) * (s.val : ℚ))) =
        2 * ((n - 1 : ℕ) : ℚ) * (∑ s : Fin (Cmax + 1), Y s * (s.val : ℚ)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; ring
    rw [h1, h2] at hq_lb; nlinarith

  have hineq3 : ((m - 1 : ℕ) : ℚ) * ((m * n * d : ℕ) : ℚ) ≤
      2 * (∑ s : Fin (Cmax + 1), Y s * (s.val : ℚ) * ((m - s.val : ℕ) : ℚ)) +
      2 * ((m - 1 : ℕ) : ℚ) * (∑ s : Fin (L + 1), X s * (s.val : ℚ)) := by
    let P_col : Finset (Fin m × Fin m × Fin n) := Finset.univ.filter (fun t => t.1 ≠ t.2.1)
    have hcard_Pcol : P_col.card = m * (m - 1) * n := by
      have h1 : P_col.card = ∑ r1 : Fin m, ∑ _r2 ∈ Finset.univ.erase r1, (Finset.univ : Finset (Fin n)).card := by
        dsimp only [P_col]
        have : P_col.card = ∑ t : Fin m × Fin m × Fin n, if t.1 ≠ t.2.1 then 1 else 0 := Finset.card_filter _ _
        rw [this]; simp_rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro r1 _
        have h2 : (∑ r2 : Fin m, ∑ _c : Fin n, if r1 ≠ r2 then (1 : ℕ) else 0) =
            ∑ r2 : Fin m, if r1 ≠ r2 then n else 0 := by
          apply Finset.sum_congr rfl; intro r2 _; split_ifs <;> simp
        rw [h2, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        have h3 : Finset.univ.filter (fun r2 : Fin m => r1 ≠ r2) = Finset.univ.erase r1 := by ext r2; simp [ne_comm]
        rw [h3, Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin]
      rw [h1]; simp [Finset.card_erase_of_mem, mul_assoc]
    have hlb : m * (m - 1) * n * (a_sc * d) ≤ ∑ t ∈ P_col,
        (Finset.univ.filter (fun j : Fin (a_sc * q) =>
          decide (accepts b l p (some (t.1, t.2.2)) (ask j)) ≠ decide (accepts b l p (some (t.2.1, t.2.2)) (ask j)))).card := by
      calc m * (m - 1) * n * (a_sc * d) = ∑ _t ∈ P_col, (a_sc * d) := by rw [Finset.sum_const, hcard_Pcol, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum (fun t ht => hsep' (some (t.1, t.2.2)) (some (t.2.1, t.2.2)) (by
            rw [Finset.mem_filter] at ht; intro heq; injection heq with heq; exact ht.2 (congrArg Prod.fst heq)))
    have hswap : (∑ t ∈ P_col,
        (Finset.univ.filter (fun j : Fin (a_sc * q) =>
          decide (accepts b l p (some (t.1, t.2.2)) (ask j)) ≠ decide (accepts b l p (some (t.2.1, t.2.2)) (ask j)))).card) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (a_sc * q) => accepts b l p none (ask j)),
          (P_col.filter (fun t => ((t.1, t.2.2) ∈ H j) ≠ ((t.2.1, t.2.2) ∈ H j))).card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun j : Fin (a_sc * q) => accepts b l p none (ask j))))]
      · apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro t _
        have hiff : (decide (accepts b l p (some (t.1, t.2.2)) (ask j)) ≠ decide (accepts b l p (some (t.2.1, t.2.2)) (ask j))) ↔
            (((t.1, t.2.2) ∈ H j) ≠ ((t.2.1, t.2.2) ∈ H j)) := by
          dsimp only [H]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h1 : accepts b l p (some (t.1, t.2.2)) (ask j) <;> by_cases h2 : accepts b l p (some (t.2.1, t.2.2)) (ask j) <;> simp [h1, h2]
        by_cases hc : ((t.1, t.2.2) ∈ H j) ≠ ((t.2.1, t.2.2) ∈ H j)
        · rw [if_pos hc, if_pos (hiff.mpr hc)]
        · rw [if_neg hc, if_neg (mt hiff.mp hc)]
      · intro j _ hj; rw [Finset.mem_filter] at hj; push_neg at hj
        apply Finset.sum_eq_zero; intro t _
        rw [if_neg (not_not.mpr (hsep_none_zero j (some (t.1, t.2.2)) (some (t.2.1, t.2.2)) (hj (Finset.mem_univ _))))]
    rw [← hunion_rc, Finset.sum_union hdisj_rc] at hswap
    have hrow_cnt : ∀ j ∈ Finset.univ.filter isRow,
        (P_col.filter (fun t => ((t.1, t.2.2) ∈ H j) ≠ ((t.2.1, t.2.2) ∈ H j))).card = 2 * (m - 1) * (H j).card := by
      intro j hj; rw [Finset.mem_filter] at hj
      rcases hj.2.2 with ⟨r0, hr0, _⟩
      let C : Finset (Fin n) := (H j).image Prod.snd
      have hC_card : C.card = (H j).card := Finset.card_image_of_injOn (fun x hx y hy hxy => Prod.ext ((hr0 x hx).trans (hr0 y hy).symm) hxy)
      have hmem_iff : ∀ r c, (r, c) ∈ H j ↔ r = r0 ∧ c ∈ C := by
        intro r c; constructor
        · intro h; exact ⟨hr0 _ h, Finset.mem_image.mpr ⟨(r, c), h, rfl⟩⟩
        · rintro ⟨hr_eq, hc⟩; rcases Finset.mem_image.mp hc with ⟨⟨r', c'⟩, h', hc'⟩
          dsimp only at hc'; subst hc'; have hr' : r' = r0 := hr0 _ h'; rw [hr_eq, ← hr']; exact h'
      have hpart : P_col.filter (fun t => ((t.1, t.2.2) ∈ H j) ≠ ((t.2.1, t.2.2) ∈ H j)) =
          ((Finset.univ.erase r0) ×ˢ C).image (fun p => (r0, p.1, p.2)) ∪
          ((Finset.univ.erase r0) ×ˢ C).image (fun p => (p.1, r0, p.2)) := by
        ext ⟨r1, r2, c⟩
        simp only [P_col, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_erase, hmem_iff]
        constructor
        · rintro ⟨hne, hdiff⟩
          by_cases hc : c ∈ C
          · by_cases h1 : r1 = r0
            · left; refine ⟨(r2, c), ⟨fun h => hne (h1.trans h.symm), hc⟩, by rw [h1]⟩
            · right; have h2 : r2 = r0 := by by_contra h2; exact hdiff (by simp [hc, h1, h2])
              exact ⟨(r1, c), ⟨h1, hc⟩, by rw [h2]⟩
          · exfalso; exact hdiff (by simp [hc])
        · rintro (⟨⟨r', c'⟩, ⟨hne', hc'⟩, heq⟩ | ⟨⟨r', c'⟩, ⟨hne', hc'⟩, heq⟩)
          · injection heq with h1 heq2; injection heq2 with h2 h3; subst h1; subst h2; subst h3
            exact ⟨Ne.symm hne', by simp [hc', hne']⟩
          · injection heq with h1 heq2; injection heq2 with h2 h3; subst h1; subst h2; subst h3
            exact ⟨hne', by simp [hc', hne']⟩
      have hdisj_lr : Disjoint (((Finset.univ.erase r0) ×ˢ C).image (fun p => (r0, p.1, p.2)))
          (((Finset.univ.erase r0) ×ˢ C).image (fun p => (p.1, r0, p.2))) := by
        rw [Finset.disjoint_left]; intro t ht1 ht2
        rcases Finset.mem_image.mp ht1 with ⟨⟨r1, c1⟩, h1, heq1⟩
        rcases Finset.mem_image.mp ht2 with ⟨⟨r2, c2⟩, h2, heq2⟩
        rw [← heq1] at heq2; injection heq2 with hr _; subst hr
        rw [Finset.mem_product, Finset.mem_erase] at h2; exact h2.1.1 rfl
      have hinj1 : Function.Injective (fun p : Fin m × Fin n => (r0, p.1, p.2)) := fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl
      have hinj2 : Function.Injective (fun p : Fin m × Fin n => (p.1, r0, p.2)) := fun _ _ h => by
        injection h with h1 h2; injection h2 with _ h3; exact Prod.ext h1 h3
      rw [hpart, Finset.card_union_of_disjoint hdisj_lr, Finset.card_image_of_injective _ hinj1,
          Finset.card_image_of_injective _ hinj2, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ r0),
          Finset.card_univ, Fintype.card_fin, hC_card]
      ring
    have hcol_cnt : ∀ j ∈ Finset.univ.filter isCol,
        (P_col.filter (fun t => ((t.1, t.2.2) ∈ H j) ≠ ((t.2.1, t.2.2) ∈ H j))).card = 2 * (H j).card * (m - (H j).card) := by
      intro j hj; rw [Finset.mem_filter] at hj
      rcases hcol_star j hj.2 with ⟨c0, hc0, _⟩
      let R : Finset (Fin m) := (H j).image Prod.fst
      have hR_card : R.card = (H j).card := Finset.card_image_of_injOn (fun x hx y hy hxy => Prod.ext hxy ((hc0 x hx).trans (hc0 y hy).symm))
      have hmem_iff : ∀ r c, (r, c) ∈ H j ↔ r ∈ R ∧ c = c0 := by
        intro r c; constructor
        · intro h; exact ⟨Finset.mem_image.mpr ⟨(r, c), h, rfl⟩, hc0 _ h⟩
        · rintro ⟨hr, hc_eq⟩; rcases Finset.mem_image.mp hr with ⟨⟨r', c'⟩, h', hr'⟩
          dsimp only at hr'; subst hr'; have hc' : c' = c0 := hc0 _ h'; rw [hc_eq, ← hc']; exact h'
      have hpart : P_col.filter (fun t => ((t.1, t.2.2) ∈ H j) ≠ ((t.2.1, t.2.2) ∈ H j)) =
          (R ×ˢ (Finset.univ \ R)).image (fun p => (p.1, p.2, c0)) ∪
          ((Finset.univ \ R) ×ˢ R).image (fun p => (p.1, p.2, c0)) := by
        ext ⟨r1, r2, c⟩
        simp only [P_col, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_sdiff, hmem_iff]
        constructor
        · rintro ⟨hne, hdiff⟩
          by_cases hc : c = c0
          · subst hc; by_cases h1 : r1 ∈ R
            · left; refine ⟨(r1, r2), ⟨h1, ?_⟩, rfl⟩; intro h2; exact hdiff (by simp [h1, h2])
            · right; refine ⟨(r1, r2), ⟨h1, ?_⟩, rfl⟩; by_contra h2; exact hdiff (by simp [h1, h2])
          · exfalso; exact hdiff (by simp [hc])
        · rintro (⟨⟨a1, a2⟩, ⟨h1, h2⟩, heq⟩ | ⟨⟨a1, a2⟩, ⟨h1, h2⟩, heq⟩)
          · injection heq with h1' heq2; injection heq2 with h2' hc; subst h1'; subst h2'; subst hc
            exact ⟨fun h => h2 (h ▸ h1), by simp [h1, h2]⟩
          · injection heq with h1' heq2; injection heq2 with h2' hc; subst h1'; subst h2'; subst hc
            exact ⟨fun h => h1 (h ▸ h2), by simp [h1, h2]⟩
      have hdisj_lr : Disjoint ((R ×ˢ (Finset.univ \ R)).image (fun p => (p.1, p.2, c0)))
          (((Finset.univ \ R) ×ˢ R).image (fun p => (p.1, p.2, c0))) := by
        rw [Finset.disjoint_left]; intro t ht1 ht2
        rcases Finset.mem_image.mp ht1 with ⟨⟨a1, a2⟩, ha, heq1⟩
        rcases Finset.mem_image.mp ht2 with ⟨⟨b1, b2⟩, hb, heq2⟩
        rw [← heq1] at heq2; injection heq2 with h1 _; subst h1
        rw [Finset.mem_product, Finset.mem_sdiff] at ha hb; exact hb.1.2 ha.1
      have hinj : Function.Injective (fun p : Fin m × Fin m => (p.1, p.2, c0)) := fun _ _ h => by
        injection h with h1 h2; injection h2 with h3 _; exact Prod.ext h1 h3
      rw [hpart, Finset.card_union_of_disjoint hdisj_lr, Finset.card_image_of_injective _ hinj,
          Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_product,
          Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hR_card]
      ring
    rw [Finset.sum_congr rfl hrow_cnt, Finset.sum_congr rfl hcol_cnt] at hswap
    have hq_lb : ((m - 1 : ℕ) : ℚ) * ((m * n * d : ℕ) : ℚ) * (a_sc : ℚ) ≤
        (∑ j ∈ Finset.univ.filter isRow, (2 * ((m - 1 : ℕ) : ℚ) * ((H j).card : ℚ))) +
        (∑ j ∈ Finset.univ.filter isCol, (2 * ((H j).card : ℚ) * ((m - (H j).card : ℕ) : ℚ))) := by
      have h1 : ((m * (m - 1) * n * (a_sc * d) : ℕ) : ℚ) ≤
          (((∑ j ∈ Finset.univ.filter isRow, 2 * (m - 1) * (H j).card) +
            (∑ j ∈ Finset.univ.filter isCol, 2 * (H j).card * (m - (H j).card)) : ℕ) : ℚ) := by
        exact_mod_cast (hswap ▸ hlb)
      push_cast at h1 ⊢; linarith
    have hr_rew := hsum_row (fun k => 2 * ((m - 1 : ℕ) : ℚ) * (k : ℚ))
    have hc_rew := hsum_col (fun k => 2 * (k : ℚ) * ((m - k : ℕ) : ℚ))
    rw [hr_rew, hc_rew] at hq_lb
    have h1 : (∑ s : Fin (L + 1), X s * (2 * ((m - 1 : ℕ) : ℚ) * (s.val : ℚ))) =
        2 * ((m - 1 : ℕ) : ℚ) * (∑ s : Fin (L + 1), X s * (s.val : ℚ)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; ring
    have h2 : (∑ s : Fin (Cmax + 1), Y s * (2 * (s.val : ℚ) * ((m - s.val : ℕ) : ℚ))) =
        2 * (∑ s : Fin (Cmax + 1), Y s * (s.val : ℚ) * ((m - s.val : ℕ) : ℚ)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; ring
    rw [h1, h2] at hq_lb; nlinarith

  obtain ⟨x, a, hx_supp, hx_sum, hx_lin, hx_quad⟩ := two_point_concentrate L X hX_nn
  obtain ⟨y, b', hy_supp, hy_sum, hy_lin, hy_quad⟩ := two_point_concentrate Cmax Y hY_nn
  have hrow_conc : (∑ i : Fin (L + 1), X i * (i.val : ℚ) * ((n - i.val : ℕ) : ℚ)) ≤
      ∑ i : Fin (L + 1), x i * (i.val : ℚ) * ((n - i.val : ℕ) : ℚ) := by
    have hrew : ∀ (f : Fin (L + 1) → ℚ),
        (∑ i : Fin (L + 1), f i * (i.val : ℚ) * ((n - i.val : ℕ) : ℚ)) =
        (n : ℚ) * (∑ i : Fin (L + 1), f i * (i.val : ℚ)) - ∑ i : Fin (L + 1), f i * (i.val : ℚ) * (i.val : ℚ) := by
      intro f; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _
      have hle : i.val ≤ n := le_trans (Nat.le_of_lt_succ i.isLt) (min_le_right _ _)
      rw [Nat.cast_sub hle]; ring
    rw [hrew X, hrew x, hx_lin]; linarith
  have hcol_conc : (∑ i : Fin (Cmax + 1), Y i * (i.val : ℚ) * ((m - i.val : ℕ) : ℚ)) ≤
      ∑ i : Fin (Cmax + 1), y i * (i.val : ℚ) * ((m - i.val : ℕ) : ℚ) := by
    have hrew : ∀ (f : Fin (Cmax + 1) → ℚ),
        (∑ i : Fin (Cmax + 1), f i * (i.val : ℚ) * ((m - i.val : ℕ) : ℚ)) =
        (m : ℚ) * (∑ i : Fin (Cmax + 1), f i * (i.val : ℚ)) - ∑ i : Fin (Cmax + 1), f i * (i.val : ℚ) * (i.val : ℚ) := by
      intro f; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _
      have hle : i.val ≤ m := le_trans (Nat.le_of_lt_succ i.isLt) (min_le_right _ _)
      rw [Nat.cast_sub hle]; ring
    rw [hrew Y, hrew y, hy_lin]; linarith
  refine ⟨x, y, a, b', hx_supp, hy_supp, by linarith, by linarith, by rw [hy_lin]; linarith, by rw [hx_lin]; linarith⟩

private lemma powersetCard_mem_count {k : ℕ} (s : ℕ) (c : Fin k) :
    k * ((Finset.univ : Finset (Fin k)).powersetCard s |>.filter (fun C => c ∈ C)).card =
      s * Nat.choose k s := by
  have heq_cnt : ∀ c1 c2 : Fin k,
      ((Finset.univ : Finset (Fin k)).powersetCard s |>.filter (fun C => c1 ∈ C)).card =
      ((Finset.univ : Finset (Fin k)).powersetCard s |>.filter (fun C => c2 ∈ C)).card := by
    intro c1 c2
    let e := Equiv.swap c1 c2
    apply Finset.card_bij (fun C _ => C.map e.toEmbedding)
    · intro C hC
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hC ⊢
      refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_map]; exact hC.1.2⟩, ?_⟩
      rw [Finset.mem_map]; exact ⟨c1, hC.2, by simp [e]⟩
    · intro C1 _ C2 _ heq
      ext x; have h := Finset.ext_iff.mp heq (e x)
      simp only [Finset.mem_map, Equiv.coe_toEmbedding] at h
      constructor
      · intro hx; rcases h.mp ⟨x, hx, rfl⟩ with ⟨y, hy, hey⟩; rw [← e.injective hey]; exact hy
      · intro hx; rcases h.mpr ⟨x, hx, rfl⟩ with ⟨y, hy, hey⟩; rw [← e.injective hey]; exact hy
    · intro C hC
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hC
      refine ⟨C.map e.toEmbedding, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_map]; exact hC.1.2⟩,
        Finset.mem_map.mpr ⟨c2, hC.2, by simp [e]⟩⟩, ?_⟩
      ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simp [e, hz]
      · intro hx; exact ⟨e x, ⟨x, hx, rfl⟩, by simp [e]⟩
  calc k * ((Finset.univ : Finset (Fin k)).powersetCard s |>.filter (fun C => c ∈ C)).card
      = ∑ c' : Fin k, ((Finset.univ : Finset (Fin k)).powersetCard s |>.filter (fun C => c' ∈ C)).card := by
          rw [Finset.sum_congr rfl (fun c' _ => (heq_cnt c c').symm)]; simp
    _ = ∑ c' : Fin k, ∑ C ∈ (Finset.univ : Finset (Fin k)).powersetCard s, if c' ∈ C then 1 else 0 := by
          apply Finset.sum_congr rfl; intro c' _; rw [Finset.card_filter]
    _ = ∑ C ∈ (Finset.univ : Finset (Fin k)).powersetCard s, ∑ c' : Fin k, if c' ∈ C then 1 else 0 := Finset.sum_comm
    _ = ∑ C ∈ (Finset.univ : Finset (Fin k)).powersetCard s, C.card := by
          apply Finset.sum_congr rfl; intro C _
          rw [← Finset.card_filter]; congr 1; ext c'; simp
    _ = ∑ _C ∈ (Finset.univ : Finset (Fin k)).powersetCard s, s := by
          apply Finset.sum_congr rfl; intro C hC; exact (Finset.mem_powersetCard.mp hC).2
    _ = s * Nat.choose k s := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

private lemma powersetCard_sep_count {k : ℕ} (s : ℕ) (c1 c2 : Fin k) (hne : c1 ≠ c2) :
    k * (k - 1) * ((Finset.univ : Finset (Fin k)).powersetCard s |>.filter
      (fun C => (c1 ∈ C ∧ c2 ∉ C) ∨ (c1 ∉ C ∧ c2 ∈ C))).card =
      2 * s * (k - s) * Nat.choose k s := by
  have heq_cnt : ∀ a1 b1 a2 b2 : Fin k, a1 ≠ b1 → a2 ≠ b2 →
      ((Finset.univ : Finset (Fin k)).powersetCard s |>.filter (fun C => (a1 ∈ C ∧ b1 ∉ C) ∨ (a1 ∉ C ∧ b1 ∈ C))).card =
      ((Finset.univ : Finset (Fin k)).powersetCard s |>.filter (fun C => (a2 ∈ C ∧ b2 ∉ C) ∨ (a2 ∉ C ∧ b2 ∈ C))).card := by
    intro a1 b1 a2 b2 h1 h2
    let e1 := Equiv.swap a1 a2
    have he1a : e1 a1 = a2 := Equiv.swap_apply_left a1 a2
    have he1b_ne : e1 b1 ≠ a2 := fun h => h1 (e1.injective (he1a.trans h.symm))
    let e2 := Equiv.swap (e1 b1) b2
    let e : Equiv.Perm (Fin k) := e1.trans e2
    have hea : e a1 = a2 := by
      change e2 (e1 a1) = a2; rw [he1a]; exact Equiv.swap_apply_of_ne_of_ne he1b_ne.symm h2
    have heb : e b1 = b2 := by
      change e2 (e1 b1) = b2; exact Equiv.swap_apply_left _ _
    have hmem : ∀ (C : Finset (Fin k)) (x : Fin k), e x ∈ C.map e.toEmbedding ↔ x ∈ C := by
      intro C x; simp
    apply Finset.card_bij (fun C _ => C.map e.toEmbedding)
    · intro C hC; rw [Finset.mem_filter, Finset.mem_powersetCard] at hC ⊢
      refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_map]; exact hC.1.2⟩, ?_⟩
      rw [← hea, ← heb, hmem, hmem]; exact hC.2
    · intro C1 _ C2 _ heq; ext x
      have h := Finset.ext_iff.mp heq (e x); simpa [hmem] using h
    · intro C hC; rw [Finset.mem_filter, Finset.mem_powersetCard] at hC
      let C' := C.map e.symm.toEmbedding
      have hmap : C'.map e.toEmbedding = C := by
        ext x; simp only [C', Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
        · intro hx; exact ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩
      refine ⟨C', Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by dsimp only [C']; rw [Finset.card_map]; exact hC.1.2⟩, ?_⟩, hmap⟩
      have h1' : a1 ∈ C' ↔ a2 ∈ C := by rw [← hmem C' a1, hmap, hea]
      have h2' : b1 ∈ C' ↔ b2 ∈ C := by rw [← hmem C' b1, hmap, heb]
      rw [h1', h2']; exact hC.2
  let P : Finset (Fin k × Fin k) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  have hP_card : P.card = k * (k - 1) := by
    have h1 : P.card = ∑ a : Fin k, (Finset.univ.erase a).card := by
      dsimp only [P]; rw [Finset.card_filter, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro a _
      rw [← Finset.card_filter]; congr 1; ext b; simp [ne_comm]
    rw [h1]; simp [Finset.card_erase_of_mem]
  calc k * (k - 1) * ((Finset.univ : Finset (Fin k)).powersetCard s |>.filter
        (fun C => (c1 ∈ C ∧ c2 ∉ C) ∨ (c1 ∉ C ∧ c2 ∈ C))).card
      = ∑ p ∈ P, ((Finset.univ : Finset (Fin k)).powersetCard s |>.filter
          (fun C => (p.1 ∈ C ∧ p.2 ∉ C) ∨ (p.1 ∉ C ∧ p.2 ∈ C))).card := by
          rw [Finset.sum_congr rfl (fun p hp => (heq_cnt c1 c2 p.1 p.2 hne (Finset.mem_filter.mp hp).2).symm),
              Finset.sum_const, hP_card, smul_eq_mul]
    _ = ∑ p ∈ P, ∑ C ∈ (Finset.univ : Finset (Fin k)).powersetCard s,
          if (p.1 ∈ C ∧ p.2 ∉ C) ∨ (p.1 ∉ C ∧ p.2 ∈ C) then 1 else 0 := by
          apply Finset.sum_congr rfl; intro p _; rw [Finset.card_filter]
    _ = ∑ C ∈ (Finset.univ : Finset (Fin k)).powersetCard s,
          ∑ p ∈ P, if (p.1 ∈ C ∧ p.2 ∉ C) ∨ (p.1 ∉ C ∧ p.2 ∈ C) then 1 else 0 := Finset.sum_comm
    _ = ∑ C ∈ (Finset.univ : Finset (Fin k)).powersetCard s, 2 * s * (k - s) := by
          apply Finset.sum_congr rfl; intro C hC
          have hCcard : C.card = s := (Finset.mem_powersetCard.mp hC).2
          rw [← Finset.card_filter]
          have hpart : P.filter (fun p => (p.1 ∈ C ∧ p.2 ∉ C) ∨ (p.1 ∉ C ∧ p.2 ∈ C)) =
              (C ×ˢ (Finset.univ \ C)) ∪ ((Finset.univ \ C) ×ˢ C) := by
            ext ⟨a, b⟩; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_product, Finset.mem_sdiff]
            constructor
            · exact fun h => h.2
            · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact ⟨fun heq => h2 (heq ▸ h1), Or.inl ⟨h1, h2⟩⟩
              · exact ⟨fun heq => h1 (heq ▸ h2), Or.inr ⟨h1, h2⟩⟩
          have hdisj : Disjoint (C ×ˢ (Finset.univ \ C)) ((Finset.univ \ C) ×ˢ C) := by
            rw [Finset.disjoint_left]; intro p h1 h2
            rw [Finset.mem_product, Finset.mem_sdiff] at h1 h2; exact h2.1.2 h1.1
          rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
              Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hCcard]; ring
    _ = 2 * s * (k - s) * Nat.choose k s := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

private def zRow {m n : ℕ} (r0 : Fin m) (C : Finset (Fin n)) (i : Fin (m + n)) : ℤ :=
  if h : i.val < m then
    if i.val = r0.val then -(C.card : ℤ) else 0
  else
    if (⟨i.val - m, by omega⟩ : Fin n) ∈ C then 1 else 0

private def zCol {m n : ℕ} (R : Finset (Fin m)) (c0 : Fin n) (i : Fin (m + n)) : ℤ :=
  if h : i.val < m then
    if (⟨i.val, h⟩ : Fin m) ∈ R then -1 else 0
  else
    if i.val - m = c0.val then (R.card : ℤ) else 0

private def menuRow {m n : ℕ} (r0 : Fin m) (C : Finset (Fin n)) : Fin (m + n) → Set ℤ :=
  fun i => {zRow r0 C i}

private def menuCol {m n : ℕ} (R : Finset (Fin m)) (c0 : Fin n) : Fin (m + n) → Set ℤ :=
  fun i => {zCol R c0 i}

private def menuZero {m n : ℕ} : Fin (m + n) → Set ℤ := fun _ => {0}

private lemma accepts_menuRow {m n b l : ℕ} (hm : 0 < m) (hn : 0 < n) (hb : 0 < b) (hl : 2 ≤ l)
    {p : Option (Fin m × Fin n) → Fin (m + n) → Fin (m + n) × Fin (m + n)}
    (hp : good m n p) (r0 : Fin m) (C : Finset (Fin n)) (hC : C.card ≤ 2 * l / 3) :
    accepts b l p none (menuRow r0 C) ∧
    ∀ r : Fin m, ∀ c : Fin n, accepts b l p (some (r, c)) (menuRow r0 C) ↔ ¬ (r = r0 ∧ c ∈ C) := by
  have hK : ∀ i : Fin (m + n), -((2 * l / 3 : ℕ) : ℤ) ≤ zRow r0 C i ∧ zRow r0 C i ≤ ((2 * l / 3 : ℕ) : ℤ) := by
    intro i; dsimp only [zRow]; split_ifs <;> omega
  have hL : ∀ i : Fin (m + n), i.val < m → zRow r0 C i ≤ 0 := by
    intro i hi; dsimp only [zRow]; rw [dif_pos hi]; split_ifs <;> omega
  have hR : ∀ j : Fin (m + n), m ≤ j.val → 0 ≤ zRow r0 C j := by
    intro j hj; dsimp only [zRow]; rw [dif_neg (by omega)]; split_ifs <;> omega
  have hsumL : ∑ i : Fin m, -zRow r0 C ⟨i.val, by omega⟩ = (C.card : ℤ) := by
    rw [Finset.sum_eq_single r0]
    · dsimp only [zRow]; rw [dif_pos r0.isLt, if_pos rfl, neg_neg]
    · intro i _ hne; dsimp only [zRow]; rw [dif_pos i.isLt, if_neg (fun h => hne (Fin.ext h)), neg_zero]
    · intro h; exact absurd (Finset.mem_univ r0) h
  have htot : ∑ i : Fin (m + n), zRow r0 C i = 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i : Fin (m + n) => i.val < m)]
    have s1 : (∑ i ∈ Finset.univ.filter (fun i : Fin (m + n) => i.val < m), zRow r0 C i) = -(C.card : ℤ) := by
      have : (∑ i ∈ Finset.univ.filter (fun i : Fin (m + n) => i.val < m), zRow r0 C i) =
          ∑ i : Fin m, zRow r0 C ⟨i.val, by omega⟩ := by
        symm; apply Finset.sum_bij (fun (i : Fin m) _ => (⟨i.val, by omega⟩ : Fin (m + n)))
        · intro i _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, i.isLt⟩
        · intro i1 _ i2 _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
        · intro u hu; rw [Finset.mem_filter] at hu; exact ⟨⟨u.val, hu.2⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro _ _; rfl
      rw [this]; have := hsumL; rw [Finset.sum_neg_distrib] at this; linarith
    have s2 : (∑ j ∈ Finset.univ.filter (fun j : Fin (m + n) => ¬ j.val < m), zRow r0 C j) = (C.card : ℤ) := by
      have : (∑ j ∈ Finset.univ.filter (fun j : Fin (m + n) => ¬ j.val < m), zRow r0 C j) =
          ∑ c : Fin n, if c ∈ C then (1 : ℤ) else 0 := by
        symm; apply Finset.sum_bij (fun (c : Fin n) _ => (⟨m + c.val, by omega⟩ : Fin (m + n)))
        · intro c _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
        · intro c1 _ c2 _ heq; have := congrArg Fin.val heq; dsimp only at this; exact Fin.ext (by omega)
        · intro u hu; rw [Finset.mem_filter] at hu; exact ⟨⟨u.val - m, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
        · intro c _; dsimp only [zRow]; rw [dif_neg (by omega)]
          have heq : (⟨m + c.val - m, by omega⟩ : Fin n) = c := Fin.ext (by dsimp only; omega); rw [heq]
      rw [this, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [s1, s2]; ring
  constructor
  · exact ⟨zRow r0 C, fun _ => rfl, (fits_iff_valid hm hn hb hl hp none _).mpr ⟨hK, htot, hL, hR, fun _ h => nomatch h⟩⟩
  · intro r c; constructor
    · rintro ⟨z, hzA, hfit⟩ ⟨hr_eq, hcC⟩
      rw [hr_eq] at hfit
      have hzeq : z = zRow r0 C := funext (fun i => hzA i)
      rw [hzeq] at hfit
      have hcut := ((fits_iff_valid hm hn hb hl hp (some (r0, c)) (zRow r0 C)).mp hfit).2.2.2.2 (r0, c) rfl
      rw [hsumL] at hcut
      have h1 : -zRow r0 C ⟨r0.val, by omega⟩ = (C.card : ℤ) := by dsimp only [zRow]; rw [dif_pos r0.isLt, if_pos rfl, neg_neg]
      have h2 : zRow r0 C ⟨m + c.val, by omega⟩ = 1 := by
        dsimp only [zRow]; rw [dif_neg (by omega)]
        have heq : (⟨m + c.val - m, by omega⟩ : Fin n) = c := Fin.ext (by dsimp only; omega); rw [heq, if_pos hcC]
      linarith
    · intro hnot
      refine ⟨zRow r0 C, fun _ => rfl, (fits_iff_valid hm hn hb hl hp (some (r, c)) _).mpr ⟨hK, htot, hL, hR, ?_⟩⟩
      rintro ⟨r', c'⟩ heq; injection heq with heq; injection heq with hr' hc'; subst hr'; subst hc'
      rw [hsumL]
      by_cases hrr : r = r0
      · have hcnot : c ∉ C := fun hc => hnot ⟨hrr, hc⟩
        have h1 : -zRow r0 C ⟨r.val, by omega⟩ = (C.card : ℤ) := by dsimp only [zRow]; rw [dif_pos r.isLt, if_pos (congrArg Fin.val hrr), neg_neg]
        have h2 : zRow r0 C ⟨m + c.val, by omega⟩ = 0 := by
          dsimp only [zRow]; rw [dif_neg (by omega)]
          have heq : (⟨m + c.val - m, by omega⟩ : Fin n) = c := Fin.ext (by dsimp only; omega); rw [heq, if_neg hcnot]
        rw [h1, h2]; linarith
      · have h1 : -zRow r0 C ⟨r.val, by omega⟩ = 0 := by
          dsimp only [zRow]; rw [dif_pos r.isLt, if_neg (fun h => hrr (Fin.ext h)), neg_zero]
        by_cases hcC : c ∈ C
        · have h2 : zRow r0 C ⟨m + c.val, by omega⟩ = 1 := by
            dsimp only [zRow]; rw [dif_neg (by omega)]
            have heq : (⟨m + c.val - m, by omega⟩ : Fin n) = c := Fin.ext (by dsimp only; omega); rw [heq, if_pos hcC]
          have hpos : 0 < C.card := Finset.card_pos.mpr ⟨c, hcC⟩
          rw [h1, h2]; omega
        · have h2 : zRow r0 C ⟨m + c.val, by omega⟩ = 0 := by
            dsimp only [zRow]; rw [dif_neg (by omega)]
            have heq : (⟨m + c.val - m, by omega⟩ : Fin n) = c := Fin.ext (by dsimp only; omega); rw [heq, if_neg hcC]
          rw [h1, h2]; omega

private lemma accepts_menuCol {m n b l : ℕ} (hm : 0 < m) (hn : 0 < n) (hb : 0 < b) (hl : 2 ≤ l)
    {p : Option (Fin m × Fin n) → Fin (m + n) → Fin (m + n) × Fin (m + n)}
    (hp : good m n p) (R : Finset (Fin m)) (c0 : Fin n) (hRcard : R.card ≤ 2 * l / 3) :
    accepts b l p none (menuCol R c0) ∧
    ∀ r : Fin m, ∀ c : Fin n, accepts b l p (some (r, c)) (menuCol R c0) ↔ ¬ (r ∈ R ∧ c = c0) := by
  have hK : ∀ i : Fin (m + n), -((2 * l / 3 : ℕ) : ℤ) ≤ zCol R c0 i ∧ zCol R c0 i ≤ ((2 * l / 3 : ℕ) : ℤ) := by
    intro i; dsimp only [zCol]; split_ifs <;> omega
  have hL : ∀ i : Fin (m + n), i.val < m → zCol R c0 i ≤ 0 := by
    intro i hi; dsimp only [zCol]; rw [dif_pos hi]; split_ifs <;> omega
  have hR : ∀ j : Fin (m + n), m ≤ j.val → 0 ≤ zCol R c0 j := by
    intro j hj; dsimp only [zCol]; rw [dif_neg (by omega)]; split_ifs <;> omega
  have hsumL : ∑ i : Fin m, -zCol R c0 ⟨i.val, by omega⟩ = (R.card : ℤ) := by
    have : (∑ i : Fin m, -zCol R c0 ⟨i.val, by omega⟩) = ∑ i : Fin m, if i ∈ R then (1 : ℤ) else 0 := by
      apply Finset.sum_congr rfl; intro i _; dsimp only [zCol]; rw [dif_pos i.isLt]
      have heq : (⟨i.val, i.isLt⟩ : Fin m) = i := rfl
      split_ifs <;> simp
    rw [this, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have htot : ∑ i : Fin (m + n), zCol R c0 i = 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i : Fin (m + n) => i.val < m)]
    have s1 : (∑ i ∈ Finset.univ.filter (fun i : Fin (m + n) => i.val < m), zCol R c0 i) = -(R.card : ℤ) := by
      have : (∑ i ∈ Finset.univ.filter (fun i : Fin (m + n) => i.val < m), zCol R c0 i) =
          ∑ i : Fin m, zCol R c0 ⟨i.val, by omega⟩ := by
        symm; apply Finset.sum_bij (fun (i : Fin m) _ => (⟨i.val, by omega⟩ : Fin (m + n)))
        · intro i _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, i.isLt⟩
        · intro i1 _ i2 _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
        · intro u hu; rw [Finset.mem_filter] at hu; exact ⟨⟨u.val, hu.2⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro _ _; rfl
      rw [this]; have := hsumL; rw [Finset.sum_neg_distrib] at this; linarith
    have s2 : (∑ j ∈ Finset.univ.filter (fun j : Fin (m + n) => ¬ j.val < m), zCol R c0 j) = (R.card : ℤ) := by
      have : (∑ j ∈ Finset.univ.filter (fun j : Fin (m + n) => ¬ j.val < m), zCol R c0 j) =
          ∑ c : Fin n, zCol R c0 ⟨m + c.val, by omega⟩ := by
        symm; apply Finset.sum_bij (fun (c : Fin n) _ => (⟨m + c.val, by omega⟩ : Fin (m + n)))
        · intro c _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
        · intro c1 _ c2 _ heq; have := congrArg Fin.val heq; dsimp only at this; exact Fin.ext (by omega)
        · intro u hu; rw [Finset.mem_filter] at hu; exact ⟨⟨u.val - m, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
        · intro _ _; rfl
      rw [this, Finset.sum_eq_single c0]
      · dsimp only [zCol]; rw [dif_neg (by omega), if_pos (by omega)]
      · intro c _ hne; dsimp only [zCol]; rw [dif_neg (by omega), if_neg (by intro h; exact hne (Fin.ext (by omega)))]
      · intro h; exact absurd (Finset.mem_univ c0) h
    rw [s1, s2]; ring
  constructor
  · exact ⟨zCol R c0, fun _ => rfl, (fits_iff_valid hm hn hb hl hp none _).mpr ⟨hK, htot, hL, hR, fun _ h => nomatch h⟩⟩
  · intro r c; constructor
    · rintro ⟨z, hzA, hfit⟩ ⟨hrR, hc_eq⟩
      rw [hc_eq] at hfit
      have hzeq : z = zCol R c0 := funext (fun i => hzA i)
      rw [hzeq] at hfit
      have hcut := ((fits_iff_valid hm hn hb hl hp (some (r, c0)) (zCol R c0)).mp hfit).2.2.2.2 (r, c0) rfl
      rw [hsumL] at hcut
      have h1 : -zCol R c0 ⟨r.val, by omega⟩ = 1 := by dsimp only [zCol]; rw [dif_pos r.isLt, if_pos hrR]; ring
      have h2 : zCol R c0 ⟨m + c0.val, by omega⟩ = (R.card : ℤ) := by dsimp only [zCol]; rw [dif_neg (by omega), if_pos (by omega)]
      linarith
    · intro hnot
      refine ⟨zCol R c0, fun _ => rfl, (fits_iff_valid hm hn hb hl hp (some (r, c)) _).mpr ⟨hK, htot, hL, hR, ?_⟩⟩
      rintro ⟨r', c'⟩ heq; injection heq with heq; injection heq with hr' hc'; subst hr'; subst hc'
      rw [hsumL]
      by_cases hcc : c = c0
      · have hrnot : r ∉ R := fun hr => hnot ⟨hr, hcc⟩
        have h1 : -zCol R c0 ⟨r.val, by omega⟩ = 0 := by dsimp only [zCol]; rw [dif_pos r.isLt, if_neg hrnot, neg_zero]
        have h2 : zCol R c0 ⟨m + c.val, by omega⟩ = (R.card : ℤ) := by
          dsimp only [zCol]; rw [dif_neg (by omega), if_pos (by rw [congrArg Fin.val hcc]; omega)]
        rw [h1, h2]; linarith
      · have h2 : zCol R c0 ⟨m + c.val, by omega⟩ = 0 := by
          dsimp only [zCol]; rw [dif_neg (by omega), if_neg (by intro h; exact hcc (Fin.ext (by omega)))]
        by_cases hrR : r ∈ R
        · have h1 : -zCol R c0 ⟨r.val, by omega⟩ = 1 := by dsimp only [zCol]; rw [dif_pos r.isLt, if_pos hrR]; ring
          have hpos : 0 < R.card := Finset.card_pos.mpr ⟨r, hrR⟩
          rw [h1, h2]; omega
        · have h1 : -zCol R c0 ⟨r.val, by omega⟩ = 0 := by dsimp only [zCol]; rw [dif_pos r.isLt, if_neg hrR, neg_zero]
          rw [h1, h2]; omega

private lemma accepts_menuZero {m n b l : ℕ} (hm : 0 < m) (hn : 0 < n) (hb : 0 < b) (hl : 2 ≤ l)
    {p : Option (Fin m × Fin n) → Fin (m + n) → Fin (m + n) × Fin (m + n)}
    (hp : good m n p) (u : Option (Fin m × Fin n)) : accepts b l p u menuZero := by
  refine ⟨fun _ => 0, fun _ => rfl, (fits_iff_valid hm hn hb hl hp u (fun _ => 0)).mpr ?_⟩
  refine ⟨fun _ => ⟨by omega, by omega⟩, by simp, fun _ _ => le_refl _, fun _ _ => le_refl _, fun _ _ => by simp⟩

private lemma finset_card_filter_list {α : Type*} (L : List α) (P : α → Bool) :
    (Finset.univ.filter (fun j : Fin L.length => P L[j.val])).card = L.countP P := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    rw [List.countP_cons]
    have hsplit : (Finset.univ.filter (fun j : Fin (a :: tl).length => P (a :: tl)[j.val])).card =
        (if P a then 1 else 0) + (Finset.univ.filter (fun j : Fin tl.length => P tl[j.val])).card := by
      have hcard : ∀ S : Finset (Fin (tl.length + 1)),
          S.card = (if (0 : Fin (tl.length + 1)) ∈ S then 1 else 0) +
                   (Finset.univ.filter (fun j : Fin tl.length => j.succ ∈ S)).card := by
        intro S
        have h1 : S = (if (0 : Fin (tl.length + 1)) ∈ S then {(0 : Fin (tl.length + 1))} else ∅) ∪
            (Finset.univ.filter (fun j : Fin tl.length => j.succ ∈ S)).image Fin.succ := by
          ext j; cases j using Fin.cases with
          | zero => split_ifs with h0 <;> simp [h0]
          | succ k => split_ifs <;> simp
        have hdisj : Disjoint (if (0 : Fin (tl.length + 1)) ∈ S then {(0 : Fin (tl.length + 1))} else ∅)
            ((Finset.univ.filter (fun j : Fin tl.length => j.succ ∈ S)).image Fin.succ) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          rcases Finset.mem_image.mp hx2 with ⟨k, _, rfl⟩
          split_ifs at hx1 with h0
          · rw [Finset.mem_singleton] at hx1; exact Fin.succ_ne_zero k hx1
          · exact Finset.notMem_empty _ hx1
        conv_lhs => rw [h1]
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (Fin.succ_injective _)]
        split_ifs <;> simp
      have h0 := hcard (Finset.univ.filter (fun j : Fin (tl.length + 1) => P (a :: tl)[j.val]))
      simpa using h0
    rw [hsplit, ih, Nat.add_comm]

private lemma list_countP_flatMap {α β : Type*} (l : List α) (f : α → List β) (P : β → Bool) :
    (l.flatMap f).countP P = (l.map (fun a => (f a).countP P)).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [List.countP_append, ih]

private lemma list_sum_map_finRange {k : ℕ} (f : Fin k → ℕ) :
    ((List.finRange k).map f).sum = ∑ i : Fin k, f i :=
  (Fin.sum_univ_def f).symm

private lemma list_sum_map_toList {α : Type*} (S : Finset α) (f : α → ℕ) :
    (S.toList.map f).sum = ∑ x ∈ S, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl

open Classical in
private lemma orbit_same_row_counts {m n b l : ℕ} (hm : 0 < m) (hn : 0 < n) (hb : 0 < b) (hl : 2 ≤ l)
    {p : Option (Fin m × Fin n) → Fin (m + n) → Fin (m + n) × Fin (m + n)} (hp : good m n p)
    {Lrow Lcol : List (Fin (m + n) → Set ℤ)}
    {multR : Fin (min (2 * l / 3) n + 1) → ℕ} {multC : Fin (min (2 * l / 3) m + 1) → ℕ}
    (hcount_row : ∀ P : (Fin (m + n) → Set ℤ) → Bool,
      Lrow.countP P = ∑ s : Fin (min (2 * l / 3) n + 1), multR s * ∑ r0 : Fin m,
        ((Finset.univ : Finset (Fin n)).powersetCard s.val |>.filter (fun C => P (menuRow r0 C))).card)
    (hcount_col : ∀ P : (Fin (m + n) → Set ℤ) → Bool,
      Lcol.countP P = ∑ s : Fin (min (2 * l / 3) m + 1), multC s * ∑ c0 : Fin n,
        ((Finset.univ : Finset (Fin m)).powersetCard s.val |>.filter (fun R => P (menuCol R c0))).card)
    (r1 : Fin m) {c1 c2 : Fin n} (hcc : c1 ≠ c2) :
    (m * n * (n - 1) * Lrow.countP (fun A => decide (accepts b l p (some (r1, c1)) A) != decide (accepts b l p (some (r1, c2)) A)) =
      ∑ s : Fin (min (2 * l / 3) n + 1), multR s * (m * Nat.choose n s.val) * (2 * s.val * (n - s.val))) ∧
    (m * n * (n - 1) * Lcol.countP (fun A => decide (accepts b l p (some (r1, c1)) A) != decide (accepts b l p (some (r1, c2)) A)) =
      ∑ s : Fin (min (2 * l / 3) m + 1), multC s * (n * Nat.choose m s.val) * (2 * (n - 1) * s.val)) := by
  constructor
  · rw [hcount_row, Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
    have hsK : s.val ≤ 2 * l / 3 := le_trans (Nat.le_of_lt_succ s.isLt) (min_le_left _ _)
    have hinner : ∑ r0 : Fin m, ((Finset.univ : Finset (Fin n)).powersetCard s.val |>.filter
        (fun C => (decide (accepts b l p (some (r1, c1)) (menuRow r0 C)) != decide (accepts b l p (some (r1, c2)) (menuRow r0 C))))).card =
        ((Finset.univ : Finset (Fin n)).powersetCard s.val |>.filter (fun C => (c1 ∈ C ∧ c2 ∉ C) ∨ (c1 ∉ C ∧ c2 ∈ C))).card := by
      rw [Finset.sum_eq_single r1]
      · congr 1; ext C; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        constructor
        · rintro ⟨hC, hne⟩; refine ⟨hC, ?_⟩
          have ha := accepts_menuRow hm hn hb hl hp r1 C (by omega)
          rw [bne_iff_ne] at hne
          by_cases h1 : c1 ∈ C <;> by_cases h2 : c2 ∈ C
          · exfalso; apply hne; rw [decide_eq_false (by rw [ha.2]; tauto), decide_eq_false (by rw [ha.2]; tauto)]
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h1, h2⟩
          · exfalso; apply hne; rw [decide_eq_true ((ha.2 r1 c1).mpr (by tauto)), decide_eq_true ((ha.2 r1 c2).mpr (by tauto))]
        · rintro ⟨hC, hor⟩; refine ⟨hC, ?_⟩
          have ha := accepts_menuRow hm hn hb hl hp r1 C (by omega)
          rw [bne_iff_ne]
          rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [decide_eq_false (by rw [ha.2]; tauto), decide_eq_true ((ha.2 r1 c2).mpr (by tauto))]; decide
          · rw [decide_eq_true ((ha.2 r1 c1).mpr (by tauto)), decide_eq_false (by rw [ha.2]; tauto)]; decide
      · intro r0 _ hne; apply Finset.card_eq_zero.mpr; rw [Finset.filter_eq_empty_iff]
        intro C hC; have hCs : C.card = s.val := (Finset.mem_powersetCard.mp hC).2
        have ha := accepts_menuRow hm hn hb hl hp r0 C (by omega)
        rw [bne_iff_ne, decide_eq_true ((ha.2 r1 c1).mpr (by tauto)), decide_eq_true ((ha.2 r1 c2).mpr (by tauto))]; simp
      · intro h; exact absurd (Finset.mem_univ r1) h
    rw [hinner]
    calc m * n * (n - 1) * (multR s * ((Finset.univ : Finset (Fin n)).powersetCard s.val |>.filter
          (fun C => (c1 ∈ C ∧ c2 ∉ C) ∨ (c1 ∉ C ∧ c2 ∈ C))).card)
        = multR s * m * (n * (n - 1) * ((Finset.univ : Finset (Fin n)).powersetCard s.val |>.filter
            (fun C => (c1 ∈ C ∧ c2 ∉ C) ∨ (c1 ∉ C ∧ c2 ∈ C))).card) := by ring
      _ = multR s * m * (2 * s.val * (n - s.val) * Nat.choose n s.val) := by rw [powersetCard_sep_count s.val c1 c2 hcc]
      _ = multR s * (m * Nat.choose n s.val) * (2 * s.val * (n - s.val)) := by ring
  · rw [hcount_col, Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
    have hsK : s.val ≤ 2 * l / 3 := le_trans (Nat.le_of_lt_succ s.isLt) (min_le_left _ _)
    have hinner : ∑ c0 : Fin n, ((Finset.univ : Finset (Fin m)).powersetCard s.val |>.filter
        (fun R => (decide (accepts b l p (some (r1, c1)) (menuCol R c0)) != decide (accepts b l p (some (r1, c2)) (menuCol R c0))))).card =
        2 * ((Finset.univ : Finset (Fin m)).powersetCard s.val |>.filter (fun R => r1 ∈ R)).card := by
      rw [← Finset.sum_subset (Finset.subset_univ ({c1, c2} : Finset (Fin n)))]
      · rw [Finset.sum_pair hcc]
        have hcnt1 : ∀ c0 ∈ ({c1, c2} : Finset (Fin n)),
            ((Finset.univ : Finset (Fin m)).powersetCard s.val |>.filter
              (fun R => (decide (accepts b l p (some (r1, c1)) (menuCol R c0)) != decide (accepts b l p (some (r1, c2)) (menuCol R c0))))).card =
            ((Finset.univ : Finset (Fin m)).powersetCard s.val |>.filter (fun R => r1 ∈ R)).card := by
          intro c0 hc0; congr 1; ext R
          simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
          rw [Finset.mem_insert, Finset.mem_singleton] at hc0
          rcases hc0 with hc_eq | hc_eq
          · rw [hc_eq]; constructor
            · rintro ⟨hR, hne⟩; refine ⟨hR, ?_⟩
              have ha := accepts_menuCol hm hn hb hl hp R c1 (by omega)
              rw [bne_iff_ne, decide_eq_true ((ha.2 r1 c2).mpr (by tauto))] at hne
              by_contra hrnot; rw [decide_eq_true ((ha.2 r1 c1).mpr (by tauto))] at hne; exact hne rfl
            · rintro ⟨hR, hrR⟩; refine ⟨hR, ?_⟩
              have ha := accepts_menuCol hm hn hb hl hp R c1 (by omega)
              rw [bne_iff_ne, decide_eq_false (by rw [ha.2]; tauto), decide_eq_true ((ha.2 r1 c2).mpr (by tauto))]; decide
          · rw [hc_eq]; constructor
            · rintro ⟨hR, hne⟩; refine ⟨hR, ?_⟩
              have ha := accepts_menuCol hm hn hb hl hp R c2 (by omega)
              rw [bne_iff_ne, decide_eq_true ((ha.2 r1 c1).mpr (by tauto))] at hne
              by_contra hrnot; rw [decide_eq_true ((ha.2 r1 c2).mpr (by tauto))] at hne; exact hne rfl
            · rintro ⟨hR, hrR⟩; refine ⟨hR, ?_⟩
              have ha := accepts_menuCol hm hn hb hl hp R c2 (by omega)
              rw [bne_iff_ne, decide_eq_true ((ha.2 r1 c1).mpr (by tauto)), decide_eq_false (by rw [ha.2]; tauto)]; decide
        rw [hcnt1 c1 (by simp), hcnt1 c2 (by simp)]; ring
      · intro c0 _ hc0; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc0
        apply Finset.card_eq_zero.mpr; rw [Finset.filter_eq_empty_iff]
        intro R hR; have hRs : R.card = s.val := (Finset.mem_powersetCard.mp hR).2
        have ha := accepts_menuCol hm hn hb hl hp R c0 (by omega)
        rw [bne_iff_ne, decide_eq_true ((ha.2 r1 c1).mpr (by tauto)), decide_eq_true ((ha.2 r1 c2).mpr (by tauto))]; simp
    rw [hinner]
    calc m * n * (n - 1) * (multC s * (2 * ((Finset.univ : Finset (Fin m)).powersetCard s.val |>.filter (fun R => r1 ∈ R)).card))
        = multC s * n * (2 * (n - 1)) * (m * ((Finset.univ : Finset (Fin m)).powersetCard s.val |>.filter (fun R => r1 ∈ R)).card) := by ring
      _ = multC s * n * (2 * (n - 1)) * (s.val * Nat.choose m s.val) := by rw [powersetCard_mem_count s.val r1]
      _ = multC s * (n * Nat.choose m s.val) * (2 * (n - 1) * s.val) := by ring

open Classical in
private lemma orbit_same_col_counts {m n b l : ℕ} (hm : 0 < m) (hn : 0 < n) (hb : 0 < b) (hl : 2 ≤ l)
    {p : Option (Fin m × Fin n) → Fin (m + n) → Fin (m + n) × Fin (m + n)} (hp : good m n p)
    {Lrow Lcol : List (Fin (m + n) → Set ℤ)}
    {multR : Fin (min (2 * l / 3) n + 1) → ℕ} {multC : Fin (min (2 * l / 3) m + 1) → ℕ}
    (hcount_row : ∀ P : (Fin (m + n) → Set ℤ) → Bool,
      Lrow.countP P = ∑ s : Fin (min (2 * l / 3) n + 1), multR s * ∑ r0 : Fin m,
        ((Finset.univ : Finset (Fin n)).powersetCard s.val |>.filter (fun C => P (menuRow r0 C))).card)
    (hcount_col : ∀ P : (Fin (m + n) → Set ℤ) → Bool,
      Lcol.countP P = ∑ s : Fin (min (2 * l / 3) m + 1), multC s * ∑ c0 : Fin n,
        ((Finset.univ : Finset (Fin m)).powersetCard s.val |>.filter (fun R => P (menuCol R c0))).card)
    {r1 r2 : Fin m} (hrr : r1 ≠ r2) (c1 : Fin n) :
    (m * (m - 1) * n * Lrow.countP (fun A => decide (accepts b l p (some (r1, c1)) A) != decide (accepts b l p (some (r2, c1)) A)) =
      ∑ s : Fin (min (2 * l / 3) n + 1), multR s * (m * Nat.choose n s.val) * (2 * (m - 1) * s.val)) ∧
    (m * (m - 1) * n * Lcol.countP (fun A => decide (accepts b l p (some (r1, c1)) A) != decide (accepts b l p (some (r2, c1)) A)) =
      ∑ s : Fin (min (2 * l / 3) m + 1), multC s * (n * Nat.choose m s.val) * (2 * s.val * (m - s.val))) := by
  constructor
  · rw [hcount_row, Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
    have hsK : s.val ≤ 2 * l / 3 := le_trans (Nat.le_of_lt_succ s.isLt) (min_le_left _ _)
    have hinner : ∑ r0 : Fin m, ((Finset.univ : Finset (Fin n)).powersetCard s.val |>.filter
        (fun C => (decide (accepts b l p (some (r1, c1)) (menuRow r0 C)) != decide (accepts b l p (some (r2, c1)) (menuRow r0 C))))).card =
        2 * ((Finset.univ : Finset (Fin n)).powersetCard s.val |>.filter (fun C => c1 ∈ C)).card := by
      rw [← Finset.sum_subset (Finset.subset_univ ({r1, r2} : Finset (Fin m)))]
      · rw [Finset.sum_pair hrr]
        have hcnt1 : ∀ r0 ∈ ({r1, r2} : Finset (Fin m)),
            ((Finset.univ : Finset (Fin n)).powersetCard s.val |>.filter
              (fun C => (decide (accepts b l p (some (r1, c1)) (menuRow r0 C)) != decide (accepts b l p (some (r2, c1)) (menuRow r0 C))))).card =
            ((Finset.univ : Finset (Fin n)).powersetCard s.val |>.filter (fun C => c1 ∈ C)).card := by
          intro r0 hr0; congr 1; ext C
          simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
          rw [Finset.mem_insert, Finset.mem_singleton] at hr0
          rcases hr0 with hr_eq | hr_eq
          · rw [hr_eq]; constructor
            · rintro ⟨hC, hne⟩; refine ⟨hC, ?_⟩
              have ha := accepts_menuRow hm hn hb hl hp r1 C (by omega)
              rw [bne_iff_ne, decide_eq_true ((ha.2 r2 c1).mpr (by tauto))] at hne
              by_contra hcnot; rw [decide_eq_true ((ha.2 r1 c1).mpr (by tauto))] at hne; exact hne rfl
            · rintro ⟨hC, hcC⟩; refine ⟨hC, ?_⟩
              have ha := accepts_menuRow hm hn hb hl hp r1 C (by omega)
              rw [bne_iff_ne, decide_eq_false (by rw [ha.2]; tauto), decide_eq_true ((ha.2 r2 c1).mpr (by tauto))]; decide
          · rw [hr_eq]; constructor
            · rintro ⟨hC, hne⟩; refine ⟨hC, ?_⟩
              have ha := accepts_menuRow hm hn hb hl hp r2 C (by omega)
              rw [bne_iff_ne, decide_eq_true ((ha.2 r1 c1).mpr (by tauto))] at hne
              by_contra hcnot; rw [decide_eq_true ((ha.2 r2 c1).mpr (by tauto))] at hne; exact hne rfl
            · rintro ⟨hC, hcC⟩; refine ⟨hC, ?_⟩
              have ha := accepts_menuRow hm hn hb hl hp r2 C (by omega)
              rw [bne_iff_ne, decide_eq_true ((ha.2 r1 c1).mpr (by tauto)), decide_eq_false (by rw [ha.2]; tauto)]; decide
        rw [hcnt1 r1 (by simp), hcnt1 r2 (by simp)]; ring
      · intro r0 _ hr0; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr0
        apply Finset.card_eq_zero.mpr; rw [Finset.filter_eq_empty_iff]
        intro C hC; have hCs : C.card = s.val := (Finset.mem_powersetCard.mp hC).2
        have ha := accepts_menuRow hm hn hb hl hp r0 C (by omega)
        rw [bne_iff_ne, decide_eq_true ((ha.2 r1 c1).mpr (by tauto)), decide_eq_true ((ha.2 r2 c1).mpr (by tauto))]; simp
    rw [hinner]
    calc m * (m - 1) * n * (multR s * (2 * ((Finset.univ : Finset (Fin n)).powersetCard s.val |>.filter (fun C => c1 ∈ C)).card))
        = multR s * m * (2 * (m - 1)) * (n * ((Finset.univ : Finset (Fin n)).powersetCard s.val |>.filter (fun C => c1 ∈ C)).card) := by ring
      _ = multR s * m * (2 * (m - 1)) * (s.val * Nat.choose n s.val) := by rw [powersetCard_mem_count s.val c1]
      _ = multR s * (m * Nat.choose n s.val) * (2 * (m - 1) * s.val) := by ring
  · rw [hcount_col, Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
    have hsK : s.val ≤ 2 * l / 3 := le_trans (Nat.le_of_lt_succ s.isLt) (min_le_left _ _)
    have hinner : ∑ c0 : Fin n, ((Finset.univ : Finset (Fin m)).powersetCard s.val |>.filter
        (fun R => (decide (accepts b l p (some (r1, c1)) (menuCol R c0)) != decide (accepts b l p (some (r2, c1)) (menuCol R c0))))).card =
        ((Finset.univ : Finset (Fin m)).powersetCard s.val |>.filter (fun R => (r1 ∈ R ∧ r2 ∉ R) ∨ (r1 ∉ R ∧ r2 ∈ R))).card := by
      rw [Finset.sum_eq_single c1]
      · congr 1; ext R; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        constructor
        · rintro ⟨hR, hne⟩; refine ⟨hR, ?_⟩
          have ha := accepts_menuCol hm hn hb hl hp R c1 (by omega)
          rw [bne_iff_ne] at hne
          by_cases h1 : r1 ∈ R <;> by_cases h2 : r2 ∈ R
          · exfalso; apply hne; rw [decide_eq_false (by rw [ha.2]; tauto), decide_eq_false (by rw [ha.2]; tauto)]
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h1, h2⟩
          · exfalso; apply hne; rw [decide_eq_true ((ha.2 r1 c1).mpr (by tauto)), decide_eq_true ((ha.2 r2 c1).mpr (by tauto))]
        · rintro ⟨hR, hor⟩; refine ⟨hR, ?_⟩
          have ha := accepts_menuCol hm hn hb hl hp R c1 (by omega)
          rw [bne_iff_ne]
          rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [decide_eq_false (by rw [ha.2]; tauto), decide_eq_true ((ha.2 r2 c1).mpr (by tauto))]; decide
          · rw [decide_eq_true ((ha.2 r1 c1).mpr (by tauto)), decide_eq_false (by rw [ha.2]; tauto)]; decide
      · intro c0 _ hne; apply Finset.card_eq_zero.mpr; rw [Finset.filter_eq_empty_iff]
        intro R hR; have hRs : R.card = s.val := (Finset.mem_powersetCard.mp hR).2
        have ha := accepts_menuCol hm hn hb hl hp R c0 (by omega)
        rw [bne_iff_ne, decide_eq_true ((ha.2 r1 c1).mpr (by tauto)), decide_eq_true ((ha.2 r2 c1).mpr (by tauto))]; simp
      · intro h; exact absurd (Finset.mem_univ c1) h
    rw [hinner]
    calc m * (m - 1) * n * (multC s * ((Finset.univ : Finset (Fin m)).powersetCard s.val |>.filter
          (fun R => (r1 ∈ R ∧ r2 ∉ R) ∨ (r1 ∉ R ∧ r2 ∈ R))).card)
        = multC s * n * (m * (m - 1) * ((Finset.univ : Finset (Fin m)).powersetCard s.val |>.filter
            (fun R => (r1 ∈ R ∧ r2 ∉ R) ∨ (r1 ∉ R ∧ r2 ∈ R))).card) := by ring
      _ = multC s * n * (2 * s.val * (m - s.val) * Nat.choose m s.val) := by rw [powersetCard_sep_count s.val r1 r2 hrr]
      _ = multC s * (n * Nat.choose m s.val) * (2 * s.val * (m - s.val)) := by ring

private lemma region_imp_reachable_singleton {m n b l q d : ℕ} (hm : 0 < m) (hn : 0 < n) (hb : 0 < b) (hl : 2 ≤ l)
    {p : Option (Fin m × Fin n) → Fin (m + n) → Fin (m + n) × Fin (m + n)}
    (hp : good m n p) (hreg : inRegion m n l q d) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∃ a_sc : ℕ, 0 < a_sc ∧ ∃ ask : Fin (a_sc * q) → (Fin (m + n) → Set ℤ),
      (∀ j, singleton (ask j)) ∧
      ∀ u v : Option (Fin m × Fin n), u ≠ v → a_sc * d ≤
        (Finset.univ.filter (fun j : Fin (a_sc * q) =>
          decide (accepts b l p u (ask j)) ≠ decide (accepts b l p v (ask j)))).card := by
  classical
  let K := 2 * l / 3
  let L := min K n
  let Cmax := min K m
  rcases hreg with ⟨x, y, _, _, hx_supp, hy_supp, hsum_q, hineq1, hineq2, hineq3⟩

  let N0 : ℕ := (∏ i : Fin (L + 1), (x i).den) * (∏ j : Fin (Cmax + 1), (y j).den)
  have hN0_pos : 0 < N0 := Nat.mul_pos (Finset.prod_pos (fun i _ => (x i).pos)) (Finset.prod_pos (fun j _ => (y j).pos))
  let Drow : ℕ := ∏ s : Fin (L + 1), (m * Nat.choose n s.val)
  let Dcol : ℕ := ∏ s : Fin (Cmax + 1), (n * Nat.choose m s.val)
  have hDrow_pos : 0 < Drow := Finset.prod_pos (fun s _ => Nat.mul_pos hm (Nat.choose_pos (le_trans (Nat.le_of_lt_succ s.isLt) (min_le_right _ _))))
  have hDcol_pos : 0 < Dcol := Finset.prod_pos (fun s _ => Nat.mul_pos hn (Nat.choose_pos (le_trans (Nat.le_of_lt_succ s.isLt) (min_le_right _ _))))
  let scale : ℕ := N0 * Drow * Dcol
  have hscale_pos : 0 < scale := Nat.mul_pos (Nat.mul_pos hN0_pos hDrow_pos) hDcol_pos
  have hscale_q : (0 : ℚ) < (scale : ℚ) := by exact_mod_cast hscale_pos

  let cx : Fin (L + 1) → ℕ := fun s => (x s).num.toNat * (N0 / (x s).den)
  let cy : Fin (Cmax + 1) → ℕ := fun s => (y s).num.toNat * (N0 / (y s).den)
  have hcx_eq : ∀ s : Fin (L + 1), (cx s : ℚ) = x s * (N0 : ℚ) := by
    intro s
    have hdvd : (x s).den ∣ N0 := dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ s)) _
    have hnum_nn : 0 ≤ (x s).num := Rat.num_nonneg.mpr (hx_supp s).1
    have h1 : ((x s).num.toNat : ℤ) = (x s).num := Int.toNat_of_nonneg hnum_nn
    have h2 : (x s).den * (N0 / (x s).den) = N0 := Nat.mul_div_cancel' hdvd
    have h3 : x s = ((x s).num : ℚ) / ((x s).den : ℚ) := (Rat.num_div_den (x s)).symm
    have hden_ne : ((x s).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (x s).pos)
    dsimp only [cx]; push_cast; conv_rhs => rw [h3, ← h1]
    simp only [Int.cast_natCast]; field_simp; norm_cast; rw [mul_assoc, mul_comm (N0 / _) _, h2]
  have hcy_eq : ∀ s : Fin (Cmax + 1), (cy s : ℚ) = y s * (N0 : ℚ) := by
    intro s
    have hdvd : (y s).den ∣ N0 := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ s)) _
    have hnum_nn : 0 ≤ (y s).num := Rat.num_nonneg.mpr (hy_supp s).1
    have h1 : ((y s).num.toNat : ℤ) = (y s).num := Int.toNat_of_nonneg hnum_nn
    have h2 : (y s).den * (N0 / (y s).den) = N0 := Nat.mul_div_cancel' hdvd
    have h3 : y s = ((y s).num : ℚ) / ((y s).den : ℚ) := (Rat.num_div_den (y s)).symm
    have hden_ne : ((y s).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (y s).pos)
    dsimp only [cy]; push_cast; conv_rhs => rw [h3, ← h1]
    simp only [Int.cast_natCast]; field_simp; norm_cast; rw [mul_assoc, mul_comm (N0 / _) _, h2]
  let multR : Fin (L + 1) → ℕ := fun s => cx s * (Drow / (m * Nat.choose n s.val)) * Dcol
  let multC : Fin (Cmax + 1) → ℕ := fun s => cy s * Drow * (Dcol / (n * Nat.choose m s.val))
  have hmultR_eq : ∀ s : Fin (L + 1), ((multR s * (m * Nat.choose n s.val) : ℕ) : ℚ) = x s * (scale : ℚ) := by
    intro s
    have hdvd : m * Nat.choose n s.val ∣ Drow := Finset.dvd_prod_of_mem _ (Finset.mem_univ s)
    have h1 : multR s * (m * Nat.choose n s.val) = cx s * Drow * Dcol := by
      dsimp only [multR]
      calc cx s * (Drow / (m * Nat.choose n s.val)) * Dcol * (m * Nat.choose n s.val)
          = cx s * ((Drow / (m * Nat.choose n s.val)) * (m * Nat.choose n s.val)) * Dcol := by ring
        _ = cx s * Drow * Dcol := by rw [Nat.div_mul_cancel hdvd]
    rw [h1]; dsimp only [scale]; push_cast; rw [hcx_eq s]; ring
  have hmultC_eq : ∀ s : Fin (Cmax + 1), ((multC s * (n * Nat.choose m s.val) : ℕ) : ℚ) = y s * (scale : ℚ) := by
    intro s
    have hdvd : n * Nat.choose m s.val ∣ Dcol := Finset.dvd_prod_of_mem _ (Finset.mem_univ s)
    have h1 : multC s * (n * Nat.choose m s.val) = cy s * Drow * Dcol := by
      dsimp only [multC]
      calc cy s * Drow * (Dcol / (n * Nat.choose m s.val)) * (n * Nat.choose m s.val)
          = cy s * Drow * ((Dcol / (n * Nat.choose m s.val)) * (n * Nat.choose m s.val)) := by ring
        _ = cy s * Drow * Dcol := by rw [Nat.div_mul_cancel hdvd]
    rw [h1]; dsimp only [scale]; push_cast; rw [hcy_eq s]; ring

  let Lrow : List (Fin (m + n) → Set ℤ) :=
    (List.finRange (L + 1)).flatMap (fun s =>
      (List.finRange m).flatMap (fun r0 =>
        ((Finset.univ : Finset (Fin n)).powersetCard s.val).toList.flatMap (fun C =>
          List.replicate (multR s) (menuRow r0 C))))
  let Lcol : List (Fin (m + n) → Set ℤ) :=
    (List.finRange (Cmax + 1)).flatMap (fun s =>
      (List.finRange n).flatMap (fun c0 =>
        ((Finset.univ : Finset (Fin m)).powersetCard s.val).toList.flatMap (fun R =>
          List.replicate (multC s) (menuCol R c0))))
  have hcount_row : ∀ P : (Fin (m + n) → Set ℤ) → Bool,
      Lrow.countP P = ∑ s : Fin (L + 1), multR s * ∑ r0 : Fin m,
        ((Finset.univ : Finset (Fin n)).powersetCard s.val |>.filter (fun C => P (menuRow r0 C))).card := by
    intro P
    dsimp only [Lrow]
    simp_rw [list_countP_flatMap, List.countP_replicate, list_sum_map_toList, list_sum_map_finRange]
    apply Finset.sum_congr rfl; intro s _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r0 _
    rw [Finset.card_filter, Finset.mul_sum]; apply Finset.sum_congr rfl; intro C _; split_ifs <;> simp
  have hcount_col : ∀ P : (Fin (m + n) → Set ℤ) → Bool,
      Lcol.countP P = ∑ s : Fin (Cmax + 1), multC s * ∑ c0 : Fin n,
        ((Finset.univ : Finset (Fin m)).powersetCard s.val |>.filter (fun R => P (menuCol R c0))).card := by
    intro P
    dsimp only [Lcol]
    simp_rw [list_countP_flatMap, List.countP_replicate, list_sum_map_toList, list_sum_map_finRange]
    apply Finset.sum_congr rfl; intro s _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c0 _
    rw [Finset.card_filter, Finset.mul_sum]; apply Finset.sum_congr rfl; intro R _; split_ifs <;> simp
  have hlen_le : Lrow.length + Lcol.length ≤ scale * q := by
    have hr : Lrow.length = ∑ s : Fin (L + 1), multR s * (m * Nat.choose n s.val) := by
      have := hcount_row (fun _ => true)
      simp only [List.countP_true, Finset.filter_true, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at this
      rw [this]; apply Finset.sum_congr rfl; intro s _; simp
    have hc : Lcol.length = ∑ s : Fin (Cmax + 1), multC s * (n * Nat.choose m s.val) := by
      have := hcount_col (fun _ => true)
      simp only [List.countP_true, Finset.filter_true, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at this
      rw [this]; apply Finset.sum_congr rfl; intro s _; simp
    have hq : ((Lrow.length + Lcol.length : ℕ) : ℚ) ≤ ((scale * q : ℕ) : ℚ) := by
      rw [hr, hc]; push_cast
      have h1 : (∑ s : Fin (L + 1), ((multR s * (m * Nat.choose n s.val) : ℕ) : ℚ)) = (∑ s, x s) * (scale : ℚ) := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro s _; exact hmultR_eq s
      have h2 : (∑ s : Fin (Cmax + 1), ((multC s * (n * Nat.choose m s.val) : ℕ) : ℚ)) = (∑ s, y s) * (scale : ℚ) := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro s _; exact hmultC_eq s
      push_cast at h1 h2; rw [h1, h2]; nlinarith
    exact_mod_cast hq
  let Lall : List (Fin (m + n) → Set ℤ) := Lrow ++ Lcol ++ List.replicate (scale * q - (Lrow.length + Lcol.length)) menuZero
  have hLall_len : Lall.length = scale * q := by dsimp only [Lall]; simp; omega
  let ask : Fin (scale * q) → (Fin (m + n) → Set ℤ) := fun j => Lall[j.val]'(by omega)
  have hsing : ∀ j, singleton (ask j) := by
    intro j
    have hmem : Lall[j.val]'(by omega) ∈ Lall := List.getElem_mem _
    dsimp only [Lall] at hmem
    simp only [List.mem_append, List.mem_flatMap, List.mem_replicate, Lrow, Lcol] at hmem
    rcases hmem with (⟨s, _, r0, _, C, _, _, heq⟩ | ⟨s, _, c0, _, R, _, _, heq⟩) | ⟨_, heq⟩
    · dsimp only [ask]; rw [heq]; intro i; exact ⟨zRow r0 C i, rfl⟩
    · dsimp only [ask]; rw [heq]; intro i; exact ⟨zCol R c0 i, rfl⟩
    · dsimp only [ask]; rw [heq]; intro i; exact ⟨0, rfl⟩
  have hcount_eq : ∀ u v : Option (Fin m × Fin n),
      (Finset.univ.filter (fun j : Fin (scale * q) =>
        decide (accepts b l p u (ask j)) ≠ decide (accepts b l p v (ask j)))).card =
      Lrow.countP (fun A => decide (accepts b l p u A) != decide (accepts b l p v A)) +
      Lcol.countP (fun A => decide (accepts b l p u A) != decide (accepts b l p v A)) := by
    intro u v
    let P : (Fin (m + n) → Set ℤ) → Bool := fun A => decide (accepts b l p u A) != decide (accepts b l p v A)
    have h1 : (Finset.univ.filter (fun j : Fin (scale * q) =>
        decide (accepts b l p u (ask j)) ≠ decide (accepts b l p v (ask j)))).card = Lall.countP P := by
      have heq : (Finset.univ.filter (fun j : Fin (scale * q) =>
          decide (accepts b l p u (ask j)) ≠ decide (accepts b l p v (ask j)))).card =
          (Finset.univ.filter (fun j : Fin Lall.length => P Lall[j.val])).card := by
        apply Finset.card_bij (fun j _ => ⟨j.val, by omega⟩)
        · intro j hj; rw [Finset.mem_filter] at hj ⊢; refine ⟨Finset.mem_univ _, ?_⟩
          dsimp only [P]; rw [bne_iff_ne]; exact hj.2
        · intro j1 _ j2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro k hk; rw [Finset.mem_filter] at hk
          refine ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
          dsimp only [P] at hk; rw [bne_iff_ne] at hk; exact hk.2
      rw [heq, finset_card_filter_list]
    have hzero : P menuZero = false := by
      dsimp only [P]; rw [decide_eq_true (accepts_menuZero hm hn hb hl hp u),
        decide_eq_true (accepts_menuZero hm hn hb hl hp v)]; rfl
    rw [h1]; dsimp only [Lall]; simp [List.countP_append, List.countP_replicate, hzero]; rfl

  have hhit_ge : ∀ r : Fin m, ∀ c : Fin n,
      scale * d ≤ Lrow.countP (fun A => decide (accepts b l p none A) != decide (accepts b l p (some (r, c)) A)) +
                  Lcol.countP (fun A => decide (accepts b l p none A) != decide (accepts b l p (some (r, c)) A)) := by
    intro r c
    have hrow_val : m * n * Lrow.countP (fun A => decide (accepts b l p none A) != decide (accepts b l p (some (r, c)) A)) =
        ∑ s : Fin (L + 1), multR s * (m * Nat.choose n s.val) * s.val := by
      rw [hcount_row, Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
      have hsK : s.val ≤ K := le_trans (Nat.le_of_lt_succ s.isLt) (min_le_left _ _)
      have hinner : ∑ r0 : Fin m, ((Finset.univ : Finset (Fin n)).powersetCard s.val |>.filter
          (fun C => (decide (accepts b l p none (menuRow r0 C)) != decide (accepts b l p (some (r, c)) (menuRow r0 C))))).card =
          ((Finset.univ : Finset (Fin n)).powersetCard s.val |>.filter (fun C => c ∈ C)).card := by
        rw [Finset.sum_eq_single r]
        · congr 1; ext C; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
          constructor
          · rintro ⟨hC, hne⟩; refine ⟨hC, ?_⟩
            have ha := accepts_menuRow hm hn hb hl hp r C (by omega)
            rw [bne_iff_ne, decide_eq_true ha.1] at hne
            have hnot : ¬ accepts b l p (some (r, c)) (menuRow r C) := by
              intro hacc; rw [decide_eq_true hacc] at hne; exact hne rfl
            by_contra hcnot; exact hnot ((ha.2 r c).mpr (by tauto))
          · rintro ⟨hC, hcC⟩; refine ⟨hC, ?_⟩
            have ha := accepts_menuRow hm hn hb hl hp r C (by omega)
            rw [bne_iff_ne, decide_eq_true ha.1, decide_eq_false (by rw [ha.2]; tauto)]; decide
        · intro r0 _ hne; apply Finset.card_eq_zero.mpr; rw [Finset.filter_eq_empty_iff]
          intro C hC; have hCs : C.card = s.val := (Finset.mem_powersetCard.mp hC).2
          have ha := accepts_menuRow hm hn hb hl hp r0 C (by omega)
          rw [bne_iff_ne, decide_eq_true ha.1, decide_eq_true ((ha.2 r c).mpr (by tauto))]; simp
        · intro h; exact absurd (Finset.mem_univ r) h
      rw [hinner]
      calc m * n * (multR s * ((Finset.univ : Finset (Fin n)).powersetCard s.val |>.filter (fun C => c ∈ C)).card)
          = multR s * m * (n * ((Finset.univ : Finset (Fin n)).powersetCard s.val |>.filter (fun C => c ∈ C)).card) := by ring
        _ = multR s * m * (s.val * Nat.choose n s.val) := by rw [powersetCard_mem_count s.val c]
        _ = multR s * (m * Nat.choose n s.val) * s.val := by ring
    have hcol_val : m * n * Lcol.countP (fun A => decide (accepts b l p none A) != decide (accepts b l p (some (r, c)) A)) =
        ∑ s : Fin (Cmax + 1), multC s * (n * Nat.choose m s.val) * s.val := by
      rw [hcount_col, Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
      have hsK : s.val ≤ K := le_trans (Nat.le_of_lt_succ s.isLt) (min_le_left _ _)
      have hinner : ∑ c0 : Fin n, ((Finset.univ : Finset (Fin m)).powersetCard s.val |>.filter
          (fun R => (decide (accepts b l p none (menuCol R c0)) != decide (accepts b l p (some (r, c)) (menuCol R c0))))).card =
          ((Finset.univ : Finset (Fin m)).powersetCard s.val |>.filter (fun R => r ∈ R)).card := by
        rw [Finset.sum_eq_single c]
        · congr 1; ext R; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
          constructor
          · rintro ⟨hR, hne⟩; refine ⟨hR, ?_⟩
            have ha := accepts_menuCol hm hn hb hl hp R c (by omega)
            rw [bne_iff_ne, decide_eq_true ha.1] at hne
            have hnot : ¬ accepts b l p (some (r, c)) (menuCol R c) := by
              intro hacc; rw [decide_eq_true hacc] at hne; exact hne rfl
            by_contra hrnot; exact hnot ((ha.2 r c).mpr (by tauto))
          · rintro ⟨hR, hrR⟩; refine ⟨hR, ?_⟩
            have ha := accepts_menuCol hm hn hb hl hp R c (by omega)
            rw [bne_iff_ne, decide_eq_true ha.1, decide_eq_false (by rw [ha.2]; tauto)]; decide
        · intro c0 _ hne; apply Finset.card_eq_zero.mpr; rw [Finset.filter_eq_empty_iff]
          intro R hR; have hRs : R.card = s.val := (Finset.mem_powersetCard.mp hR).2
          have ha := accepts_menuCol hm hn hb hl hp R c0 (by omega)
          rw [bne_iff_ne, decide_eq_true ha.1, decide_eq_true ((ha.2 r c).mpr (by tauto))]; simp
        · intro h; exact absurd (Finset.mem_univ c) h
      rw [hinner]
      calc m * n * (multC s * ((Finset.univ : Finset (Fin m)).powersetCard s.val |>.filter (fun R => r ∈ R)).card)
          = multC s * n * (m * ((Finset.univ : Finset (Fin m)).powersetCard s.val |>.filter (fun R => r ∈ R)).card) := by ring
        _ = multC s * n * (s.val * Nat.choose m s.val) := by rw [powersetCard_mem_count s.val r]
        _ = multC s * (n * Nat.choose m s.val) * s.val := by ring
    have hmn_pos : 0 < m * n := Nat.mul_pos hm hn
    have hmul_le : m * n * (scale * d) ≤ m * n * (Lrow.countP (fun A => decide (accepts b l p none A) != decide (accepts b l p (some (r, c)) A)) +
        Lcol.countP (fun A => decide (accepts b l p none A) != decide (accepts b l p (some (r, c)) A))) := by
      rw [mul_add, hrow_val, hcol_val]
      have hq : ((m * n * (scale * d) : ℕ) : ℚ) ≤
          (((∑ s : Fin (L + 1), multR s * (m * Nat.choose n s.val) * s.val) +
            (∑ s : Fin (Cmax + 1), multC s * (n * Nat.choose m s.val) * s.val) : ℕ) : ℚ) := by
        push_cast
        have h1 : (∑ s : Fin (L + 1), (multR s : ℚ) * ((m : ℚ) * (Nat.choose n s.val : ℚ)) * (s.val : ℚ)) =
            (∑ s, x s * (s.val : ℚ)) * (scale : ℚ) := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro s _
          have := hmultR_eq s; push_cast at this; rw [this]; ring
        have h2 : (∑ s : Fin (Cmax + 1), (multC s : ℚ) * ((n : ℚ) * (Nat.choose m s.val : ℚ)) * (s.val : ℚ)) =
            (∑ s, y s * (s.val : ℚ)) * (scale : ℚ) := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro s _
          have := hmultC_eq s; push_cast at this; rw [this]; ring
        rw [h1, h2]; push_cast at hineq1; nlinarith
      exact_mod_cast hq
    exact Nat.le_of_mul_le_mul_left hmul_le hmn_pos

  refine ⟨scale, hscale_pos, ask, hsing, ?_⟩
  intro u v huv
  suffices h : scale * d ≤
      Lrow.countP (fun A => decide (accepts b l p u A) != decide (accepts b l p v A)) +
      Lcol.countP (fun A => decide (accepts b l p u A) != decide (accepts b l p v A)) by
    refine le_trans h (le_of_eq ?_)
    symm; convert hcount_eq u v
  cases u with
  | none =>
    cases v with
    | none => exact absurd rfl huv
    | some e => exact hhit_ge e.1 e.2
  | some e1 =>
    cases v with
    | none =>
      have hsymm : ∀ A, (decide (accepts b l p (some e1) A) != decide (accepts b l p none A)) =
          (decide (accepts b l p none A) != decide (accepts b l p (some e1) A)) := fun A => by
        cases decide (accepts b l p (some e1) A) <;> cases decide (accepts b l p none A) <;> rfl
      simp_rw [hsymm]; exact hhit_ge e1.1 e1.2
    | some e2 =>
      rcases e1 with ⟨r1, c1⟩; rcases e2 with ⟨r2, c2⟩
      by_cases hrr : r1 = r2
      · subst hrr
        have hcc : c1 ≠ c2 := fun h => huv (by rw [h])
        have hn2 : 2 ≤ n := by
          have : ({c1, c2} : Finset (Fin n)).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
          rw [Finset.card_pair hcc, Finset.card_univ, Fintype.card_fin] at this; exact this
        obtain ⟨hrow_val, hcol_val⟩ := orbit_same_row_counts hm hn hb hl hp hcount_row hcount_col r1 hcc
        have hpos : 0 < m * n * (n - 1) := Nat.mul_pos (Nat.mul_pos hm hn) (by omega)
        have hmul_le : m * n * (n - 1) * (scale * d) ≤
            m * n * (n - 1) * (Lrow.countP (fun A => decide (accepts b l p (some (r1, c1)) A) != decide (accepts b l p (some (r1, c2)) A)) +
            Lcol.countP (fun A => decide (accepts b l p (some (r1, c1)) A) != decide (accepts b l p (some (r1, c2)) A))) := by
          rw [mul_add, hrow_val, hcol_val]
          have hq : ((m * n * (n - 1) * (scale * d) : ℕ) : ℚ) ≤
              (((∑ s : Fin (L + 1), multR s * (m * Nat.choose n s.val) * (2 * s.val * (n - s.val))) +
                (∑ s : Fin (Cmax + 1), multC s * (n * Nat.choose m s.val) * (2 * (n - 1) * s.val)) : ℕ) : ℚ) := by
            push_cast
            have h1 : (∑ s : Fin (L + 1), (multR s : ℚ) * ((m : ℚ) * (Nat.choose n s.val : ℚ)) * (2 * (s.val : ℚ) * ((n - s.val : ℕ) : ℚ))) =
                2 * (∑ s : Fin (L + 1), x s * (s.val : ℚ) * ((n - s.val : ℕ) : ℚ)) * (scale : ℚ) := by
              rw [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro s _
              have := hmultR_eq s; push_cast at this; rw [this]; ring
            have h2 : (∑ s : Fin (Cmax + 1), (multC s : ℚ) * ((n : ℚ) * (Nat.choose m s.val : ℚ)) * (2 * ((n - 1 : ℕ) : ℚ) * (s.val : ℚ))) =
                2 * ((n - 1 : ℕ) : ℚ) * (∑ s : Fin (Cmax + 1), y s * (s.val : ℚ)) * (scale : ℚ) := by
              rw [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro s _
              have := hmultC_eq s; push_cast at this; rw [this]; ring
            rw [h1, h2]; push_cast at hineq2; nlinarith
          exact_mod_cast hq
        exact Nat.le_of_mul_le_mul_left hmul_le hpos
      · by_cases hcc : c1 = c2
        · subst hcc
          have hm2 : 2 ≤ m := by
            have : ({r1, r2} : Finset (Fin m)).card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
            rw [Finset.card_pair hrr, Finset.card_univ, Fintype.card_fin] at this; exact this
          obtain ⟨hrow_val, hcol_val⟩ := orbit_same_col_counts hm hn hb hl hp hcount_row hcount_col hrr c1
          have hpos : 0 < m * (m - 1) * n := Nat.mul_pos (Nat.mul_pos hm (by omega)) hn
          have hmul_le : m * (m - 1) * n * (scale * d) ≤
              m * (m - 1) * n * (Lrow.countP (fun A => decide (accepts b l p (some (r1, c1)) A) != decide (accepts b l p (some (r2, c1)) A)) +
              Lcol.countP (fun A => decide (accepts b l p (some (r1, c1)) A) != decide (accepts b l p (some (r2, c1)) A))) := by
            rw [mul_add, hrow_val, hcol_val]
            have hq : ((m * (m - 1) * n * (scale * d) : ℕ) : ℚ) ≤
                (((∑ s : Fin (L + 1), multR s * (m * Nat.choose n s.val) * (2 * (m - 1) * s.val)) +
                  (∑ s : Fin (Cmax + 1), multC s * (n * Nat.choose m s.val) * (2 * s.val * (m - s.val))) : ℕ) : ℚ) := by
              push_cast
              have h1 : (∑ s : Fin (L + 1), (multR s : ℚ) * ((m : ℚ) * (Nat.choose n s.val : ℚ)) * (2 * ((m - 1 : ℕ) : ℚ) * (s.val : ℚ))) =
                  2 * ((m - 1 : ℕ) : ℚ) * (∑ s : Fin (L + 1), x s * (s.val : ℚ)) * (scale : ℚ) := by
                rw [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro s _
                have := hmultR_eq s; push_cast at this; rw [this]; ring
              have h2 : (∑ s : Fin (Cmax + 1), (multC s : ℚ) * ((n : ℚ) * (Nat.choose m s.val : ℚ)) * (2 * (s.val : ℚ) * ((m - s.val : ℕ) : ℚ))) =
                  2 * (∑ s : Fin (Cmax + 1), y s * (s.val : ℚ) * ((m - s.val : ℕ) : ℚ)) * (scale : ℚ) := by
                rw [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro s _
                have := hmultC_eq s; push_cast at this; rw [this]; ring
              rw [h1, h2]; push_cast at hineq3; nlinarith
            exact_mod_cast hq
          exact Nat.le_of_mul_le_mul_left hmul_le hpos
        ·
          have hge1 := hhit_ge r1 c1
          have hrow_mono : Lrow.countP (fun A => decide (accepts b l p none A) != decide (accepts b l p (some (r1, c1)) A)) ≤
              Lrow.countP (fun A => decide (accepts b l p (some (r1, c1)) A) != decide (accepts b l p (some (r2, c2)) A)) := by
            apply List.countP_mono_left; intro A hA hhit
            dsimp only [Lrow] at hA; simp only [List.mem_flatMap, List.mem_replicate] at hA
            rcases hA with ⟨s, _, r0, _, C, hC, _, rfl⟩
            have hCs : C.card = s.val := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hC)).2
            have hsK : s.val ≤ K := le_trans (Nat.le_of_lt_succ s.isLt) (min_le_left _ _)
            have ha := accepts_menuRow hm hn hb hl hp r0 C (by omega)
            rw [bne_iff_ne, decide_eq_true ha.1] at hhit
            have hnot1 : ¬ accepts b l p (some (r1, c1)) (menuRow r0 C) := fun h => hhit (by rw [decide_eq_true h])
            have hr10 : r1 = r0 := by by_contra h; exact hnot1 ((ha.2 r1 c1).mpr (by tauto))
            rw [bne_iff_ne, decide_eq_false hnot1, decide_eq_true ((ha.2 r2 c2).mpr (by intro ⟨h, _⟩; exact hrr (hr10.trans h.symm)))]; decide
          have hcol_mono : Lcol.countP (fun A => decide (accepts b l p none A) != decide (accepts b l p (some (r1, c1)) A)) ≤
              Lcol.countP (fun A => decide (accepts b l p (some (r1, c1)) A) != decide (accepts b l p (some (r2, c2)) A)) := by
            apply List.countP_mono_left; intro A hA hhit
            dsimp only [Lcol] at hA; simp only [List.mem_flatMap, List.mem_replicate] at hA
            rcases hA with ⟨s, _, c0, _, R, hR, _, rfl⟩
            have hRs : R.card = s.val := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hR)).2
            have hsK : s.val ≤ K := le_trans (Nat.le_of_lt_succ s.isLt) (min_le_left _ _)
            have ha := accepts_menuCol hm hn hb hl hp R c0 (by omega)
            rw [bne_iff_ne, decide_eq_true ha.1] at hhit
            have hnot1 : ¬ accepts b l p (some (r1, c1)) (menuCol R c0) := fun h => hhit (by rw [decide_eq_true h])
            have hc10 : c1 = c0 := by by_contra h; exact hnot1 ((ha.2 r1 c1).mpr (by tauto))
            rw [bne_iff_ne, decide_eq_false hnot1, decide_eq_true ((ha.2 r2 c2).mpr (by intro ⟨_, h⟩; exact hcc (hc10.trans h.symm)))]; decide
          omega

end PEqualNP.Outside.L_lib_2405

theorem PEqualNP.Outside.L_lib_2405 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m n b l : ℕ, 0 < m → m ≤ n → 0 < b → 2 ≤ l →
  let s := m+n
  let pitch := b+l
  let D := s*pitch+b
  let mesh := fun (x y : ℕ) => x % pitch ≤ b ∨ y % pitch ≤ b
  let C := ℕ → ℕ → Fin 3
  let legal := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, mesh x y →
    (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < D → mesh x (y+1) → f x y ≠ f x (y+1))
  let rim := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, x=0 ∨ x=D ∨ y=0 ∨ y=D →
    (f x y).val = (x+y) % 3
  let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : ℤ) else -1
  let hx := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f (x+i) y) (f (x+i+1) y)
  let vy := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f x (y+i)) (f x (y+i+1))
  let around := fun (f : C) (x y : ℕ) =>
    hx f x y + vy f (x+l) y - hx f x (y+l) - vy f x y
  let F := Fin s × Fin s
  let V := F → ℤ
  let fits := fun (w : V) => ∃ f : C, legal f ∧ rim f ∧
    ∀ i : F, around f (i.1.val*pitch+b) (i.2.val*pitch+b) = 6*w i
  let J := Fin s
  let E := Fin m × Fin n
  let Family := Option E → J → F
  let good := fun (p : Family) => ∀ d : Option E,
    Function.Injective (fun i => (p d i).1) ∧ Function.Injective (fun i => (p d i).2) ∧
    ∀ i j : J, ((p d i).1 < (p d j).1 ∧ (p d j).2 < (p d i).2) ↔
      i.val < m ∧ m ≤ j.val ∧ ∀ e : E, d = some e →
        (i.val,j.val) ≠ (e.1.val,m+e.2.val)
  let Menu := J → Set ℤ
  let accepts := fun (p : Family) (d : Option E) (A : Menu) => ∃ z : J → ℤ,
    (∀ i, z i ∈ A i) ∧ fits (fun h => ∑ i : J, if p d i = h then z i else 0)
  let K := 2*l/3
  let singleton := fun (A : Menu) => ∀ i, ∃ z : ℤ, A i = {z}
  let L := min K n
  let separates := fun (p : Family) (Q : Menu → Prop) (q d : ℕ) =>
    ∃ ask : Fin q → Menu, (∀ j, Q (ask j)) ∧
      ∀ u v : Option E, u ≠ v → d ≤
        (Finset.univ.filter (fun j : Fin q =>
          decide (accepts p u (ask j)) ≠ decide (accepts p v (ask j)))).card
  let Cmax := min K m
  let region := fun (q d : ℕ) =>
    ∃ (x : Fin (L+1) → ℚ) (y : Fin (Cmax+1) → ℚ) (a b' : ℕ),
      (∀ i, 0 ≤ x i ∧ (x i ≠ 0 → a ≤ i.val ∧ i.val ≤ a+1)) ∧
      (∀ i, 0 ≤ y i ∧ (y i ≠ 0 → b' ≤ i.val ∧ i.val ≤ b'+1)) ∧
      (∑ i, x i) + (∑ i, y i) ≤ (q : ℚ) ∧
      let A := ∑ i, x i * (i.val : ℚ)
      let B := ∑ i, y i * (i.val : ℚ)
      let T := ((m*n*d : ℕ) : ℚ)
      let nr := ((n-1 : ℕ) : ℚ)
      let mr := ((m-1 : ℕ) : ℚ)
      T ≤ A+B ∧
      nr*T ≤ 2*(∑ i, x i * (i.val : ℚ) * ((n-i.val : ℕ) : ℚ)) + 2*nr*B ∧
      mr*T ≤ 2*(∑ i, y i * (i.val : ℚ) * ((m-i.val : ℕ) : ℚ)) + 2*mr*A
  ∀ (p : Family), good p → ∀ q d : ℕ, 0 < d →
    let reachable := fun (Q : Menu → Prop) =>
      ∃ a : ℕ, 0 < a ∧ separates p Q (a*q) (a*d)
    (reachable (fun _ => True) ↔ region q d) ∧ (reachable singleton ↔ region q d)) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro m n b l hm hmn hb hl
  dsimp only
  intro p hp q d _
  have hn : 0 < n := lt_of_lt_of_le hm hmn
  have hstep_eq : ∀ a c : Fin 3,
      (if (a.val + 1) % 3 = c.val then (1 : ℤ) else -1) = PEqualNP.Outside.L_lib_2405.step a c := by
    intro a c; dsimp only [PEqualNP.Outside.L_lib_2405.step]; split_ifs <;> rfl
  have haround_eq : ∀ f x y,
      (∑ i ∈ Finset.range l, (if ((f (x + i) y).val + 1) % 3 = (f (x + i + 1) y).val then (1 : ℤ) else -1)) +
      (∑ i ∈ Finset.range l, (if ((f (x + l) (y + i)).val + 1) % 3 = (f (x + l) (y + i + 1)).val then (1 : ℤ) else -1)) -
      (∑ i ∈ Finset.range l, (if ((f (x + i) (y + l)).val + 1) % 3 = (f (x + i + 1) (y + l)).val then (1 : ℤ) else -1)) -
      (∑ i ∈ Finset.range l, (if ((f x (y + i)).val + 1) % 3 = (f x (y + i + 1)).val then (1 : ℤ) else -1)) =
      PEqualNP.Outside.L_lib_2405.around l f x y := by
    intro f x y
    dsimp only [PEqualNP.Outside.L_lib_2405.around, PEqualNP.Outside.L_lib_2405.hx, PEqualNP.Outside.L_lib_2405.vy]
    simp_rw [hstep_eq]
  have hprof_eq : ∀ (d0 : Option (Fin m × Fin n)) (z : Fin (m + n) → ℤ) (h : Fin (m + n) × Fin (m + n)),
      (∑ i : Fin (m + n), if p d0 i = h then z i else 0) = PEqualNP.Outside.L_lib_2405.profileOf p d0 z h := by
    intro d0 z h; dsimp only [PEqualNP.Outside.L_lib_2405.profileOf]
    apply Finset.sum_congr rfl; intro i _; split_ifs <;> rfl
  have hacc_eq : ∀ (d0 : Option (Fin m × Fin n)) (A : Fin (m + n) → Set ℤ),
      (∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ A i) ∧
        (∃ f : ℕ → ℕ → Fin 3,
          (∀ x ≤ (m + n) * (b + l) + b, ∀ y ≤ (m + n) * (b + l) + b, (x % (b + l) ≤ b ∨ y % (b + l) ≤ b) →
            (x < (m + n) * (b + l) + b → ((x + 1) % (b + l) ≤ b ∨ y % (b + l) ≤ b) → f x y ≠ f (x + 1) y) ∧
            (y < (m + n) * (b + l) + b → (x % (b + l) ≤ b ∨ (y + 1) % (b + l) ≤ b) → f x y ≠ f x (y + 1))) ∧
          (∀ x ≤ (m + n) * (b + l) + b, ∀ y ≤ (m + n) * (b + l) + b,
            x = 0 ∨ x = (m + n) * (b + l) + b ∨ y = 0 ∨ y = (m + n) * (b + l) + b → (f x y).val = (x + y) % 3) ∧
          ∀ i : Fin (m + n) × Fin (m + n),
            (∑ k ∈ Finset.range l, (if ((f (i.1.val * (b + l) + b + k) (i.2.val * (b + l) + b)).val + 1) % 3 =
                (f (i.1.val * (b + l) + b + k + 1) (i.2.val * (b + l) + b)).val then (1 : ℤ) else -1)) +
            (∑ k ∈ Finset.range l, (if ((f (i.1.val * (b + l) + b + l) (i.2.val * (b + l) + b + k)).val + 1) % 3 =
                (f (i.1.val * (b + l) + b + l) (i.2.val * (b + l) + b + k + 1)).val then (1 : ℤ) else -1)) -
            (∑ k ∈ Finset.range l, (if ((f (i.1.val * (b + l) + b + k) (i.2.val * (b + l) + b + l)).val + 1) % 3 =
                (f (i.1.val * (b + l) + b + k + 1) (i.2.val * (b + l) + b + l)).val then (1 : ℤ) else -1)) -
            (∑ k ∈ Finset.range l, (if ((f (i.1.val * (b + l) + b) (i.2.val * (b + l) + b + k)).val + 1) % 3 =
                (f (i.1.val * (b + l) + b) (i.2.val * (b + l) + b + k + 1)).val then (1 : ℤ) else -1)) =
            6 * ∑ j : Fin (m + n), if p d0 j = i then z j else 0)) ↔
      PEqualNP.Outside.L_lib_2405.accepts b l p d0 A := by
    intro d0 A; constructor
    · rintro ⟨z, hzA, f, hleg, hrim, har⟩
      exact ⟨z, hzA, f, hleg, hrim, fun i => by rw [← haround_eq, har i, hprof_eq]⟩
    · rintro ⟨z, hzA, f, hleg, hrim, har⟩
      exact ⟨z, hzA, f, hleg, hrim, fun i => by rw [haround_eq, har i, ← hprof_eq]⟩
  have hp' : PEqualNP.Outside.L_lib_2405.good m n p := hp
  have h1_to_reg : (∃ a : ℕ, 0 < a ∧ ∃ ask : Fin (a * q) → (Fin (m + n) → Set ℤ),
      (∀ _j : Fin (a * q), True) ∧ ∀ u v : Option (Fin m × Fin n), u ≠ v → a * d ≤
        (Finset.univ.filter (fun j : Fin (a * q) =>
          decide (PEqualNP.Outside.L_lib_2405.accepts b l p u (ask j)) ≠
          decide (PEqualNP.Outside.L_lib_2405.accepts b l p v (ask j)))).card) →
      PEqualNP.Outside.L_lib_2405.inRegion m n l q d := by
    rintro ⟨a, ha, ask, _, hsep⟩
    exact PEqualNP.Outside.L_lib_2405.reachable_imp_region hm hn hb hl hp' ha ask hsep
  have hreg_to_sing : PEqualNP.Outside.L_lib_2405.inRegion m n l q d →
      ∃ a : ℕ, 0 < a ∧ ∃ ask : Fin (a * q) → (Fin (m + n) → Set ℤ),
        (∀ j, PEqualNP.Outside.L_lib_2405.singleton (ask j)) ∧
        ∀ u v : Option (Fin m × Fin n), u ≠ v → a * d ≤
          (Finset.univ.filter (fun j : Fin (a * q) =>
            decide (PEqualNP.Outside.L_lib_2405.accepts b l p u (ask j)) ≠
            decide (PEqualNP.Outside.L_lib_2405.accepts b l p v (ask j)))).card :=
    PEqualNP.Outside.L_lib_2405.region_imp_reachable_singleton hm hn hb hl hp'
  have hcard_iff : ∀ (a : ℕ) (ask : Fin (a * q) → (Fin (m + n) → Set ℤ)) (u v : Option (Fin m × Fin n)),
      (Finset.univ.filter (fun j : Fin (a * q) =>
        decide (∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ ask j i) ∧
          (∃ f : ℕ → ℕ → Fin 3,
            (∀ x ≤ (m + n) * (b + l) + b, ∀ y ≤ (m + n) * (b + l) + b, (x % (b + l) ≤ b ∨ y % (b + l) ≤ b) →
              (x < (m + n) * (b + l) + b → ((x + 1) % (b + l) ≤ b ∨ y % (b + l) ≤ b) → f x y ≠ f (x + 1) y) ∧
              (y < (m + n) * (b + l) + b → (x % (b + l) ≤ b ∨ (y + 1) % (b + l) ≤ b) → f x y ≠ f x (y + 1))) ∧
            (∀ x ≤ (m + n) * (b + l) + b, ∀ y ≤ (m + n) * (b + l) + b,
              x = 0 ∨ x = (m + n) * (b + l) + b ∨ y = 0 ∨ y = (m + n) * (b + l) + b → (f x y).val = (x + y) % 3) ∧
            ∀ i : Fin (m + n) × Fin (m + n),
              (∑ k ∈ Finset.range l, (if ((f (i.1.val * (b + l) + b + k) (i.2.val * (b + l) + b)).val + 1) % 3 =
                  (f (i.1.val * (b + l) + b + k + 1) (i.2.val * (b + l) + b)).val then (1 : ℤ) else -1)) +
              (∑ k ∈ Finset.range l, (if ((f (i.1.val * (b + l) + b + l) (i.2.val * (b + l) + b + k)).val + 1) % 3 =
                  (f (i.1.val * (b + l) + b + l) (i.2.val * (b + l) + b + k + 1)).val then (1 : ℤ) else -1)) -
              (∑ k ∈ Finset.range l, (if ((f (i.1.val * (b + l) + b + k) (i.2.val * (b + l) + b + l)).val + 1) % 3 =
                  (f (i.1.val * (b + l) + b + k + 1) (i.2.val * (b + l) + b + l)).val then (1 : ℤ) else -1)) -
              (∑ k ∈ Finset.range l, (if ((f (i.1.val * (b + l) + b) (i.2.val * (b + l) + b + k)).val + 1) % 3 =
                  (f (i.1.val * (b + l) + b) (i.2.val * (b + l) + b + k + 1)).val then (1 : ℤ) else -1)) =
              6 * ∑ j' : Fin (m + n), if p u j' = i then z j' else 0)) ≠
        decide (∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ ask j i) ∧
          (∃ f : ℕ → ℕ → Fin 3,
            (∀ x ≤ (m + n) * (b + l) + b, ∀ y ≤ (m + n) * (b + l) + b, (x % (b + l) ≤ b ∨ y % (b + l) ≤ b) →
              (x < (m + n) * (b + l) + b → ((x + 1) % (b + l) ≤ b ∨ y % (b + l) ≤ b) → f x y ≠ f (x + 1) y) ∧
              (y < (m + n) * (b + l) + b → (x % (b + l) ≤ b ∨ (y + 1) % (b + l) ≤ b) → f x y ≠ f x (y + 1))) ∧
            (∀ x ≤ (m + n) * (b + l) + b, ∀ y ≤ (m + n) * (b + l) + b,
              x = 0 ∨ x = (m + n) * (b + l) + b ∨ y = 0 ∨ y = (m + n) * (b + l) + b → (f x y).val = (x + y) % 3) ∧
            ∀ i : Fin (m + n) × Fin (m + n),
              (∑ k ∈ Finset.range l, (if ((f (i.1.val * (b + l) + b + k) (i.2.val * (b + l) + b)).val + 1) % 3 =
                  (f (i.1.val * (b + l) + b + k + 1) (i.2.val * (b + l) + b)).val then (1 : ℤ) else -1)) +
              (∑ k ∈ Finset.range l, (if ((f (i.1.val * (b + l) + b + l) (i.2.val * (b + l) + b + k)).val + 1) % 3 =
                  (f (i.1.val * (b + l) + b + l) (i.2.val * (b + l) + b + k + 1)).val then (1 : ℤ) else -1)) -
              (∑ k ∈ Finset.range l, (if ((f (i.1.val * (b + l) + b + k) (i.2.val * (b + l) + b + l)).val + 1) % 3 =
                  (f (i.1.val * (b + l) + b + k + 1) (i.2.val * (b + l) + b + l)).val then (1 : ℤ) else -1)) -
              (∑ k ∈ Finset.range l, (if ((f (i.1.val * (b + l) + b) (i.2.val * (b + l) + b + k)).val + 1) % 3 =
                  (f (i.1.val * (b + l) + b) (i.2.val * (b + l) + b + k + 1)).val then (1 : ℤ) else -1)) =
              6 * ∑ j' : Fin (m + n), if p v j' = i then z j' else 0)))).card =
      (Finset.univ.filter (fun j : Fin (a * q) =>
        decide (PEqualNP.Outside.L_lib_2405.accepts b l p u (ask j)) ≠
        decide (PEqualNP.Outside.L_lib_2405.accepts b l p v (ask j)))).card := by
    intro a ask u v
    congr 1; apply Finset.filter_congr; intro j _
    rw [decide_eq_decide.mpr (hacc_eq u (ask j)), decide_eq_decide.mpr (hacc_eq v (ask j))]
  constructor
  · constructor
    · rintro ⟨a, ha, ask, _, hsep⟩
      exact h1_to_reg ⟨a, ha, ask, fun _ => trivial, fun u v huv => by rw [← hcard_iff a ask u v]; exact hsep u v huv⟩
    · intro hreg
      rcases hreg_to_sing hreg with ⟨a, ha, ask, _, hsep⟩
      exact ⟨a, ha, ask, fun _ => trivial, fun u v huv => by rw [hcard_iff a ask u v]; exact hsep u v huv⟩
  · constructor
    · rintro ⟨a, ha, ask, _, hsep⟩
      exact h1_to_reg ⟨a, ha, ask, fun _ => trivial, fun u v huv => by rw [← hcard_iff a ask u v]; exact hsep u v huv⟩
    · intro hreg
      rcases hreg_to_sing hreg with ⟨a, ha, ask, hsing, hsep⟩
      exact ⟨a, ha, ask, hsing, fun u v huv => by rw [hcard_iff a ask u v]; exact hsep u v huv⟩
