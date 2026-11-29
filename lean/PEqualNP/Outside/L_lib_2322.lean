import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2322

private def step (a c : Fin 3) : ℤ :=
  if (a.val + 1) % 3 = c.val then 1 else -1

private def hx (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ :=
  ∑ i ∈ Finset.range 2, step (f (x + i) y) (f (x + i + 1) y)

private def vy (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ :=
  ∑ i ∈ Finset.range 2, step (f x (y + i)) (f x (y + i + 1))

private def around (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ :=
  hx f x y + vy f (x + 2) y - hx f x (y + 2) - vy f x y

private def mesh (b x y : ℕ) : Prop :=
  x % (b + 2) ≤ b ∨ y % (b + 2) ≤ b

private def legal (k b : ℕ) (f : ℕ → ℕ → Fin 3) : Prop :=
  let D := 4 * k * (b + 2) + b
  ∀ x ≤ D, ∀ y ≤ D, mesh b x y →
    (x < D → mesh b (x + 1) y → f x y ≠ f (x + 1) y) ∧
    (y < D → mesh b x (y + 1) → f x y ≠ f x (y + 1))

private def rim (k b : ℕ) (f : ℕ → ℕ → Fin 3) : Prop :=
  let D := 4 * k * (b + 2) + b
  ∀ x ≤ D, ∀ y ≤ D, x = 0 ∨ x = D ∨ y = 0 ∨ y = D →
    (f x y).val = (x + y) % 3

private def fits (k b : ℕ) (w : Fin (4 * k) × Fin (4 * k) → ℤ) : Prop :=
  ∃ f : ℕ → ℕ → Fin 3, legal k b f ∧ rim k b f ∧
    ∀ i : Fin (4 * k) × Fin (4 * k),
      around f (i.1.val * (b + 2) + b) (i.2.val * (b + 2) + b) = 6 * w i

private def profile (k : ℕ) (z : Fin (2 * k) → ℤ) (h : Fin (4 * k) × Fin (4 * k)) : ℤ :=
  if h.1.val < k - 1 ∧ h.2.val = 3 * k + h.1.val then (-1 : ℤ)
  else if h.2.val < k - 1 ∧ h.1.val = 3 * k + h.2.val then 1
  else if h.1.val = h.2.val then
    ∑ i : Fin (2 * k), if h.1.val = k + i.val then z i else 0
  else 0

private def allowed (k : ℕ) (z : Fin (2 * k) → ℤ) : Prop :=
  (∀ i, (z i).natAbs ≤ 1) ∧ (∑ i, z i) = 0

private def posSum {k : ℕ} (z : Fin (2 * k) → ℤ) : ℤ :=
  ∑ i : Fin (2 * k), max (z i) 0

private lemma step_le_one (a c : Fin 3) : step a c ≤ 1 := by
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

private def hspan (f : ℕ → ℕ → Fin 3) (x1 x2 y : ℕ) : ℤ :=
  ∑ t ∈ Finset.range (x2 - x1), step (f (x1 + t) y) (f (x1 + t + 1) y)

private def vspan (f : ℕ → ℕ → Fin 3) (x y1 y2 : ℕ) : ℤ :=
  ∑ t ∈ Finset.range (y2 - y1), step (f x (y1 + t)) (f x (y1 + t + 1))

private def rectCurl (f : ℕ → ℕ → Fin 3) (x1 x2 y1 y2 : ℕ) : ℤ :=
  hspan f x1 x2 y1 + vspan f x2 y1 y2 - hspan f x1 x2 y2 - vspan f x1 y1 y2

private lemma hspan_le (f : ℕ → ℕ → Fin 3) (x1 x2 y : ℕ) :
    hspan f x1 x2 y ≤ ((x2 - x1 : ℕ) : ℤ) := by
  dsimp only [hspan]
  calc ∑ t ∈ Finset.range (x2 - x1), step (f (x1 + t) y) (f (x1 + t + 1) y)
      ≤ ∑ _t ∈ Finset.range (x2 - x1), (1 : ℤ) :=
        Finset.sum_le_sum (fun t _ => step_le_one _ _)
    _ = ((x2 - x1 : ℕ) : ℤ) := by simp

private lemma vspan_le (f : ℕ → ℕ → Fin 3) (x y1 y2 : ℕ) :
    vspan f x y1 y2 ≤ ((y2 - y1 : ℕ) : ℤ) := by
  dsimp only [vspan]
  calc ∑ t ∈ Finset.range (y2 - y1), step (f x (y1 + t)) (f x (y1 + t + 1))
      ≤ ∑ _t ∈ Finset.range (y2 - y1), (1 : ℤ) :=
        Finset.sum_le_sum (fun t _ => step_le_one _ _)
    _ = ((y2 - y1 : ℕ) : ℤ) := by simp

private lemma hspan_split (f : ℕ → ℕ → Fin 3) {x1 xm x2 : ℕ} (h1 : x1 ≤ xm) (h2 : xm ≤ x2) (y : ℕ) :
    hspan f x1 x2 y = hspan f x1 xm y + hspan f xm x2 y := by
  dsimp only [hspan]
  have hsub : x2 - x1 = (xm - x1) + (x2 - xm) := by omega
  rw [hsub, Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  have heq : x1 + (xm - x1 + t) = xm + t := by omega
  rw [heq]

private lemma vspan_split (f : ℕ → ℕ → Fin 3) (x : ℕ) {y1 ym y2 : ℕ} (h1 : y1 ≤ ym) (h2 : ym ≤ y2) :
    vspan f x y1 y2 = vspan f x y1 ym + vspan f x ym y2 := by
  dsimp only [vspan]
  have hsub : y2 - y1 = (ym - y1) + (y2 - ym) := by omega
  rw [hsub, Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  have heq : y1 + (ym - y1 + t) = ym + t := by omega
  rw [heq]

private lemma rectCurl_split_x (f : ℕ → ℕ → Fin 3) {x1 xm x2 : ℕ} (h1 : x1 ≤ xm) (h2 : xm ≤ x2)
    (y1 y2 : ℕ) :
    rectCurl f x1 x2 y1 y2 = rectCurl f x1 xm y1 y2 + rectCurl f xm x2 y1 y2 := by
  dsimp only [rectCurl]
  rw [hspan_split f h1 h2 y1, hspan_split f h1 h2 y2]
  ring

private lemma rectCurl_split_y (f : ℕ → ℕ → Fin 3) (x1 x2 : ℕ) {y1 ym y2 : ℕ} (h1 : y1 ≤ ym) (h2 : ym ≤ y2) :
    rectCurl f x1 x2 y1 y2 = rectCurl f x1 x2 y1 ym + rectCurl f x1 x2 ym y2 := by
  dsimp only [rectCurl]
  rw [vspan_split f x2 h1 h2, vspan_split f x1 h1 h2]
  ring

private lemma rectCurl_self_x (f : ℕ → ℕ → Fin 3) (x y1 y2 : ℕ) :
    rectCurl f x x y1 y2 = 0 := by
  dsimp only [rectCurl, hspan]; simp

private lemma rectCurl_self_y (f : ℕ → ℕ → Fin 3) (x1 x2 y : ℕ) :
    rectCurl f x1 x2 y y = 0 := by
  dsimp only [rectCurl, vspan]; simp

private lemma rectCurl_unit {k b : ℕ} {f : ℕ → ℕ → Fin 3} (hleg : legal k b f)
    {x y : ℕ} (hxD : x + 1 ≤ 4 * k * (b + 2) + b) (hyD : y + 1 ≤ 4 * k * (b + 2) + b)
    (hm00 : mesh b x y) (hm10 : mesh b (x + 1) y)
    (hm01 : mesh b x (y + 1)) (hm11 : mesh b (x + 1) (y + 1)) :
    rectCurl f x (x + 1) y (y + 1) = 0 := by
  dsimp only [rectCurl, hspan, vspan]
  simp only [Nat.add_sub_cancel_left, Finset.sum_range_one, Nat.add_zero]
  exact curl_unit (f x y) (f (x + 1) y) (f (x + 1) (y + 1)) (f x (y + 1))
    ((hleg x (by omega) y (by omega) hm00).1 (by omega) hm10)
    ((hleg (x + 1) (by omega) y (by omega) hm10).2 (by omega) hm11)
    ((hleg x (by omega) (y + 1) (by omega) hm01).1 (by omega) hm11)
    ((hleg x (by omega) y (by omega) hm00).2 (by omega) hm01)

private lemma rectCurl_zero_of_mesh {k b : ℕ} {f : ℕ → ℕ → Fin 3} (hleg : legal k b f)
    {x1 x2 y1 y2 : ℕ} (hx : x1 ≤ x2) (hy : y1 ≤ y2)
    (hxD : x2 ≤ 4 * k * (b + 2) + b) (hyD : y2 ≤ 4 * k * (b + 2) + b)
    (hm : ∀ x, x1 ≤ x → x ≤ x2 → ∀ y, y1 ≤ y → y ≤ y2 → mesh b x y) :
    rectCurl f x1 x2 y1 y2 = 0 := by
  obtain ⟨dx, rfl⟩ := Nat.exists_eq_add_of_le hx
  induction dx generalizing x1 with
  | zero => simp [rectCurl_self_x]
  | succ dx ihx =>
    rw [show x1 + (dx + 1) = (x1 + dx) + 1 by omega]
    rw [rectCurl_split_x f (by omega : x1 ≤ x1 + dx) (by omega : x1 + dx ≤ x1 + dx + 1) y1 y2]
    have hleft : rectCurl f x1 (x1 + dx) y1 y2 = 0 :=
      ihx (by omega) (by omega) (fun x hx1 hx2 y hy1 hy2 => hm x hx1 (by omega) y hy1 hy2)
    rw [hleft, zero_add]
    obtain ⟨dy, rfl⟩ := Nat.exists_eq_add_of_le hy
    have hstrip : ∀ dy', y1 + dy' ≤ 4 * k * (b + 2) + b →
        (∀ x, x1 ≤ x → x ≤ x1 + dx + 1 → ∀ y, y1 ≤ y → y ≤ y1 + dy' → mesh b x y) →
        rectCurl f (x1 + dx) (x1 + dx + 1) y1 (y1 + dy') = 0 := by
      intro dy'
      induction dy' with
      | zero => intros; simp [rectCurl_self_y]
      | succ dy' ihy =>
        intro hyD' hm'
        rw [show y1 + (dy' + 1) = (y1 + dy') + 1 by omega]
        rw [rectCurl_split_y f (x1 + dx) (x1 + dx + 1) (by omega : y1 ≤ y1 + dy') (by omega)]
        have hbot := ihy (by omega) (fun x hx1 hx2 y hy1 hy2 => hm' x hx1 hx2 y hy1 (by omega))
        rw [hbot, zero_add]
        exact rectCurl_unit hleg (by omega) (by omega)
          (hm' (x1 + dx) (by omega) (by omega) (y1 + dy') (by omega) (by omega))
          (hm' (x1 + dx + 1) (by omega) (by omega) (y1 + dy') (by omega) (by omega))
          (hm' (x1 + dx) (by omega) (by omega) (y1 + dy' + 1) (by omega) (by omega))
          (hm' (x1 + dx + 1) (by omega) (by omega) (y1 + dy' + 1) (by omega) (by omega))
    exact hstrip dy hyD (fun x hx1 hx2 y hy1 hy2 => hm x hx1 (by omega) y hy1 hy2)

private lemma rectCurl_cell {k b : ℕ} {f : ℕ → ℕ → Fin 3} (hleg : legal k b f)
    {i j : ℕ} (hi : i < 4 * k) (hj : j < 4 * k) :
    let p := b + 2
    rectCurl f (i * p) ((i + 1) * p) (j * p) ((j + 1) * p) = around f (i * p + b) (j * p + b) := by
  intro p
  have hp1 : (i + 1) * p = i * p + b + 2 := by dsimp only [p]; ring
  have hp2 : (j + 1) * p = j * p + b + 2 := by dsimp only [p]; ring
  have hD1 : (i + 1) * p ≤ 4 * k * p + b := by nlinarith
  have hD2 : (j + 1) * p ≤ 4 * k * p + b := by nlinarith
  rw [rectCurl_split_x f (by omega : i * p ≤ i * p + b) (by omega : i * p + b ≤ (i + 1) * p)]
  have hleft : rectCurl f (i * p) (i * p + b) (j * p) ((j + 1) * p) = 0 := by
    apply rectCurl_zero_of_mesh hleg (by omega) (by nlinarith) (by dsimp only [p] at *; omega) hD2
    intro x hx1 hx2 y _ _
    left
    dsimp only [p] at hx1 hx2
    have hmod : x % (b + 2) = x - i * (b + 2) := by
      have h1 : x = i * (b + 2) + (x - i * (b + 2)) := by omega
      have h2 : x - i * (b + 2) < b + 2 := by omega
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
    have hmod : y % (b + 2) = y - j * (b + 2) := by
      have h1 : y = j * (b + 2) + (y - j * (b + 2)) := by omega
      have h2 : y - j * (b + 2) < b + 2 := by omega
      conv_lhs => rw [h1]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h2]
    omega
  rw [hbot, zero_add]
  dsimp only [rectCurl, around, hspan, vspan, hx, vy]
  have hsub1 : (i + 1) * p - (i * p + b) = 2 := by omega
  have hsub2 : (j + 1) * p - (j * p + b) = 2 := by omega
  rw [hsub1, hsub2, hp1, hp2]

private lemma rectCurl_col {k b : ℕ} {f : ℕ → ℕ → Fin 3} (hleg : legal k b f)
    {i m : ℕ} (hi : i < 4 * k) (hm : m ≤ 4 * k) :
    let p := b + 2
    rectCurl f (i * p) ((i + 1) * p) 0 (m * p) =
      ∑ j ∈ Finset.range m, around f (i * p + b) (j * p + b) := by
  intro p
  induction m with
  | zero => simp [rectCurl_self_y]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih (by omega)]
    rw [rectCurl_split_y f (i * p) ((i + 1) * p) (Nat.zero_le _) (by nlinarith : m * p ≤ (m + 1) * p)]
    rw [rectCurl_cell hleg hi (by omega)]

private lemma hspan_rim_bot {k b : ℕ} {f : ℕ → ℕ → Fin 3} (hrim : rim k b f)
    {x1 x2 : ℕ} (hx : x1 ≤ x2) (hxD : x2 ≤ 4 * k * (b + 2) + b) :
    hspan f x1 x2 0 = ((x2 - x1 : ℕ) : ℤ) := by
  dsimp only [hspan]
  have h1 : ∀ t ∈ Finset.range (x2 - x1), step (f (x1 + t) 0) (f (x1 + t + 1) 0) = 1 := by
    intro t ht
    rw [Finset.mem_range] at ht
    exact step_of_mod3
      (hrim (x1 + t) (by omega) 0 (Nat.zero_le _) (Or.inr (Or.inr (Or.inl rfl))))
      (hrim (x1 + t + 1) (by omega) 0 (Nat.zero_le _) (Or.inr (Or.inr (Or.inl rfl))))
  rw [Finset.sum_congr rfl h1]
  simp

private lemma vspan_rim_right {k b : ℕ} {f : ℕ → ℕ → Fin 3} (hrim : rim k b f)
    {y1 y2 : ℕ} (hy : y1 ≤ y2) (hyD : y2 ≤ 4 * k * (b + 2) + b) :
    vspan f (4 * k * (b + 2) + b) y1 y2 = ((y2 - y1 : ℕ) : ℤ) := by
  dsimp only [vspan]
  set D := 4 * k * (b + 2) + b
  have h1 : ∀ t ∈ Finset.range (y2 - y1), step (f D (y1 + t)) (f D (y1 + t + 1)) = 1 := by
    intro t ht
    rw [Finset.mem_range] at ht
    have hA := hrim D (le_refl D) (y1 + t) (by omega) (Or.inr (Or.inl rfl))
    have hB := hrim D (le_refl D) (y1 + t + 1) (by omega) (Or.inr (Or.inl rfl))
    rw [show D + (y1 + t + 1) = (D + (y1 + t)) + 1 by omega] at hB
    exact step_of_mod3 hA hB
  rw [Finset.sum_congr rfl h1]
  simp

private lemma staircase_sum_nonneg {k b : ℕ} {f : ℕ → ℕ → Fin 3}
    (hleg : legal k b f) (hrim : rim k b f)
    (H : ℕ → ℕ) (hH0 : H 0 = 0) (hHlast : H (4 * k) = 4 * k)
    (hHmono : ∀ i < 4 * k, H i ≤ H (i + 1)) :
    0 ≤ ∑ i ∈ Finset.range (4 * k), ∑ j ∈ Finset.range (H i),
      around f (i * (b + 2) + b) (j * (b + 2) + b) := by
  set p := b + 2
  set s := 4 * k
  set D := s * p + b
  have hHle : ∀ i ≤ s, H i ≤ s := by
    intro i hi
    have hrec : ∀ m, i + m ≤ s → H i ≤ H (i + m) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        exact le_trans (ih (by omega)) (hHmono (i + m) (by omega))
    have := hrec (s - i) (by omega)
    rw [show i + (s - i) = s by omega, hHlast] at this
    exact this
  have hcol : ∀ i ∈ Finset.range s,
      (∑ j ∈ Finset.range (H i), around f (i * p + b) (j * p + b)) =
        rectCurl f (i * p) ((i + 1) * p) 0 (H i * p) := by
    intro i hi
    rw [Finset.mem_range] at hi
    exact (rectCurl_col hleg hi (hHle i (by omega))).symm
  rw [Finset.sum_congr rfl hcol]
  have hright : rectCurl f (s * p) D 0 (s * p) = 0 := by
    apply rectCurl_zero_of_mesh hleg (by omega) (Nat.zero_le _) (le_refl D) (by dsimp only [D, s, p]; omega)
    intro x hx1 hx2 y _ _
    left
    have hmod : x % p = x - s * p := by
      have h1 : x = s * p + (x - s * p) := by omega
      have h2 : x - s * p < p := by dsimp only [D, p] at hx2 ⊢; omega
      conv_lhs => rw [h1]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h2]
    dsimp only [D, p] at hmod hx2 ⊢; omega

  have htel : ∀ m ≤ s,
      (∑ i ∈ Finset.range m, rectCurl f (i * p) ((i + 1) * p) 0 (H i * p)) =
        (∑ i ∈ Finset.range m, (hspan f (i * p) ((i + 1) * p) 0 - hspan f (i * p) ((i + 1) * p) (H i * p))) +
        vspan f (m * p) 0 (H m * p) -
        ∑ i ∈ Finset.range m, vspan f ((i + 1) * p) (H i * p) (H (i + 1) * p) := by
    intro m hm
    induction m with
    | zero =>
      simp [hH0, vspan]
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
    intro i hi
    rw [Finset.mem_range] at hi
    have hle1 : i * p ≤ (i + 1) * p := Nat.mul_le_mul_right p (Nat.le_succ i)
    have hle2 : (i + 1) * p ≤ 4 * k * (b + 2) + b := by
      have : (i + 1) * p ≤ s * p := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hi)
      dsimp only [s, p] at this ⊢; omega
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
    apply Finset.sum_nonneg
    intro i hi
    rw [hbot_eq i hi]
    linarith [htop_le i hi]
  have hV_right : vspan f (s * p) 0 (s * p) =
      hspan f (s * p) D 0 + vspan f D 0 (s * p) - hspan f (s * p) D (s * p) := by
    dsimp only [rectCurl] at hright
    linarith
  have hrb : hspan f (s * p) D 0 = (b : ℤ) := by
    have h := hspan_rim_bot hrim (by omega : s * p ≤ D) (le_refl D)
    have hsub : D - s * p = b := by omega
    rw [hsub] at h; exact h
  have hrr : vspan f D 0 (s * p) = ((s * p : ℕ) : ℤ) := by
    have h := vspan_rim_right hrim (Nat.zero_le (s * p)) (by dsimp only [s, p]; omega)
    simpa using h
  have hrt : hspan f (s * p) D (s * p) ≤ (b : ℤ) := by
    have h := hspan_le f (s * p) D (s * p)
    have hsub : D - s * p = b := by omega
    rw [hsub] at h; exact h
  have hV_step_le : (∑ i ∈ Finset.range s, vspan f ((i + 1) * p) (H i * p) (H (i + 1) * p)) ≤
      ((s * p : ℕ) : ℤ) := by
    calc ∑ i ∈ Finset.range s, vspan f ((i + 1) * p) (H i * p) (H (i + 1) * p)
        ≤ ∑ i ∈ Finset.range s, ((H (i + 1) * p - H i * p : ℕ) : ℤ) :=
          Finset.sum_le_sum (fun i _ => vspan_le _ _ _ _)
      _ = ∑ i ∈ Finset.range s, (((H (i + 1) * p : ℕ) : ℤ) - ((H i * p : ℕ) : ℤ)) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mem_range] at hi
          have hle : H i * p ≤ H (i + 1) * p := Nat.mul_le_mul_right p (hHmono i hi)
          omega
      _ = ((H s * p : ℕ) : ℤ) - ((H 0 * p : ℕ) : ℤ) :=
          Finset.sum_range_sub (fun i => ((H i * p : ℕ) : ℤ)) s
      _ = ((s * p : ℕ) : ℤ) := by simp [hH0, hHlast]
  linarith

private lemma profile_diag {k : ℕ} (z : Fin (2 * k) → ℤ) (r : Fin (2 * k)) :
    profile k z (⟨k + r.val, by omega⟩, ⟨k + r.val, by omega⟩) = z r := by
  dsimp only [profile]
  have h1 : ¬ (k + r.val < k - 1 ∧ k + r.val = 3 * k + (k + r.val)) := by omega
  have h2 : ¬ (k + r.val < k - 1 ∧ k + r.val = 3 * k + (k + r.val)) := by omega
  rw [if_neg h1, if_neg h2, if_pos rfl]
  rw [Finset.sum_eq_single r]
  · simp
  · intro j _ hne
    have : k + r.val ≠ k + j.val := by
      intro heq; apply hne; exact Fin.ext (by omega)
    rw [if_neg this]
  · intro h; exact absurd (Finset.mem_univ r) h

private lemma fits_implies_posSum_le {k b : ℕ} (hk : 0 < k) {z : Fin (2 * k) → ℤ}
    (hall : allowed k z) (hfit : fits k b (profile k z)) :
    posSum z ≤ (k : ℤ) - 1 := by
  rcases hfit with ⟨f, hleg, hrim, haround⟩
  let S : Finset (Fin (2 * k)) := Finset.univ.filter (fun r => z r = -1)
  let H : ℕ → ℕ := fun i =>
    if i < k then i
    else if h : i < 3 * k then
      if (⟨i - k, by omega⟩ : Fin (2 * k)) ∈ S then i + 1 else i
    else 4 * k
  have hH0 : H 0 = 0 := by dsimp only [H]; rw [if_pos hk]
  have hHlast : H (4 * k) = 4 * k := by
    dsimp only [H]
    rw [if_neg (by omega), dif_neg (by omega)]
  have hHmono : ∀ i < 4 * k, H i ≤ H (i + 1) := by
    intro i hi
    dsimp only [H]
    split_ifs <;> omega
  have hge := staircase_sum_nonneg hleg hrim H hH0 hHlast hHmono
  have hrewrite : (∑ i ∈ Finset.range (4 * k), ∑ j ∈ Finset.range (H i),
      around f (i * (b + 2) + b) (j * (b + 2) + b)) =
      6 * ((k : ℤ) - 1 + ∑ r ∈ S, z r) := by
    have hstep1 : ∀ i ∈ Finset.range (4 * k),
        (∑ j ∈ Finset.range (H i), around f (i * (b + 2) + b) (j * (b + 2) + b)) =
        6 * (∑ j ∈ Finset.range (H i),
          if h4 : i < 4 * k ∧ j < 4 * k then profile k z (⟨i, h4.1⟩, ⟨j, h4.2⟩) else 0) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      have hj4 : j < 4 * k := by
        have hle : H i ≤ 4 * k := by dsimp only [H]; split_ifs <;> omega
        omega
      rw [dif_pos ⟨hi, hj4⟩]
      exact haround (⟨i, hi⟩, ⟨j, hj4⟩)
    rw [Finset.sum_congr rfl hstep1, ← Finset.mul_sum]
    congr 1
    have hsplit : 4 * k = k + 2 * k + k := by omega
    conv_lhs => rw [show Finset.range (4 * k) = Finset.range (k + 2 * k + k) by rw [hsplit]]
    rw [Finset.sum_range_add, Finset.sum_range_add]
    have hpart1 : (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range (H i),
        if h4 : i < 4 * k ∧ j < 4 * k then profile k z (⟨i, h4.1⟩, ⟨j, h4.2⟩) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro i hi
      rw [Finset.mem_range] at hi
      apply Finset.sum_eq_zero; intro j hj
      rw [Finset.mem_range] at hj
      have hHi : H i = i := by dsimp only [H]; rw [if_pos hi]
      rw [hHi] at hj
      rw [dif_pos ⟨by omega, by omega⟩]
      dsimp only [profile]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have hpart2 : (∑ r ∈ Finset.range (2 * k), ∑ j ∈ Finset.range (H (k + r)),
        if h4 : k + r < 4 * k ∧ j < 4 * k then profile k z (⟨k + r, h4.1⟩, ⟨j, h4.2⟩) else 0) =
        ∑ r ∈ S, z r := by
      have hcol_r : ∀ r ∈ Finset.range (2 * k),
          (∑ j ∈ Finset.range (H (k + r)),
            if h4 : k + r < 4 * k ∧ j < 4 * k then profile k z (⟨k + r, h4.1⟩, ⟨j, h4.2⟩) else 0) =
          if hr : r < 2 * k then (if (⟨r, hr⟩ : Fin (2 * k)) ∈ S then z ⟨r, hr⟩ else 0) else 0 := by
        intro r hr
        rw [Finset.mem_range] at hr
        rw [dif_pos hr]
        have hHr : H (k + r) = if (⟨r, hr⟩ : Fin (2 * k)) ∈ S then k + r + 1 else k + r := by
          dsimp only [H]
          rw [if_neg (by omega), dif_pos (by omega)]
          have : (⟨k + r - k, by omega⟩ : Fin (2 * k)) = ⟨r, hr⟩ := Fin.ext (by dsimp only; omega)
          rw [this]
        rw [hHr]
        by_cases hmem : (⟨r, hr⟩ : Fin (2 * k)) ∈ S
        · rw [if_pos hmem, if_pos hmem, Finset.sum_range_succ]
          have hprev : (∑ j ∈ Finset.range (k + r),
              if h4 : k + r < 4 * k ∧ j < 4 * k then profile k z (⟨k + r, h4.1⟩, ⟨j, h4.2⟩) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro j hj
            rw [Finset.mem_range] at hj
            rw [dif_pos ⟨by omega, by omega⟩]
            dsimp only [profile]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          rw [hprev, zero_add, dif_pos ⟨by omega, by omega⟩]
          exact profile_diag z ⟨r, hr⟩
        · rw [if_neg hmem, if_neg hmem]
          apply Finset.sum_eq_zero; intro j hj
          rw [Finset.mem_range] at hj
          rw [dif_pos ⟨by omega, by omega⟩]
          dsimp only [profile]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [Finset.sum_congr rfl hcol_r]
      rw [← Fin.sum_univ_eq_sum_range (fun r : ℕ => if hr : r < 2 * k then (if (⟨r, hr⟩ : Fin (2 * k)) ∈ S then z ⟨r, hr⟩ else 0) else 0) (2 * k)]
      have hsimp : (∑ r : Fin (2 * k), if hr : r.val < 2 * k then (if (⟨r.val, hr⟩ : Fin (2 * k)) ∈ S then z ⟨r.val, hr⟩ else 0) else 0) =
          ∑ r : Fin (2 * k), if r ∈ S then z r else 0 := by
        apply Finset.sum_congr rfl; intro r _; rw [dif_pos r.isLt]
      rw [hsimp, Finset.sum_filter]
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have hpart3 : (∑ t ∈ Finset.range k, ∑ j ∈ Finset.range (H (k + 2 * k + t)),
        if h4 : k + 2 * k + t < 4 * k ∧ j < 4 * k then profile k z (⟨k + 2 * k + t, h4.1⟩, ⟨j, h4.2⟩) else 0) =
        (k : ℤ) - 1 := by
      have hcol_t : ∀ t ∈ Finset.range k,
          (∑ j ∈ Finset.range (H (k + 2 * k + t)),
            if h4 : k + 2 * k + t < 4 * k ∧ j < 4 * k then profile k z (⟨k + 2 * k + t, h4.1⟩, ⟨j, h4.2⟩) else 0) =
          if t < k - 1 then (1 : ℤ) else 0 := by
        intro t ht
        rw [Finset.mem_range] at ht
        have hHt : H (k + 2 * k + t) = 4 * k := by
          dsimp only [H]
          rw [if_neg (by omega), dif_neg (by omega)]
        rw [hHt]
        by_cases htl : t < k - 1
        · rw [if_pos htl]
          rw [Finset.sum_eq_single t]
          · rw [dif_pos ⟨by omega, by omega⟩]
            dsimp only [profile]
            rw [if_neg (by omega), if_pos (by omega)]
          · intro j hj hne
            rw [Finset.mem_range] at hj
            rw [dif_pos ⟨by omega, hj⟩]
            dsimp only [profile]
            rw [if_neg (by omega), if_neg (by omega)]
            by_cases hjeq : k + 2 * k + t = j
            · rw [if_pos hjeq]
              apply Finset.sum_eq_zero; intro i _
              rw [if_neg (by omega)]
            · rw [if_neg hjeq]
          · intro h; rw [Finset.mem_range] at h; omega
        · rw [if_neg htl]
          apply Finset.sum_eq_zero; intro j hj
          rw [Finset.mem_range] at hj
          rw [dif_pos ⟨by omega, hj⟩]
          dsimp only [profile]
          rw [if_neg (by omega), if_neg (by omega)]
          by_cases hjeq : k + 2 * k + t = j
          · rw [if_pos hjeq]
            apply Finset.sum_eq_zero; intro i _
            rw [if_neg (by omega)]
          · rw [if_neg hjeq]
      rw [Finset.sum_congr rfl hcol_t]
      conv_lhs => rw [show Finset.range k = Finset.range ((k - 1) + 1) by congr 1; omega]
      rw [Finset.sum_range_succ]
      simp only [lt_self_iff_false, ↓reduceIte, add_zero]
      have h1 : ∀ t ∈ Finset.range (k - 1), (if t < k - 1 then (1 : ℤ) else 0) = 1 := by
        intro t ht; rw [Finset.mem_range] at ht; rw [if_pos ht]
      rw [Finset.sum_congr rfl h1]
      simp; omega
    rw [hpart1, hpart2, hpart3]; ring
  rw [hrewrite] at hge

  have hrel : posSum z = -(∑ r ∈ S, z r) := by
    have hsplit : ∑ r : Fin (2 * k), z r = posSum z + ∑ r ∈ S, z r := by
      dsimp only [posSum, S]
      rw [Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r _
      have hle := hall.1 r
      have hcases : z r = -1 ∨ z r = 0 ∨ z r = 1 := by omega
      rcases hcases with h | h | h <;> simp [h]
    linarith [hall.2]
  linarith

private def ribbon (xB yB xA yA x y : ℕ) : Fin 3 :=
  if x < xA ∧ y < yB ∧ xB ≤ x ∧ yA ≤ y then
    let s := min (x - xB) (y - yA)
    if s = 0 then 1 else if s = 1 then 2 else 0
  else 0

private lemma ribbon_eq_zero_of_out {xB yB xA yA x y : ℕ}
    (h : ¬ (x < xA ∧ y < yB ∧ xB ≤ x ∧ yA ≤ y ∧ (x ≤ xB + 1 ∨ y ≤ yA + 1))) :
    ribbon xB yB xA yA x y = 0 := by
  dsimp only [ribbon]
  by_cases h1 : x < xA ∧ y < yB ∧ xB ≤ x ∧ yA ≤ y
  · rw [if_pos h1]
    have h2 : ¬ (x ≤ xB + 1 ∨ y ≤ yA + 1) := fun h2 => h ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2⟩
    have hm : 2 ≤ min (x - xB) (y - yA) := by omega
    rw [if_neg (by omega), if_neg (by omega)]
  · rw [if_neg h1]

private lemma ribbon_supp {xB yB xA yA x y : ℕ} (hne : ribbon xB yB xA yA x y ≠ 0) :
    x < xA ∧ y < yB ∧ xB ≤ x ∧ yA ≤ y ∧ (x ≤ xB + 1 ∨ y ≤ yA + 1) := by
  by_contra h
  exact hne (ribbon_eq_zero_of_out h)

private lemma mul_p_step {b a c : ℕ} (hb : 0 < b) (h : a < c) :
    a * (b + 2) + b + 2 < c * (b + 2) + b := by
  have h1 : a * (b + 2) + (b + 2) ≤ c * (b + 2) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right (b + 2) h
  omega

private lemma ribbon_step_x {b iB jB iA jA : ℕ}
    (hi : iB < iA) (hj : jA < jB) {x y : ℕ}
    (hm2 : mesh b (x + 1) y) :
    let p := b + 2
    let rb := ribbon (iB * p + b + 1) (jB * p + b + 1) (iA * p + b + 1) (jA * p + b + 1)
    rb (x + 1) y = rb x y ∨ rb (x + 1) y = rb x y + 1 := by
  intro p rb
  set xB := iB * p + b + 1
  set yB := jB * p + b + 1
  set xA := iA * p + b + 1
  set yA := jA * p + b + 1
  have hdx : xB + 2 ≤ xA := by
    have h1 : iB * p + p ≤ iA * p := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right p hi
    dsimp only [xB, xA, p] at *; omega
  have hdx_strict : xB + 2 < xA ∨ b = 0 := by
    have h1 : iB * p + p ≤ iA * p := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right p hi
    dsimp only [xB, xA, p] at *; omega
  by_cases hy : y < yB ∧ yA ≤ y
  · by_cases hx1 : x + 1 < xA
    · by_cases hxb : xB ≤ x
      · have hL : rb (x + 1) y =
            if min (x + 1 - xB) (y - yA) = 0 then 1
            else if min (x + 1 - xB) (y - yA) = 1 then 2 else 0 := by
          dsimp only [rb, ribbon]; rw [if_pos ⟨hx1, hy.1, by omega, hy.2⟩]
        have hR : rb x y =
            if min (x - xB) (y - yA) = 0 then 1
            else if min (x - xB) (y - yA) = 1 then 2 else 0 := by
          dsimp only [rb, ribbon]; rw [if_pos ⟨by omega, hy.1, hxb, hy.2⟩]
        rw [hL, hR]
        have hstep : min (x + 1 - xB) (y - yA) = min (x - xB) (y - yA) ∨
            min (x + 1 - xB) (y - yA) = min (x - xB) (y - yA) + 1 := by omega
        rcases hstep with hs | hs
        · left; rw [hs]
        · rw [hs]
          rcases Nat.eq_zero_or_pos (min (x - xB) (y - yA)) with h0 | hpos
          · rw [h0]; right; rfl
          · by_cases h1 : min (x - xB) (y - yA) = 1
            · rw [h1]; right; rfl
            · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
              left; rfl
      · by_cases hxb1 : xB ≤ x + 1
        · have hL : rb (x + 1) y = 1 := by
            dsimp only [rb, ribbon]; rw [if_pos ⟨hx1, hy.1, hxb1, hy.2⟩]
            rw [if_pos (by omega)]
          have hR : rb x y = 0 := by dsimp only [rb, ribbon]; rw [if_neg (by omega)]
          rw [hL, hR]; right; rfl
        · have hL : rb (x + 1) y = 0 := by dsimp only [rb, ribbon]; rw [if_neg (by omega)]
          have hR : rb x y = 0 := by dsimp only [rb, ribbon]; rw [if_neg (by omega)]
          rw [hL, hR]; left; rfl
    · by_cases hxa : x + 1 = xA
      · have hL : rb (x + 1) y = 0 := by dsimp only [rb, ribbon]; rw [if_neg (by omega)]
        by_cases hy0 : y = yA
        · exfalso
          have hxmod : (x + 1) % (b + 2) = b + 1 := by
            rw [hxa]; dsimp only [xA, p]
            rw [show iA * (b + 2) + b + 1 = iA * (b + 2) + (b + 1) by omega]
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          have hymod : y % (b + 2) = b + 1 := by
            rw [hy0]; dsimp only [yA, p]
            rw [show jA * (b + 2) + b + 1 = jA * (b + 2) + (b + 1) by omega]
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          rcases hm2 with h | h <;> omega
        · have hR : rb x y =
              if min (x - xB) (y - yA) = 0 then 1
              else if min (x - xB) (y - yA) = 1 then 2 else 0 := by
            dsimp only [rb, ribbon]; rw [if_pos ⟨by omega, hy.1, by omega, hy.2⟩]
          rw [hL, hR]
          by_cases hy1 : y = yA + 1
          · have hm : min (x - xB) (y - yA) = 1 := by omega
            rw [if_neg (by omega), if_pos hm]; right; rfl
          · have h2le : 2 ≤ min (x - xB) (y - yA) ∨ (b = 0 ∧ x - xB = 1) := by omega
            rcases h2le with hm | ⟨hb0, hx1'⟩
            · rw [if_neg (by omega), if_neg (by omega)]; left; rfl
            · have hm : min (x - xB) (y - yA) = 1 := by omega
              rw [if_neg (by omega), if_pos hm]; right; rfl
      · have hL : rb (x + 1) y = 0 := by dsimp only [rb, ribbon]; rw [if_neg (by omega)]
        have hR : rb x y = 0 := by dsimp only [rb, ribbon]; rw [if_neg (by omega)]
        rw [hL, hR]; left; rfl
  · have hL : rb (x + 1) y = 0 := by dsimp only [rb, ribbon]; rw [if_neg (by tauto)]
    have hR : rb x y = 0 := by dsimp only [rb, ribbon]; rw [if_neg (by tauto)]
    rw [hL, hR]; left; rfl

private lemma ribbon_step_y {b iB jB iA jA : ℕ}
    (hi : iB < iA) (hj : jA < jB) {x y : ℕ}
    (hm2 : mesh b x (y + 1)) :
    let p := b + 2
    let rb := ribbon (iB * p + b + 1) (jB * p + b + 1) (iA * p + b + 1) (jA * p + b + 1)
    rb x (y + 1) = rb x y ∨ rb x (y + 1) = rb x y + 1 := by
  intro p rb
  set xB := iB * p + b + 1
  set yB := jB * p + b + 1
  set xA := iA * p + b + 1
  set yA := jA * p + b + 1
  have hdy : yA + 2 ≤ yB := by
    have h1 : jA * p + p ≤ jB * p := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right p hj
    dsimp only [yA, yB, p] at *; omega
  have hdy_strict : yA + 2 < yB ∨ b = 0 := by
    have h1 : jA * p + p ≤ jB * p := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right p hj
    dsimp only [yA, yB, p] at *; omega
  by_cases hx : x < xA ∧ xB ≤ x
  · by_cases hy1 : y + 1 < yB
    · by_cases hya : yA ≤ y
      · have hL : rb x (y + 1) =
            if min (x - xB) (y + 1 - yA) = 0 then 1
            else if min (x - xB) (y + 1 - yA) = 1 then 2 else 0 := by
          dsimp only [rb, ribbon]; rw [if_pos ⟨hx.1, hy1, hx.2, by omega⟩]
        have hR : rb x y =
            if min (x - xB) (y - yA) = 0 then 1
            else if min (x - xB) (y - yA) = 1 then 2 else 0 := by
          dsimp only [rb, ribbon]; rw [if_pos ⟨hx.1, by omega, hx.2, hya⟩]
        rw [hL, hR]
        have hstep : min (x - xB) (y + 1 - yA) = min (x - xB) (y - yA) ∨
            min (x - xB) (y + 1 - yA) = min (x - xB) (y - yA) + 1 := by omega
        rcases hstep with hs | hs
        · left; rw [hs]
        · rw [hs]
          rcases Nat.eq_zero_or_pos (min (x - xB) (y - yA)) with h0 | hpos
          · rw [h0]; right; rfl
          · by_cases h1 : min (x - xB) (y - yA) = 1
            · rw [h1]; right; rfl
            · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
              left; rfl
      · by_cases hya1 : yA ≤ y + 1
        · have hL : rb x (y + 1) = 1 := by
            dsimp only [rb, ribbon]; rw [if_pos ⟨hx.1, hy1, hx.2, hya1⟩]
            rw [if_pos (by omega)]
          have hR : rb x y = 0 := by dsimp only [rb, ribbon]; rw [if_neg (by omega)]
          rw [hL, hR]; right; rfl
        · have hL : rb x (y + 1) = 0 := by dsimp only [rb, ribbon]; rw [if_neg (by omega)]
          have hR : rb x y = 0 := by dsimp only [rb, ribbon]; rw [if_neg (by omega)]
          rw [hL, hR]; left; rfl
    · by_cases hyb : y + 1 = yB
      · have hL : rb x (y + 1) = 0 := by dsimp only [rb, ribbon]; rw [if_neg (by omega)]
        by_cases hx0 : x = xB
        · exfalso
          have hxmod : x % (b + 2) = b + 1 := by
            rw [hx0]; dsimp only [xB, p]
            rw [show iB * (b + 2) + b + 1 = iB * (b + 2) + (b + 1) by omega]
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          have hymod : (y + 1) % (b + 2) = b + 1 := by
            rw [hyb]; dsimp only [yB, p]
            rw [show jB * (b + 2) + b + 1 = jB * (b + 2) + (b + 1) by omega]
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          rcases hm2 with h | h <;> omega
        · have hR : rb x y =
              if min (x - xB) (y - yA) = 0 then 1
              else if min (x - xB) (y - yA) = 1 then 2 else 0 := by
            dsimp only [rb, ribbon]; rw [if_pos ⟨hx.1, by omega, hx.2, by omega⟩]
          rw [hL, hR]
          by_cases hx1 : x = xB + 1
          · have hm : min (x - xB) (y - yA) = 1 := by omega
            rw [if_neg (by omega), if_pos hm]; right; rfl
          · have h2le : 2 ≤ min (x - xB) (y - yA) ∨ (b = 0 ∧ y - yA = 1) := by omega
            rcases h2le with hm | ⟨hb0, hy1'⟩
            · rw [if_neg (by omega), if_neg (by omega)]; left; rfl
            · have hm : min (x - xB) (y - yA) = 1 := by omega
              rw [if_neg (by omega), if_pos hm]; right; rfl
      · have hL : rb x (y + 1) = 0 := by dsimp only [rb, ribbon]; rw [if_neg (by omega)]
        have hR : rb x y = 0 := by dsimp only [rb, ribbon]; rw [if_neg (by omega)]
        rw [hL, hR]; left; rfl
  · have hL : rb x (y + 1) = 0 := by dsimp only [rb, ribbon]; rw [if_neg (by tauto)]
    have hR : rb x y = 0 := by dsimp only [rb, ribbon]; rw [if_neg (by tauto)]
    rw [hL, hR]; left; rfl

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

private lemma around_eq_of_eq {f g : ℕ → ℕ → Fin 3} {x0 y0 : ℕ}
    (h : ∀ dx ≤ 2, ∀ dy ≤ 2, f (x0 + dx) (y0 + dy) = g (x0 + dx) (y0 + dy)) :
    around f x0 y0 = around g x0 y0 := by
  dsimp only [around, hx, vy]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero, Nat.add_assoc]
  have h00 := h 0 (by omega) 0 (by omega); simp only [Nat.add_zero] at h00
  have h10 := h 1 (by omega) 0 (by omega); simp only [Nat.add_zero] at h10
  have h20 := h 2 (by omega) 0 (by omega); simp only [Nat.add_zero] at h20
  have h21 := h 2 (by omega) 1 (by omega)
  have h22 := h 2 (by omega) 2 (by omega)
  have h12 := h 1 (by omega) 2 (by omega)
  have h02 := h 0 (by omega) 2 (by omega); simp only [Nat.add_zero] at h02
  have h01 := h 0 (by omega) 1 (by omega); simp only [Nat.add_zero] at h01
  rw [h00, h10, h20, h21, h22, h12, h02, h01]

private lemma around_of_vals {c : ℕ → ℕ → Fin 3} {x0 y0 : ℕ}
    {v00 v10 v20 v21 v22 v12 v02 v01 : Fin 3}
    (h00 : c x0 y0 = v00) (h10 : c (x0 + 1) y0 = v10) (h20 : c (x0 + 2) y0 = v20)
    (h21 : c (x0 + 2) (y0 + 1) = v21) (h22 : c (x0 + 2) (y0 + 2) = v22)
    (h12 : c (x0 + 1) (y0 + 2) = v12) (h02 : c x0 (y0 + 2) = v02) (h01 : c x0 (y0 + 1) = v01)
    (e1 : v10 = v00 ∨ v10 = v00 + 1) (e2 : v20 = v10 ∨ v20 = v10 + 1)
    (e3 : v21 = v20 ∨ v21 = v20 + 1) (e4 : v22 = v21 ∨ v22 = v21 + 1)
    (e5 : v12 = v02 ∨ v12 = v02 + 1) (e6 : v22 = v12 ∨ v22 = v12 + 1)
    (e7 : v01 = v00 ∨ v01 = v00 + 1) (e8 : v02 = v01 ∨ v02 = v01 + 1) :
    around (colorOf c) x0 y0 =
      ((if v10 = v00 then (1 : ℤ) else -1) + (if v20 = v10 then 1 else -1)) +
      ((if v21 = v20 then 1 else -1) + (if v22 = v21 then 1 else -1)) -
      ((if v12 = v02 then 1 else -1) + (if v22 = v12 then 1 else -1)) -
      ((if v01 = v00 then 1 else -1) + (if v02 = v01 then 1 else -1)) := by
  dsimp only [around, hx, vy]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero, Nat.add_assoc]
  rw [step_colorOf (by omega) (by rw [h00, h10]; exact e1),
      step_colorOf (by omega) (by rw [h10, h20]; exact e2),
      step_colorOf (by omega) (by rw [h20, h21]; exact e3),
      step_colorOf (by omega) (by rw [h21, h22]; exact e4),
      step_colorOf (by omega) (by rw [h02, h12]; exact e5),
      step_colorOf (by omega) (by rw [h12, h22]; exact e6),
      step_colorOf (by omega) (by rw [h00, h01]; exact e7),
      step_colorOf (by omega) (by rw [h01, h02]; exact e8)]
  rw [h00, h10, h20, h21, h22, h12, h02, h01]

private lemma around_zero (x0 y0 : ℕ) :
    around (colorOf (fun _ _ => 0)) x0 y0 = 0 := by
  rw [around_of_vals (v00 := 0) (v10 := 0) (v20 := 0) (v21 := 0) (v22 := 0) (v12 := 0) (v02 := 0) (v01 := 0)]
  all_goals first | rfl | (left; rfl)

private lemma ribbon_around {b iB jB iA jA : ℕ} (hb : 0 < b) (hi : iB < iA) (hj : jA < jB) (i j : ℕ) :
    let p := b + 2
    let rb := ribbon (iB * p + b + 1) (jB * p + b + 1) (iA * p + b + 1) (jA * p + b + 1)
    around (colorOf rb) (i * p + b) (j * p + b) =
      if i = iA ∧ j = jA then 6 else if i = iB ∧ j = jB then -6 else 0 := by
  intro p rb
  set xB := iB * p + b + 1
  set yB := jB * p + b + 1
  set xA := iA * p + b + 1
  set yA := jA * p + b + 1
  set x0 := i * p + b
  set y0 := j * p + b
  have hdx_AB : xB + 2 < xA := by have := mul_p_step hb hi; dsimp only [xB, xA, p]; omega
  have hdy_AB : yA + 2 < yB := by have := mul_p_step hb hj; dsimp only [yA, yB, p]; omega
  by_cases h1 : i = iA ∧ j = jA
  · rw [if_pos h1]
    have hx0 : x0 + 1 = xA := by dsimp only [x0, xA]; rw [h1.1]
    have hy0 : y0 + 1 = yA := by dsimp only [y0, yA]; rw [h1.2]
    rw [around_of_vals (v00 := 0) (v10 := 0) (v20 := 0) (v21 := 0) (v22 := 0) (v12 := 0) (v02 := 2) (v01 := 1)]
    · rfl
    · dsimp only [rb, ribbon]; rw [if_neg (by omega)]
    · dsimp only [rb, ribbon]; rw [if_neg (by omega)]
    · dsimp only [rb, ribbon]; rw [if_neg (by omega)]
    · dsimp only [rb, ribbon]; rw [if_neg (by omega)]
    · dsimp only [rb, ribbon]; rw [if_neg (by omega)]
    · dsimp only [rb, ribbon]; rw [if_neg (by omega)]
    · dsimp only [rb, ribbon]; rw [if_pos (by omega)]
      have : min (x0 - xB) (y0 + 2 - yA) = 1 := by omega
      rw [if_neg (by omega), if_pos this]
    · dsimp only [rb, ribbon]; rw [if_pos (by omega)]
      have : min (x0 - xB) (y0 + 1 - yA) = 0 := by omega
      rw [if_pos this]
    all_goals first | (left; rfl) | (right; rfl)
  · rw [if_neg h1]
    by_cases h2 : i = iB ∧ j = jB
    · rw [if_pos h2]
      have hx0 : x0 + 1 = xB := by dsimp only [x0, xB]; rw [h2.1]
      have hy0 : y0 + 1 = yB := by dsimp only [y0, yB]; rw [h2.2]
      rw [around_of_vals (v00 := 0) (v10 := 1) (v20 := 2) (v21 := 0) (v22 := 0) (v12 := 0) (v02 := 0) (v01 := 0)]
      · rfl
      · dsimp only [rb, ribbon]; rw [if_neg (by omega)]
      · dsimp only [rb, ribbon]; rw [if_pos (by omega)]
        have : min (x0 + 1 - xB) (y0 - yA) = 0 := by omega
        rw [if_pos this]
      · dsimp only [rb, ribbon]; rw [if_pos (by omega)]
        have : min (x0 + 2 - xB) (y0 - yA) = 1 := by omega
        rw [if_neg (by omega), if_pos this]
      · dsimp only [rb, ribbon]; rw [if_neg (by omega)]
      · dsimp only [rb, ribbon]; rw [if_neg (by omega)]
      · dsimp only [rb, ribbon]; rw [if_neg (by omega)]
      · dsimp only [rb, ribbon]; rw [if_neg (by omega)]
      · dsimp only [rb, ribbon]; rw [if_neg (by omega)]
      all_goals first | (left; rfl) | (right; rfl)
    · rw [if_neg h2]
      by_cases hL : (i = iB ∧ jA ≤ j ∧ j < jB) ∨ (j = jA ∧ iB ≤ i ∧ i < iA)
      · rcases hL with ⟨hiB, hj1, hj2⟩ | ⟨hjA, hi1, hi2⟩
        · by_cases hjA : j = jA
          · have hx0 : x0 + 1 = xB := by dsimp only [x0, xB]; rw [hiB]
            have hy0 : y0 + 1 = yA := by dsimp only [y0, yA]; rw [hjA]
            rw [around_of_vals (v00 := 0) (v10 := 0) (v20 := 0) (v21 := 1) (v22 := 2) (v12 := 1) (v02 := 0) (v01 := 0)]
            · rfl
            · dsimp only [rb, ribbon]; rw [if_neg (by omega)]
            · dsimp only [rb, ribbon]; rw [if_neg (by omega)]
            · dsimp only [rb, ribbon]; rw [if_neg (by omega)]
            · dsimp only [rb, ribbon]; rw [if_pos (by omega)]
              have : min (x0 + 2 - xB) (y0 + 1 - yA) = 0 := by omega
              rw [if_pos this]
            · dsimp only [rb, ribbon]; rw [if_pos (by omega)]
              have : min (x0 + 2 - xB) (y0 + 2 - yA) = 1 := by omega
              rw [if_neg (by omega), if_pos this]
            · dsimp only [rb, ribbon]; rw [if_pos (by omega)]
              have : min (x0 + 1 - xB) (y0 + 2 - yA) = 0 := by omega
              rw [if_pos this]
            · dsimp only [rb, ribbon]; rw [if_neg (by omega)]
            · dsimp only [rb, ribbon]; rw [if_neg (by omega)]
            all_goals first | (left; rfl) | (right; rfl)
          · have hx0 : x0 + 1 = xB := by dsimp only [x0, xB]; rw [hiB]
            have hy1 : yA + 2 ≤ y0 := by have := mul_p_step hb (by omega : jA < j); dsimp only [yA, y0, p]; omega
            have hy2 : y0 + 2 < yB := by have := mul_p_step hb hj2; dsimp only [yB, y0, p]; omega
            rw [around_of_vals (v00 := 0) (v10 := 1) (v20 := 2) (v21 := 2) (v22 := 2) (v12 := 1) (v02 := 0) (v01 := 0)]
            · rfl
            · dsimp only [rb, ribbon]; rw [if_neg (by omega)]
            · dsimp only [rb, ribbon]; rw [if_pos (by omega)]; rw [if_pos (by omega)]
            · dsimp only [rb, ribbon]; rw [if_pos (by omega)]; rw [if_neg (by omega), if_pos (by omega)]
            · dsimp only [rb, ribbon]; rw [if_pos (by omega)]; rw [if_neg (by omega), if_pos (by omega)]
            · dsimp only [rb, ribbon]; rw [if_pos (by omega)]; rw [if_neg (by omega), if_pos (by omega)]
            · dsimp only [rb, ribbon]; rw [if_pos (by omega)]; rw [if_pos (by omega)]
            · dsimp only [rb, ribbon]; rw [if_neg (by omega)]
            · dsimp only [rb, ribbon]; rw [if_neg (by omega)]
            all_goals first | (left; rfl) | (right; rfl)
        · by_cases hiB : i = iB
          · have hx0 : x0 + 1 = xB := by dsimp only [x0, xB]; rw [hiB]
            have hy0 : y0 + 1 = yA := by dsimp only [y0, yA]; rw [hjA]
            rw [around_of_vals (v00 := 0) (v10 := 0) (v20 := 0) (v21 := 1) (v22 := 2) (v12 := 1) (v02 := 0) (v01 := 0)]
            · rfl
            · dsimp only [rb, ribbon]; rw [if_neg (by omega)]
            · dsimp only [rb, ribbon]; rw [if_neg (by omega)]
            · dsimp only [rb, ribbon]; rw [if_neg (by omega)]
            · dsimp only [rb, ribbon]; rw [if_pos (by omega)]
              have : min (x0 + 2 - xB) (y0 + 1 - yA) = 0 := by omega
              rw [if_pos this]
            · dsimp only [rb, ribbon]; rw [if_pos (by omega)]
              have : min (x0 + 2 - xB) (y0 + 2 - yA) = 1 := by omega
              rw [if_neg (by omega), if_pos this]
            · dsimp only [rb, ribbon]; rw [if_pos (by omega)]
              have : min (x0 + 1 - xB) (y0 + 2 - yA) = 0 := by omega
              rw [if_pos this]
            · dsimp only [rb, ribbon]; rw [if_neg (by omega)]
            · dsimp only [rb, ribbon]; rw [if_neg (by omega)]
            all_goals first | (left; rfl) | (right; rfl)
          · have hy0 : y0 + 1 = yA := by dsimp only [y0, yA]; rw [hjA]
            have hx1 : xB + 2 ≤ x0 := by have := mul_p_step hb (by omega : iB < i); dsimp only [xB, x0, p]; omega
            have hx2 : x0 + 2 < xA := by have := mul_p_step hb hi2; dsimp only [xA, x0, p]; omega
            rw [around_of_vals (v00 := 0) (v10 := 0) (v20 := 0) (v21 := 1) (v22 := 2) (v12 := 2) (v02 := 2) (v01 := 1)]
            · rfl
            · dsimp only [rb, ribbon]; rw [if_neg (by omega)]
            · dsimp only [rb, ribbon]; rw [if_neg (by omega)]
            · dsimp only [rb, ribbon]; rw [if_neg (by omega)]
            · dsimp only [rb, ribbon]; rw [if_pos (by omega)]; rw [if_pos (by omega)]
            · dsimp only [rb, ribbon]; rw [if_pos (by omega)]; rw [if_neg (by omega), if_pos (by omega)]
            · dsimp only [rb, ribbon]; rw [if_pos (by omega)]; rw [if_neg (by omega), if_pos (by omega)]
            · dsimp only [rb, ribbon]; rw [if_pos (by omega)]; rw [if_neg (by omega), if_pos (by omega)]
            · dsimp only [rb, ribbon]; rw [if_pos (by omega)]; rw [if_pos (by omega)]
            all_goals first | (left; rfl) | (right; rfl)
      · rw [around_eq_of_eq (g := colorOf (fun _ _ => 0))]
        · exact around_zero x0 y0
        · intro dx hdx dy hdy
          dsimp only [colorOf]
          congr 1
          apply ribbon_eq_zero_of_out
          rintro ⟨h1', h2', h3', h4', h5'⟩
          have hi_ge : iB ≤ i := by
            by_contra hlt; have := mul_p_step hb (by omega : i < iB); dsimp only [x0, xB, p] at *; omega
          have hi_le : i ≤ iA := by
            by_contra hgt; have := mul_p_step hb (by omega : iA < i); dsimp only [x0, xA, p] at *; omega
          have hj_ge : jA ≤ j := by
            by_contra hlt; have := mul_p_step hb (by omega : j < jA); dsimp only [y0, yA, p] at *; omega
          have hj_le : j ≤ jB := by
            by_contra hgt; have := mul_p_step hb (by omega : jB < j); dsimp only [y0, yB, p] at *; omega
          have hnotboth : ¬ (iB < i ∧ jA < j) := by
            rintro ⟨hlt1, hlt2⟩
            have hs1 := mul_p_step hb hlt1
            have hs2 := mul_p_step hb hlt2
            dsimp only [x0, y0, xB, yA, p] at *
            rcases h5' with h5' | h5' <;> omega
          by_cases heqi : i = iB
          · subst heqi
            by_cases heqj : j = jB
            · exact h2 ⟨rfl, heqj⟩
            · exact hL (Or.inl ⟨rfl, hj_ge, by omega⟩)
          · have heqj : j = jA := by omega
            subst heqj
            by_cases heqiA : i = iA
            · exact h1 ⟨heqiA, rfl⟩
            · exact hL (Or.inr ⟨rfl, hi_ge, by omega⟩)

private lemma ribbon_zero_outside_holeL {b iB jB iA jA i j : ℕ} (hb : 0 < b)
    (hL : ¬ ((i = iB ∧ jA ≤ j ∧ j ≤ jB) ∨ (j = jA ∧ iB ≤ i ∧ i ≤ iA)))
    {dx dy : ℕ} (hdx : dx ≤ 2) (hdy : dy ≤ 2) :
    let p := b + 2
    ribbon (iB * p + b + 1) (jB * p + b + 1) (iA * p + b + 1) (jA * p + b + 1)
      (i * p + b + dx) (j * p + b + dy) = 0 := by
  intro p
  apply ribbon_eq_zero_of_out
  rintro ⟨h1', h2', h3', h4', h5'⟩
  have hi_ge : iB ≤ i := by by_contra hlt; have := mul_p_step hb (by omega : i < iB); dsimp only [p] at *; omega
  have hi_le : i ≤ iA := by by_contra hgt; have := mul_p_step hb (by omega : iA < i); dsimp only [p] at *; omega
  have hj_ge : jA ≤ j := by by_contra hlt; have := mul_p_step hb (by omega : j < jA); dsimp only [p] at *; omega
  have hj_le : j ≤ jB := by by_contra hgt; have := mul_p_step hb (by omega : jB < j); dsimp only [p] at *; omega
  have hnotboth : ¬ (iB < i ∧ jA < j) := by
    rintro ⟨hlt1, hlt2⟩
    have hs1 := mul_p_step hb hlt1
    have hs2 := mul_p_step hb hlt2
    dsimp only [p] at *
    rcases h5' with h5' | h5' <;> omega
  by_cases heqi : i = iB
  · exact hL (Or.inl ⟨heqi, hj_ge, hj_le⟩)
  · exact hL (Or.inr ⟨by omega, hi_ge, hi_le⟩)

private structure RibData where
  iB : ℕ
  jB : ℕ
  iA : ℕ
  jA : ℕ

private def evalRib (b : ℕ) (r : RibData) (x y : ℕ) : Fin 3 :=
  let p := b + 2
  ribbon (r.iB * p + b + 1) (r.jB * p + b + 1) (r.iA * p + b + 1) (r.jA * p + b + 1) x y

private def inHoleL (r : RibData) (i j : ℕ) : Prop :=
  (i = r.iB ∧ r.jA ≤ j ∧ j ≤ r.jB) ∨ (j = r.jA ∧ r.iB ≤ i ∧ i ≤ r.iA)

private lemma posSum_le_implies_fits {k b : ℕ} (hk : 0 < k) (hb : 0 < b) {z : Fin (2 * k) → ℤ}
    (hall : allowed k z) (hpos : posSum z ≤ (k : ℤ) - 1) :
    fits k b (profile k z) := by
  set p := b + 2
  set D := 4 * k * p + b
  let P : Finset (Fin (2 * k)) := Finset.univ.filter (fun i => z i = 1)
  let N : Finset (Fin (2 * k)) := Finset.univ.filter (fun i => z i = -1)
  have hPcard_eq : (P.card : ℤ) = posSum z := by
    dsimp only [P, posSum]
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    have hle := hall.1 i
    have hcases : z i = -1 ∨ z i = 0 ∨ z i = 1 := by omega
    rcases hcases with h | h | h <;> simp [h]
  have hNcard_eq : N.card = P.card := by
    have hsum : ∑ i : Fin (2 * k), z i = (P.card : ℤ) - (N.card : ℤ) := by
      dsimp only [P, N]
      rw [Finset.card_filter, Finset.card_filter]
      push_cast
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hle := hall.1 i
      have hcases : z i = -1 ∨ z i = 0 ∨ z i = 1 := by omega
      rcases hcases with h | h | h <;> simp [h]
    have := hall.2
    omega
  set m := P.card
  have hm_le : m ≤ k - 1 := by omega
  set off := (k - 1) - m
  let u : Fin m ↪o Fin (2 * k) := P.orderEmbOfFin rfl
  let v : Fin m ↪o Fin (2 * k) := N.orderEmbOfFin hNcard_eq
  have hu_mem : ∀ t : Fin m, z (u t) = 1 := by
    intro t
    have hmem : u t ∈ P := Finset.orderEmbOfFin_mem P rfl t
    exact (Finset.mem_filter.mp hmem).2
  have hv_mem : ∀ t : Fin m, z (v t) = -1 := by
    intro t
    have hmem : v t ∈ N := Finset.orderEmbOfFin_mem N hNcard_eq t
    exact (Finset.mem_filter.mp hmem).2
  have huv_ne : ∀ t1 t2 : Fin m, (u t1).val ≠ (v t2).val := by
    intro t1 t2 heq
    have h1 := hu_mem t1
    have h2 := hv_mem t2
    have : u t1 = v t2 := Fin.ext heq
    rw [this] at h1; omega

  let Idx := Fin off ⊕ (Fin m ⊕ Fin m)
  let rib : Idx → RibData := fun idx =>
    match idx with
    | Sum.inl r => ⟨r.val, 3 * k + r.val, 3 * k + r.val, r.val⟩
    | Sum.inr (Sum.inl t) => ⟨off + t.val, 3 * k + off + t.val, k + (u t).val, k + (u t).val⟩
    | Sum.inr (Sum.inr t) => ⟨k + (v t).val, k + (v t).val, 3 * k + off + t.val, off + t.val⟩
  have hrib_ok : ∀ idx : Idx, (rib idx).iB < (rib idx).iA ∧ (rib idx).jA < (rib idx).jB ∧
      (rib idx).iA < 4 * k - 1 ∧ (rib idx).jB < 4 * k - 1 := by
    intro idx
    rcases idx with r | (t | t) <;> dsimp only [rib]
    · refine ⟨by omega, by omega, by omega, by omega⟩
    · refine ⟨by omega, by omega, by omega, by omega⟩
    · refine ⟨by omega, by omega, by omega, by omega⟩
  have hstep : ∀ a c : ℕ, a < c → a * p + b + 2 < c * p + b := by
    intro a c hlt
    exact mul_p_step hb hlt

  have hpix_sep : ∀ idx1 idx2 : Idx, idx1 ≠ idx2 →
      ∀ x1 y1 x2 y2 : ℕ,
        evalRib b (rib idx1) x1 y1 ≠ 0 → evalRib b (rib idx2) x2 y2 ≠ 0 →
        ¬ ((x1 = x2 ∧ (y1 + 1 = y2 ∨ y2 + 1 = y1 ∨ y1 = y2)) ∨
           (y1 = y2 ∧ (x1 + 1 = x2 ∨ x2 + 1 = x1))) := by

    have hsep_box : ∀ {r1 r2 : RibData} {x1 y1 x2 y2 : ℕ},
        r1.iB < r2.iB → r1.jA < r2.jA →
        evalRib b r1 x1 y1 ≠ 0 → evalRib b r2 x2 y2 ≠ 0 →
        ¬ ((x1 = x2 ∧ (y1 + 1 = y2 ∨ y2 + 1 = y1 ∨ y1 = y2)) ∨
           (y1 = y2 ∧ (x1 + 1 = x2 ∨ x2 + 1 = x1))) := by
      intro r1 r2 x1 y1 x2 y2 hi hj h1 h2
      obtain ⟨_, _, _, _, h1L⟩ := ribbon_supp h1
      obtain ⟨_, _, h2x, h2y, _⟩ := ribbon_supp h2
      have hgx : r1.iB * p + b + 2 < r2.iB * p + b := hstep r1.iB r2.iB hi
      have hgy : r1.jA * p + b + 2 < r2.jA * p + b := hstep r1.jA r2.jA hj
      dsimp only [p] at hgx hgy
      rcases h1L with hx1 | hy1 <;> omega
    have hsep_diag : ∀ {r1 r2 : RibData} {x1 y1 x2 y2 : ℕ},
        r1.iA = r1.jA → r2.iB = r2.jB →
        evalRib b r1 x1 y1 ≠ 0 → evalRib b r2 x2 y2 ≠ 0 →
        ¬ ((x1 = x2 ∧ (y1 + 1 = y2 ∨ y2 + 1 = y1 ∨ y1 = y2)) ∨
           (y1 = y2 ∧ (x1 + 1 = x2 ∨ x2 + 1 = x1))) := by
      intro r1 r2 x1 y1 x2 y2 h1eq h2eq h1 h2
      obtain ⟨h1x, _, _, h1y, _⟩ := ribbon_supp h1
      obtain ⟨_, h2y, h2x, _, _⟩ := ribbon_supp h2
      rw [h1eq] at h1x
      rw [h2eq] at h2x

      omega
    intro idx1 idx2 hne x1 y1 x2 y2 h1 h2
    rcases idx1 with r1 | (t1 | t1) <;> rcases idx2 with r2 | (t2 | t2)
    · have hne' : r1.val ≠ r2.val := fun h => hne (by congr; exact Fin.ext h)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact hsep_box hlt hlt h1 h2
      · intro hadj; exact hsep_box hgt hgt h2 h1 (by omega)
    · exact hsep_box (by dsimp only [rib]; omega) (by dsimp only [rib]; omega) h1 h2
    · exact hsep_box (by dsimp only [rib]; omega) (by dsimp only [rib]; omega) h1 h2
    · intro hadj
      exact hsep_box (by dsimp only [rib]; omega) (by dsimp only [rib]; omega) h2 h1 (by omega)
    · have hne' : t1 ≠ t2 := fun h => hne (by rw [h])
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact hsep_box (by dsimp only [rib]; exact Nat.add_lt_add_left hlt off)
          (by dsimp only [rib]; exact Nat.add_lt_add_left (u.strictMono hlt) k) h1 h2
      · intro hadj
        exact hsep_box (by dsimp only [rib]; exact Nat.add_lt_add_left hgt off)
          (by dsimp only [rib]; exact Nat.add_lt_add_left (u.strictMono hgt) k) h2 h1 (by omega)
    · exact hsep_diag rfl rfl h1 h2
    · intro hadj
      exact hsep_box (by dsimp only [rib]; omega) (by dsimp only [rib]; omega) h2 h1 (by omega)
    · intro hadj
      exact hsep_diag rfl rfl h2 h1 (by omega)
    · have hne' : t1 ≠ t2 := fun h => hne (by rw [h])
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact hsep_box (by dsimp only [rib]; exact Nat.add_lt_add_left (v.strictMono hlt) k)
          (by dsimp only [rib]; exact Nat.add_lt_add_left hlt off) h1 h2
      · intro hadj
        exact hsep_box (by dsimp only [rib]; exact Nat.add_lt_add_left (v.strictMono hgt) k)
          (by dsimp only [rib]; exact Nat.add_lt_add_left hgt off) h2 h1 (by omega)

  have hhole_sep : ∀ idx1 idx2 : Idx, idx1 ≠ idx2 →
      ∀ i j : ℕ, inHoleL (rib idx1) i j → ¬ inHoleL (rib idx2) i j := by
    intro idx1 idx2 hne i j h1 h2
    rcases idx1 with r1 | (t1 | t1) <;> rcases idx2 with r2 | (t2 | t2) <;>
      dsimp only [rib, inHoleL] at h1 h2
    · have hne' : r1.val ≠ r2.val := fun h => hne (by congr; exact Fin.ext h)
      omega
    · omega
    · omega
    · omega
    · have hne' : t1 ≠ t2 := fun h => hne (by rw [h])
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · have hu : (u t1).val < (u t2).val := u.strictMono hlt
        omega
      · have hu : (u t2).val < (u t1).val := u.strictMono hgt
        omega
    · have hu := huv_ne t1 t2
      omega
    · omega
    · have hu := huv_ne t2 t1
      omega
    · have hne' : t1 ≠ t2 := fun h => hne (by rw [h])
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · have hv : (v t1).val < (v t2).val := v.strictMono hlt
        omega
      · have hv : (v t2).val < (v t1).val := v.strictMono hgt
        omega

  let c : ℕ → ℕ → Fin 3 := fun x y => ∑ idx : Idx, evalRib b (rib idx) x y
  let f : ℕ → ℕ → Fin 3 := colorOf c
  refine ⟨f, ?_, ?_, ?_⟩
  ·
    intro x hxD y hyD hxy
    constructor
    · intro hxlt hxy'
      have hdc : c (x + 1) y = c x y ∨ c (x + 1) y = c x y + 1 := by
        by_cases hex : ∃ idx : Idx, evalRib b (rib idx) x y ≠ 0 ∨ evalRib b (rib idx) (x + 1) y ≠ 0
        · rcases hex with ⟨idx0, h0⟩
          have hc1 : c x y = evalRib b (rib idx0) x y := by
            dsimp only [c]
            rw [Finset.sum_eq_single idx0]
            · intro idx _ hne
              by_contra hnz
              rcases h0 with h0a | h0b
              · exact hpix_sep idx0 idx hne.symm x y x y h0a hnz (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩)
              · exact hpix_sep idx0 idx hne.symm (x + 1) y x y h0b hnz (Or.inr ⟨rfl, Or.inr rfl⟩)
            · intro h; exact absurd (Finset.mem_univ idx0) h
          have hc2 : c (x + 1) y = evalRib b (rib idx0) (x + 1) y := by
            dsimp only [c]
            rw [Finset.sum_eq_single idx0]
            · intro idx _ hne
              by_contra hnz
              rcases h0 with h0a | h0b
              · exact hpix_sep idx0 idx hne.symm x y (x + 1) y h0a hnz (Or.inr ⟨rfl, Or.inl rfl⟩)
              · exact hpix_sep idx0 idx hne.symm (x + 1) y (x + 1) y h0b hnz (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩)
            · intro h; exact absurd (Finset.mem_univ idx0) h
          rw [hc1, hc2]
          have hok := hrib_ok idx0
          exact ribbon_step_x hok.1 hok.2.1 hxy'
        · push_neg at hex
          have hc1 : c x y = 0 := Finset.sum_eq_zero (fun idx _ => (hex idx).1)
          have hc2 : c (x + 1) y = 0 := Finset.sum_eq_zero (fun idx _ => (hex idx).2)
          left; rw [hc1, hc2]
      exact ne_colorOf (by omega) hdc
    · intro hylt hxy'
      have hdc : c x (y + 1) = c x y ∨ c x (y + 1) = c x y + 1 := by
        by_cases hex : ∃ idx : Idx, evalRib b (rib idx) x y ≠ 0 ∨ evalRib b (rib idx) x (y + 1) ≠ 0
        · rcases hex with ⟨idx0, h0⟩
          have hc1 : c x y = evalRib b (rib idx0) x y := by
            dsimp only [c]
            rw [Finset.sum_eq_single idx0]
            · intro idx _ hne
              by_contra hnz
              rcases h0 with h0a | h0b
              · exact hpix_sep idx0 idx hne.symm x y x y h0a hnz (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩)
              · exact hpix_sep idx0 idx hne.symm x (y + 1) x y h0b hnz (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)
            · intro h; exact absurd (Finset.mem_univ idx0) h
          have hc2 : c x (y + 1) = evalRib b (rib idx0) x (y + 1) := by
            dsimp only [c]
            rw [Finset.sum_eq_single idx0]
            · intro idx _ hne
              by_contra hnz
              rcases h0 with h0a | h0b
              · exact hpix_sep idx0 idx hne.symm x y x (y + 1) h0a hnz (Or.inl ⟨rfl, Or.inl rfl⟩)
              · exact hpix_sep idx0 idx hne.symm x (y + 1) x (y + 1) h0b hnz (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩)
            · intro h; exact absurd (Finset.mem_univ idx0) h
          rw [hc1, hc2]
          have hok := hrib_ok idx0
          exact ribbon_step_y hok.1 hok.2.1 hxy'
        · push_neg at hex
          have hc1 : c x y = 0 := Finset.sum_eq_zero (fun idx _ => (hex idx).1)
          have hc2 : c x (y + 1) = 0 := Finset.sum_eq_zero (fun idx _ => (hex idx).2)
          left; rw [hc1, hc2]
      exact ne_colorOf (by omega) hdc
  ·
    intro x hxD y hyD hbd
    have hc0 : c x y = 0 := by
      apply Finset.sum_eq_zero; intro idx _
      have hok := hrib_ok idx
      apply ribbon_eq_zero_of_out
      rintro ⟨h1, h2, h3, h4, _⟩
      have hA_lt : (rib idx).iA * p + b + 1 < D := by
        have h1' : (rib idx).iA * p + p ≤ 4 * k * p := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right p (by omega)
        dsimp only [D, p] at *; omega
      have hB_lt : (rib idx).jB * p + b + 1 < D := by
        have h1' : (rib idx).jB * p + p ≤ 4 * k * p := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right p (by omega)
        dsimp only [D, p] at *; omega
      dsimp only [D, p] at hA_lt hB_lt h1 h2 h3 h4
      rcases hbd with rfl | rfl | rfl | rfl <;> omega
    dsimp only [f, colorOf]
    rw [hc0, add_zero]
    simp
  ·
    intro h
    set i := h.1.val
    set j := h.2.val
    have haround_sum : around f (i * p + b) (j * p + b) =
        ∑ idx : Idx, if i = (rib idx).iA ∧ j = (rib idx).jA then (6 : ℤ)
          else if i = (rib idx).iB ∧ j = (rib idx).jB then -6 else 0 := by
      by_cases hex : ∃ idx : Idx, inHoleL (rib idx) i j
      · rcases hex with ⟨idx0, hL0⟩
        have heq_f : ∀ dx ≤ 2, ∀ dy ≤ 2,
            f (i * p + b + dx) (j * p + b + dy) =
            colorOf (evalRib b (rib idx0)) (i * p + b + dx) (j * p + b + dy) := by
          intro dx hdx dy hdy
          dsimp only [f, colorOf, c]
          congr 1
          rw [Finset.sum_eq_single idx0]
          · intro idx _ hne
            exact ribbon_zero_outside_holeL hb (hhole_sep idx0 idx hne.symm i j hL0) hdx hdy
          · intro hmem; exact absurd (Finset.mem_univ idx0) hmem
        rw [around_eq_of_eq heq_f]
        have hok := hrib_ok idx0
        unfold evalRib; dsimp only [p]
        rw [ribbon_around hb hok.1 hok.2.1 i j]
        rw [Finset.sum_eq_single idx0]
        · intro idx _ hne
          have hnotL := hhole_sep idx0 idx hne.symm i j hL0
          have hok' := hrib_ok idx
          have hnotA : ¬ (i = (rib idx).iA ∧ j = (rib idx).jA) := by
            rintro ⟨hiA, hjA⟩
            exact hnotL (Or.inr ⟨hjA, by omega, by omega⟩)
          have hnotB : ¬ (i = (rib idx).iB ∧ j = (rib idx).jB) := by
            rintro ⟨hiB, hjB⟩
            exact hnotL (Or.inl ⟨hiB, by omega, by omega⟩)
          rw [if_neg hnotA, if_neg hnotB]
        · intro hmem; exact absurd (Finset.mem_univ idx0) hmem
      · push_neg at hex
        have heq_f : ∀ dx ≤ 2, ∀ dy ≤ 2,
            f (i * p + b + dx) (j * p + b + dy) =
            colorOf (fun _ _ => 0) (i * p + b + dx) (j * p + b + dy) := by
          intro dx hdx dy hdy
          dsimp only [f, colorOf, c]
          congr 1
          apply Finset.sum_eq_zero; intro idx _
          exact ribbon_zero_outside_holeL hb (hex idx) hdx hdy
        rw [around_eq_of_eq heq_f, around_zero]
        symm
        apply Finset.sum_eq_zero; intro idx _
        have hnotL := hex idx
        have hok' := hrib_ok idx
        have hnotA : ¬ (i = (rib idx).iA ∧ j = (rib idx).jA) := by
          rintro ⟨hiA, hjA⟩
          exact hnotL (Or.inr ⟨hjA, by omega, by omega⟩)
        have hnotB : ¬ (i = (rib idx).iB ∧ j = (rib idx).jB) := by
          rintro ⟨hiB, hjB⟩
          exact hnotL (Or.inl ⟨hiB, by omega, by omega⟩)
        rw [if_neg hnotA, if_neg hnotB]
    rw [haround_sum]

    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    dsimp only [rib, profile]
    by_cases hTL : i < k - 1 ∧ j = 3 * k + i
    · rw [if_pos hTL]

      have hG2 : (∑ t : Fin m,
          if i = 3 * k + off + t.val ∧ j = off + t.val then (6 : ℤ)
          else if i = k + (v t).val ∧ j = k + (v t).val then -6 else 0) = 0 := by
        apply Finset.sum_eq_zero; intro t _
        rw [if_neg (by omega), if_neg (by omega)]
      by_cases hioff : i < off
      · have hG3 : (∑ r : Fin off,
            if i = 3 * k + r.val ∧ j = r.val then (6 : ℤ)
            else if i = r.val ∧ j = 3 * k + r.val then -6 else 0) = -6 := by
          rw [Finset.sum_eq_single (⟨i, hioff⟩ : Fin off)]
          · rw [if_neg (by omega), if_pos ⟨rfl, hTL.2⟩]
          · intro r _ hne
            have hne' : r.val ≠ i := fun heq => hne (Fin.ext heq)
            rw [if_neg (by omega), if_neg (by omega)]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        have hG1 : (∑ t : Fin m,
            if i = k + (u t).val ∧ j = k + (u t).val then (6 : ℤ)
            else if i = off + t.val ∧ j = 3 * k + off + t.val then -6 else 0) = 0 := by
          apply Finset.sum_eq_zero; intro t _
          rw [if_neg (by omega), if_neg (by omega)]
        rw [hG3, hG1, hG2]; ring
      · have ht_lt : i - off < m := by omega
        have hG3 : (∑ r : Fin off,
            if i = 3 * k + r.val ∧ j = r.val then (6 : ℤ)
            else if i = r.val ∧ j = 3 * k + r.val then -6 else 0) = 0 := by
          apply Finset.sum_eq_zero; intro r _
          rw [if_neg (by omega), if_neg (by omega)]
        have hG1 : (∑ t : Fin m,
            if i = k + (u t).val ∧ j = k + (u t).val then (6 : ℤ)
            else if i = off + t.val ∧ j = 3 * k + off + t.val then -6 else 0) = -6 := by
          rw [Finset.sum_eq_single (⟨i - off, ht_lt⟩ : Fin m)]
          · simp only []; rw [if_neg (by omega), if_pos (by omega)]
          · intro t _ hne
            have hne' : t.val ≠ i - off := fun heq => hne (Fin.ext heq)
            rw [if_neg (by omega), if_neg (by omega)]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hG3, hG1, hG2]; ring
    · rw [if_neg hTL]
      by_cases hBR : j < k - 1 ∧ i = 3 * k + j
      · rw [if_pos hBR]
        have hG1 : (∑ t : Fin m,
            if i = k + (u t).val ∧ j = k + (u t).val then (6 : ℤ)
            else if i = off + t.val ∧ j = 3 * k + off + t.val then -6 else 0) = 0 := by
          apply Finset.sum_eq_zero; intro t _
          rw [if_neg (by omega), if_neg (by omega)]
        by_cases hjoff : j < off
        · have hG3 : (∑ r : Fin off,
              if i = 3 * k + r.val ∧ j = r.val then (6 : ℤ)
              else if i = r.val ∧ j = 3 * k + r.val then -6 else 0) = 6 := by
            rw [Finset.sum_eq_single (⟨j, hjoff⟩ : Fin off)]
            · rw [if_pos ⟨hBR.2, rfl⟩]
            · intro r _ hne
              have hne' : r.val ≠ j := fun heq => hne (Fin.ext heq)
              rw [if_neg (by omega), if_neg (by omega)]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          have hG2 : (∑ t : Fin m,
              if i = 3 * k + off + t.val ∧ j = off + t.val then (6 : ℤ)
              else if i = k + (v t).val ∧ j = k + (v t).val then -6 else 0) = 0 := by
            apply Finset.sum_eq_zero; intro t _
            rw [if_neg (by omega), if_neg (by omega)]
          rw [hG3, hG1, hG2]; ring
        · have ht_lt : j - off < m := by omega
          have hG3 : (∑ r : Fin off,
              if i = 3 * k + r.val ∧ j = r.val then (6 : ℤ)
              else if i = r.val ∧ j = 3 * k + r.val then -6 else 0) = 0 := by
            apply Finset.sum_eq_zero; intro r _
            rw [if_neg (by omega), if_neg (by omega)]
          have hG2 : (∑ t : Fin m,
              if i = 3 * k + off + t.val ∧ j = off + t.val then (6 : ℤ)
              else if i = k + (v t).val ∧ j = k + (v t).val then -6 else 0) = 6 := by
            rw [Finset.sum_eq_single (⟨j - off, ht_lt⟩ : Fin m)]
            · simp only []; rw [if_pos (by omega)]
            · intro t _ hne
              have hne' : t.val ≠ j - off := fun heq => hne (Fin.ext heq)
              rw [if_neg (by omega), if_neg (by omega)]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          rw [hG3, hG1, hG2]; ring
      · rw [if_neg hBR]
        have hG3 : (∑ r : Fin off,
            if i = 3 * k + r.val ∧ j = r.val then (6 : ℤ)
            else if i = r.val ∧ j = 3 * k + r.val then -6 else 0) = 0 := by
          apply Finset.sum_eq_zero; intro r _
          rw [if_neg (by omega), if_neg (by omega)]
        by_cases hdiag : i = j
        · rw [if_pos hdiag]
          by_cases hrange : k ≤ i ∧ i < 3 * k
          · let r0 : Fin (2 * k) := ⟨i - k, by omega⟩
            have hsum_z : (∑ idx : Fin (2 * k), if i = k + idx.val then z idx else 0) = z r0 := by
              rw [Finset.sum_eq_single r0]
              · rw [if_pos (by dsimp only [r0]; omega)]
              · intro idx _ hne
                rw [if_neg (by intro heq; apply hne; exact Fin.ext (by dsimp only [r0]; omega))]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            rw [hsum_z]
            have hcases : z r0 = -1 ∨ z r0 = 0 ∨ z r0 = 1 := by have := hall.1 r0; omega
            rcases hcases with hneg | hzero | hpos1
            ·
              have hr0N : r0 ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneg⟩
              have hexv : ∃ t0 : Fin m, v t0 = r0 := by
                have hrange_v := Finset.range_orderEmbOfFin N hNcard_eq
                have : r0 ∈ Set.range v := by rw [hrange_v]; exact hr0N
                exact this
              rcases hexv with ⟨t0, ht0⟩
              have hG1 : (∑ t : Fin m,
                  if i = k + (u t).val ∧ j = k + (u t).val then (6 : ℤ)
                  else if i = off + t.val ∧ j = 3 * k + off + t.val then -6 else 0) = 0 := by
                apply Finset.sum_eq_zero; intro t _
                have hne_u : i ≠ k + (u t).val := by
                  intro heq
                  have : (u t).val = (v t0).val := by rw [ht0]; dsimp only [r0]; omega
                  exact huv_ne t t0 this
                rw [if_neg (by omega), if_neg (by omega)]
              have hG2 : (∑ t : Fin m,
                  if i = 3 * k + off + t.val ∧ j = off + t.val then (6 : ℤ)
                  else if i = k + (v t).val ∧ j = k + (v t).val then -6 else 0) = -6 := by
                rw [Finset.sum_eq_single t0]
                · rw [if_neg (by omega), if_pos (by rw [ht0]; dsimp only [r0]; omega)]
                · intro t _ hne
                  have hne_v : (v t).val ≠ (v t0).val := fun heq => hne (v.injective (Fin.ext heq))
                  rw [if_neg (by omega), if_neg (by rw [ht0] at hne_v; dsimp only [r0] at hne_v; omega)]
                · intro hmem; exact absurd (Finset.mem_univ _) hmem
              rw [hG3, hG1, hG2, hneg]; ring
            ·
              have hG1 : (∑ t : Fin m,
                  if i = k + (u t).val ∧ j = k + (u t).val then (6 : ℤ)
                  else if i = off + t.val ∧ j = 3 * k + off + t.val then -6 else 0) = 0 := by
                apply Finset.sum_eq_zero; intro t _
                have hne_u : i ≠ k + (u t).val := by
                  intro heq
                  have hEq : u t = r0 := Fin.ext (by dsimp only [r0]; omega)
                  have := hu_mem t; rw [hEq, hzero] at this; omega
                rw [if_neg (by omega), if_neg (by omega)]
              have hG2 : (∑ t : Fin m,
                  if i = 3 * k + off + t.val ∧ j = off + t.val then (6 : ℤ)
                  else if i = k + (v t).val ∧ j = k + (v t).val then -6 else 0) = 0 := by
                apply Finset.sum_eq_zero; intro t _
                have hne_v : i ≠ k + (v t).val := by
                  intro heq
                  have hEq : v t = r0 := Fin.ext (by dsimp only [r0]; omega)
                  have := hv_mem t; rw [hEq, hzero] at this; omega
                rw [if_neg (by omega), if_neg (by omega)]
              rw [hG3, hG1, hG2, hzero]; ring
            ·
              have hr0P : r0 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos1⟩
              have hexu : ∃ t0 : Fin m, u t0 = r0 := by
                have hrange_u := Finset.range_orderEmbOfFin P rfl
                have : r0 ∈ Set.range u := by rw [hrange_u]; exact hr0P
                exact this
              rcases hexu with ⟨t0, ht0⟩
              have hG1 : (∑ t : Fin m,
                  if i = k + (u t).val ∧ j = k + (u t).val then (6 : ℤ)
                  else if i = off + t.val ∧ j = 3 * k + off + t.val then -6 else 0) = 6 := by
                rw [Finset.sum_eq_single t0]
                · rw [if_pos (by rw [ht0]; dsimp only [r0]; omega)]
                · intro t _ hne
                  have hne_u : (u t).val ≠ (u t0).val := fun heq => hne (u.injective (Fin.ext heq))
                  rw [if_neg (by rw [ht0] at hne_u; dsimp only [r0] at hne_u; omega), if_neg (by omega)]
                · intro hmem; exact absurd (Finset.mem_univ _) hmem
              have hG2 : (∑ t : Fin m,
                  if i = 3 * k + off + t.val ∧ j = off + t.val then (6 : ℤ)
                  else if i = k + (v t).val ∧ j = k + (v t).val then -6 else 0) = 0 := by
                apply Finset.sum_eq_zero; intro t _
                have hne_v : i ≠ k + (v t).val := by
                  intro heq
                  have : (u t0).val = (v t).val := by rw [ht0]; dsimp only [r0]; omega
                  exact huv_ne t0 t this
                rw [if_neg (by omega), if_neg (by omega)]
              rw [hG3, hG1, hG2, hpos1]; ring
          ·
            have hsum_z : (∑ idx : Fin (2 * k), if i = k + idx.val then z idx else 0) = 0 := by
              apply Finset.sum_eq_zero; intro idx _
              rw [if_neg (by omega)]
            have hG1 : (∑ t : Fin m,
                if i = k + (u t).val ∧ j = k + (u t).val then (6 : ℤ)
                else if i = off + t.val ∧ j = 3 * k + off + t.val then -6 else 0) = 0 := by
              apply Finset.sum_eq_zero; intro t _
              rw [if_neg (by omega), if_neg (by omega)]
            have hG2 : (∑ t : Fin m,
                if i = 3 * k + off + t.val ∧ j = off + t.val then (6 : ℤ)
                else if i = k + (v t).val ∧ j = k + (v t).val then -6 else 0) = 0 := by
              apply Finset.sum_eq_zero; intro t _
              rw [if_neg (by omega), if_neg (by omega)]
            rw [hG3, hG1, hG2, hsum_z]; ring
        ·
          rw [if_neg hdiag]
          have hG1 : (∑ t : Fin m,
              if i = k + (u t).val ∧ j = k + (u t).val then (6 : ℤ)
              else if i = off + t.val ∧ j = 3 * k + off + t.val then -6 else 0) = 0 := by
            apply Finset.sum_eq_zero; intro t _
            rw [if_neg (by omega), if_neg (by omega)]
          have hG2 : (∑ t : Fin m,
              if i = 3 * k + off + t.val ∧ j = off + t.val then (6 : ℤ)
              else if i = k + (v t).val ∧ j = k + (v t).val then -6 else 0) = 0 := by
            apply Finset.sum_eq_zero; intro t _
            rw [if_neg (by omega), if_neg (by omega)]
          rw [hG3, hG1, hG2]; ring

private lemma fits_iff_posSum {k b : ℕ} (hk : 0 < k) (hb : 0 < b) {z : Fin (2 * k) → ℤ}
    (hall : allowed k z) :
    fits k b (profile k z) ↔ posSum z ≤ (k : ℤ) - 1 :=
  ⟨fits_implies_posSum_le hk hall, posSum_le_implies_fits hk hb hall⟩

private lemma farkas_fm : ∀ (d r : ℕ) (A : Fin r → Fin d → ℝ) (c : Fin r → ℝ),
    (¬ ∃ y : Fin d → ℝ, ∀ t : Fin r, (∑ j : Fin d, A t j * y j) + c t ≤ 0) →
    ∃ lam : Fin r → ℝ, (∀ t, 0 ≤ lam t) ∧ (∑ t, lam t = 1) ∧
      (∀ j : Fin d, ∑ t, lam t * A t j = 0) ∧ (0 < ∑ t, lam t * c t) := by
  intro d
  induction d with
  | zero =>
    intro r A c hno
    have hex : ∃ t0 : Fin r, 0 < c t0 := by
      by_contra hall
      push_neg at hall
      apply hno
      refine ⟨fun j => j.elim0, fun t => ?_⟩
      simpa using hall t
    rcases hex with ⟨t0, ht0⟩
    refine ⟨fun t => if t = t0 then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro t; dsimp only; split_ifs <;> linarith
    · simp
    · intro j; exact j.elim0
    · simpa using ht0
  | succ d ih =>
    intro r A c hno
    let a : Fin r → ℝ := fun t => A t (Fin.last d)
    let Z : Finset (Fin r) := Finset.univ.filter (fun t => a t = 0)
    let P : Finset (Fin r) := Finset.univ.filter (fun t => 0 < a t)
    let N : Finset (Fin r) := Finset.univ.filter (fun t => a t < 0)
    let I := {t // t ∈ Z} ⊕ ({p // p ∈ P} × {n // n ∈ N})
    let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
    let A' : Fin (Fintype.card I) → Fin d → ℝ := fun idx j =>
      match e.symm idx with
      | Sum.inl t => A t.val j.castSucc
      | Sum.inr (p, n) => (-a n.val) * A p.val j.castSucc + a p.val * A n.val j.castSucc
    let c' : Fin (Fintype.card I) → ℝ := fun idx =>
      match e.symm idx with
      | Sum.inl t => c t.val
      | Sum.inr (p, n) => (-a n.val) * c p.val + a p.val * c n.val
    have hno' : ¬ ∃ y' : Fin d → ℝ, ∀ idx, (∑ j : Fin d, A' idx j * y' j) + c' idx ≤ 0 := by
      rintro ⟨y', hy'⟩
      let L : Fin r → ℝ := fun t => (∑ j : Fin d, A t j.castSucc * y' j) + c t
      have hZ : ∀ t ∈ Z, L t ≤ 0 := by
        intro t ht
        have := hy' (e (Sum.inl ⟨t, ht⟩))
        simpa [A', c', L] using this
      have hPN : ∀ p ∈ P, ∀ n ∈ N, (-a n) * L p + a p * L n ≤ 0 := by
        intro p hp n hn
        have h1 := hy' (e (Sum.inr (⟨p, hp⟩, ⟨n, hn⟩)))
        simp only [A', c', Equiv.symm_apply_apply] at h1
        have hcalc : (∑ j : Fin d, ((-a n) * A p j.castSucc + a p * A n j.castSucc) * y' j) +
            ((-a n) * c p + a p * c n) = (-a n) * L p + a p * L n := by
          dsimp only [L]
          rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
          have : (∑ j : Fin d, ((-a n) * A p j.castSucc + a p * A n j.castSucc) * y' j) =
              (∑ j : Fin d, (-a n) * (A p j.castSucc * y' j)) +
              (∑ j : Fin d, a p * (A n j.castSucc * y' j)) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro j _; ring
          linarith
        linarith

      have hex_yd : ∃ yd : ℝ, (∀ p ∈ P, L p + a p * yd ≤ 0) ∧ (∀ n ∈ N, L n + a n * yd ≤ 0) := by
        by_cases hPne : P.Nonempty
        · obtain ⟨p0, hp0, hp0min⟩ := P.exists_min_image (fun p => -L p / a p) hPne
          refine ⟨-L p0 / a p0, ?_, ?_⟩
          · intro p hp
            have hap : 0 < a p := (Finset.mem_filter.mp hp).2
            have hle : -L p0 / a p0 ≤ -L p / a p := hp0min p hp
            have hmul : a p * (-L p0 / a p0) ≤ a p * (-L p / a p) :=
              mul_le_mul_of_nonneg_left hle (le_of_lt hap)
            have hsimp : a p * (-L p / a p) = -L p := mul_div_cancel₀ _ (ne_of_gt hap)
            linarith
          · intro n hn
            have han : a n < 0 := (Finset.mem_filter.mp hn).2
            have hap0 : 0 < a p0 := (Finset.mem_filter.mp hp0).2
            have hcomb := hPN p0 hp0 n hn
            have hmul : a p0 * (L n + a n * (-L p0 / a p0)) = (-a n) * L p0 + a p0 * L n := by
              field_simp [ne_of_gt hap0]; ring
            nlinarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hPne
          by_cases hNne : N.Nonempty
          · obtain ⟨n0, hn0, hn0max⟩ := N.exists_max_image (fun n => -L n / a n) hNne
            refine ⟨-L n0 / a n0, fun p hp => by simp [hPne] at hp, ?_⟩
            intro n hn
            have han : a n < 0 := (Finset.mem_filter.mp hn).2
            have hle : -L n / a n ≤ -L n0 / a n0 := hn0max n hn
            have hmul : a n * (-L n0 / a n0) ≤ a n * (-L n / a n) :=
              mul_le_mul_of_nonpos_left hle (le_of_lt han)
            have hsimp : a n * (-L n / a n) = -L n := mul_div_cancel₀ _ (ne_of_lt han)
            linarith
          · rw [Finset.not_nonempty_iff_eq_empty] at hNne
            exact ⟨0, fun p hp => by simp [hPne] at hp, fun n hn => by simp [hNne] at hn⟩
      rcases hex_yd with ⟨yd, hPd, hNd⟩
      apply hno
      refine ⟨Fin.snoc y' yd, fun t => ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have hsplit : (∑ j : Fin d, A t j.castSucc * y' j) + A t (Fin.last d) * yd + c t =
          L t + a t * yd := by dsimp only [L, a]; ring
      rw [hsplit]
      rcases lt_trichotomy (a t) 0 with hlt | heq | hgt
      · exact hNd t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      · rw [heq, zero_mul, add_zero]
        exact hZ t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
      · exact hPd t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
    obtain ⟨mu, hmu_nn, _, hmu_A, hmu_c⟩ := ih (Fintype.card I) A' c' hno'
    let muZ : {t // t ∈ Z} → ℝ := fun t => mu (e (Sum.inl t))
    let muPN : {p // p ∈ P} × {n // n ∈ N} → ℝ := fun pn => mu (e (Sum.inr pn))
    let lam0 : Fin r → ℝ := fun t =>
      (if ht : t ∈ Z then muZ ⟨t, ht⟩ else 0) +
      (if hp : t ∈ P then ∑ n : {n // n ∈ N}, muPN (⟨t, hp⟩, n) * (-a n.val) else 0) +
      (if hn : t ∈ N then ∑ p : {p // p ∈ P}, muPN (p, ⟨t, hn⟩) * a p.val else 0)
    have hlam0_nn : ∀ t, 0 ≤ lam0 t := by
      intro t
      dsimp only [lam0]
      have h1 : 0 ≤ (if ht : t ∈ Z then muZ ⟨t, ht⟩ else 0) := by
        split_ifs
        · exact hmu_nn _
        · exact le_refl 0
      have h2 : 0 ≤ (if hp : t ∈ P then ∑ n : {n // n ∈ N}, muPN (⟨t, hp⟩, n) * (-a n.val) else 0) := by
        split_ifs
        · apply Finset.sum_nonneg; intro n _
          have han : a n.val < 0 := (Finset.mem_filter.mp n.property).2
          exact mul_nonneg (hmu_nn _) (by linarith)
        · exact le_refl 0
      have h3 : 0 ≤ (if hn : t ∈ N then ∑ p : {p // p ∈ P}, muPN (p, ⟨t, hn⟩) * a p.val else 0) := by
        split_ifs
        · apply Finset.sum_nonneg; intro p _
          have hap : 0 < a p.val := (Finset.mem_filter.mp p.property).2
          exact mul_nonneg (hmu_nn _) (le_of_lt hap)
        · exact le_refl 0
      linarith
    have hlin : ∀ (v : Fin r → ℝ),
        (∑ t : Fin r, lam0 t * v t) =
          (∑ t : {t // t ∈ Z}, muZ t * v t.val) +
          (∑ pn : {p // p ∈ P} × {n // n ∈ N},
            muPN pn * ((-a pn.2.val) * v pn.1.val + a pn.1.val * v pn.2.val)) := by
      intro v
      dsimp only [lam0]
      simp_rw [add_mul, Finset.sum_add_distrib]
      have s1' : (∑ t : Fin r, (if ht : t ∈ Z then muZ ⟨t, ht⟩ else 0) * v t) =
          ∑ t : {t // t ∈ Z}, muZ t * v t.val := by
        have hstep : (∑ t : Fin r, (if ht : t ∈ Z then muZ ⟨t, ht⟩ else 0) * v t) =
            ∑ t ∈ Z, if ht : t ∈ Z then muZ ⟨t, ht⟩ * v t else 0 := by
          trans (∑ t : Fin r, if ht : t ∈ Z then muZ ⟨t, ht⟩ * v t else 0)
          · apply Finset.sum_congr rfl; intro t _; split_ifs <;> ring
          · symm; apply Finset.sum_subset (Finset.subset_univ Z)
            intro t _ hnt; rw [dif_neg hnt]
        rw [hstep, ← Finset.sum_attach Z, ← Finset.univ_eq_attach]
        apply Finset.sum_congr rfl; intro t _; rw [dif_pos t.property]
      have s2' : (∑ t : Fin r, (if hp : t ∈ P then ∑ n : {n // n ∈ N}, muPN (⟨t, hp⟩, n) * (-a n.val) else 0) * v t) =
          ∑ p : {p // p ∈ P}, ∑ n : {n // n ∈ N}, muPN (p, n) * ((-a n.val) * v p.val) := by
        have hstep : (∑ t : Fin r, (if hp : t ∈ P then ∑ n : {n // n ∈ N}, muPN (⟨t, hp⟩, n) * (-a n.val) else 0) * v t) =
            ∑ t ∈ P, if hp : t ∈ P then (∑ n : {n // n ∈ N}, muPN (⟨t, hp⟩, n) * (-a n.val)) * v t else 0 := by
          trans (∑ t : Fin r, if hp : t ∈ P then (∑ n : {n // n ∈ N}, muPN (⟨t, hp⟩, n) * (-a n.val)) * v t else 0)
          · apply Finset.sum_congr rfl; intro t _; split_ifs <;> ring
          · symm; apply Finset.sum_subset (Finset.subset_univ P)
            intro t _ hnt; rw [dif_neg hnt]
        rw [hstep, ← Finset.sum_attach P, ← Finset.univ_eq_attach]
        apply Finset.sum_congr rfl; intro p _
        rw [dif_pos p.property, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro n _; ring
      have s3'' : (∑ t : Fin r, (if hn : t ∈ N then ∑ p : {p // p ∈ P}, muPN (p, ⟨t, hn⟩) * a p.val else 0) * v t) =
          ∑ p : {p // p ∈ P}, ∑ n : {n // n ∈ N}, muPN (p, n) * (a p.val * v n.val) := by
        have hstep : (∑ t : Fin r, (if hn : t ∈ N then ∑ p : {p // p ∈ P}, muPN (p, ⟨t, hn⟩) * a p.val else 0) * v t) =
            ∑ t ∈ N, if hn : t ∈ N then (∑ p : {p // p ∈ P}, muPN (p, ⟨t, hn⟩) * a p.val) * v t else 0 := by
          trans (∑ t : Fin r, if hn : t ∈ N then (∑ p : {p // p ∈ P}, muPN (p, ⟨t, hn⟩) * a p.val) * v t else 0)
          · apply Finset.sum_congr rfl; intro t _; split_ifs <;> ring
          · symm; apply Finset.sum_subset (Finset.subset_univ N)
            intro t _ hnt; rw [dif_neg hnt]
        rw [hstep, ← Finset.sum_attach N, ← Finset.univ_eq_attach]
        have h1 : (∑ n : {n // n ∈ N}, if hn : n.val ∈ N then (∑ p : {p // p ∈ P}, muPN (p, ⟨n.val, hn⟩) * a p.val) * v n.val else 0) =
            ∑ n : {n // n ∈ N}, ∑ p : {p // p ∈ P}, muPN (p, n) * (a p.val * v n.val) := by
          apply Finset.sum_congr rfl; intro n _
          rw [dif_pos n.property, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro p _; ring
        rw [h1, Finset.sum_comm]
      rw [s1', s2', s3'', Fintype.sum_prod_type]
      have hmerge : (∑ p : {p // p ∈ P}, ∑ n : {n // n ∈ N}, muPN (p, n) * ((-a n.val) * v p.val)) +
          (∑ p : {p // p ∈ P}, ∑ n : {n // n ∈ N}, muPN (p, n) * (a p.val * v n.val)) =
          ∑ p : {p // p ∈ P}, ∑ n : {n // n ∈ N},
            muPN (p, n) * ((-a n.val) * v p.val + a p.val * v n.val) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro p _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro n _; ring
      linarith
    have hlam0_A : ∀ j : Fin (d + 1), ∑ t, lam0 t * A t j = 0 := by
      intro j
      refine Fin.lastCases ?_ ?_ j
      ·
        rw [hlin (fun t => A t (Fin.last d))]
        have h1 : (∑ t : {t // t ∈ Z}, muZ t * A t.val (Fin.last d)) = 0 := by
          apply Finset.sum_eq_zero; intro t _
          have haz : A t.val (Fin.last d) = 0 := (Finset.mem_filter.mp t.property).2
          rw [haz, mul_zero]
        have h2 : (∑ pn : {p // p ∈ P} × {n // n ∈ N},
            muPN pn * ((-a pn.2.val) * A pn.1.val (Fin.last d) + a pn.1.val * A pn.2.val (Fin.last d))) = 0 := by
          apply Finset.sum_eq_zero; intro pn _
          dsimp only [a]; ring
        rw [h1, h2, add_zero]
      ·
        intro j0
        rw [hlin (fun t => A t j0.castSucc)]
        have hsum_e := hmu_A j0
        rw [← e.sum_comp (fun idx => mu idx * A' idx j0), Fintype.sum_sum_type] at hsum_e
        simpa [muZ, muPN, A'] using hsum_e
    have hlam0_c : 0 < ∑ t, lam0 t * c t := by
      rw [hlin c]
      have hsum_e := hmu_c
      rw [← e.sum_comp (fun idx => mu idx * c' idx), Fintype.sum_sum_type] at hsum_e
      simpa [muZ, muPN, c'] using hsum_e
    have hS_pos : 0 < ∑ t, lam0 t := by
      by_contra hle
      push_neg at hle
      have hzero : ∑ t, lam0 t = 0 := le_antisymm hle (Finset.sum_nonneg (fun t _ => hlam0_nn t))
      have hall0 : ∀ t ∈ (Finset.univ : Finset (Fin r)), lam0 t = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => hlam0_nn t)).mp hzero
      have hcz : ∑ t, lam0 t * c t = 0 := by
        apply Finset.sum_eq_zero; intro t _; rw [hall0 t (Finset.mem_univ t), zero_mul]
      linarith
    set S := ∑ t, lam0 t
    refine ⟨fun t => lam0 t / S, ?_, ?_, ?_, ?_⟩
    · intro t; exact div_nonneg (hlam0_nn t) (le_of_lt hS_pos)
    · rw [← Finset.sum_div]; exact div_self (ne_of_gt hS_pos)
    · intro j
      have : (∑ t, lam0 t / S * A t j) = (∑ t, lam0 t * A t j) / S := by
        rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro t _; ring
      rw [this, hlam0_A j, zero_div]
    · have : (∑ t, lam0 t / S * c t) = (∑ t, lam0 t * c t) / S := by
        rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro t _; ring
      rw [this]
      exact div_pos hlam0_c hS_pos

private lemma exists_nontrivial_relation : ∀ (m : ℕ) {α : Type*} [DecidableEq α]
    (S : Finset α) (v : α → Fin m → ℝ), m < S.card →
    ∃ mu : α → ℝ, (∀ t, t ∉ S → mu t = 0) ∧ (∃ t ∈ S, mu t ≠ 0) ∧
      (∀ j : Fin m, ∑ t ∈ S, mu t * v t j = 0) := by
  intro m
  induction m with
  | zero =>
    intro α _ S v hcard
    obtain ⟨t0, ht0⟩ := Finset.card_pos.mp hcard
    refine ⟨fun t => if t = t0 then 1 else 0, ?_, ⟨t0, ht0, by simp⟩, fun j => j.elim0⟩
    intro t ht; dsimp only; rw [if_neg (by intro heq; subst heq; exact ht ht0)]
  | succ m ih =>
    intro α _ S v hcard
    by_cases hall0 : ∀ t ∈ S, v t (Fin.last m) = 0
    · obtain ⟨mu, hsupp, hnz, hrel⟩ := ih S (fun t j => v t j.castSucc) (by omega)
      refine ⟨mu, hsupp, hnz, ?_⟩
      intro j
      refine Fin.lastCases ?_ ?_ j
      · apply Finset.sum_eq_zero; intro t ht; rw [hall0 t ht, mul_zero]
      · exact hrel
    · push_neg at hall0
      obtain ⟨t0, ht0, hv0⟩ := hall0
      let S' := S.erase t0
      have hcard' : m < S'.card := by
        have hcs : S'.card = S.card - 1 := Finset.card_erase_of_mem ht0
        omega
      let w : α → Fin m → ℝ := fun t j =>
        v t j.castSucc - (v t (Fin.last m) / v t0 (Fin.last m)) * v t0 j.castSucc
      obtain ⟨mu', hsupp', ⟨t1, ht1, hmu1⟩, hrel'⟩ := ih S' w hcard'
      let c0 : ℝ := -(∑ s ∈ S', mu' s * v s (Fin.last m)) / v t0 (Fin.last m)
      let mu : α → ℝ := fun t => if t = t0 then c0 else mu' t
      refine ⟨mu, ?_, ?_, ?_⟩
      · intro t ht
        have hne : t ≠ t0 := fun heq => ht (heq ▸ ht0)
        have ht' : t ∉ S' := fun hm => ht (Finset.mem_of_mem_erase hm)
        dsimp only [mu]; rw [if_neg hne]; exact hsupp' t ht'
      · refine ⟨t1, Finset.mem_of_mem_erase ht1, ?_⟩
        have hne : t1 ≠ t0 := (Finset.mem_erase.mp ht1).1
        dsimp only [mu]; rw [if_neg hne]; exact hmu1
      · intro j
        rw [← Finset.add_sum_erase S _ ht0]
        have hrest : (∑ t ∈ S', mu t * v t j) = ∑ t ∈ S', mu' t * v t j := by
          apply Finset.sum_congr rfl; intro t ht
          have hne : t ≠ t0 := (Finset.mem_erase.mp ht).1
          dsimp only [mu]; rw [if_neg hne]
        rw [hrest]
        have h0 : mu t0 = c0 := if_pos rfl
        rw [h0]
        refine Fin.lastCases ?_ ?_ j
        · dsimp only [c0]
          rw [div_mul_cancel₀ _ hv0]; ring
        · intro j0
          have hrel0 := hrel' j0
          have hcalc : c0 * v t0 j0.castSucc + ∑ t ∈ S', mu' t * v t j0.castSucc =
              ∑ t ∈ S', mu' t * w t j0 := by
            dsimp only [c0, w]
            have h1 : (-(∑ s ∈ S', mu' s * v s (Fin.last m)) / v t0 (Fin.last m)) * v t0 j0.castSucc =
                -(∑ s ∈ S', mu' s * ((v s (Fin.last m) / v t0 (Fin.last m)) * v t0 j0.castSucc)) := by
              rw [neg_div, neg_mul, Finset.sum_div, Finset.sum_mul]
              congr 1; apply Finset.sum_congr rfl; intro s _; ring
            rw [h1]
            have h2 : (∑ t ∈ S', mu' t * (v t j0.castSucc - (v t (Fin.last m) / v t0 (Fin.last m)) * v t0 j0.castSucc)) =
                (∑ t ∈ S', mu' t * v t j0.castSucc) -
                (∑ t ∈ S', mu' t * ((v t (Fin.last m) / v t0 (Fin.last m)) * v t0 j0.castSucc)) := by
              rw [← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl; intro t _; ring
            linarith
          linarith

private def ColVec {r d : ℕ} (aux : Fin r → Fin d → ℝ) (t : Fin r) : Fin (d + 1) → ℝ :=
  Fin.snoc (aux t) 1

private def IndepCols {r d : ℕ} (aux : Fin r → Fin d → ℝ) (S : Finset (Fin r)) : Prop :=
  ∀ mu : Fin r → ℝ, (∀ t, t ∉ S → mu t = 0) →
    (∀ j : Fin (d + 1), ∑ t ∈ S, mu t * ColVec aux t j = 0) → ∀ t ∈ S, mu t = 0

private lemma indep_card_le {r d : ℕ} {aux : Fin r → Fin d → ℝ} {S : Finset (Fin r)}
    (hind : IndepCols aux S) : S.card ≤ d + 1 := by
  by_contra hgt
  obtain ⟨mu, hsupp, ⟨t, ht, hnz⟩, hrel⟩ := exists_nontrivial_relation (d + 1) S (ColVec aux) (by omega)
  exact hnz (hind mu hsupp hrel t ht)

private lemma exists_min_supp_multiplier {r d : ℕ} (aux : Fin r → Fin d → ℝ) (c : Fin r → ℝ)
    (hno : ¬ ∃ y : Fin d → ℝ, ∀ t : Fin r, (∑ j : Fin d, aux t j * y j) + c t ≤ 0) :
    ∃ (lam : Fin r → ℝ) (S : Finset (Fin r)),
      (∀ t, 0 ≤ lam t) ∧ (∑ t, lam t = 1) ∧
      (∀ j : Fin d, ∑ t, lam t * aux t j = 0) ∧ (0 < ∑ t, lam t * c t) ∧
      (S = Finset.univ.filter (fun t => lam t ≠ 0)) ∧
      IndepCols aux S := by
  let Good : Fin r → ℝ → Prop := fun _ _ => True
  let Valid : (Fin r → ℝ) → Prop := fun lam =>
    (∀ t, 0 ≤ lam t) ∧ (∑ t, lam t = 1) ∧
    (∀ j : Fin d, ∑ t, lam t * aux t j = 0) ∧ (0 < ∑ t, lam t * c t)
  have hex0 : ∃ n : ℕ, ∃ lam : Fin r → ℝ, Valid lam ∧ (Finset.univ.filter (fun t => lam t ≠ 0)).card = n := by
    obtain ⟨lam, h1, h2, h3, h4⟩ := farkas_fm d r aux c hno
    exact ⟨_, lam, ⟨h1, h2, h3, h4⟩, rfl⟩
  classical
  let nmin := Nat.find hex0
  obtain ⟨lam, hval, hcard⟩ := Nat.find_spec hex0
  set S := Finset.univ.filter (fun t => lam t ≠ 0)
  refine ⟨lam, S, hval.1, hval.2.1, hval.2.2.1, hval.2.2.2, rfl, ?_⟩
  intro mu hsupp hrel
  by_contra hnotall
  push_neg at hnotall
  obtain ⟨t_nz, ht_nz, hmu_nz⟩ := hnotall

  have hmu_sum : ∑ t ∈ S, mu t = 0 := by
    have h := hrel (Fin.last d)
    simpa [ColVec] using h
  have hmu_aux : ∀ j : Fin d, ∑ t ∈ S, mu t * aux t j = 0 := by
    intro j
    have h := hrel j.castSucc
    simpa [ColVec] using h
  have hflip : ∃ nu : Fin r → ℝ, (∀ t, t ∉ S → nu t = 0) ∧ (∃ t ∈ S, nu t ≠ 0) ∧
      (∑ t ∈ S, nu t = 0) ∧ (∀ j : Fin d, ∑ t ∈ S, nu t * aux t j = 0) ∧
      (0 ≤ ∑ t ∈ S, nu t * c t) := by
    by_cases hge : 0 ≤ ∑ t ∈ S, mu t * c t
    · exact ⟨mu, hsupp, ⟨t_nz, ht_nz, hmu_nz⟩, hmu_sum, hmu_aux, hge⟩
    · refine ⟨fun t => -mu t, fun t ht => by simp [hsupp t ht], ⟨t_nz, ht_nz, by dsimp only; intro h; exact hmu_nz (by linarith)⟩, ?_, ?_, ?_⟩
      · simp [hmu_sum]
      · intro j; simp [hmu_aux j]
      · simp only [neg_mul, Finset.sum_neg_distrib]; linarith
  rcases hflip with ⟨nu, hnu_supp, ⟨t1, ht1, hnu1⟩, hnu_sum, hnu_aux, hnu_c⟩

  let Neg := S.filter (fun t => nu t < 0)
  have hNeg_ne : Neg.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall_nn : ∀ t ∈ S, 0 ≤ nu t := by
      intro t ht; by_contra hlt; push_neg at hlt
      have : t ∈ Neg := Finset.mem_filter.mpr ⟨ht, hlt⟩
      simp [hemp] at this
    have hall_z := (Finset.sum_eq_zero_iff_of_nonneg hall_nn).mp hnu_sum
    exact hnu1 (hall_z t1 ht1)
  obtain ⟨tstar, htstar, htstar_min⟩ := Neg.exists_min_image (fun t => -lam t / nu t) hNeg_ne
  have htstar_S : tstar ∈ S := (Finset.mem_filter.mp htstar).1
  have hnu_tstar : nu tstar < 0 := (Finset.mem_filter.mp htstar).2
  have hlam_tstar : 0 < lam tstar := by
    have hnn := hval.1 tstar
    have hne : lam tstar ≠ 0 := (Finset.mem_filter.mp htstar_S).2
    exact lt_of_le_of_ne hnn (Ne.symm hne)
  set alpha := -lam tstar / nu tstar
  have halpha_pos : 0 < alpha := div_pos_of_neg_of_neg (by linarith) hnu_tstar
  let lam' : Fin r → ℝ := fun t => lam t + alpha * nu t
  have hlam'_nn : ∀ t, 0 ≤ lam' t := by
    intro t
    dsimp only [lam']
    by_cases htS : t ∈ S
    · by_cases hlt : nu t < 0
      · have htNeg : t ∈ Neg := Finset.mem_filter.mpr ⟨htS, hlt⟩
        have hle : alpha ≤ -lam t / nu t := htstar_min t htNeg
        have hmul : alpha * (-nu t) ≤ (-lam t / nu t) * (-nu t) :=
          mul_le_mul_of_nonneg_right hle (by linarith)
        have hsimp : (-lam t / nu t) * (-nu t) = lam t := by
          field_simp [ne_of_lt hlt]
        linarith
      · push_neg at hlt
        linarith [hval.1 t, mul_nonneg (le_of_lt halpha_pos) hlt]
    · have hl0 : lam t = 0 := by
        by_contra hne; exact htS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      rw [hl0, hnu_supp t htS]; ring_nf; exact le_refl 0
  have hsum_nu_univ : ∀ (g : Fin r → ℝ), ∑ t : Fin r, nu t * g t = ∑ t ∈ S, nu t * g t := by
    intro g
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro t _ htS; rw [hnu_supp t htS, zero_mul]
  have hlam'_sum : ∑ t, lam' t = 1 := by
    dsimp only [lam']
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hval.2.1]
    have hnu_all : ∑ t : Fin r, nu t = 0 := by
      have h1 := hsum_nu_univ (fun _ => 1)
      simp only [mul_one] at h1
      exact h1.trans hnu_sum
    rw [hnu_all]; ring
  have hlam'_aux : ∀ j : Fin d, ∑ t, lam' t * aux t j = 0 := by
    intro j
    dsimp only [lam']
    have : (∑ t, (lam t + alpha * nu t) * aux t j) =
        (∑ t, lam t * aux t j) + alpha * (∑ t, nu t * aux t j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro t _; ring
    rw [this, hval.2.2.1 j, hsum_nu_univ, hnu_aux j]; ring
  have hlam'_c : 0 < ∑ t, lam' t * c t := by
    dsimp only [lam']
    have : (∑ t, (lam t + alpha * nu t) * c t) =
        (∑ t, lam t * c t) + alpha * (∑ t, nu t * c t) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro t _; ring
    rw [this, hsum_nu_univ]
    linarith [hval.2.2.2, mul_nonneg (le_of_lt halpha_pos) hnu_c]

  set S' := Finset.univ.filter (fun t => lam' t ≠ 0)
  have hS'_ss : S' ⊂ S := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro t ht
      have hne : lam' t ≠ 0 := (Finset.mem_filter.mp ht).2
      by_contra htS
      have hl0 : lam t = 0 := by
        by_contra h1; exact htS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      apply hne
      dsimp only [lam']; rw [hl0, hnu_supp t htS]; ring
    · intro heq
      have hmem : tstar ∈ S' := heq ▸ htstar_S
      have hne : lam' tstar ≠ 0 := (Finset.mem_filter.mp hmem).2
      apply hne
      dsimp only [lam', alpha]
      rw [div_mul_cancel₀ _ (ne_of_lt hnu_tstar)]; ring
  have hcard_lt : S'.card < nmin := by
    dsimp only [nmin]; rw [← hcard]; exact Finset.card_lt_card hS'_ss
  exact Nat.find_min hex0 hcard_lt ⟨lam', ⟨hlam'_nn, hlam'_sum, hlam'_aux, hlam'_c⟩, rfl⟩

private lemma lower_bound_proof {k b r d : ℕ} (hk : 0 < k) (hb : 0 < b)
    (coef : Fin r → Fin (4 * k) × Fin (4 * k) → ℝ)
    (aux : Fin r → Fin d → ℝ) (rhs : Fin r → ℝ)
    (hlift : ∀ z, allowed k z → (fits k b (profile k z) ↔
      ∃ y : Fin d → ℝ, ∀ t : Fin r,
        (∑ h : Fin (4 * k) × Fin (4 * k), coef t h * ((profile k z h : ℤ) : ℝ)) +
          (∑ j : Fin d, aux t j * y j) ≤ rhs t)) :
    Nat.choose (2 * k) k ≤ ∑ j ∈ Finset.range (d + 1), Nat.choose r (j + 1) := by
  classical
  let BadSets : Finset (Finset (Fin (2 * k))) := Finset.powersetCard k Finset.univ
  let zOf : Finset (Fin (2 * k)) → (Fin (2 * k) → ℤ) := fun A i => if i ∈ A then 1 else -1
  have hzOf_allowed : ∀ A ∈ BadSets, allowed k (zOf A) := by
    intro A hA
    rw [Finset.mem_powersetCard] at hA
    refine ⟨fun i => by dsimp only [zOf]; split_ifs <;> simp, ?_⟩
    dsimp only [zOf]
    have hsum : (∑ i : Fin (2 * k), if i ∈ A then (1 : ℤ) else -1) =
        (A.card : ℤ) - ((Finset.univ \ A).card : ℤ) := by
      have h1 : (∑ i : Fin (2 * k), if i ∈ A then (1 : ℤ) else -1) =
          (∑ i ∈ A, (1 : ℤ)) + (∑ i ∈ Finset.univ \ A, (-1 : ℤ)) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ A)
              (fun i => if i ∈ A then (1 : ℤ) else -1)]
        have hAeq : Finset.univ.filter (fun i => i ∈ A) = A := by ext i; simp
        have hCeq : Finset.univ.filter (fun i => ¬ i ∈ A) = Finset.univ \ A := by ext i; simp
        rw [hAeq, hCeq]
        congr 1
        · apply Finset.sum_congr rfl; intro i hi; rw [if_pos hi]
        · apply Finset.sum_congr rfl; intro i hi
          rw [Finset.mem_sdiff] at hi; rw [if_neg hi.2]
      rw [h1]; simp; ring
    have hcompl : (Finset.univ \ A).card = 2 * k - A.card := by
      rw [Finset.card_sdiff]; simp
    rw [hsum, hcompl, hA.2]; omega
  have hzOf_nofit : ∀ A ∈ BadSets, ¬ fits k b (profile k (zOf A)) := by
    intro A hA hfit
    have hle := fits_implies_posSum_le hk (hzOf_allowed A hA) hfit
    rw [Finset.mem_powersetCard] at hA
    have hpos : posSum (zOf A) = (k : ℤ) := by
      dsimp only [posSum, zOf]
      have h1 : (∑ i : Fin (2 * k), max (if i ∈ A then (1 : ℤ) else -1) 0) =
          ∑ i : Fin (2 * k), if i ∈ A then (1 : ℤ) else 0 := by
        apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp
      rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
      simp [hA.2]
    omega
  let cOf : (Fin (2 * k) → ℤ) → Fin r → ℝ := fun z t =>
    (∑ h : Fin (4 * k) × Fin (4 * k), coef t h * ((profile k z h : ℤ) : ℝ)) - rhs t
  have hcert : ∀ A : Finset (Fin (2 * k)), A ∈ BadSets →
      ∃ (lam : Fin r → ℝ) (S : Finset (Fin r)),
        (∀ t, 0 ≤ lam t) ∧ (∑ t, lam t = 1) ∧
        (∀ j : Fin d, ∑ t, lam t * aux t j = 0) ∧ (0 < ∑ t, lam t * cOf (zOf A) t) ∧
        (S = Finset.univ.filter (fun t => lam t ≠ 0)) ∧
        IndepCols aux S := by
    intro A hA
    apply exists_min_supp_multiplier aux (cOf (zOf A))
    intro hex
    apply hzOf_nofit A hA
    rw [hlift (zOf A) (hzOf_allowed A hA)]
    rcases hex with ⟨y, hy⟩
    refine ⟨y, fun t => ?_⟩
    have := hy t
    dsimp only [cOf] at this
    linarith

  let lamOf : Finset (Fin (2 * k)) → (Fin r → ℝ) := fun A =>
    if hA : A ∈ BadSets then Classical.choose (hcert A hA) else 0
  let suppOf : Finset (Fin (2 * k)) → Finset (Fin r) := fun A =>
    Finset.univ.filter (fun t => lamOf A t ≠ 0)
  have hlamOf_spec : ∀ A (hA : A ∈ BadSets),
      (∀ t, 0 ≤ lamOf A t) ∧ (∑ t, lamOf A t = 1) ∧
      (∀ j : Fin d, ∑ t, lamOf A t * aux t j = 0) ∧ (0 < ∑ t, lamOf A t * cOf (zOf A) t) ∧
      IndepCols aux (suppOf A) := by
    intro A hA
    have hsp := Classical.choose_spec (hcert A hA)
    rcases hsp with ⟨S, h1, h2, h3, h4, h5, h6⟩
    have hlam : lamOf A = Classical.choose (hcert A hA) := dif_pos hA
    have hSeq : suppOf A = S := by dsimp only [suppOf]; rw [hlam, ← h5]
    rw [hlam, hSeq]
    exact ⟨h1, h2, h3, h4, h6⟩

  let Target : Finset (Finset (Fin r)) :=
    (Finset.range (d + 1)).biUnion (fun j => Finset.powersetCard (j + 1) Finset.univ)
  have hmaps : ∀ A ∈ BadSets, suppOf A ∈ Target := by
    intro A hA
    have hsp := hlamOf_spec A hA
    have hle : (suppOf A).card ≤ d + 1 := indep_card_le hsp.2.2.2.2
    have hpos : 0 < (suppOf A).card := by
      by_contra h0
      have hemp : suppOf A = ∅ := Finset.card_eq_zero.mp (by omega)
      have hall0 : ∀ t : Fin r, lamOf A t = 0 := by
        intro t; by_contra hne
        have : t ∈ suppOf A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        simp [hemp] at this
      have : ∑ t, lamOf A t = 0 := Finset.sum_eq_zero (fun t _ => hall0 t)
      linarith [hsp.2.1]
    rw [Finset.mem_biUnion]
    refine ⟨(suppOf A).card - 1, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by omega⟩

  have hinj : Set.InjOn suppOf BadSets := by
    intro A1 hA1 A2 hA2 hSeq
    by_contra hAne
    have hsp1 := hlamOf_spec A1 hA1
    have hsp2 := hlamOf_spec A2 hA2

    have hlam_eq : lamOf A1 = lamOf A2 := by
      have hdiff0 : ∀ t ∈ suppOf A1, lamOf A1 t - lamOf A2 t = 0 := by
        apply hsp1.2.2.2.2 (fun t => lamOf A1 t - lamOf A2 t)
        · intro t ht
          have h1 : lamOf A1 t = 0 := by
            by_contra hne; exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          have h2 : lamOf A2 t = 0 := by
            by_contra hne
            have : t ∈ suppOf A2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
            rw [← hSeq] at this; exact ht this
          rw [h1, h2, sub_self]
        · intro j
          have hsub : ∀ (g : Fin r → ℝ),
              (∑ t ∈ suppOf A1, (lamOf A1 t - lamOf A2 t) * g t) =
              (∑ t : Fin r, lamOf A1 t * g t) - (∑ t : Fin r, lamOf A2 t * g t) := by
            intro g
            have s1 : ∑ t ∈ suppOf A1, lamOf A1 t * g t = ∑ t : Fin r, lamOf A1 t * g t := by
              apply Finset.sum_subset (Finset.subset_univ _)
              intro t _ ht
              have h1 : lamOf A1 t = 0 := by
                by_contra hne; exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
              rw [h1, zero_mul]
            have s2 : ∑ t ∈ suppOf A1, lamOf A2 t * g t = ∑ t : Fin r, lamOf A2 t * g t := by
              rw [hSeq]
              apply Finset.sum_subset (Finset.subset_univ _)
              intro t _ ht
              have h2 : lamOf A2 t = 0 := by
                by_contra hne; exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
              rw [h2, zero_mul]
            simp_rw [sub_mul]
            rw [Finset.sum_sub_distrib, s1, s2]
          rw [hsub]
          refine Fin.lastCases ?_ ?_ j
          · simp [ColVec, hsp1.2.1, hsp2.2.1]
          · intro j0; simp [ColVec, hsp1.2.2.1 j0, hsp2.2.2.1 j0]
      funext t
      by_cases ht : t ∈ suppOf A1
      · linarith [hdiff0 t ht]
      · have h1 : lamOf A1 t = 0 := by
          by_contra hne; exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        have h2 : lamOf A2 t = 0 := by
          by_contra hne
          have : t ∈ suppOf A2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          rw [← hSeq] at this; exact ht this
        rw [h1, h2]

    let w : Fin (2 * k) → ℤ := fun i =>
      if i ∈ A1 ∧ i ∈ A2 then 1 else if i ∉ A1 ∧ i ∉ A2 then -1 else 0
    have hw_eq : ∀ i : Fin (2 * k), 2 * w i = zOf A1 i + zOf A2 i := by
      intro i; dsimp only [w, zOf]
      by_cases h1 : i ∈ A1 <;> by_cases h2 : i ∈ A2 <;> simp [h1, h2]
    have hw_allowed : allowed k w := by
      refine ⟨fun i => by dsimp only [w]; split_ifs <;> simp, ?_⟩
      have h1 := (hzOf_allowed A1 hA1).2
      have h2 := (hzOf_allowed A2 hA2).2
      have h2sum : 2 * (∑ i : Fin (2 * k), w i) = (∑ i, zOf A1 i) + (∑ i, zOf A2 i) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => hw_eq i)
      omega
    have hw_posSum : posSum w ≤ (k : ℤ) - 1 := by

      have hA1c : A1.card = k := (Finset.mem_powersetCard.mp hA1).2
      have hA2c : A2.card = k := (Finset.mem_powersetCard.mp hA2).2
      have hinter_lt : (A1 ∩ A2).card < k := by
        have hle : (A1 ∩ A2).card ≤ A1.card := Finset.card_le_card Finset.inter_subset_left
        by_contra hge
        have heq1 : A1 ∩ A2 = A1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have hsub : A1 ⊆ A2 := Finset.inter_eq_left.mp heq1
        have heq12 : A1 = A2 := Finset.eq_of_subset_of_card_le hsub (by omega)
        exact hAne heq12
      have hpos_eq : posSum w = ((A1 ∩ A2).card : ℤ) := by
        dsimp only [posSum, w]
        have h1 : (∑ i : Fin (2 * k), max (if i ∈ A1 ∧ i ∈ A2 then (1 : ℤ) else if i ∉ A1 ∧ i ∉ A2 then -1 else 0) 0) =
            ∑ i : Fin (2 * k), if i ∈ A1 ∩ A2 then (1 : ℤ) else 0 := by
          apply Finset.sum_congr rfl; intro i _
          by_cases h1 : i ∈ A1 <;> by_cases h2 : i ∈ A2 <;> simp [h1, h2]
        rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
        simp
      omega
    have hw_fits : fits k b (profile k w) := (fits_iff_posSum hk hb hw_allowed).mpr hw_posSum
    obtain ⟨y, hy⟩ := (hlift w hw_allowed).mp hw_fits

    have hprof_mid : ∀ h : Fin (4 * k) × Fin (4 * k),
        2 * ((profile k w h : ℤ) : ℝ) =
        ((profile k (zOf A1) h : ℤ) : ℝ) + ((profile k (zOf A2) h : ℤ) : ℝ) := by
      intro h
      have hint : 2 * profile k w h = profile k (zOf A1) h + profile k (zOf A2) h := by
        dsimp only [profile]
        split_ifs
        · omega
        · omega
        · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _
          split_ifs
          · exact hw_eq i
          · omega
        · omega
      exact_mod_cast hint
    have hc_mid : ∀ t : Fin r, 2 * cOf w t = cOf (zOf A1) t + cOf (zOf A2) t := by
      intro t
      dsimp only [cOf]
      have h1 : 2 * (∑ h : Fin (4 * k) × Fin (4 * k), coef t h * ((profile k w h : ℤ) : ℝ)) =
          (∑ h, coef t h * ((profile k (zOf A1) h : ℤ) : ℝ)) +
          (∑ h, coef t h * ((profile k (zOf A2) h : ℤ) : ℝ)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro h _
        have hm := hprof_mid h
        calc 2 * (coef t h * ((profile k w h : ℤ) : ℝ))
            = coef t h * (2 * ((profile k w h : ℤ) : ℝ)) := by ring
          _ = coef t h * (((profile k (zOf A1) h : ℤ) : ℝ) + ((profile k (zOf A2) h : ℤ) : ℝ)) := by rw [hm]
          _ = coef t h * ((profile k (zOf A1) h : ℤ) : ℝ) + coef t h * ((profile k (zOf A2) h : ℤ) : ℝ) := by ring
      linarith
    have hpos_mid : 0 < ∑ t, lamOf A1 t * cOf w t := by
      have h2 : 2 * (∑ t, lamOf A1 t * cOf w t) =
          (∑ t, lamOf A1 t * cOf (zOf A1) t) + (∑ t, lamOf A2 t * cOf (zOf A2) t) := by
        rw [← hlam_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro t _
        have hm := hc_mid t
        calc 2 * (lamOf A1 t * cOf w t)
            = lamOf A1 t * (2 * cOf w t) := by ring
          _ = lamOf A1 t * (cOf (zOf A1) t + cOf (zOf A2) t) := by rw [hm]
          _ = lamOf A1 t * cOf (zOf A1) t + lamOf A1 t * cOf (zOf A2) t := by ring
      linarith [hsp1.2.2.2.1, hsp2.2.2.2.1]
    have hle_mid : ∑ t, lamOf A1 t * cOf w t ≤ 0 := by
      have hcomb : ∑ t : Fin r, lamOf A1 t * (cOf w t + ∑ j : Fin d, aux t j * y j) ≤ 0 := by
        apply Finset.sum_nonpos; intro t _
        have ht := hy t
        have hle0 : cOf w t + ∑ j : Fin d, aux t j * y j ≤ 0 := by dsimp only [cOf]; linarith
        exact mul_nonpos_of_nonneg_of_nonpos (hsp1.1 t) hle0
      have hsplit : (∑ t : Fin r, lamOf A1 t * (cOf w t + ∑ j : Fin d, aux t j * y j)) =
          (∑ t : Fin r, lamOf A1 t * cOf w t) +
          ∑ j : Fin d, (∑ t : Fin r, lamOf A1 t * aux t j) * y j := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro t _; ring
      rw [hsplit] at hcomb
      have hvan : ∑ j : Fin d, (∑ t : Fin r, lamOf A1 t * aux t j) * y j = 0 := by
        apply Finset.sum_eq_zero; intro j _; rw [hsp1.2.2.1 j, zero_mul]
      linarith
    linarith

  have hcard_le : BadSets.card ≤ Target.card := Finset.card_le_card_of_injOn suppOf hmaps hinj
  have hBad_card : BadSets.card = Nat.choose (2 * k) k := by
    dsimp only [BadSets]; simp
  have hTarget_card : Target.card ≤ ∑ j ∈ Finset.range (d + 1), Nat.choose r (j + 1) := by
    dsimp only [Target]
    calc ((Finset.range (d + 1)).biUnion (fun j => Finset.powersetCard (j + 1) Finset.univ)).card
        ≤ ∑ j ∈ Finset.range (d + 1), (Finset.powersetCard (j + 1) (Finset.univ : Finset (Fin r))).card :=
          Finset.card_biUnion_le
      _ = ∑ j ∈ Finset.range (d + 1), Nat.choose r (j + 1) := by
          apply Finset.sum_congr rfl; intro j _; simp
  omega

private lemma upper_bound_proof {k b g : ℕ} (hk : 0 < k) (hb : 0 < b) (hg1 : 1 ≤ g) (hg2 : g ≤ 2 * k) :
    let q := (2 * k + g - 1) / g
    let r := g * 2 ^ q
    let d := g - 1
    ∃ (coef : Fin r → Fin (4 * k) × Fin (4 * k) → ℝ) (aux : Fin r → Fin d → ℝ) (rhs : Fin r → ℝ),
      ∀ z, allowed k z → (fits k b (profile k z) ↔ ∃ y : Fin d → ℝ, ∀ t : Fin r,
        (∑ h : Fin (4 * k) × Fin (4 * k), coef t h * ((profile k z h : ℤ) : ℝ)) +
          (∑ j : Fin d, aux t j * y j) ≤ rhs t) := by
  intro q r d
  have hq_pos : 0 < q := by
    dsimp only [q]
    exact Nat.div_pos (by omega) (by omega)
  have hgq : 2 * k ≤ g * q := by
    dsimp only [q]
    have hdiv := Nat.div_add_mod (2 * k + g - 1) g
    have hmod : (2 * k + g - 1) % g < g := Nat.mod_lt _ (by omega)
    omega

  have hcard_eq : Fintype.card (Fin g × (Fin q → Bool)) = r := by
    simp [r]
  let e : Fin r ≃ Fin g × (Fin q → Bool) := (Fintype.equivFinOfCardEq hcard_eq).symm

  have hblk_lt : ∀ i : Fin (2 * k), i.val / q < g := by
    intro i
    have hqg : 2 * k ≤ q * g := by rw [mul_comm q g]; exact hgq
    exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le i.isLt hqg)
  let coef : Fin r → Fin (4 * k) × Fin (4 * k) → ℝ := fun t h =>
    let m := (e t).1
    let S := (e t).2
    if h1 : h.1.val = h.2.val ∧ k ≤ h.1.val ∧ h.1.val < 3 * k then
      let i : Fin (2 * k) := ⟨h.1.val - k, by omega⟩
      if i.val / q = m.val ∧ S ⟨i.val % q, Nat.mod_lt _ hq_pos⟩ = true then 1 else 0
    else 0
  let aux : Fin r → Fin d → ℝ := fun t j =>
    let m := (e t).1
    if m.val < d then (if m.val = j.val then -1 else 0) else 1
  let rhs : Fin r → ℝ := fun t =>
    let m := (e t).1
    if m.val < d then 0 else ((k : ℝ) - 1)
  refine ⟨coef, aux, rhs, fun z hall => ?_⟩
  rw [fits_iff_posSum hk hb hall]

  have hvis : ∀ (m : Fin g) (S : Fin q → Bool),
      (∑ h : Fin (4 * k) × Fin (4 * k), coef (e.symm (m, S)) h * ((profile k z h : ℤ) : ℝ)) =
        ∑ i : Fin (2 * k),
          if i.val / q = m.val ∧ S ⟨i.val % q, Nat.mod_lt _ hq_pos⟩ = true then ((z i : ℤ) : ℝ) else 0 := by
    intro m S
    let emb : Fin (2 * k) ↪ Fin (4 * k) × Fin (4 * k) :=
      ⟨fun i => (⟨k + i.val, by omega⟩, ⟨k + i.val, by omega⟩), by
        intro i1 i2 heq
        have := congrArg (fun p => p.1.val) heq
        exact Fin.ext (by dsimp at this; omega)⟩
    have hsum_sub : (∑ h : Fin (4 * k) × Fin (4 * k), coef (e.symm (m, S)) h * ((profile k z h : ℤ) : ℝ)) =
        ∑ h ∈ Finset.univ.map emb, coef (e.symm (m, S)) h * ((profile k z h : ℤ) : ℝ) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro h _ hnot
      have hcoef0 : coef (e.symm (m, S)) h = 0 := by
        dsimp only [coef]
        rw [dif_neg]
        rintro ⟨heq, hk1, hk2⟩
        apply hnot
        rw [Finset.mem_map]
        refine ⟨⟨h.1.val - k, by omega⟩, Finset.mem_univ _, ?_⟩
        change (⟨k + (h.1.val - k), by omega⟩, ⟨k + (h.1.val - k), by omega⟩) = h
        apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega
      rw [hcoef0, zero_mul]
    rw [hsum_sub, Finset.sum_map]
    apply Finset.sum_congr rfl; intro i _
    have hemb : emb i = (⟨k + i.val, by omega⟩, ⟨k + i.val, by omega⟩) := rfl
    rw [hemb]
    dsimp only [coef]
    rw [Equiv.apply_symm_apply]
    have hcond : (k + i.val = k + i.val ∧ k ≤ k + i.val ∧ k + i.val < 3 * k) := ⟨rfl, by omega, by omega⟩
    rw [dif_pos hcond]
    simp only [Nat.add_sub_cancel_left]
    rw [profile_diag z i]
    split_ifs <;> ring
  have haux_val : ∀ (m : Fin g) (S : Fin q → Bool) (y : Fin d → ℝ),
      (∑ j : Fin d, aux (e.symm (m, S)) j * y j) =
        if hm : m.val < d then -y ⟨m.val, hm⟩ else ∑ j : Fin d, y j := by
    intro m S y
    dsimp only [aux]
    simp only [Equiv.apply_symm_apply]
    by_cases hm : m.val < d
    · rw [dif_pos hm]
      simp only [if_pos hm]
      rw [Finset.sum_eq_single (⟨m.val, hm⟩ : Fin d)]
      · simp
      · intro j _ hne
        have : m.val ≠ j.val := fun heq => hne (Fin.ext heq.symm)
        rw [if_neg this, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [dif_neg hm]
      simp only [if_neg hm, one_mul]
  constructor
  ·
    intro hpos
    let y : Fin d → ℝ := fun j =>
      ∑ i : Fin (2 * k), if i.val / q = j.val then ((max (z i) 0 : ℤ) : ℝ) else 0
    refine ⟨y, fun t => ?_⟩
    set m := (e t).1
    set S := (e t).2
    have ht_eq : t = e.symm (m, S) := by simp [m, S]
    rw [ht_eq, hvis m S, haux_val m S y]
    dsimp only [rhs]
    rw [Equiv.apply_symm_apply]
    have hblk_le : (∑ i : Fin (2 * k),
        if i.val / q = m.val ∧ S ⟨i.val % q, Nat.mod_lt _ hq_pos⟩ = true then ((z i : ℤ) : ℝ) else 0) ≤
        ∑ i : Fin (2 * k), if i.val / q = m.val then ((max (z i) 0 : ℤ) : ℝ) else 0 := by
      apply Finset.sum_le_sum; intro i _
      by_cases h1 : i.val / q = m.val
      · rw [if_pos h1]
        by_cases h2 : S ⟨i.val % q, Nat.mod_lt _ hq_pos⟩ = true
        · rw [if_pos ⟨h1, h2⟩]
          exact_mod_cast le_max_left (z i) 0
        · rw [if_neg (by tauto)]
          exact_mod_cast le_max_right (z i) 0
      · rw [if_neg h1, if_neg (by tauto)]
    by_cases hm : m.val < d
    · rw [dif_pos hm, if_pos hm]
      dsimp only [y]
      linarith
    · rw [dif_neg hm, if_neg hm]
      have hm_eq : m.val = d := by omega
      have htot : (∑ i : Fin (2 * k), if i.val / q = d then ((max (z i) 0 : ℤ) : ℝ) else 0) +
          (∑ j : Fin d, y j) = ((posSum z : ℤ) : ℝ) := by
        dsimp only [y, posSum]
        rw [Finset.sum_comm, ← Finset.sum_add_distrib, Int.cast_sum]
        apply Finset.sum_congr rfl; intro i _
        have hlt := hblk_lt i
        by_cases hid : i.val / q = d
        · rw [if_pos hid]
          have h0 : (∑ j : Fin d, if i.val / q = j.val then ((max (z i) 0 : ℤ) : ℝ) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro j _; rw [if_neg (by omega)]
          rw [h0, add_zero]
        · rw [if_neg hid, zero_add]
          rw [Finset.sum_eq_single (⟨i.val / q, by omega⟩ : Fin d)]
          · rw [if_pos rfl]
          · intro j _ hne
            rw [if_neg (by intro heq; apply hne; exact Fin.ext heq.symm)]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hposR : ((posSum z : ℤ) : ℝ) ≤ (k : ℝ) - 1 := by exact_mod_cast hpos
      rw [hm_eq] at hblk_le ⊢
      linarith
  ·
    rintro ⟨y, hy⟩
    let Sopt : Fin g → Fin q → Bool := fun m a =>
      if h : m.val * q + a.val < 2 * k then decide (0 < z ⟨m.val * q + a.val, h⟩) else false
    have hineq : ∀ m : Fin g,
        (∑ i : Fin (2 * k), if i.val / q = m.val then ((max (z i) 0 : ℤ) : ℝ) else 0) +
        (if hm : m.val < d then -y ⟨m.val, hm⟩ else ∑ j : Fin d, y j) ≤
        (if m.val < d then (0 : ℝ) else (k : ℝ) - 1) := by
      intro m
      have h1 := hy (e.symm (m, Sopt m))
      rw [hvis m (Sopt m), haux_val m (Sopt m) y] at h1
      dsimp only [rhs] at h1
      rw [Equiv.apply_symm_apply] at h1
      have hmatch : (∑ i : Fin (2 * k),
          if i.val / q = m.val ∧ Sopt m ⟨i.val % q, Nat.mod_lt _ hq_pos⟩ = true then ((z i : ℤ) : ℝ) else 0) =
          ∑ i : Fin (2 * k), if i.val / q = m.val then ((max (z i) 0 : ℤ) : ℝ) else 0 := by
        apply Finset.sum_congr rfl; intro i _
        by_cases hb1 : i.val / q = m.val
        · rw [if_pos hb1]
          have hrecon : m.val * q + i.val % q = i.val := by
            rw [← hb1, mul_comm]; exact Nat.div_add_mod i.val q
          have hlt2k : m.val * q + i.val % q < 2 * k := by rw [hrecon]; exact i.isLt
          have hSval : Sopt m ⟨i.val % q, Nat.mod_lt _ hq_pos⟩ = decide (0 < z i) := by
            dsimp only [Sopt]
            rw [dif_pos hlt2k]
            have hfin : (⟨m.val * q + i.val % q, hlt2k⟩ : Fin (2 * k)) = i := Fin.ext hrecon
            rw [hfin]
          rw [hSval]
          by_cases hzp : 0 < z i
          · rw [if_pos ⟨hb1, decide_eq_true hzp⟩]
            have : max (z i) 0 = z i := max_eq_left (le_of_lt hzp)
            rw [this]
          · rw [if_neg (by simp [hzp])]
            have : max (z i) 0 = 0 := max_eq_right (by omega)
            rw [this]; simp
        · rw [if_neg hb1, if_neg (by tauto)]
      rw [← hmatch]; exact h1
    have hsum_all := Finset.sum_le_sum (fun (m : Fin g) (_ : m ∈ Finset.univ) => hineq m)
    rw [Finset.sum_add_distrib] at hsum_all
    have hleft1 : (∑ m : Fin g, ∑ i : Fin (2 * k), if i.val / q = m.val then ((max (z i) 0 : ℤ) : ℝ) else 0) =
        ((posSum z : ℤ) : ℝ) := by
      rw [Finset.sum_comm]
      dsimp only [posSum]
      push_cast
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_eq_single (⟨i.val / q, hblk_lt i⟩ : Fin g)]
      · rw [if_pos rfl]
      · intro m _ hne
        rw [if_neg (by intro heq; apply hne; exact Fin.ext heq.symm)]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hleft2 : (∑ m : Fin g, if hm : m.val < d then -y ⟨m.val, hm⟩ else ∑ j : Fin d, y j) = 0 := by
      have hg_eq : g = d + 1 := by omega
      let lastM : Fin g := ⟨d, by omega⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ lastM)]
      have hlast : (if hm : lastM.val < d then -y ⟨lastM.val, hm⟩ else ∑ j : Fin d, y j) = ∑ j : Fin d, y j := by
        rw [dif_neg (by dsimp only [lastM]; omega)]
      rw [hlast]
      have hrest : (∑ m ∈ Finset.univ.erase lastM,
          if hm : m.val < d then -y ⟨m.val, hm⟩ else ∑ j : Fin d, y j) = -(∑ j : Fin d, y j) := by
        rw [← Finset.sum_neg_distrib]
        symm
        apply Finset.sum_bij (fun (j : Fin d) _ => (⟨j.val, by omega⟩ : Fin g))
        · intro j _
          rw [Finset.mem_erase]
          exact ⟨by intro heq; have := congrArg Fin.val heq; dsimp only [lastM] at this; omega, Finset.mem_univ _⟩
        · intro j1 _ j2 _ heq
          exact Fin.ext (by have := congrArg Fin.val heq; simpa using this)
        · intro m hm
          rw [Finset.mem_erase] at hm
          have hmlt : m.val < d := by
            have hne : m.val ≠ d := fun h => hm.1 (Fin.ext h)
            omega
          exact ⟨⟨m.val, hmlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro j _
          rw [dif_pos j.isLt]
      linarith
    have hright : (∑ m : Fin g, if m.val < d then (0 : ℝ) else (k : ℝ) - 1) = (k : ℝ) - 1 := by
      let lastM : Fin g := ⟨d, by omega⟩
      rw [Finset.sum_eq_single lastM]
      · rw [if_neg (by dsimp only [lastM]; omega)]
      · intro m _ hne
        have hlt : m.val < d := by
          have : m.val ≠ d := fun h => hne (Fin.ext h)
          omega
        rw [if_pos hlt]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hleft1, hleft2, add_zero, hright] at hsum_all
    have hcast : (posSum z : ℝ) ≤ ((k : ℤ) - 1 : ℤ) := by
      push_cast; exact hsum_all
    exact_mod_cast hcast

private lemma ite_congr_dec {α : Type*} (P : Prop) {d1 d2 : Decidable P} (a b : α) :
    @ite α P d1 a b = @ite α P d2 a b := by
  by_cases h : P <;> simp [h]

end PEqualNP.Outside.L_lib_2322

theorem PEqualNP.Outside.L_lib_2322 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k b : ℕ, 0 < k → 0 < b →
  let s := 4*k
  let l := 2
  let p := b+l
  let D := s*p+b
  let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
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
    ∀ i : F, around f (i.1.val*p+b) (i.2.val*p+b) = 6*w i
  let profile := fun (z : Fin (2*k) → ℤ) (h : F) =>
    if h.1.val < k-1 ∧ h.2.val = 3*k+h.1.val then (-1 : ℤ)
    else if h.2.val < k-1 ∧ h.1.val = 3*k+h.2.val then 1
    else if h.1.val = h.2.val then
      ∑ i : Fin (2*k), if h.1.val = k+i.val then z i else 0
    else 0
  let allowed := fun (z : Fin (2*k) → ℤ) => (∀ i, (z i).natAbs ≤ 1) ∧ (∑ i, z i) = 0
  let lifted := fun (r d : ℕ) =>
    ∃ (coef : Fin r → F → ℝ) (aux : Fin r → Fin d → ℝ) (rhs : Fin r → ℝ),
      ∀ z, allowed z → (fits (profile z) ↔ ∃ y : Fin d → ℝ, ∀ t : Fin r,
        (∑ h : F, coef t h * ((profile z h : ℤ) : ℝ)) +
          (∑ j : Fin d, aux t j * y j) ≤ rhs t)
  (∀ r d : ℕ, lifted r d → Nat.choose (2*k) k ≤
    ∑ j ∈ Finset.range (d+1), Nat.choose r (j+1)) ∧
  ∀ g : ℕ, 1 ≤ g → g ≤ 2*k →
    lifted (g*2^((2*k+g-1)/g)) (g-1)) := by
  dsimp only
  intro k b hk hb
  have hstep_eq : ∀ u v : Fin 3,
      @ite ℤ ((u.val + 1) % 3 = v.val) (Classical.propDecidable _) 1 (-1) =
      PEqualNP.Outside.L_lib_2322.step u v := fun u v =>
    PEqualNP.Outside.L_lib_2322.ite_congr_dec _ 1 (-1)
  have hprof_eq : ∀ (z : Fin (2 * k) → ℤ) (h : Fin (4 * k) × Fin (4 * k)),
      @ite ℤ (h.1.val < k - 1 ∧ h.2.val = 3 * k + h.1.val) (Classical.propDecidable _) (-1)
        (@ite ℤ (h.2.val < k - 1 ∧ h.1.val = 3 * k + h.2.val) (Classical.propDecidable _) 1
          (@ite ℤ (h.1.val = h.2.val) (Classical.propDecidable _)
            (∑ i : Fin (2 * k), @ite ℤ (h.1.val = k + i.val) (Classical.propDecidable _) (z i) 0) 0)) =
      PEqualNP.Outside.L_lib_2322.profile k z h := by
    intro z h
    unfold PEqualNP.Outside.L_lib_2322.profile
    rw [PEqualNP.Outside.L_lib_2322.ite_congr_dec (d2 := inferInstance)]
    congr 1
    rw [PEqualNP.Outside.L_lib_2322.ite_congr_dec (d2 := inferInstance)]
    congr 1
    rw [PEqualNP.Outside.L_lib_2322.ite_congr_dec (d2 := inferInstance)]
    congr 1
    apply Finset.sum_congr rfl; intro i _
    exact PEqualNP.Outside.L_lib_2322.ite_congr_dec _ _ _
  have haround_eq : ∀ (f : ℕ → ℕ → Fin 3) (x y : ℕ),
      (∑ i ∈ Finset.range 2, @ite ℤ (((f (x + i) y).val + 1) % 3 = (f (x + i + 1) y).val) (Classical.propDecidable _) 1 (-1)) +
      (∑ i ∈ Finset.range 2, @ite ℤ (((f (x + 2) (y + i)).val + 1) % 3 = (f (x + 2) (y + i + 1)).val) (Classical.propDecidable _) 1 (-1)) -
      (∑ i ∈ Finset.range 2, @ite ℤ (((f (x + i) (y + 2)).val + 1) % 3 = (f (x + i + 1) (y + 2)).val) (Classical.propDecidable _) 1 (-1)) -
      (∑ i ∈ Finset.range 2, @ite ℤ (((f x (y + i)).val + 1) % 3 = (f x (y + i + 1)).val) (Classical.propDecidable _) 1 (-1)) =
      PEqualNP.Outside.L_lib_2322.around f x y := fun f x y => by
    unfold PEqualNP.Outside.L_lib_2322.around PEqualNP.Outside.L_lib_2322.hx PEqualNP.Outside.L_lib_2322.vy
    simp only [hstep_eq]
  simp only [hprof_eq, haround_eq]
  constructor
  · rintro r d ⟨coef, aux, rhs, hlift⟩
    exact PEqualNP.Outside.L_lib_2322.lower_bound_proof hk hb coef aux rhs hlift
  · intro g hg1 hg2
    exact PEqualNP.Outside.L_lib_2322.upper_bound_proof hk hb hg1 hg2
