import PEqualNP.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Push

namespace PEqualNP.Outside.L_lib_1438_aux

def qVal (n m : Nat) : Nat := n + m + 10
def tVal (n m : Nat) : Nat := qVal n m * qVal n m
def uVal (n m : Nat) : Nat := tVal n m * n
def zVal (n m : Nat) : Nat := uVal n m + n + 2 * qVal n m
def rVal (n m : Nat) : Nat := zVal n m + m + 2 * qVal n m + 1

def tagL (n m j : Nat) : Finset Nat :=
  {uVal n m + j % n, uVal n m + n + (j / n) / qVal n m, uVal n m + n + qVal n m + (j / n) % qVal n m}

def tagR (n m j : Nat) : Finset Nat :=
  Finset.Ico (uVal n m) (zVal n m) ∪
    {zVal n m + j % m, zVal n m + m + (j / m) / qVal n m, zVal n m + m + qVal n m + (j / m) % qVal n m, rVal n m - 1}

def boxA (n m : Nat) (s : Fin (uVal n m + tVal n m * m)) : Finset Nat :=
  if s.val < uVal n m then insert s.val (tagL n m s.val) else tagR n m (s.val - uVal n m)

def boxB (n m : Nat) (E : Finset Nat) (s : Fin (uVal n m + tVal n m * m)) : Finset Nat :=
  if s.val < uVal n m then Finset.range (uVal n m) ∪ tagL n m s.val
  else
    let j := s.val - uVal n m
    tagR n m j ∪ (Finset.range (uVal n m)).filter (fun i => i / n ≠ j / m ∨ (i % n) * m + j % m ∉ E)

def widthF (n m : Nat) (E : Finset Nat) (k : Nat) : Prop :=
  ∃ (g h : Finset Nat → Finset Nat), Monotone g ∧ Monotone h ∧
    (∀ X ⊆ Finset.range (rVal n m), g X ⊆ Finset.range k) ∧
    (∀ Y ⊆ Finset.range k, h Y ⊆ Finset.range (rVal n m)) ∧
    ∀ i X, boxA n m i ⊆ X → X ⊆ boxB n m E i → boxA n m i ⊆ h (g X) ∧ h (g X) ⊆ boxB n m E i

def rectF (n m : Nat) (E : Finset Nat) (k : Nat) : Prop :=
  ∃ (P N : Fin k → Finset Nat),
    ∀ i < n, ∀ j < m, i * m + j ∈ E ↔ ∃ h, i ∈ P h ∧ j ∈ N h

lemma qVal_ge (n m : Nat) : 10 ≤ qVal n m := by unfold qVal; omega

lemma tVal_ge (n m : Nat) : 100 ≤ tVal n m := by
  unfold tVal
  have hq := qVal_ge n m
  calc 100 = 10 * 10 := rfl
    _ ≤ qVal n m * qVal n m := Nat.mul_le_mul hq hq

lemma overhead_lt_tVal (n m : Nat) : n + m + 4 * qVal n m + 1 ≤ tVal n m - 1 := by
  unfold tVal
  have hq := qVal_ge n m
  have h1 : 10 * qVal n m ≤ qVal n m * qVal n m := Nat.mul_le_mul_right (qVal n m) hq
  have h2 : n + m + 4 * qVal n m + 1 < 10 * qVal n m := by unfold qVal; omega
  omega

lemma tagL_sub_Ico {n m j : Nat} (hj : j < uVal n m) :
    tagL n m j ⊆ Finset.Ico (uVal n m) (zVal n m) := by
  have hn : 0 < n := by
    by_contra h0; push Not at h0
    have hn0 : n = 0 := by omega
    rw [uVal, hn0, mul_zero] at hj; omega
  have hq : 0 < qVal n m := by have := qVal_ge n m; omega
  have hmod_n : j % n < n := Nat.mod_lt j hn
  have hdiv_t : j / n < tVal n m := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj)
  have hdiv_q : (j / n) / qVal n m < qVal n m := Nat.div_lt_of_lt_mul hdiv_t
  have hmod_q : (j / n) % qVal n m < qVal n m := Nat.mod_lt _ hq
  intro x hx
  simp only [tagL, Finset.mem_insert, Finset.mem_singleton] at hx
  simp only [Finset.mem_Ico, zVal]
  generalize (j / n) / qVal n m = d1 at hdiv_q hx
  generalize (j / n) % qVal n m = m1 at hmod_q hx
  rcases hx with rfl | rfl | rfl <;> omega

lemma tagR_sub_Ico {n m j : Nat} (hj : j < tVal n m * m) :
    tagR n m j ⊆ Finset.Ico (uVal n m) (rVal n m) := by
  have hm : 0 < m := by
    by_contra h0; push Not at h0
    have hm0 : m = 0 := by omega
    rw [hm0, mul_zero] at hj; omega
  have hq : 0 < qVal n m := by have := qVal_ge n m; omega
  have hmod_m : j % m < m := Nat.mod_lt j hm
  have hdiv_t : j / m < tVal n m := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj)
  have hdiv_q : (j / m) / qVal n m < qVal n m := Nat.div_lt_of_lt_mul hdiv_t
  have hmod_q : (j / m) % qVal n m < qVal n m := Nat.mod_lt _ hq
  intro x hx
  simp only [tagR, Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at hx
  simp only [Finset.mem_Ico, rVal, zVal] at hx ⊢
  generalize (j / m) / qVal n m = d1 at hdiv_q hx
  generalize (j / m) % qVal n m = m1 at hmod_q hx
  rcases hx with ⟨h1, h2⟩ | rfl | rfl | rfl | rfl <;> omega

lemma tagL_inj {n m j1 j2 : Nat} (h1 : j1 < uVal n m) (h2 : j2 < uVal n m)
    (hsub : tagL n m j1 ⊆ tagL n m j2) : j1 = j2 := by
  have hn : 0 < n := by
    by_contra h0; push Not at h0
    have hn0 : n = 0 := by omega
    rw [uVal, hn0, mul_zero] at h1; omega
  have hq : 0 < qVal n m := by have := qVal_ge n m; omega
  have h1m := Nat.mod_lt j1 hn
  have h2m := Nat.mod_lt j2 hn
  have h1d : j1 / n < tVal n m := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h1)
  have h2d : j2 / n < tVal n m := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h2)
  have h1dq : (j1 / n) / qVal n m < qVal n m := Nat.div_lt_of_lt_mul h1d
  have h2dq : (j2 / n) / qVal n m < qVal n m := Nat.div_lt_of_lt_mul h2d
  have h1mq : (j1 / n) % qVal n m < qVal n m := Nat.mod_lt _ hq
  have h2mq : (j2 / n) % qVal n m < qVal n m := Nat.mod_lt _ hq
  have he1 : uVal n m + j1 % n ∈ tagL n m j2 := hsub (by simp [tagL])
  have he2 : uVal n m + n + (j1 / n) / qVal n m ∈ tagL n m j2 := hsub (by simp [tagL])
  have he3 : uVal n m + n + qVal n m + (j1 / n) % qVal n m ∈ tagL n m j2 := hsub (by simp [tagL])
  simp only [tagL, Finset.mem_insert, Finset.mem_singleton] at he1 he2 he3
  have hmod : j1 % n = j2 % n := by
    generalize (j1 / n) / qVal n m = d1 at h1dq he1
    generalize (j2 / n) / qVal n m = d2 at h2dq he1
    omega
  have hdq : (j1 / n) / qVal n m = (j2 / n) / qVal n m := by
    generalize (j1 / n) / qVal n m = d1 at h1dq he2 ⊢
    generalize (j2 / n) / qVal n m = d2 at h2dq he2 ⊢
    omega
  have hmq : (j1 / n) % qVal n m = (j2 / n) % qVal n m := by
    generalize (j1 / n) / qVal n m = d1 at h1dq he3
    generalize (j2 / n) / qVal n m = d2 at h2dq he3
    omega
  have hdiv : j1 / n = j2 / n := by
    rw [← Nat.div_add_mod (j1 / n) (qVal n m), ← Nat.div_add_mod (j2 / n) (qVal n m), hdq, hmq]
  rw [← Nat.div_add_mod j1 n, ← Nat.div_add_mod j2 n, hdiv, hmod]

lemma tagR_inj {n m j1 j2 : Nat} (h1 : j1 < tVal n m * m) (h2 : j2 < tVal n m * m)
    (hsub : tagR n m j1 ⊆ tagR n m j2) : j1 = j2 := by
  have hm : 0 < m := by
    by_contra h0; push Not at h0
    have hm0 : m = 0 := by omega
    rw [hm0, mul_zero] at h1; omega
  have hq : 0 < qVal n m := by have := qVal_ge n m; omega
  have h1m := Nat.mod_lt j1 hm
  have h2m := Nat.mod_lt j2 hm
  have h1d : j1 / m < tVal n m := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h1)
  have h2d : j2 / m < tVal n m := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h2)
  have h1dq : (j1 / m) / qVal n m < qVal n m := Nat.div_lt_of_lt_mul h1d
  have h2dq : (j2 / m) / qVal n m < qVal n m := Nat.div_lt_of_lt_mul h2d
  have h1mq : (j1 / m) % qVal n m < qVal n m := Nat.mod_lt _ hq
  have h2mq : (j2 / m) % qVal n m < qVal n m := Nat.mod_lt _ hq
  have he1 : zVal n m + j1 % m ∈ tagR n m j2 := hsub (by simp [tagR])
  have he2 : zVal n m + m + (j1 / m) / qVal n m ∈ tagR n m j2 := hsub (by simp [tagR])
  have he3 : zVal n m + m + qVal n m + (j1 / m) % qVal n m ∈ tagR n m j2 := hsub (by simp [tagR])
  simp only [tagR, Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton, rVal] at he1 he2 he3
  have hmod : j1 % m = j2 % m := by
    generalize (j1 / m) / qVal n m = d1 at h1dq he1
    generalize (j2 / m) / qVal n m = d2 at h2dq he1
    omega
  have hdq : (j1 / m) / qVal n m = (j2 / m) / qVal n m := by
    generalize (j1 / m) / qVal n m = d1 at h1dq he2 ⊢
    generalize (j2 / m) / qVal n m = d2 at h2dq he2 ⊢
    omega
  have hmq : (j1 / m) % qVal n m = (j2 / m) % qVal n m := by
    generalize (j1 / m) / qVal n m = d1 at h1dq he3
    generalize (j2 / m) / qVal n m = d2 at h2dq he3
    omega
  have hdiv : j1 / m = j2 / m := by
    rw [← Nat.div_add_mod (j1 / m) (qVal n m), ← Nat.div_add_mod (j2 / m) (qVal n m), hdq, hmq]
  rw [← Nat.div_add_mod j1 m, ← Nat.div_add_mod j2 m, hdiv, hmod]

lemma boxes_valid (n m : Nat) (E : Finset Nat) (i : Fin (uVal n m + tVal n m * m)) :
    boxA n m i ⊆ boxB n m E i ∧ boxB n m E i ⊆ Finset.range (rVal n m) := by
  unfold boxA boxB
  split_ifs with hi
  · constructor
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_range] at hx ⊢
      rcases hx with rfl | hx
      · exact Or.inl hi
      · exact Or.inr hx
    · intro x hx
      simp only [Finset.mem_union, Finset.mem_range] at hx ⊢
      rcases hx with hx | hx
      · unfold rVal zVal; omega
      · have hico := tagL_sub_Ico hi hx
        simp only [Finset.mem_Ico] at hico
        unfold rVal; omega
  · have hj : i.val - uVal n m < tVal n m * m := by omega
    constructor
    · exact Finset.subset_union_left
    · intro x hx
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range] at hx ⊢
      rcases hx with hx | ⟨hx, _⟩
      · have hico := tagR_sub_Ico hj hx
        exact (Finset.mem_Ico.mp hico).2
      · unfold rVal zVal; omega

lemma boxes_disjoint (n m : Nat) (E : Finset Nat) (i j : Fin (uVal n m + tVal n m * m))
    (X : Finset Nat) (hAi : boxA n m i ⊆ X) (hBi : X ⊆ boxB n m E i)
    (hAj : boxA n m j ⊆ X) (hBj : X ⊆ boxB n m E j) : i = j := by
  have hAiBj : boxA n m i ⊆ boxB n m E j := Finset.Subset.trans hAi hBj
  have hAjBi : boxA n m j ⊆ boxB n m E i := Finset.Subset.trans hAj hBi
  unfold boxA boxB at hAiBj hAjBi
  by_cases hi : i.val < uVal n m <;> by_cases hj : j.val < uVal n m
  · simp only [hi, hj, ite_true] at hAiBj
    have hsub : tagL n m i.val ⊆ tagL n m j.val := by
      intro x hx
      have hx_in := hAiBj (Finset.mem_insert_of_mem hx)
      have hx_ge : uVal n m ≤ x := (Finset.mem_Ico.mp (tagL_sub_Ico hi hx)).1
      simp only [Finset.mem_union, Finset.mem_range] at hx_in
      rcases hx_in with hlt | htag
      · omega
      · exact htag
    exact Fin.ext (tagL_inj hi hj hsub)
  · simp only [hi, hj, ite_true, ite_false] at hAjBi
    have hrm : rVal n m - 1 ∈ tagR n m (j.val - uVal n m) := by simp [tagR]
    have hrm_in := hAjBi hrm
    simp only [Finset.mem_union, Finset.mem_range] at hrm_in
    rcases hrm_in with hlt | htag
    · unfold rVal zVal at hlt; omega
    · have hlt := (Finset.mem_Ico.mp (tagL_sub_Ico hi htag)).2
      unfold rVal at hlt; omega
  · simp only [hi, hj, ite_true, ite_false] at hAiBj
    have hrm : rVal n m - 1 ∈ tagR n m (i.val - uVal n m) := by simp [tagR]
    have hrm_in := hAiBj hrm
    simp only [Finset.mem_union, Finset.mem_range] at hrm_in
    rcases hrm_in with hlt | htag
    · unfold rVal zVal at hlt; omega
    · have hlt := (Finset.mem_Ico.mp (tagL_sub_Ico hj htag)).2
      unfold rVal at hlt; omega
  · simp only [hi, hj, ite_false] at hAiBj
    have hi' : i.val - uVal n m < tVal n m * m := by omega
    have hj' : j.val - uVal n m < tVal n m * m := by omega
    have hsub : tagR n m (i.val - uVal n m) ⊆ tagR n m (j.val - uVal n m) := by
      intro x hx
      have hx_in := hAiBj hx
      have hx_ge : uVal n m ≤ x := (Finset.mem_Ico.mp (tagR_sub_Ico hi' hx)).1
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range] at hx_in
      rcases hx_in with htag | ⟨hlt, _⟩
      · exact htag
      · omega
    have heq := tagR_inj hi' hj' hsub
    exact Fin.ext (by omega)

lemma rect_imp_width {n m : Nat} {E : Finset Nat} {k : Nat} (hr : rectF n m E k) :
    widthF n m E (tVal n m * k + n + m + 4 * qVal n m + 1) := by
  obtain ⟨P, N, hPN⟩ := hr
  let t := tVal n m
  let u := uVal n m
  let r := rVal n m
  let W := t * k + n + m + 4 * qVal n m + 1
  have hru : r - u = n + m + 4 * qVal n m + 1 := by dsimp only [r, u]; unfold rVal zVal; omega
  have hW : W = t * k + (r - u) := by dsimp only [W]; omega
  let g' : Finset Nat → Finset Nat := fun X =>
    (Finset.range (t * k)).filter (fun idx =>
      ∃ (c : Fin t) (α : Fin k), idx = c.val * k + α.val ∧
        ∃ x ∈ X, x < u ∧ x / n = c.val ∧ x % n ∈ P α) ∪
    ((Finset.Ico u r).filter (fun y => y ∈ X)).image (fun y => t * k + (y - u))
  let h' : Finset Nat → Finset Nat := fun Y =>
    (Finset.range u).filter (fun y => ∀ α : Fin k, y % n ∈ P α → (y / n) * k + α.val ∈ Y) ∪
    (Finset.Ico u r).filter (fun y => t * k + (y - u) ∈ Y)
  have hg_mono : Monotone g' := by
    intro X1 X2 hX z hz
    simp only [g', Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_Ico] at hz ⊢
    rcases hz with ⟨hzr, c, α, hidx, x, hx1, hxu, hdiv, hmod⟩ | ⟨y, ⟨hy, hyX1⟩, rfl⟩
    · exact Or.inl ⟨hzr, c, α, hidx, x, hX hx1, hxu, hdiv, hmod⟩
    · exact Or.inr ⟨y, ⟨hy, hX hyX1⟩, rfl⟩
  have hh_mono : Monotone h' := by
    intro Y1 Y2 hY z hz
    simp only [h', Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hz ⊢
    rcases hz with ⟨hzu, hall⟩ | ⟨hico, hin⟩
    · exact Or.inl ⟨hzu, fun α hα => hY (hall α hα)⟩
    · exact Or.inr ⟨hico, hY hin⟩
  have hg_sub : ∀ X ⊆ Finset.range r, g' X ⊆ Finset.range W := by
    intro X _ z hz
    simp only [g', Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_range, Finset.mem_Ico] at hz ⊢
    rcases hz with ⟨hzr, _⟩ | ⟨y, ⟨⟨h1, h2⟩, _⟩, rfl⟩
    · dsimp only [W]; omega
    · rw [hW]; omega
  have hh_sub : ∀ Y ⊆ Finset.range W, h' Y ⊆ Finset.range r := by
    intro Y _ z hz
    simp only [h', Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hz ⊢
    rcases hz with ⟨hzu, _⟩ | ⟨⟨_, hzr⟩, _⟩
    · dsimp only [r, u] at *; unfold rVal zVal at *; omega
    · exact hzr
  have htag_pres : ∀ (X : Finset Nat) (y : Nat), u ≤ y → y < r → (y ∈ h' (g' X) ↔ y ∈ X) := by
    intro X y hy1 hy2
    simp only [h', Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    have hnot_lt : ¬ (y < u) := by omega
    simp only [hnot_lt, false_and, false_or, hy1, hy2, and_self, true_and]
    simp only [g', Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro (⟨hlt, _⟩ | ⟨y', ⟨⟨hy'1, _⟩, hy'X⟩, heq⟩)
      · omega
      · have : y' = y := by omega
        subst this; exact hy'X
    · intro hyX
      exact Or.inr ⟨y, ⟨⟨hy1, hy2⟩, hyX⟩, rfl⟩
  refine ⟨g', h', hg_mono, hh_mono, hg_sub, hh_sub, ?_⟩
  intro s X hAsX hXBs
  by_cases hs : s.val < u
  · have hA_eq : boxA n m s = insert s.val (tagL n m s.val) := by unfold boxA; rw [if_pos hs]
    have hB_eq : boxB n m E s = Finset.range u ∪ tagL n m s.val := by unfold boxB; rw [if_pos hs]
    constructor
    · intro y hy
      rw [hA_eq] at hy
      simp only [Finset.mem_insert] at hy
      rcases hy with rfl | hyt
      · have hsX : s.val ∈ X := hAsX (by rw [hA_eq]; exact Finset.mem_insert_self _ _)
        have hn_pos : 0 < n := by
          by_contra h0
          have hn0 : n = 0 := by omega
          have hu0 : u = 0 := by dsimp only [u]; unfold uVal; rw [hn0, mul_zero]
          omega
        have hs' : s.val < n * t := lt_of_lt_of_eq hs (mul_comm t n)
        have hdiv_t : s.val / n < t := Nat.div_lt_of_lt_mul hs'
        simp only [h', Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        left
        refine ⟨hs, fun α hα => ?_⟩
        simp only [g', Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        left
        refine ⟨?_, ⟨s.val / n, hdiv_t⟩, α, rfl, s.val, hsX, hs, rfl, hα⟩
        have h1 : (s.val / n) * k + α.val < (s.val / n + 1) * k := by
          rw [Nat.add_mul, one_mul]; omega
        have h2 : (s.val / n + 1) * k ≤ t * k := Nat.mul_le_mul_right k hdiv_t
        omega
      · have hico := tagL_sub_Ico hs hyt
        have hy1 : u ≤ y := (Finset.mem_Ico.mp hico).1
        have hy2 : y < r := by have := (Finset.mem_Ico.mp hico).2; dsimp only [r]; unfold rVal; omega
        rw [htag_pres X y hy1 hy2]
        exact hAsX (by rw [hA_eq]; exact Finset.mem_insert_of_mem hyt)
    · intro y hy
      rw [hB_eq]
      by_cases hyu : y < u
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr hyu)
      · have hyr : y < r := Finset.mem_range.mp (hh_sub (g' X) (hg_sub X (Finset.Subset.trans hXBs (boxes_valid n m E s).2)) hy)
        have hyX : y ∈ X := (htag_pres X y (by omega) hyr).mp hy
        have hyB := hXBs hyX
        rw [hB_eq] at hyB
        exact hyB
  · have hj : s.val - u < t * m := by have hlt := s.isLt; dsimp only [t, u]; omega
    have hA_eq : boxA n m s = tagR n m (s.val - u) := by unfold boxA; rw [if_neg hs]
    have hB_eq : boxB n m E s = tagR n m (s.val - u) ∪
        (Finset.range u).filter (fun i => i / n ≠ (s.val - u) / m ∨ (i % n) * m + (s.val - u) % m ∉ E) := by
      unfold boxB; rw [if_neg hs]
    constructor
    · intro y hy
      rw [hA_eq] at hy
      have hico := tagR_sub_Ico hj hy
      rw [htag_pres X y (Finset.mem_Ico.mp hico).1 (Finset.mem_Ico.mp hico).2]
      exact hAsX (by rw [hA_eq]; exact hy)
    · intro y hy
      rw [hB_eq]
      by_cases hyu : y < u
      · apply Finset.mem_union_right
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hyu, ?_⟩
        by_contra hbad
        push Not at hbad
        obtain ⟨hdiv_eq, hmemE⟩ := hbad
        have hn_pos : 0 < n := by
          by_contra h0
          have hn0 : n = 0 := by omega
          have hu0 : u = 0 := by dsimp only [u]; unfold uVal; rw [hn0, mul_zero]
          omega
        have hm_pos : 0 < m := by
          by_contra h0
          have hm0 : m = 0 := by omega
          have htm0 : t * m = 0 := by rw [hm0, mul_zero]
          omega
        obtain ⟨α, hPα, hNα⟩ := (hPN (y % n) (Nat.mod_lt y hn_pos) ((s.val - u) % m) (Nat.mod_lt _ hm_pos)).mp hmemE
        have hy_h : ∀ β : Fin k, y % n ∈ P β → (y / n) * k + β.val ∈ g' X := by
          simp only [h', Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hy
          rcases hy with ⟨_, hall⟩ | ⟨⟨hge, _⟩, _⟩
          · exact hall
          · omega
        have hin_g := hy_h α hPα
        simp only [g', Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_Ico] at hin_g
        rcases hin_g with ⟨_, c, α', hidx, x, hxX, hxu, hxdiv, hxmod⟩ | ⟨y', _, heq⟩
        · have hk_pos : 0 < k := Nat.pos_of_ne_zero (fun h0 => by have := α.isLt; omega)
          have hdiv_c : c.val = y / n := by
            have h1 : (c.val * k + α'.val) / k = c.val := by
              rw [Nat.mul_comm, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt α'.isLt, add_zero]
            have h2 : ((y / n) * k + α.val) / k = y / n := by
              rw [Nat.mul_comm, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt α.isLt, add_zero]
            rw [← h2, hidx, h1]
          have hmod_α : α' = α := by
            have h1 : (c.val * k + α'.val) % k = α'.val := by
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt α'.isLt]
            have h2 : ((y / n) * k + α.val) % k = α.val := by
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt α.isLt]
            exact Fin.ext (by rw [← h1, ← hidx, h2])
          subst hmod_α
          have hxB := hXBs hxX
          rw [hB_eq] at hxB
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range] at hxB
          rcases hxB with hxtag | ⟨_, hxcond⟩
          · have hge := (Finset.mem_Ico.mp (tagR_sub_Ico hj hxtag)).1; omega
          · rcases hxcond with hne | hnotE
            · omega
            · exact hnotE ((hPN (x % n) (Nat.mod_lt x hn_pos) ((s.val - u) % m) (Nat.mod_lt _ hm_pos)).mpr ⟨α', hxmod, hNα⟩)
        · have hdiv_t : y / n < t := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hyu)
          have h1 : (y / n) * k + α.val < (y / n + 1) * k := by rw [Nat.add_mul, one_mul]; omega
          have h2 : (y / n + 1) * k ≤ t * k := Nat.mul_le_mul_right k hdiv_t
          omega
      · have hyr : y < r := Finset.mem_range.mp (hh_sub (g' X) (hg_sub X (Finset.Subset.trans hXBs (boxes_valid n m E s).2)) hy)
        have hyX : y ∈ X := (htag_pres X y (by omega) hyr).mp hy
        have hyB := hXBs hyX
        rw [hB_eq] at hyB
        exact hyB

lemma width_imp_rect {n m : Nat} {E : Finset Nat} {k : Nat} (hw : widthF n m E k) :
    rectF n m E (k / tVal n m) := by
  by_cases hn0 : n = 0
  · refine ⟨fun _ => ∅, fun _ => ∅, fun i hi => by omega⟩
  by_cases hm0 : m = 0
  · refine ⟨fun _ => ∅, fun _ => ∅, fun i _ j hj => by omega⟩
  have hn : 0 < n := by omega
  have hm : 0 < m := by omega
  obtain ⟨g, h, hg_mono, hh_mono, hg_sub, _, hbox⟩ := hw
  let t := tVal n m
  let u := uVal n m
  have ht_pos : 0 < t := by have := tVal_ge n m; omega
  let leftIdx (c a : Nat) (hc : c < t) (ha : a < n) : Fin (u + t * m) :=
    ⟨c * n + a, by
      have h1 : c * n + a < (c + 1) * n := by rw [Nat.add_mul, one_mul]; omega
      have h2 : (c + 1) * n ≤ t * n := Nat.mul_le_mul_right n hc
      dsimp only [t, u] at *; unfold uVal; omega⟩
  let rightIdx (c b : Nat) (hc : c < t) (hb : b < m) : Fin (u + t * m) :=
    ⟨u + (c * m + b), by
      have h1 : c * m + b < (c + 1) * m := by rw [Nat.add_mul, one_mul]; omega
      have h2 : (c + 1) * m ≤ t * m := Nat.mul_le_mul_right m hc
      omega⟩
  have hcross_sub : ∀ (c1 c2 a b : Nat) (hc1 : c1 < t) (hc2 : c2 < t) (ha : a < n) (hb : b < m),
      c1 ≠ c2 → boxA n m (leftIdx c1 a hc1 ha) ⊆ boxB n m E (rightIdx c2 b hc2 hb) := by
    intro c1 c2 a b hc1 hc2 ha hb hne
    have hl_lt : (leftIdx c1 a hc1 ha).val < u := by
      dsimp only [leftIdx, t, u] at *
      have h1 : c1 * n + a < (c1 + 1) * n := by rw [Nat.add_mul, one_mul]; omega
      have h2 : (c1 + 1) * n ≤ tVal n m * n := Nat.mul_le_mul_right n hc1
      unfold uVal; omega
    have hr_ge : ¬ ((rightIdx c2 b hc2 hb).val < u) := by dsimp only [rightIdx]; omega
    unfold boxA boxB
    rw [if_pos hl_lt, if_neg hr_ge]
    intro x hx
    simp only [Finset.mem_insert] at hx
    rcases hx with rfl | hxt
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl_lt, Or.inl ?_⟩)
      dsimp only [leftIdx, rightIdx, u] at *
      have h1 : (c1 * n + a) / n = c1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt ha, add_zero]
      have h2 : (uVal n m + (c2 * m + b) - uVal n m) / m = c2 := by
        rw [Nat.add_sub_cancel_left, Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hb, add_zero]
      omega
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (tagL_sub_Ico hl_lt hxt))
  let active (c : Fin t) (β : Fin k) : Prop :=
    ∃ (a : Fin n) (b : Fin m), a.val * m + b.val ∈ E ∧
      β.val ∈ g (boxA n m (leftIdx c.val a.val c.isLt a.isLt)) ∧
      β.val ∉ g (boxB n m E (rightIdx c.val b.val c.isLt b.isLt))
  let Act (c : Fin t) : Finset (Fin k) :=
    (Finset.univ : Finset (Fin k)).filter (fun β => @decide (active c β) (Classical.propDecidable _) = true)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin t)) : Set (Fin t)) Act := by
    intro c1 _ c2 _ hne
    change Disjoint (Act c1) (Act c2)
    rw [Finset.disjoint_left]
    intro β h1 h2
    simp only [Act, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at h1 h2
    obtain ⟨a1, _, _, hβ_in, _⟩ := h1
    obtain ⟨_, b2, _, _, hβ_out⟩ := h2
    have hsub := hcross_sub c1.val c2.val a1.val b2.val c1.isLt c2.isLt a1.isLt b2.isLt (fun h => hne (Fin.ext h))
    exact hβ_out (hg_mono hsub hβ_in)
  have hsum_le : (Finset.univ : Finset (Fin t)).sum (fun c => (Act c).card) ≤ k := by
    rw [← Finset.card_biUnion (fun c1 h1 c2 h2 hne => hdisj h1 h2 hne)]
    calc ((Finset.univ : Finset (Fin t)).biUnion Act).card
        ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = k := by simp
  have hex_c0 : ∃ c0 : Fin t, (Act c0).card ≤ k / t := by
    by_contra hall
    push Not at hall
    have hge : t * (k / t + 1) ≤ (Finset.univ : Finset (Fin t)).sum (fun c => (Act c).card) := by
      have h1 : (Finset.univ : Finset (Fin t)).sum (fun _ => k / t + 1) ≤
          (Finset.univ : Finset (Fin t)).sum (fun c => (Act c).card) :=
        Finset.sum_le_sum (fun c _ => hall c)
      simpa [Finset.sum_const, Finset.card_fin] using h1
    have hdm := Nat.div_add_mod k t
    have hmod_lt := Nat.mod_lt k ht_pos
    rw [Nat.mul_add, mul_one] at hge
    omega
  obtain ⟨c0, hc0_card⟩ := hex_c0
  let L := (Act c0).toList
  have hL_len : L.length ≤ k / t := by rw [Finset.length_toList]; exact hc0_card
  let P : Fin (k / t) → Finset Nat := fun idx =>
    if hi : idx.val < L.length then
      (Finset.range n).filter (fun a =>
        if ha : a < n then (L[idx.val]'hi).val ∈ g (boxA n m (leftIdx c0.val a c0.isLt ha)) else false)
    else ∅
  let N : Fin (k / t) → Finset Nat := fun idx =>
    if hi : idx.val < L.length then
      (Finset.range m).filter (fun b =>
        if hb : b < m then (L[idx.val]'hi).val ∉ g (boxB n m E (rightIdx c0.val b c0.isLt hb)) else false)
    else ∅
  refine ⟨P, N, ?_⟩
  intro a ha b hb
  constructor
  · intro hmemE
    have hnot_sub : ¬ (g (boxA n m (leftIdx c0.val a c0.isLt ha)) ⊆ g (boxB n m E (rightIdx c0.val b c0.isLt hb))) := by
      intro hsub_g
      have hsub_hg : h (g (boxA n m (leftIdx c0.val a c0.isLt ha))) ⊆ h (g (boxB n m E (rightIdx c0.val b c0.isLt hb))) :=
        hh_mono hsub_g
      have hA_valid := (boxes_valid n m E (leftIdx c0.val a c0.isLt ha)).1
      have hB_valid := (boxes_valid n m E (rightIdx c0.val b c0.isLt hb)).1
      have h1 := (hbox (leftIdx c0.val a c0.isLt ha) _ (Finset.Subset.refl _) hA_valid).1
      have h2 := (hbox (rightIdx c0.val b c0.isLt hb) _ hB_valid (Finset.Subset.refl _)).2
      have hAB : boxA n m (leftIdx c0.val a c0.isLt ha) ⊆ boxB n m E (rightIdx c0.val b c0.isLt hb) :=
        Finset.Subset.trans h1 (Finset.Subset.trans hsub_hg h2)
      have hl_lt : (leftIdx c0.val a c0.isLt ha).val < u := by
        dsimp only [leftIdx, t, u] at *
        have h1' : c0.val * n + a < (c0.val + 1) * n := by rw [Nat.add_mul, one_mul]; omega
        have h2' : (c0.val + 1) * n ≤ tVal n m * n := Nat.mul_le_mul_right n c0.isLt
        unfold uVal; omega
      have hr_ge : ¬ ((rightIdx c0.val b c0.isLt hb).val < u) := by dsimp only [rightIdx]; omega
      have hx_inA : c0.val * n + a ∈ boxA n m (leftIdx c0.val a c0.isLt ha) := by
        unfold boxA; rw [if_pos hl_lt]; exact Finset.mem_insert_self _ _
      have hx_inB := hAB hx_inA
      unfold boxB at hx_inB
      rw [if_neg hr_ge] at hx_inB
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range] at hx_inB
      rcases hx_inB with htag | ⟨_, hcond⟩
      · have hrm_lt : u + (c0.val * m + b) - uVal n m < tVal n m * m := by
          have h1' : c0.val * m + b < (c0.val + 1) * m := by rw [Nat.add_mul, one_mul]; omega
          have h2' : (c0.val + 1) * m ≤ tVal n m * m := Nat.mul_le_mul_right m c0.isLt
          dsimp only [u] at *; omega
        have hge := (Finset.mem_Ico.mp (tagR_sub_Ico hrm_lt htag)).1
        dsimp only [leftIdx, u] at hl_lt; omega
      · dsimp only [rightIdx] at hcond
        have hdiv1 : (c0.val * n + a) / n = c0.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt ha, add_zero]
        have hmod1 : (c0.val * n + a) % n = a := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
        have hdiv2 : (u + (c0.val * m + b) - u) / m = c0.val := by
          rw [Nat.add_sub_cancel_left, Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hb, add_zero]
        have hmod2 : (u + (c0.val * m + b) - u) % m = b := by
          rw [Nat.add_sub_cancel_left, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
        rw [hdiv1, hdiv2, hmod1, hmod2] at hcond
        rcases hcond with hne | hnotE
        · exact hne rfl
        · exact hnotE hmemE
    rw [Finset.not_subset] at hnot_sub
    obtain ⟨β_nat, hβ_in, hβ_out⟩ := hnot_sub
    have hA_sub_r : boxA n m (leftIdx c0.val a c0.isLt ha) ⊆ Finset.range (rVal n m) :=
      Finset.Subset.trans (boxes_valid n m E _).1 (boxes_valid n m E _).2
    have hβ_lt : β_nat < k := Finset.mem_range.mp (hg_sub _ hA_sub_r hβ_in)
    let β : Fin k := ⟨β_nat, hβ_lt⟩
    have hβ_act : β ∈ Act c0 := by
      simp only [Act, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hmemE, hβ_in, hβ_out⟩
    have hβ_L : β ∈ L := Finset.mem_toList.mpr hβ_act
    obtain ⟨idx, hidx_lt, hL_eq⟩ := List.mem_iff_getElem.mp hβ_L
    refine ⟨⟨idx, lt_of_lt_of_le hidx_lt hL_len⟩, ?_, ?_⟩
    · simp only [P, hidx_lt, dite_true, Finset.mem_filter, Finset.mem_range, ha, hL_eq]
      exact ⟨trivial, hβ_in⟩
    · simp only [N, hidx_lt, dite_true, Finset.mem_filter, Finset.mem_range, hb, hL_eq]
      exact ⟨trivial, hβ_out⟩
  · rintro ⟨idx, haP, hbN⟩
    by_cases hidx : idx.val < L.length
    · simp only [P, N, hidx, dite_true, Finset.mem_filter, Finset.mem_range, ha, hb] at haP hbN
      by_contra hnotE
      have hl_lt : (leftIdx c0.val a c0.isLt ha).val < u := by
        dsimp only [leftIdx, t, u] at *
        have h1' : c0.val * n + a < (c0.val + 1) * n := by rw [Nat.add_mul, one_mul]; omega
        have h2' : (c0.val + 1) * n ≤ tVal n m * n := Nat.mul_le_mul_right n c0.isLt
        unfold uVal; omega
      have hr_ge : ¬ ((rightIdx c0.val b c0.isLt hb).val < u) := by dsimp only [rightIdx]; omega
      have hAB : boxA n m (leftIdx c0.val a c0.isLt ha) ⊆ boxB n m E (rightIdx c0.val b c0.isLt hb) := by
        unfold boxA boxB
        rw [if_pos hl_lt, if_neg hr_ge]
        intro x hx
        simp only [Finset.mem_insert] at hx
        rcases hx with rfl | hxt
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl_lt, Or.inr ?_⟩)
          dsimp only [leftIdx, rightIdx, u] at *
          have hmod1 : (c0.val * n + a) % n = a := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
          have hmod2 : (uVal n m + (c0.val * m + b) - uVal n m) % m = b := by
            rw [Nat.add_sub_cancel_left, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
          rw [hmod1, hmod2]
          exact hnotE
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (tagL_sub_Ico hl_lt hxt))
      exact hbN.2 (hg_mono hAB haP.2)
    · simp only [P, hidx, dite_false, Finset.notMem_empty] at haP

end PEqualNP.Outside.L_lib_1438_aux

open PEqualNP.Outside.L_lib_1438_aux in
theorem PEqualNP.Outside.L_lib_1438 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (n m : Nat) (E : Finset Nat), E ⊆ Finset.range (n*m) →
  let q := n+m+10
  let t := q*q
  let u := t*n
  let z := u+n+2*q
  let r := z+m+2*q+1
  let tagL := fun j : Nat => ({u+j % n,u+n+(j/n)/q,u+n+q+(j/n) % q} : Finset Nat)
  let tagR := fun j : Nat => (Finset.Ico u z) ∪ ({z+j % m,z+m+(j/m)/q,z+m+q+(j/m) % q,r-1} : Finset Nat)
  let A := fun (s : Fin (u+t*m)) => if s.val<u then insert s.val (tagL s.val) else tagR (s.val-u)
  let B := fun (s : Fin (u+t*m)) => if s.val<u then Finset.range u ∪ tagL s.val else
    let j := s.val-u
    tagR j ∪ (Finset.range u).filter (fun i => i/n ≠ j/m ∨ (i % n)*m+j % m ∉ E)
  let width := fun (k : Nat) => ∃ (g h : Finset Nat → Finset Nat), Monotone g ∧ Monotone h ∧
    (∀ X ⊆ Finset.range r, g X ⊆ Finset.range k) ∧ (∀ Y ⊆ Finset.range k, h Y ⊆ Finset.range r) ∧
    ∀ i X, A i ⊆ X → X ⊆ B i → A i ⊆ h (g X) ∧ h (g X) ⊆ B i
  let rect := fun k : Nat => ∃ (P N : Fin k → Finset Nat),
    ∀ i < n, ∀ j < m, i*m+j ∈ E ↔ ∃ h, i ∈ P h ∧ j ∈ N h
  (∀ i, A i ⊆ B i ∧ B i ⊆ Finset.range r) ∧
  (∀ i j X, A i ⊆ X → X ⊆ B i → A j ⊆ X → X ⊆ B j → i=j) ∧
  (∀ k, rect k → width (t*k+n+m+4*q+1)) ∧ (∀ k, width k → rect (k/t)) ∧
  ∀ k, rect k ↔ width (t*(k+1)-1)) := by
  intro n m E _
  have hA_eq : ∀ s : Fin ((n+m+10)*(n+m+10)*n + (n+m+10)*(n+m+10)*m),
      (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
       let q := n+m+10
       let t := q*q
       let u := t*n
       let z := u+n+2*q
       let r := z+m+2*q+1
       let tagL := fun j : Nat => ({u+j % n,u+n+(j/n)/q,u+n+q+(j/n) % q} : Finset Nat)
       let tagR := fun j : Nat => (Finset.Ico u z) ∪ ({z+j % m,z+m+(j/m)/q,z+m+q+(j/m) % q,r-1} : Finset Nat)
       if s.val<u then insert s.val (tagL s.val) else tagR (s.val-u)) = boxA n m s := by
    intro s
    dsimp only
    unfold boxA tagL tagR rVal zVal uVal tVal qVal
    split_ifs <;> (ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton])
  have hB_eq : ∀ s : Fin ((n+m+10)*(n+m+10)*n + (n+m+10)*(n+m+10)*m),
      (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
       let q := n+m+10
       let t := q*q
       let u := t*n
       let z := u+n+2*q
       let r := z+m+2*q+1
       let tagL := fun j : Nat => ({u+j % n,u+n+(j/n)/q,u+n+q+(j/n) % q} : Finset Nat)
       let tagR := fun j : Nat => (Finset.Ico u z) ∪ ({z+j % m,z+m+(j/m)/q,z+m+q+(j/m) % q,r-1} : Finset Nat)
       if s.val<u then Finset.range u ∪ tagL s.val else
         let j := s.val-u
         tagR j ∪ (Finset.range u).filter (fun i => i/n ≠ j/m ∨ (i % n)*m+j % m ∉ E)) = boxB n m E s := by
    intro s
    dsimp only
    unfold boxB tagL tagR rVal zVal uVal tVal qVal
    split_ifs <;> (ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter])
  dsimp only at hA_eq hB_eq ⊢
  simp only [hA_eq, hB_eq]
  refine ⟨boxes_valid n m E, boxes_disjoint n m E, fun k hr => rect_imp_width hr,
          fun k hw => width_imp_rect hw, fun k => ?_⟩
  constructor
  · intro hr
    have hw := rect_imp_width (n := n) (m := m) (E := E) hr
    obtain ⟨g, h, hg, hh, hgs, hhs, hbox⟩ := hw
    have hle : tVal n m * k + n + m + 4 * qVal n m + 1 ≤ tVal n m * (k + 1) - 1 := by
      have hov := overhead_lt_tVal n m
      have ht := tVal_ge n m
      rw [Nat.mul_add, mul_one]; omega
    let h2 : Finset Nat → Finset Nat := fun Y => h (Y ∩ Finset.range (tVal n m * k + n + m + 4 * qVal n m + 1))
    refine ⟨g, h2, hg, fun Y1 Y2 hY => hh (Finset.inter_subset_inter_right hY),
            fun X hX => Finset.Subset.trans (hgs X hX) (Finset.range_mono hle),
            fun Y _ => hhs _ Finset.inter_subset_right, ?_⟩
    intro i X hAX hXB
    have hX_sub_r : X ⊆ Finset.range (rVal n m) := Finset.Subset.trans hXB (boxes_valid n m E i).2
    have hgX_eq : g X ∩ Finset.range (tVal n m * k + n + m + 4 * qVal n m + 1) = g X :=
      Finset.inter_eq_left.mpr (hgs X hX_sub_r)
    dsimp only [h2]
    rw [hgX_eq]
    exact hbox i X hAX hXB
  · intro hw
    have hr := width_imp_rect (n := n) (m := m) (E := E) hw
    have hdiv : ((n + m + 10) * (n + m + 10) * (k + 1) - 1) / tVal n m = k := by
      change (tVal n m * (k + 1) - 1) / tVal n m = k
      have ht := tVal_ge n m
      have h1 : tVal n m * (k + 1) - 1 = tVal n m * k + (tVal n m - 1) := by
        rw [Nat.mul_add, mul_one]; omega
      rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    rw [hdiv] at hr
    exact hr
