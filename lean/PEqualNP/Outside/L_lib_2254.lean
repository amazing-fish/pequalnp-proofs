import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2254

private def ink (t : Int) : Fin 3 :=
  Fin.ofNat 3 (t % 3).toNat

private def step (u v : Fin 3) : Int :=
  if (u.val + 1) % 3 = v.val then 1 else -1

private lemma ink_val_int (t : Int) : ((ink t).val : Int) = t % 3 := by
  dsimp only [ink]
  have h0 : 0 ≤ t % 3 := Int.emod_nonneg t (by decide)
  have h3 : t % 3 < 3 := Int.emod_lt_of_pos t (by decide)
  have hto : ((t % 3).toNat : Int) = t % 3 := Int.toNat_of_nonneg h0
  have hlt : (t % 3).toNat < 3 := by omega
  simp only [Fin.val_ofNat, Nat.mod_eq_of_lt hlt, hto]

private lemma ink_eq_iff (a b : Int) : ink a = ink b ↔ a % 3 = b % 3 := by
  constructor
  · intro h
    have hv := congrArg (fun x : Fin 3 => (x.val : Int)) h
    simpa only [ink_val_int] using hv
  · intro h
    apply Fin.ext
    have ha := ink_val_int a
    have hb := ink_val_int b
    omega

private lemma ink_ne_of_abs_sub_eq_one {a b : Int} (h : |a - b| = 1) : ink a ≠ ink b := by
  intro hEq
  rw [ink_eq_iff] at hEq
  rcases abs_eq (by decide : (0 : Int) ≤ 1) |>.mp h with h1 | h1 <;> omega

private lemma step_ink_of_abs_sub_eq_one {a b : Int} (h : |a - b| = 1) :
    step (ink a) (ink b) = b - a := by
  dsimp only [step]
  have ha := ink_val_int a
  have hb := ink_val_int b
  rcases abs_eq (by decide : (0 : Int) ≤ 1) |>.mp h with h1 | h1
  · have hne : ¬ (((ink a).val + 1) % 3 = (ink b).val) := by omega
    rw [if_neg hne]; omega
  · have heq : ((ink a).val + 1) % 3 = (ink b).val := by omega
    rw [if_pos heq]; omega

private lemma step_antisymm {u v : Fin 3} (h : u ≠ v) : step v u = -step u v := by
  fin_cases u <;> fin_cases v <;> simp_all [step]

private lemma step_dvd_three {u v : Fin 3} (h : u ≠ v) :
    (3 : Int) ∣ (step u v - ((v.val : Int) - (u.val : Int))) := by
  fin_cases u <;> fin_cases v <;> simp_all [step]

private lemma step_le_one (u v : Fin 3) : step u v ≤ 1 := by
  dsimp only [step]; split_ifs <;> decide

private lemma step_ge_neg_one (u v : Fin 3) : -1 ≤ step u v := by
  dsimp only [step]; split_ifs <;> decide

private lemma step_sub_one_even (u v : Fin 3) : (2 : Int) ∣ (step u v - 1) := by
  dsimp only [step]; split_ifs <;> norm_num

private lemma curl_zero {u0 u1 u2 u3 : Fin 3}
    (h01 : u0 ≠ u1) (h12 : u1 ≠ u2) (h32 : u3 ≠ u2) (h03 : u0 ≠ u3) :
    step u0 u1 + step u1 u2 - step u3 u2 - step u0 u3 = 0 := by
  set s := step u0 u1 + step u1 u2 - step u3 u2 - step u0 u3
  have hs : s = step u0 u1 + step u1 u2 + step u2 u3 + step u3 u0 := by
    dsimp only [s]
    rw [step_antisymm h32, step_antisymm h03]
    ring
  have hd3 : (3 : Int) ∣ s := by
    have hsum : (3 : Int) ∣
        ((step u0 u1 - ((u1.val : Int) - (u0.val : Int))) +
         (step u1 u2 - ((u2.val : Int) - (u1.val : Int))) +
         (step u2 u3 - ((u3.val : Int) - (u2.val : Int))) +
         (step u3 u0 - ((u0.val : Int) - (u3.val : Int)))) :=
      dvd_add (dvd_add (dvd_add (step_dvd_three h01) (step_dvd_three h12))
        (step_dvd_three h32.symm)) (step_dvd_three h03.symm)
    have heq : (step u0 u1 - ((u1.val : Int) - (u0.val : Int))) +
         (step u1 u2 - ((u2.val : Int) - (u1.val : Int))) +
         (step u2 u3 - ((u3.val : Int) - (u2.val : Int))) +
         (step u3 u0 - ((u0.val : Int) - (u3.val : Int))) = s := by
      rw [hs]; ring
    rwa [heq] at hsum
  have hd2 : (2 : Int) ∣ s := by
    have hsum : (2 : Int) ∣
        ((step u0 u1 - 1) + (step u1 u2 - 1) + (step u2 u3 - 1) + (step u3 u0 - 1)) :=
      dvd_add (dvd_add (dvd_add (step_sub_one_even u0 u1) (step_sub_one_even u1 u2))
        (step_sub_one_even u2 u3)) (step_sub_one_even u3 u0)
    have htot := dvd_add hsum (⟨2, by norm_num⟩ : (2 : Int) ∣ 4)
    have heq : ((step u0 u1 - 1) + (step u1 u2 - 1) + (step u2 u3 - 1) + (step u3 u0 - 1)) + 4 = s := by
      rw [hs]; ring
    rwa [heq] at htot
  have hle : s ≤ 4 := by
    rw [hs]; linarith [step_le_one u0 u1, step_le_one u1 u2, step_le_one u2 u3, step_le_one u3 u0]
  have hge : -4 ≤ s := by
    rw [hs]; linarith [step_ge_neg_one u0 u1, step_ge_neg_one u1 u2, step_ge_neg_one u2 u3, step_ge_neg_one u3 u0]
  rcases hd3 with ⟨q3, hq3⟩
  rcases hd2 with ⟨q2, hq2⟩
  omega

private lemma fin3_forced {u v w : Fin 3} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (x : Fin 3) (hxu : x ≠ u) (hxw : x ≠ w) : x = v := by
  have h1 : u.val ≠ v.val := fun h => huv (Fin.ext h)
  have h2 : v.val ≠ w.val := fun h => hvw (Fin.ext h)
  have h3 : u.val ≠ w.val := fun h => huw (Fin.ext h)
  have h4 : x.val ≠ u.val := fun h => hxu (Fin.ext h)
  have h5 : x.val ≠ w.val := fun h => hxw (Fin.ext h)
  exact Fin.ext (by omega)

private lemma cycle8_values {u0 u1 u2 u3 u4 u5 u6 u7 : Fin 3}
    (h01 : u0 ≠ u1) (h12 : u1 ≠ u2) (h23 : u2 ≠ u3) (h34 : u3 ≠ u4)
    (h54 : u5 ≠ u4) (h65 : u6 ≠ u5) (h76 : u7 ≠ u6) (h07 : u0 ≠ u7) :
    let s := step u0 u1 + step u1 u2 + step u2 u3 + step u3 u4 -
             step u5 u4 - step u6 u5 - step u7 u6 - step u0 u7
    s = -6 ∨ s = 0 ∨ s = 6 := by
  intro s
  have hs : s = step u0 u1 + step u1 u2 + step u2 u3 + step u3 u4 +
      step u4 u5 + step u5 u6 + step u6 u7 + step u7 u0 := by
    dsimp only [s]
    rw [step_antisymm h54, step_antisymm h65, step_antisymm h76, step_antisymm h07]
    ring
  have hd3 : (3 : Int) ∣ s := by
    have hsum : (3 : Int) ∣
        ((step u0 u1 - ((u1.val : Int) - (u0.val : Int))) +
         (step u1 u2 - ((u2.val : Int) - (u1.val : Int))) +
         (step u2 u3 - ((u3.val : Int) - (u2.val : Int))) +
         (step u3 u4 - ((u4.val : Int) - (u3.val : Int))) +
         (step u4 u5 - ((u5.val : Int) - (u4.val : Int))) +
         (step u5 u6 - ((u6.val : Int) - (u5.val : Int))) +
         (step u6 u7 - ((u7.val : Int) - (u6.val : Int))) +
         (step u7 u0 - ((u0.val : Int) - (u7.val : Int)))) :=
      dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add
        (step_dvd_three h01) (step_dvd_three h12)) (step_dvd_three h23))
        (step_dvd_three h34)) (step_dvd_three h54.symm)) (step_dvd_three h65.symm))
        (step_dvd_three h76.symm)) (step_dvd_three h07.symm)
    have heq : (step u0 u1 - ((u1.val : Int) - (u0.val : Int))) +
         (step u1 u2 - ((u2.val : Int) - (u1.val : Int))) +
         (step u2 u3 - ((u3.val : Int) - (u2.val : Int))) +
         (step u3 u4 - ((u4.val : Int) - (u3.val : Int))) +
         (step u4 u5 - ((u5.val : Int) - (u4.val : Int))) +
         (step u5 u6 - ((u6.val : Int) - (u5.val : Int))) +
         (step u6 u7 - ((u7.val : Int) - (u6.val : Int))) +
         (step u7 u0 - ((u0.val : Int) - (u7.val : Int))) = s := by
      rw [hs]; ring
    rwa [heq] at hsum
  have hd2 : (2 : Int) ∣ s := by
    have hsum : (2 : Int) ∣
        ((step u0 u1 - 1) + (step u1 u2 - 1) + (step u2 u3 - 1) + (step u3 u4 - 1) +
         (step u4 u5 - 1) + (step u5 u6 - 1) + (step u6 u7 - 1) + (step u7 u0 - 1)) :=
      dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add
        (step_sub_one_even u0 u1) (step_sub_one_even u1 u2)) (step_sub_one_even u2 u3))
        (step_sub_one_even u3 u4)) (step_sub_one_even u4 u5)) (step_sub_one_even u5 u6))
        (step_sub_one_even u6 u7)) (step_sub_one_even u7 u0)
    have h8 : (2 : Int) ∣ 8 := ⟨4, by norm_num⟩
    have htot := dvd_add hsum h8
    have heq : ((step u0 u1 - 1) + (step u1 u2 - 1) + (step u2 u3 - 1) + (step u3 u4 - 1) +
         (step u4 u5 - 1) + (step u5 u6 - 1) + (step u6 u7 - 1) + (step u7 u0 - 1)) + 8 = s := by
      rw [hs]; ring
    rwa [heq] at htot
  have hle : s ≤ 8 := by
    rw [hs]
    linarith [step_le_one u0 u1, step_le_one u1 u2, step_le_one u2 u3, step_le_one u3 u4,
              step_le_one u4 u5, step_le_one u5 u6, step_le_one u6 u7, step_le_one u7 u0]
  have hge : -8 ≤ s := by
    rw [hs]
    linarith [step_ge_neg_one u0 u1, step_ge_neg_one u1 u2, step_ge_neg_one u2 u3, step_ge_neg_one u3 u4,
              step_ge_neg_one u4 u5, step_ge_neg_one u5 u6, step_ge_neg_one u6 u7, step_ge_neg_one u7 u0]
  rcases hd3 with ⟨q3, hq3⟩
  rcases hd2 with ⟨q2, hq2⟩
  omega

private abbrev J (k : Nat) := Fin (4 * k + 2 + 1)
private abbrev V (k : Nat) := J k × J k

private def adj {k : Nat} (p q : V k) : Prop :=
  (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
  (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val))

private def keep {k : Nat} (hole : Bool) (p : V k) : Prop :=
  hole = false ∨ p.1.val ≠ 2 * k + 1 ∨ p.2.val ≠ 2 * k + 1

private def edges {k : Nat} (hole : Bool) (p q : V k) : Prop :=
  keep hole p ∧ keep hole q ∧ adj p q

private def pins {k : Nat} (S : Finset (J k)) (a b : J k → Fin 3) (f : V k → Fin 3) : Prop :=
  (∀ x : J k, f (x, 0) = a x ∧ f (x, Fin.last (4 * k + 2)) = b x) ∧
  ∀ y ∈ S, f (0, y) = ink (y.val : Int)

private def locks {k : Nat} (S : Finset (J k)) : Prop :=
  ∀ i j : J k, 0 < i.val → j.val = i.val + 1 → j.val < 4 * k + 2 → i ∈ S ∨ j ∈ S

private def rim {k : Nat} (f : V k → Fin 3) : Int :=
  ∑ i : Fin (4 * k + 2),
    (step (f (i.castSucc, 0)) (f (i.succ, 0)) +
     step (f (Fin.last (4 * k + 2), i.castSucc)) (f (Fin.last (4 * k + 2), i.succ)) -
     step (f (i.castSucc, Fin.last (4 * k + 2))) (f (i.succ, Fin.last (4 * k + 2))) -
     step (f (0, i.castSucc)) (f (0, i.succ)))

private def height {k : Nat} (upper : Bool) (A : Finset (Fin k)) (x : J k) : Int :=
  if x.val % 2 = 0 then 0
  else if x.val < 2 * k + 1 then
    if ∃ i ∈ A, x.val = 2 * i.val + 1 then 1 else -1
  else if x.val = 2 * k + 1 then
    if upper then 1 else -1
  else 1

private lemma height_zero {k : Nat} (upper : Bool) (A : Finset (Fin k)) :
    height upper A 0 = 0 := by
  simp [height]

private lemma height_last {k : Nat} (upper : Bool) (A : Finset (Fin k)) :
    height upper A (Fin.last (4 * k + 2)) = 0 := by
  have hmod : (Fin.last (4 * k + 2) : J k).val % 2 = 0 := by simp; omega
  dsimp only [height]
  rw [if_pos hmod]

private lemma height_abs_step {k : Nat} (upper : Bool) (A : Finset (Fin k)) (i : Fin (4 * k + 2)) :
    |height upper A i.castSucc - height upper A i.succ| = 1 := by
  dsimp only [height]
  have hval : i.succ.val = i.castSucc.val + 1 := by simp
  by_cases he : i.castSucc.val % 2 = 0
  · have ho : i.succ.val % 2 ≠ 0 := by omega
    rw [if_pos he, if_neg ho]
    split_ifs <;> decide
  · have ho : i.succ.val % 2 = 0 := by omega
    rw [if_neg he, if_pos ho]
    split_ifs <;> decide

private lemma fin_telescope {n : Nat} (g : Fin (n + 1) → Int) :
    (∑ i : Fin n, (g i.succ - g i.castSucc)) = g (Fin.last n) - g 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hcongr : (∑ i : Fin m, (g i.castSucc.succ - g i.castSucc.castSucc)) =
        ∑ i : Fin m, (g i.succ.castSucc - g i.castSucc.castSucc) := by
      apply Finset.sum_congr rfl; intro i _
      have heq : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
      rw [heq]
    rw [hcongr, ih (fun j => g j.castSucc)]
    have h2 : (Fin.last m).succ = Fin.last m.succ := Fin.ext (by simp)
    have h3 : (0 : Fin (m + 1)).castSucc = 0 := Fin.ext (by simp)
    rw [h2, h3]
    ring

private def colSum {k : Nat} (f : V k → Fin 3) (x : J k) : Int :=
  ∑ y : Fin (4 * k + 2), step (f (x, y.castSucc)) (f (x, y.succ))

private def curl {k : Nat} (f : V k → Fin 3) (x y : Fin (4 * k + 2)) : Int :=
  step (f (x.castSucc, y.castSucc)) (f (x.succ, y.castSucc)) +
  step (f (x.succ, y.castSucc)) (f (x.succ, y.succ)) -
  step (f (x.castSucc, y.succ)) (f (x.succ, y.succ)) -
  step (f (x.castSucc, y.castSucc)) (f (x.castSucc, y.succ))

private lemma sum_curl_col {k : Nat} (f : V k → Fin 3) (x : Fin (4 * k + 2)) :
    (∑ y : Fin (4 * k + 2), curl f x y) =
      step (f (x.castSucc, 0)) (f (x.succ, 0)) -
      step (f (x.castSucc, Fin.last (4 * k + 2))) (f (x.succ, Fin.last (4 * k + 2))) +
      colSum f x.succ - colSum f x.castSucc := by
  have hsplit : ∀ y : Fin (4 * k + 2),
      curl f x y =
        -(step (f (x.castSucc, y.succ)) (f (x.succ, y.succ)) -
          step (f (x.castSucc, y.castSucc)) (f (x.succ, y.castSucc))) +
        (step (f (x.succ, y.castSucc)) (f (x.succ, y.succ)) -
         step (f (x.castSucc, y.castSucc)) (f (x.castSucc, y.succ))) := by
    intro y; dsimp only [curl]; ring
  rw [Finset.sum_congr rfl (fun y _ => hsplit y), Finset.sum_add_distrib, Finset.sum_neg_distrib,
      fin_telescope (fun y => step (f (x.castSucc, y)) (f (x.succ, y))),
      Finset.sum_sub_distrib]
  dsimp only [colSum]
  ring

private lemma sum_curl_all_eq_rim {k : Nat} (f : V k → Fin 3) :
    (∑ x : Fin (4 * k + 2), ∑ y : Fin (4 * k + 2), curl f x y) = rim f := by
  rw [Finset.sum_congr rfl (fun x _ => sum_curl_col f x)]
  have hsplit : ∀ x : Fin (4 * k + 2),
      step (f (x.castSucc, 0)) (f (x.succ, 0)) -
      step (f (x.castSucc, Fin.last (4 * k + 2))) (f (x.succ, Fin.last (4 * k + 2))) +
      colSum f x.succ - colSum f x.castSucc =
      (step (f (x.castSucc, 0)) (f (x.succ, 0)) -
       step (f (x.castSucc, Fin.last (4 * k + 2))) (f (x.succ, Fin.last (4 * k + 2)))) +
      (colSum f x.succ - colSum f x.castSucc) := by
    intro x; ring
  rw [Finset.sum_congr rfl (fun x _ => hsplit x), Finset.sum_add_distrib,
      fin_telescope (colSum f)]
  dsimp only [rim, colSum]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

private lemma colSum_le_D {k : Nat} (f : V k → Fin 3) (x : J k) :
    colSum f x ≤ (4 * k + 2 : Int) := by
  dsimp only [colSum]
  calc (∑ y : Fin (4 * k + 2), step (f (x, y.castSucc)) (f (x, y.succ)))
      ≤ ∑ _y : Fin (4 * k + 2), (1 : Int) := Finset.sum_le_sum (fun y _ => step_le_one _ _)
    _ = (4 * k + 2 : Int) := by simp

private lemma sum_prefix_height {k : Nat} (upper : Bool) (A : Finset (Fin k)) (off : Int)
    (X : Nat) (hX : X ≤ 4 * k + 2) :
    (∑ x ∈ Finset.univ.filter (fun x : Fin (4 * k + 2) => x.val < X),
      step (ink (off + height upper A x.castSucc)) (ink (off + height upper A x.succ))) =
    height upper A ⟨X, by omega⟩ := by
  induction X with
  | zero =>
    have h0 : Finset.univ.filter (fun x : Fin (4 * k + 2) => x.val < 0) = ∅ := by
      ext x; simp
    rw [h0, Finset.sum_empty]
    exact (height_zero upper A).symm
  | succ m ih =>
    let xm : Fin (4 * k + 2) := ⟨m, by omega⟩
    have hsplit : Finset.univ.filter (fun x : Fin (4 * k + 2) => x.val < m + 1) =
        insert xm (Finset.univ.filter (fun x : Fin (4 * k + 2) => x.val < m)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, xm]
      omega
    have hnm : xm ∉ Finset.univ.filter (fun x : Fin (4 * k + 2) => x.val < m) := by
      simp [xm]
    rw [hsplit, Finset.sum_insert hnm, ih (by omega)]
    have habs : |(off + height upper A xm.castSucc) - (off + height upper A xm.succ)| = 1 := by
      have heq : (off + height upper A xm.castSucc) - (off + height upper A xm.succ) =
          height upper A xm.castSucc - height upper A xm.succ := by ring
      rw [heq]
      exact height_abs_step upper A xm
    rw [step_ink_of_abs_sub_eq_one habs]
    have hc1 : xm.castSucc = ⟨m, by omega⟩ := Fin.ext rfl
    have hc2 : xm.succ = ⟨m + 1, by omega⟩ := Fin.ext rfl
    rw [hc1, hc2]
    ring

private lemma sum_curl_prefix {k : Nat} (f : V k → Fin 3) (X : Nat) (hX : X ≤ 4 * k + 2) :
    (∑ x ∈ Finset.univ.filter (fun x : Fin (4 * k + 2) => x.val < X),
      ∑ y : Fin (4 * k + 2), curl f x y) =
    (∑ x ∈ Finset.univ.filter (fun x : Fin (4 * k + 2) => x.val < X),
      step (f (x.castSucc, 0)) (f (x.succ, 0))) -
    (∑ x ∈ Finset.univ.filter (fun x : Fin (4 * k + 2) => x.val < X),
      step (f (x.castSucc, Fin.last (4 * k + 2))) (f (x.succ, Fin.last (4 * k + 2)))) +
    colSum f ⟨X, by omega⟩ - colSum f 0 := by
  induction X with
  | zero =>
    have h0 : Finset.univ.filter (fun x : Fin (4 * k + 2) => x.val < 0) = ∅ := by
      ext x; simp
    rw [h0, Finset.sum_empty, Finset.sum_empty, Finset.sum_empty]
    have hz : (⟨0, by omega⟩ : J k) = 0 := Fin.ext rfl
    rw [hz]; ring
  | succ m ih =>
    let xm : Fin (4 * k + 2) := ⟨m, by omega⟩
    have hsplit : Finset.univ.filter (fun x : Fin (4 * k + 2) => x.val < m + 1) =
        insert xm (Finset.univ.filter (fun x : Fin (4 * k + 2) => x.val < m)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, xm]
      omega
    have hnm : xm ∉ Finset.univ.filter (fun x : Fin (4 * k + 2) => x.val < m) := by
      simp [xm]
    rw [hsplit, Finset.sum_insert hnm, Finset.sum_insert hnm, Finset.sum_insert hnm,
        ih (by omega), sum_curl_col f xm]
    have hc1 : xm.castSucc = ⟨m, by omega⟩ := Fin.ext rfl
    have hc2 : xm.succ = ⟨m + 1, by omega⟩ := Fin.ext rfl
    rw [hc1, hc2]
    ring

private lemma curl_eq_zero_of_keep {k : Nat} {hole : Bool} {f : V k → Fin 3}
    (hprop : ∀ p q : V k, edges hole p q → f p ≠ f q)
    (x y : Fin (4 * k + 2))
    (hk0 : keep hole (x.castSucc, y.castSucc))
    (hk1 : keep hole (x.succ, y.castSucc))
    (hk2 : keep hole (x.succ, y.succ))
    (hk3 : keep hole (x.castSucc, y.succ)) :
    curl f x y = 0 := by
  dsimp only [curl]
  apply curl_zero
  · exact hprop _ _ ⟨hk0, hk1, Or.inr ⟨rfl, Or.inl (by simp)⟩⟩
  · exact hprop _ _ ⟨hk1, hk2, Or.inl ⟨rfl, Or.inl (by simp)⟩⟩
  · exact hprop _ _ ⟨hk3, hk2, Or.inr ⟨rfl, Or.inl (by simp)⟩⟩
  · exact hprop _ _ ⟨hk0, hk3, Or.inl ⟨rfl, Or.inl (by simp)⟩⟩

private lemma locks_forces_left {k : Nat} (hk : 1 ≤ k) {hole : Bool}
    {A B : Finset (Fin k)} {S : Finset (J k)} {f : V k → Fin 3}
    (hlock : locks S)
    (hpin : pins S (fun x => ink (height false A x))
      (fun x => ink ((4 * k + 2 : Int) + height true B x)) f)
    (hprop : ∀ p q : V k, edges hole p q → f p ≠ f q) :
    ∀ y : J k, f (0, y) = ink (y.val : Int) := by
  have h0 : f (0, 0) = ink 0 := by
    rw [(hpin.1 0).1]
    dsimp only
    rw [height_zero]
  have hD : f (0, Fin.last (4 * k + 2)) = ink ((4 * k + 2 : Nat) : Int) := by
    rw [(hpin.1 0).2]
    dsimp only
    rw [height_zero, add_zero]
    push_cast; rfl
  intro y
  by_cases hy0 : y.val = 0
  · have : y = 0 := Fin.ext hy0
    rw [this, h0]; rfl
  · by_cases hyD : y.val = 4 * k + 2
    · have : y = Fin.last (4 * k + 2) := Fin.ext hyD
      rw [this, hD]; rfl
    · by_cases hyS : y ∈ S
      · exact hpin.2 y hyS
      · have hy_pos : 0 < y.val := by omega
        have hy_lt : y.val < 4 * k + 2 := by omega
        let yp : J k := ⟨y.val - 1, by omega⟩
        let yn : J k := ⟨y.val + 1, by omega⟩
        have hyp : f (0, yp) = ink ((y.val - 1 : Nat) : Int) := by
          by_cases hp0 : y.val - 1 = 0
          · have : yp = 0 := Fin.ext hp0
            rw [this, h0, hp0]; rfl
          · have hmem : yp ∈ S := by
              rcases hlock yp y (by simp [yp]; omega) (by simp [yp]; omega) hy_lt with h | h
              · exact h
              · exact absurd h hyS
            exact hpin.2 yp hmem
        have hyn : f (0, yn) = ink ((y.val + 1 : Nat) : Int) := by
          by_cases hnD : y.val + 1 = 4 * k + 2
          · have : yn = Fin.last (4 * k + 2) := Fin.ext hnD
            rw [this, hD, hnD]
          · have hmem : yn ∈ S := by
              rcases hlock y yn hy_pos (by simp [yn]) (by simp [yn]; omega) with h | h
              · exact absurd h hyS
              · exact h
            exact hpin.2 yn hmem
        have hkeep0 : ∀ z : J k, keep hole (0, z) := fun z =>
          Or.inr (Or.inl (by simp))
        have hne_p : f (0, y) ≠ f (0, yp) :=
          hprop (0, y) (0, yp) ⟨hkeep0 y, hkeep0 yp, Or.inl ⟨rfl, Or.inr (by simp [yp]; omega)⟩⟩
        have hne_n : f (0, y) ≠ f (0, yn) :=
          hprop (0, y) (0, yn) ⟨hkeep0 y, hkeep0 yn, Or.inl ⟨rfl, Or.inl (by simp [yn])⟩⟩
        rw [hyp] at hne_p
        rw [hyn] at hne_n
        have h12 : ink ((y.val - 1 : Nat) : Int) ≠ ink (y.val : Int) :=
          ink_ne_of_abs_sub_eq_one (by
            have : ((y.val - 1 : Nat) : Int) - (y.val : Int) = -1 := by omega
            rw [this]; decide)
        have h23 : ink (y.val : Int) ≠ ink ((y.val + 1 : Nat) : Int) :=
          ink_ne_of_abs_sub_eq_one (by
            have : (y.val : Int) - ((y.val + 1 : Nat) : Int) = -1 := by omega
            rw [this]; decide)
        have h13 : ink ((y.val - 1 : Nat) : Int) ≠ ink ((y.val + 1 : Nat) : Int) := by
          intro hEq; rw [ink_eq_iff] at hEq; omega
        exact fin3_forced h12 h23 h13 (f (0, y)) hne_p hne_n

private lemma colSum_zero_of_left {k : Nat} {f : V k → Fin 3}
    (hleft : ∀ y : J k, f (0, y) = ink (y.val : Int)) :
    colSum f 0 = (4 * k + 2 : Int) := by
  dsimp only [colSum]
  have h1 : ∀ y : Fin (4 * k + 2), step (f (0, y.castSucc)) (f (0, y.succ)) = 1 := by
    intro y
    rw [hleft y.castSucc, hleft y.succ]
    have habs : |(y.castSucc.val : Int) - (y.succ.val : Int)| = 1 := by
      have : (y.castSucc.val : Int) - (y.succ.val : Int) = -1 := by simp
      rw [this]; decide
    rw [step_ink_of_abs_sub_eq_one habs]
    simp
  rw [Finset.sum_congr rfl (fun y _ => h1 y)]
  simp

private lemma rim_eq_colSum_diff {k : Nat} {A B : Finset (Fin k)} {S : Finset (J k)}
    {f : V k → Fin 3}
    (hpin : pins S (fun x => ink (height false A x))
      (fun x => ink ((4 * k + 2 : Int) + height true B x)) f) :
    rim f = colSum f (Fin.last (4 * k + 2)) - colSum f 0 := by
  dsimp only [rim, colSum]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hbot : (∑ i : Fin (4 * k + 2), step (f (i.castSucc, 0)) (f (i.succ, 0))) = 0 := by
    have h1 := sum_prefix_height (k := k) false A 0 (4 * k + 2) le_rfl
    have hfilt : Finset.univ.filter (fun x : Fin (4 * k + 2) => x.val < 4 * k + 2) = Finset.univ := by
      ext x; simp
    rw [hfilt] at h1
    have h2 : (∑ i : Fin (4 * k + 2), step (f (i.castSucc, 0)) (f (i.succ, 0))) =
        ∑ i : Fin (4 * k + 2), step (ink (0 + height false A i.castSucc))
          (ink (0 + height false A i.succ)) := by
      apply Finset.sum_congr rfl; intro i _
      rw [(hpin.1 i.castSucc).1, (hpin.1 i.succ).1, zero_add, zero_add]
    rw [h2, h1]
    have hlast : (⟨4 * k + 2, by omega⟩ : J k) = Fin.last (4 * k + 2) := Fin.ext rfl
    rw [hlast, height_last]
  have htop : (∑ i : Fin (4 * k + 2),
      step (f (i.castSucc, Fin.last (4 * k + 2))) (f (i.succ, Fin.last (4 * k + 2)))) = 0 := by
    have h1 := sum_prefix_height (k := k) true B (4 * k + 2 : Int) (4 * k + 2) le_rfl
    have hfilt : Finset.univ.filter (fun x : Fin (4 * k + 2) => x.val < 4 * k + 2) = Finset.univ := by
      ext x; simp
    rw [hfilt] at h1
    have h2 : (∑ i : Fin (4 * k + 2),
        step (f (i.castSucc, Fin.last (4 * k + 2))) (f (i.succ, Fin.last (4 * k + 2)))) =
        ∑ i : Fin (4 * k + 2), step (ink ((4 * k + 2 : Int) + height true B i.castSucc))
          (ink ((4 * k + 2 : Int) + height true B i.succ)) := by
      apply Finset.sum_congr rfl; intro i _
      rw [(hpin.1 i.castSucc).2, (hpin.1 i.succ).2]
    rw [h2, h1]
    have hlast : (⟨4 * k + 2, by omega⟩ : J k) = Fin.last (4 * k + 2) := Fin.ext rfl
    rw [hlast, height_last]
  rw [hbot, htop]
  ring

private lemma rim_values_hole {k : Nat} (hk : 1 ≤ k) {f : V k → Fin 3}
    (hprop : ∀ p q : V k, edges true p q → f p ≠ f q) :
    rim f = -6 ∨ rim f = 0 ∨ rim f = 6 := by
  let xL : Fin (4 * k + 2) := ⟨2 * k, by omega⟩
  let xR : Fin (4 * k + 2) := ⟨2 * k + 1, by omega⟩
  have hzero : ∀ x y : Fin (4 * k + 2),
      (x ≠ xL ∧ x ≠ xR) ∨ (y ≠ xL ∧ y ≠ xR) → curl f x y = 0 := by
    intro x y h
    apply curl_eq_zero_of_keep hprop x y
    · rcases h with ⟨hx1, hx2⟩ | ⟨hy1, hy2⟩
      · exact Or.inr (Or.inl (by intro heq; apply hx2; apply Fin.ext; simp only [Fin.val_castSucc] at heq; exact heq))
      · exact Or.inr (Or.inr (by intro heq; apply hy2; apply Fin.ext; simp only [Fin.val_castSucc] at heq; exact heq))
    · rcases h with ⟨hx1, hx2⟩ | ⟨hy1, hy2⟩
      · exact Or.inr (Or.inl (by intro heq; apply hx1; apply Fin.ext; simp only [Fin.val_succ] at heq; dsimp only [xL]; omega))
      · exact Or.inr (Or.inr (by intro heq; apply hy2; apply Fin.ext; simp only [Fin.val_castSucc] at heq; exact heq))
    · rcases h with ⟨hx1, hx2⟩ | ⟨hy1, hy2⟩
      · exact Or.inr (Or.inl (by intro heq; apply hx1; apply Fin.ext; simp only [Fin.val_succ] at heq; dsimp only [xL]; omega))
      · exact Or.inr (Or.inr (by intro heq; apply hy1; apply Fin.ext; simp only [Fin.val_succ] at heq; dsimp only [xL]; omega))
    · rcases h with ⟨hx1, hx2⟩ | ⟨hy1, hy2⟩
      · exact Or.inr (Or.inl (by intro heq; apply hx2; apply Fin.ext; simp only [Fin.val_castSucc] at heq; exact heq))
      · exact Or.inr (Or.inr (by intro heq; apply hy1; apply Fin.ext; simp only [Fin.val_succ] at heq; dsimp only [xL]; omega))
  have hne : xL ≠ xR := by intro h; have := congrArg Fin.val h; simp [xL, xR] at this
  have hsum_y : ∀ x : Fin (4 * k + 2),
      (∑ y : Fin (4 * k + 2), curl f x y) = curl f x xL + curl f x xR := by
    intro x
    rw [← Finset.sum_subset (Finset.subset_univ ({xL, xR} : Finset (Fin (4 * k + 2))))]
    · rw [Finset.sum_pair hne]
    · intro y _ hy
      apply hzero x y
      right
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      exact hy
  have hrim_four : rim f =
      curl f xL xL + curl f xL xR + curl f xR xL + curl f xR xR := by
    rw [← sum_curl_all_eq_rim f]
    rw [Finset.sum_congr rfl (fun x _ => hsum_y x)]
    rw [← Finset.sum_subset (Finset.subset_univ ({xL, xR} : Finset (Fin (4 * k + 2))))]
    · rw [Finset.sum_pair hne]; ring
    · intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rw [hzero x xL (Or.inl hx), hzero x xR (Or.inl hx), add_zero]
  have hxc : xL.succ = xR.castSucc := Fin.ext (by simp [xL, xR])
  have hcancel : curl f xL xL + curl f xL xR + curl f xR xL + curl f xR xR =
      step (f (xL.castSucc, xL.castSucc)) (f (xR.castSucc, xL.castSucc)) +
      step (f (xR.castSucc, xL.castSucc)) (f (xR.succ, xL.castSucc)) +
      step (f (xR.succ, xL.castSucc)) (f (xR.succ, xR.castSucc)) +
      step (f (xR.succ, xR.castSucc)) (f (xR.succ, xR.succ)) -
      step (f (xR.castSucc, xR.succ)) (f (xR.succ, xR.succ)) -
      step (f (xL.castSucc, xR.succ)) (f (xR.castSucc, xR.succ)) -
      step (f (xL.castSucc, xR.castSucc)) (f (xL.castSucc, xR.succ)) -
      step (f (xL.castSucc, xL.castSucc)) (f (xL.castSucc, xR.castSucc)) := by
    dsimp only [curl]
    rw [hxc]
    ring
  rw [hrim_four, hcancel]
  have hk0 : keep true (xL.castSucc, xL.castSucc) := Or.inr (Or.inl (by simp [xL]))
  have hk1 : keep true (xR.castSucc, xL.castSucc) := Or.inr (Or.inr (by simp [xL]))
  have hk2 : keep true (xR.succ, xL.castSucc) := Or.inr (Or.inl (by simp [xR]))
  have hk3 : keep true (xR.succ, xR.castSucc) := Or.inr (Or.inl (by simp [xR]))
  have hk4 : keep true (xR.succ, xR.succ) := Or.inr (Or.inl (by simp [xR]))
  have hk5 : keep true (xR.castSucc, xR.succ) := Or.inr (Or.inr (by simp [xR]))
  have hk6 : keep true (xL.castSucc, xR.succ) := Or.inr (Or.inl (by simp [xL]))
  have hk7 : keep true (xL.castSucc, xR.castSucc) := Or.inr (Or.inl (by simp [xL]))
  exact cycle8_values
    (hprop _ _ ⟨hk0, hk1, Or.inr ⟨rfl, Or.inl (by simp [xL, xR])⟩⟩)
    (hprop _ _ ⟨hk1, hk2, Or.inr ⟨rfl, Or.inl (by simp [xR])⟩⟩)
    (hprop _ _ ⟨hk2, hk3, Or.inl ⟨rfl, Or.inl (by simp [xL, xR])⟩⟩)
    (hprop _ _ ⟨hk3, hk4, Or.inl ⟨rfl, Or.inl (by simp [xR])⟩⟩)
    (hprop _ _ ⟨hk5, hk4, Or.inr ⟨rfl, Or.inl (by simp [xR])⟩⟩)
    (hprop _ _ ⟨hk6, hk5, Or.inr ⟨rfl, Or.inl (by simp [xL, xR])⟩⟩)
    (hprop _ _ ⟨hk7, hk6, Or.inl ⟨rfl, Or.inl (by simp [xR])⟩⟩)
    (hprop _ _ ⟨hk0, hk7, Or.inl ⟨rfl, Or.inl (by simp [xL, xR])⟩⟩)

private lemma necessity_of_locks {k : Nat} (hk : 1 ≤ k) {hole : Bool}
    {A B : Finset (Fin k)} {S : Finset (J k)} {f : V k → Fin 3}
    (hlock : locks S)
    (hpin : pins S (fun x => ink (height false A x))
      (fun x => ink ((4 * k + 2 : Int) + height true B x)) f)
    (hprop : ∀ p q : V k, edges hole p q → f p ≠ f q) :
    hole = true ∧ B ⊆ A ∧ (rim f = 0 ∨ rim f = -6) := by
  have hleft := locks_forces_left hk hlock hpin hprop
  have hcol0 := colSum_zero_of_left hleft
  have hrect : ∀ (X : Nat) (hX : X ≤ 4 * k + 2),
      (hole = false ∨ X < 2 * k + 1) →
      height true B ⟨X, by omega⟩ ≤ height false A ⟨X, by omega⟩ := by
    intro X hX hsafe
    have hzero : (∑ x ∈ Finset.univ.filter (fun x : Fin (4 * k + 2) => x.val < X),
        ∑ y : Fin (4 * k + 2), curl f x y) = 0 := by
      apply Finset.sum_eq_zero; intro x hx
      have hxlt : x.val < X := (Finset.mem_filter.mp hx).2
      apply Finset.sum_eq_zero; intro y _
      apply curl_eq_zero_of_keep hprop x y
      · rcases hsafe with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (by simp; omega))
      · rcases hsafe with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (by simp; omega))
      · rcases hsafe with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (by simp; omega))
      · rcases hsafe with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (by simp; omega))
    have hpre := sum_curl_prefix f X hX
    rw [hzero] at hpre
    have hbot : (∑ x ∈ Finset.univ.filter (fun x : Fin (4 * k + 2) => x.val < X),
        step (f (x.castSucc, 0)) (f (x.succ, 0))) = height false A ⟨X, by omega⟩ := by
      rw [← sum_prefix_height false A 0 X hX]
      apply Finset.sum_congr rfl; intro x _
      rw [(hpin.1 x.castSucc).1, (hpin.1 x.succ).1, zero_add, zero_add]
    have htop : (∑ x ∈ Finset.univ.filter (fun x : Fin (4 * k + 2) => x.val < X),
        step (f (x.castSucc, Fin.last (4 * k + 2))) (f (x.succ, Fin.last (4 * k + 2)))) =
        height true B ⟨X, by omega⟩ := by
      rw [← sum_prefix_height true B (4 * k + 2 : Int) X hX]
      apply Finset.sum_congr rfl; intro x _
      rw [(hpin.1 x.castSucc).2, (hpin.1 x.succ).2]
    rw [hbot, htop, hcol0] at hpre
    have hle := colSum_le_D f ⟨X, by omega⟩
    omega
  have hhole : hole = true := by
    cases hole with
    | true => rfl
    | false =>
      have hc := hrect (2 * k + 1) (by omega) (Or.inl rfl)
      have hodd : (2 * k + 1) % 2 ≠ 0 := by omega
      simp [height, hodd] at hc
  have hsub : B ⊆ A := by
    intro i hiB
    have hlt : 2 * i.val + 1 < 2 * k + 1 := by omega
    have hle := hrect (2 * i.val + 1) (by omega) (Or.inr hlt)
    have hodd : (2 * i.val + 1) % 2 ≠ 0 := by omega
    have hB1 : height true B ⟨2 * i.val + 1, by omega⟩ = 1 := by
      dsimp only [height]
      simp only [hodd, ↓reduceIte, hlt]
      rw [if_pos ⟨i, hiB, rfl⟩]
    rw [hB1] at hle
    dsimp only [height] at hle
    simp only [hodd, ↓reduceIte, hlt] at hle
    by_cases hex : ∃ j ∈ A, 2 * i.val + 1 = 2 * j.val + 1
    · rcases hex with ⟨j, hjA, heq⟩
      have : j = i := Fin.ext (by omega)
      rwa [← this]
    · rw [if_neg hex] at hle; omega
  have hrim : rim f = 0 ∨ rim f = -6 := by
    subst hhole
    have hvals := rim_values_hole hk hprop
    have hdiff := rim_eq_colSum_diff hpin
    have hle := colSum_le_D f (Fin.last (4 * k + 2))
    rw [hcol0] at hdiff
    omega
  exact ⟨hhole, hsub, hrim⟩

private def H_incl {k : Nat} (A B : Finset (Fin k)) (p : V k) : Int :=
  let c := 2 * k + 1
  let x := p.1.val
  let y := p.2.val
  if x % 2 = 0 then (y : Int)
  else if x < c then
    if ∃ i ∈ B, x = 2 * i.val + 1 then (y : Int) + 1
    else if (∃ i ∈ A, x = 2 * i.val + 1) ∧ y = 0 then 1
    else (y : Int) - 1
  else if x = c then
    if y < c then (y : Int) - 1 else (y : Int) + 1
  else (y : Int) + 1

private lemma H_incl_bot {k : Nat} (hk : 1 ≤ k) {A B : Finset (Fin k)} (hBA : B ⊆ A) (x : J k) :
    H_incl A B (x, 0) = height false A x := by
  dsimp only [H_incl, height]
  have h0 : (0 : J k).val = 0 := rfl
  simp only [h0, Nat.cast_zero, zero_add]
  by_cases he : x.val % 2 = 0
  · simp [he]
  · simp only [he, ↓reduceIte]
    by_cases hlt : x.val < 2 * k + 1
    · simp only [hlt, ↓reduceIte]
      by_cases hB : ∃ i ∈ B, x.val = 2 * i.val + 1
      · rcases hB with ⟨i, hiB, hxi⟩
        have hA : ∃ j ∈ A, x.val = 2 * j.val + 1 := ⟨i, hBA hiB, hxi⟩
        rw [if_pos ⟨i, hiB, hxi⟩, if_pos hA]
      · rw [if_neg hB]
        by_cases hA : ∃ i ∈ A, x.val = 2 * i.val + 1
        · rw [if_pos ⟨hA, trivial⟩, if_pos hA]
        · rw [if_neg (fun h => hA h.1), if_neg hA]; norm_num
    · simp only [hlt, ↓reduceIte]
      by_cases hxc : x.val = 2 * k + 1
      · have h0c : 0 < 2 * k + 1 := by omega
        simp [hxc, h0c]
      · simp [hxc]

private lemma H_incl_top {k : Nat} (hk : 1 ≤ k) (A B : Finset (Fin k)) (x : J k) :
    H_incl A B (x, Fin.last (4 * k + 2)) = (4 * k + 2 : Int) + height true B x := by
  dsimp only [H_incl, height]
  have hD : (Fin.last (4 * k + 2) : J k).val = 4 * k + 2 := by simp
  simp only [hD]
  have hDne0 : 4 * k + 2 ≠ 0 := by omega
  have hDnc : ¬ (4 * k + 2 < 2 * k + 1) := by omega
  by_cases he : x.val % 2 = 0
  · simp [he]
  · simp only [he, ↓reduceIte]
    by_cases hlt : x.val < 2 * k + 1
    · simp only [hlt, ↓reduceIte]
      by_cases hB : ∃ i ∈ B, x.val = 2 * i.val + 1
      · rw [if_pos hB, if_pos hB]; push_cast; ring
      · rw [if_neg hB, if_neg (fun h => hDne0 h.2), if_neg hB]; push_cast; ring
    · simp only [hlt, ↓reduceIte]
      by_cases hxc : x.val = 2 * k + 1
      · simp [hxc, hDnc]
      · simp [hxc]

private lemma H_incl_left {k : Nat} (A B : Finset (Fin k)) (y : J k) :
    H_incl A B (0, y) = (y.val : Int) := by
  simp [H_incl]

private lemma H_incl_edge {k : Nat} (A B : Finset (Fin k)) {p q : V k}
    (he : edges true p q) : |H_incl A B p - H_incl A B q| = 1 := by
  rcases he with ⟨hp, hq, hadj⟩
  have hstep_v : ∀ (x : J k) (y1 y2 : J k),
      keep true (x, y1) → keep true (x, y2) → y1.val + 1 = y2.val →
      |H_incl A B (x, y1) - H_incl A B (x, y2)| = 1 := by
    intro x y1 y2 hk1 hk2 hy
    dsimp only [H_incl]
    by_cases hx : x.val % 2 = 0
    · simp only [hx, ↓reduceIte]
      have : (y1.val : Int) - (y2.val : Int) = -1 := by omega
      rw [this]; decide
    · simp only [hx, ↓reduceIte]
      by_cases hlt : x.val < 2 * k + 1
      · simp only [hlt, ↓reduceIte]
        by_cases hB : ∃ i ∈ B, x.val = 2 * i.val + 1
        · simp only [hB, ↓reduceIte]
          have : ((y1.val : Int) + 1) - ((y2.val : Int) + 1) = -1 := by omega
          rw [this]; decide
        · simp only [hB, ↓reduceIte]
          by_cases hA : ∃ i ∈ A, x.val = 2 * i.val + 1
          · by_cases hy1 : y1.val = 0
            · have hy2 : y2.val = 1 := by omega
              have hne2 : ¬ ((∃ i ∈ A, x.val = 2 * i.val + 1) ∧ y2.val = 0) := by omega
              rw [if_pos ⟨hA, hy1⟩, if_neg hne2, hy2]; decide
            · have hne1 : ¬ ((∃ i ∈ A, x.val = 2 * i.val + 1) ∧ y1.val = 0) := by omega
              have hne2 : ¬ ((∃ i ∈ A, x.val = 2 * i.val + 1) ∧ y2.val = 0) := by omega
              rw [if_neg hne1, if_neg hne2]
              have : ((y1.val : Int) - 1) - ((y2.val : Int) - 1) = -1 := by omega
              rw [this]; decide
          · have hne1 : ¬ ((∃ i ∈ A, x.val = 2 * i.val + 1) ∧ y1.val = 0) := fun h => hA h.1
            have hne2 : ¬ ((∃ i ∈ A, x.val = 2 * i.val + 1) ∧ y2.val = 0) := fun h => hA h.1
            rw [if_neg hne1, if_neg hne2]
            have : ((y1.val : Int) - 1) - ((y2.val : Int) - 1) = -1 := by omega
            rw [this]; decide
      · simp only [hlt, ↓reduceIte]
        by_cases hxc : x.val = 2 * k + 1
        · simp only [hxc, ↓reduceIte]
          have hy1c : y1.val ≠ 2 * k + 1 := by
            rcases hk1 with h | h | h
            · exact Bool.noConfusion h
            · exact absurd hxc h
            · exact h
          have hy2c : y2.val ≠ 2 * k + 1 := by
            rcases hk2 with h | h | h
            · exact Bool.noConfusion h
            · exact absurd hxc h
            · exact h
          by_cases h1 : y1.val < 2 * k + 1
          · have h2 : y2.val < 2 * k + 1 := by omega
            rw [if_pos h1, if_pos h2]
            have : ((y1.val : Int) - 1) - ((y2.val : Int) - 1) = -1 := by omega
            rw [this]; decide
          · have h2 : ¬ (y2.val < 2 * k + 1) := by omega
            rw [if_neg h1, if_neg h2]
            have : ((y1.val : Int) + 1) - ((y2.val : Int) + 1) = -1 := by omega
            rw [this]; decide
        · simp only [hxc, ↓reduceIte]
          have : ((y1.val : Int) + 1) - ((y2.val : Int) + 1) = -1 := by omega
          rw [this]; decide
  have hstep_h : ∀ (x1 x2 y : J k), x1.val + 1 = x2.val →
      |H_incl A B (x1, y) - H_incl A B (x2, y)| = 1 := by
    intro x1 x2 y hx
    have hval : ∀ (x : J k), x.val % 2 ≠ 0 →
        H_incl A B (x, y) = (y.val : Int) + 1 ∨ H_incl A B (x, y) = (y.val : Int) - 1 := by
      intro x hxo
      dsimp only [H_incl]
      rw [if_neg hxo]
      split_ifs with h1 h2 h3 h4 h5
      · exact Or.inl rfl
      · left; rw [h3.2]; norm_num
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
    by_cases h1 : x1.val % 2 = 0
    · have h2 : x2.val % 2 ≠ 0 := by omega
      have he1 : H_incl A B (x1, y) = (y.val : Int) := by simp [H_incl, h1]
      rw [he1]
      rcases hval x2 h2 with hv | hv <;> rw [hv]
      · have : (y.val : Int) - ((y.val : Int) + 1) = -1 := by ring
        rw [this]; decide
      · have : (y.val : Int) - ((y.val : Int) - 1) = 1 := by ring
        rw [this]; decide
    · have h2 : x2.val % 2 = 0 := by omega
      have he2 : H_incl A B (x2, y) = (y.val : Int) := by simp [H_incl, h2]
      rw [he2]
      rcases hval x1 h1 with hv | hv <;> rw [hv]
      · have : ((y.val : Int) + 1) - (y.val : Int) = 1 := by ring
        rw [this]; decide
      · have : ((y.val : Int) - 1) - (y.val : Int) = -1 := by ring
        rw [this]; decide
  rcases hadj with ⟨hx, hy | hy⟩ | ⟨hy, hx | hx⟩
  · have : q = (p.1, q.2) := Prod.ext hx.symm rfl
    rw [this]; exact hstep_v p.1 p.2 q.2 hp (this ▸ hq) hy
  · have : p = (q.1, p.2) := Prod.ext hx rfl
    rw [abs_sub_comm, this]; exact hstep_v q.1 q.2 p.2 hq (this ▸ hp) hy
  · have : q = (q.1, p.2) := Prod.ext rfl hy.symm
    rw [this]; exact hstep_h p.1 q.1 p.2 hx
  · have : p = (p.1, q.2) := Prod.ext rfl hy
    rw [abs_sub_comm, this]; exact hstep_h q.1 p.1 q.2 hx

private lemma lifted_incl {k : Nat} (hk : 1 ≤ k) {A B : Finset (Fin k)}
    (S : Finset (J k)) (hBA : B ⊆ A) :
    ∃ H : V k → Int,
      pins S (fun x => ink (height false A x))
        (fun x => ink ((4 * k + 2 : Int) + height true B x)) (fun p => ink (H p)) ∧
      (∀ p q : V k, edges true p q → |H p - H q| = 1) ∧
      rim (fun p => ink (H p)) = 0 := by
  have hpin : pins S (fun x => ink (height false A x))
      (fun x => ink ((4 * k + 2 : Int) + height true B x)) (fun p => ink (H_incl A B p)) := by
    refine ⟨fun x => ⟨?_, ?_⟩, fun y _ => ?_⟩
    · dsimp only; rw [H_incl_bot hk hBA x]
    · dsimp only; rw [H_incl_top hk A B x]
    · dsimp only; rw [H_incl_left A B y]
  refine ⟨H_incl A B, hpin, fun p q he => H_incl_edge A B he, ?_⟩
  rw [rim_eq_colSum_diff hpin]
  have hL : colSum (fun p => ink (H_incl A B p)) 0 = (4 * k + 2 : Int) :=
    colSum_zero_of_left (fun y => by rw [H_incl_left A B y])
  have hR : colSum (fun p => ink (H_incl A B p)) (Fin.last (4 * k + 2)) = (4 * k + 2 : Int) := by
    dsimp only [colSum]
    have he : (Fin.last (4 * k + 2) : J k).val % 2 = 0 := by simp; omega
    have h1 : ∀ y : Fin (4 * k + 2),
        step (ink (H_incl A B (Fin.last (4 * k + 2), y.castSucc)))
             (ink (H_incl A B (Fin.last (4 * k + 2), y.succ))) = 1 := by
      intro y
      have hA1 : H_incl A B (Fin.last (4 * k + 2), y.castSucc) = (y.castSucc.val : Int) := by
        dsimp only [H_incl]; rw [if_pos he]
      have hA2 : H_incl A B (Fin.last (4 * k + 2), y.succ) = (y.succ.val : Int) := by
        dsimp only [H_incl]; rw [if_pos he]
      rw [hA1, hA2, step_ink_of_abs_sub_eq_one]
      · simp
      · have : (y.castSucc.val : Int) - (y.succ.val : Int) = -1 := by simp
        rw [this]; decide
    rw [Finset.sum_congr rfl (fun y _ => h1 y)]; simp
  rw [hL, hR]; ring

private def baseGap (r y : Nat) : Int :=
  if y < r then (y : Int)
  else if y = r then (r : Int) - 2
  else if y = r + 1 then (r : Int) - 3
  else (y : Int) - 6

private lemma baseGap_step {r : Nat} (hr : 1 ≤ r) (y : Nat) :
    |baseGap r y - baseGap r (y + 1)| = 1 := by
  dsimp only [baseGap]
  by_cases h1 : y + 1 < r
  · have h0 : y < r := by omega
    rw [if_pos h0, if_pos h1]
    have : (y : Int) - ((y + 1 : Nat) : Int) = -1 := by omega
    rw [this]; decide
  · by_cases h2 : y + 1 = r
    · have h0 : y < r := by omega
      have hne1 : ¬ (y + 1 < r) := by omega
      rw [if_pos h0, if_neg hne1, if_pos h2]
      have : (y : Int) - ((r : Int) - 2) = 1 := by omega
      rw [this]; decide
    · by_cases h3 : y = r
      · have hne0 : ¬ (y < r) := by omega
        have hne1 : ¬ (y + 1 < r) := by omega
        have hne2 : ¬ (y + 1 = r) := by omega
        have heq3 : y + 1 = r + 1 := by omega
        rw [if_neg hne0, if_pos h3, if_neg hne1, if_neg hne2, if_pos heq3]
        have : ((r : Int) - 2) - ((r : Int) - 3) = 1 := by ring
        rw [this]; decide
      · by_cases h4 : y = r + 1
        · have hne0 : ¬ (y < r) := by omega
          have hne0' : ¬ (y = r) := by omega
          have hne1 : ¬ (y + 1 < r) := by omega
          have hne2 : ¬ (y + 1 = r) := by omega
          have hne3 : ¬ (y + 1 = r + 1) := by omega
          rw [if_neg hne0, if_neg hne0', if_pos h4, if_neg hne1, if_neg hne2, if_neg hne3]
          have : ((r : Int) - 3) - (((y + 1 : Nat) : Int) - 6) = 1 := by omega
          rw [this]; decide
        · have hne0 : ¬ (y < r) := by omega
          have hne1 : ¬ (y + 1 < r) := by omega
          have hne2 : ¬ (y + 1 = r) := by omega
          have hne3 : ¬ (y + 1 = r + 1) := by omega
          rw [if_neg hne0, if_neg h3, if_neg h4, if_neg hne1, if_neg hne2, if_neg hne3]
          have : ((y : Int) - 6) - (((y + 1 : Nat) : Int) - 6) = -1 := by omega
          rw [this]; decide

private def H_gap {k : Nat} (A B : Finset (Fin k)) (r : Nat) (p : V k) : Int :=
  let x := p.1
  let y := p.2.val
  let u := if 2 ≤ r then 0 else 4 * k + 1
  if x.val % 2 = 0 then baseGap r y
  else
    let hb := height false A x
    let ht := height true B x
    if hb = ht then baseGap r y + hb
    else if hb = 1 then
      if y ≤ u then baseGap r y + 1 else baseGap r y - 1
    else
      if y ≤ r - 1 then baseGap r y - 1 else baseGap r y + 1

private lemma lifted_of_not_locks {k : Nat} (hk : 1 ≤ k) (hole : Bool)
    (A B : Finset (Fin k)) (S : Finset (J k)) (hnlock : ¬ locks S) :
    ∃ H : V k → Int,
      pins S (fun x => ink (height false A x))
        (fun x => ink ((4 * k + 2 : Int) + height true B x)) (fun p => ink (H p)) ∧
      ∀ p q : V k, edges hole p q → |H p - H q| = 1 := by
  have hex : ∃ (r : Nat) (hr : 1 ≤ r ∧ r + 1 < 4 * k + 2),
      (⟨r, by omega⟩ : J k) ∉ S ∧ (⟨r + 1, by omega⟩ : J k) ∉ S := by
    by_contra hall
    apply hnlock
    intro i j hi hij hj
    by_contra hnor
    push Not at hnor
    apply hall
    refine ⟨i.val, ⟨by omega, by omega⟩, ?_, ?_⟩
    · convert hnor.1
    · convert hnor.2; exact hij.symm
  rcases hex with ⟨r, ⟨hr1, hr2⟩, hr_nS, hr1_nS⟩
  refine ⟨H_gap A B r, ?_, ?_⟩
  · refine ⟨fun x => ⟨?_, ?_⟩, fun y hyS => ?_⟩
    · dsimp only [H_gap]
      have h0 : (0 : J k).val = 0 := rfl
      have hbg0 : baseGap r 0 = 0 := by dsimp only [baseGap]; rw [if_pos (by omega)]; rfl
      simp only [h0, hbg0]
      by_cases he : x.val % 2 = 0
      · simp [he, height]
      · simp only [he, ↓reduceIte]
        have hbot_pm : height false A x = 1 ∨ height false A x = -1 := by
          dsimp only [height]; rw [if_neg he]; split_ifs <;> simp
        by_cases h1 : height false A x = height true B x
        · rw [if_pos h1, zero_add]
        · rw [if_neg h1]
          by_cases h2 : height false A x = 1
          · rw [if_pos h2, if_pos (Nat.zero_le _), zero_add, h2]
          · rw [if_neg h2, if_pos (Nat.zero_le _)]
            rcases hbot_pm with hb | hb
            · exact absurd hb h2
            · rw [hb]; norm_num
    · dsimp only [H_gap]
      have hD : (Fin.last (4 * k + 2) : J k).val = 4 * k + 2 := by simp
      have hbgD : baseGap r (4 * k + 2) = (4 * k + 2 : Int) - 6 := by
        dsimp only [baseGap]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        push_cast; ring
      simp only [hD, hbgD]
      have hmod6 : ∀ z : Int, ink ((4 * k + 2 : Int) - 6 + z) = ink ((4 * k + 2 : Int) + z) := by
        intro z; rw [ink_eq_iff]; omega
      by_cases he : x.val % 2 = 0
      · simp only [he, ↓reduceIte]
        have hh : height true B x = 0 := by dsimp only [height]; rw [if_pos he]
        rw [hh, add_zero, ink_eq_iff]; omega
      · simp only [he, ↓reduceIte]
        have hbot_pm : height false A x = 1 ∨ height false A x = -1 := by
          dsimp only [height]; rw [if_neg he]; split_ifs <;> simp
        have htop_pm : height true B x = 1 ∨ height true B x = -1 := by
          dsimp only [height]; rw [if_neg he]; split_ifs <;> simp
        have hu_lt : ¬ (4 * k + 2 ≤ if 2 ≤ r then 0 else 4 * k + 1) := by
          split_ifs <;> omega
        have hr_lt : ¬ (4 * k + 2 ≤ r - 1) := by omega
        by_cases h1 : height false A x = height true B x
        · rw [if_pos h1, h1, hmod6]
        · rw [if_neg h1]
          by_cases h2 : height false A x = 1
          · rw [if_pos h2, if_neg hu_lt]
            rcases htop_pm with ht | ht
            · exfalso; exact h1 (by omega)
            · rw [ht, ink_eq_iff]; omega
          · rw [if_neg h2, if_neg hr_lt]
            rcases hbot_pm with hb | hb
            · exact absurd hb h2
            · rcases htop_pm with ht | ht
              · rw [ht, ink_eq_iff]; omega
              · exfalso; exact h1 (by omega)
    · have h0e : (0 : J k).val % 2 = 0 := by simp
      have hne1 : y.val ≠ r := by
        intro heq
        have hye : (⟨r, by omega⟩ : J k) = y := Fin.ext heq.symm
        exact hr_nS (hye ▸ hyS)
      have hne2 : y.val ≠ r + 1 := by
        intro heq
        have hye : (⟨r + 1, by omega⟩ : J k) = y := Fin.ext heq.symm
        exact hr1_nS (hye ▸ hyS)
      dsimp only [H_gap]
      rw [if_pos h0e]
      dsimp only [baseGap]
      by_cases hlt : y.val < r
      · rw [if_pos hlt]
      · rw [if_neg hlt, if_neg hne1, if_neg hne2, ink_eq_iff]; omega
  · intro p q ⟨_, _, hadj⟩
    have hstep_v : ∀ (x y1 y2 : J k), y1.val + 1 = y2.val →
        |H_gap A B r (x, y1) - H_gap A B r (x, y2)| = 1 := by
      intro x y1 y2 hy
      let u := if 2 ≤ r then 0 else 4 * k + 1
      have hbu : baseGap r (u + 1) = baseGap r u + 1 := by
        by_cases h2 : 2 ≤ r
        · have hu0 : u = 0 := by simp [u, h2]
          rw [hu0]
          dsimp only [baseGap]
          rw [if_pos (by omega), if_pos (by omega)]
          norm_num
        · have hu1 : u = 4 * k + 1 := by simp [u, h2]
          rw [hu1]
          dsimp only [baseGap]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          push_cast; ring
      have hbr : baseGap r r = baseGap r (r - 1) - 1 := by
        dsimp only [baseGap]
        rw [if_neg (by omega), if_pos rfl, if_pos (by omega)]
        omega
      dsimp only [H_gap]
      by_cases hx : x.val % 2 = 0
      · simp only [hx, ↓reduceIte]
        rw [← hy]; exact baseGap_step hr1 y1.val
      · simp only [hx, ↓reduceIte]
        by_cases h1 : height false A x = height true B x
        · rw [if_pos h1, if_pos h1]
          have heq : (baseGap r y1.val + height false A x) - (baseGap r y2.val + height false A x) =
              baseGap r y1.val - baseGap r (y1.val + 1) := by rw [← hy]; ring
          rw [heq]; exact baseGap_step hr1 y1.val
        · rw [if_neg h1, if_neg h1]
          by_cases h2 : height false A x = 1
          · rw [if_pos h2, if_pos h2]
            by_cases hy1 : y1.val ≤ u
            · by_cases hy2 : y2.val ≤ u
              · rw [if_pos hy1, if_pos hy2]
                have heq : (baseGap r y1.val + 1) - (baseGap r y2.val + 1) =
                    baseGap r y1.val - baseGap r (y1.val + 1) := by rw [← hy]; ring
                rw [heq]; exact baseGap_step hr1 y1.val
              · rw [if_pos hy1, if_neg hy2]
                have hy1u : y1.val = u := by omega
                have hy2u : y2.val = u + 1 := by omega
                rw [hy1u, hy2u, hbu]
                have : (baseGap r u + 1) - (baseGap r u + 1 - 1) = 1 := by ring
                rw [this]; decide
            · have hy2 : ¬ (y2.val ≤ u) := by omega
              rw [if_neg hy1, if_neg hy2]
              have heq : (baseGap r y1.val - 1) - (baseGap r y2.val - 1) =
                  baseGap r y1.val - baseGap r (y1.val + 1) := by rw [← hy]; ring
              rw [heq]; exact baseGap_step hr1 y1.val
          · rw [if_neg h2, if_neg h2]
            by_cases hy1 : y1.val ≤ r - 1
            · by_cases hy2 : y2.val ≤ r - 1
              · rw [if_pos hy1, if_pos hy2]
                have heq : (baseGap r y1.val - 1) - (baseGap r y2.val - 1) =
                    baseGap r y1.val - baseGap r (y1.val + 1) := by rw [← hy]; ring
                rw [heq]; exact baseGap_step hr1 y1.val
              · rw [if_pos hy1, if_neg hy2]
                have hy1r : y1.val = r - 1 := by omega
                have hy2r : y2.val = r := by omega
                rw [hy1r, hy2r, hbr]
                have : (baseGap r (r - 1) - 1) - (baseGap r (r - 1) - 1 + 1) = -1 := by ring
                rw [this]; decide
            · have hy2 : ¬ (y2.val ≤ r - 1) := by omega
              rw [if_neg hy1, if_neg hy2]
              have heq : (baseGap r y1.val + 1) - (baseGap r y2.val + 1) =
                  baseGap r y1.val - baseGap r (y1.val + 1) := by rw [← hy]; ring
              rw [heq]; exact baseGap_step hr1 y1.val
    have hstep_h : ∀ (x1 x2 y : J k), x1.val + 1 = x2.val →
        |H_gap A B r (x1, y) - H_gap A B r (x2, y)| = 1 := by
      intro x1 x2 y hx
      have hodd : ∀ x : J k, x.val % 2 ≠ 0 →
          H_gap A B r (x, y) = baseGap r y.val + 1 ∨
          H_gap A B r (x, y) = baseGap r y.val - 1 := by
        intro x hxo
        have hpm : height false A x = 1 ∨ height false A x = -1 := by
          dsimp only [height]; rw [if_neg hxo]; split_ifs <;> simp
        dsimp only [H_gap]
        rw [if_neg hxo]
        by_cases h1 : height false A x = height true B x
        · rw [if_pos h1]
          rcases hpm with h | h
          · exact Or.inl (by rw [h])
          · exact Or.inr (by rw [h]; ring)
        · rw [if_neg h1]
          by_cases h2 : height false A x = 1
          · rw [if_pos h2]
            by_cases hyu : y.val ≤ if 2 ≤ r then 0 else 4 * k + 1
            · rw [if_pos hyu]; exact Or.inl rfl
            · rw [if_neg hyu]; exact Or.inr rfl
          · rw [if_neg h2]
            by_cases hyr : y.val ≤ r - 1
            · rw [if_pos hyr]; exact Or.inr rfl
            · rw [if_neg hyr]; exact Or.inl rfl
      by_cases h1 : x1.val % 2 = 0
      · have h2 : x2.val % 2 ≠ 0 := by omega
        have he1 : H_gap A B r (x1, y) = baseGap r y.val := by simp [H_gap, h1]
        rw [he1]
        rcases hodd x2 h2 with hv | hv <;> rw [hv]
        · have : baseGap r y.val - (baseGap r y.val + 1) = -1 := by ring
          rw [this]; decide
        · have : baseGap r y.val - (baseGap r y.val - 1) = 1 := by ring
          rw [this]; decide
      · have h2 : x2.val % 2 = 0 := by omega
        have he2 : H_gap A B r (x2, y) = baseGap r y.val := by simp [H_gap, h2]
        rw [he2]
        rcases hodd x1 h1 with hv | hv <;> rw [hv]
        · have : (baseGap r y.val + 1) - baseGap r y.val = 1 := by ring
          rw [this]; decide
        · have : (baseGap r y.val - 1) - baseGap r y.val = -1 := by ring
          rw [this]; decide
    rcases hadj with ⟨hx, hy | hy⟩ | ⟨hy, hx | hx⟩
    · have : q = (p.1, q.2) := Prod.ext hx.symm rfl
      rw [this]; exact hstep_v p.1 p.2 q.2 hy
    · have : p = (q.1, p.2) := Prod.ext hx rfl
      rw [abs_sub_comm, this]; exact hstep_v q.1 q.2 p.2 hy
    · have : q = (q.1, p.2) := Prod.ext rfl hy.symm
      rw [this]; exact hstep_h p.1 q.1 p.2 hx
    · have : p = (p.1, q.2) := Prod.ext rfl hy
      rw [abs_sub_comm, this]; exact hstep_h q.1 p.1 q.2 hx

private def H_wind {k : Nat} (A B : Finset (Fin k)) (p : V k) : Int :=
  if p.1.val ≤ 2 * k + 1 then H_incl A B p
  else baseGap (2 * k + 1) p.2.val + if p.1.val % 2 = 0 then 0 else 1

private lemma proper_wind_neg_one {k : Nat} (hk : 1 ≤ k) {A B : Finset (Fin k)}
    (S : Finset (J k)) (hBA : B ⊆ A) :
    ∃ f : V k → Fin 3,
      pins S (fun x => ink (height false A x))
        (fun x => ink ((4 * k + 2 : Int) + height true B x)) f ∧
      (∀ p q : V k, edges true p q → f p ≠ f q) ∧
      rim f = -6 := by
  let f : V k → Fin 3 := fun p => ink (H_wind A B p)
  have hpin : pins S (fun x => ink (height false A x))
      (fun x => ink ((4 * k + 2 : Int) + height true B x)) f := by
    refine ⟨fun x => ⟨?_, ?_⟩, fun y _ => ?_⟩
    · dsimp only [f, H_wind]
      by_cases hle : x.val ≤ 2 * k + 1
      · rw [if_pos hle, H_incl_bot hk hBA x]
      · rw [if_neg hle]
        have hbg0 : baseGap (2 * k + 1) 0 = 0 := by
          dsimp only [baseGap]; rw [if_pos (by omega)]; rfl
        have h0 : (0 : J k).val = 0 := rfl
        rw [h0, hbg0, zero_add]
        dsimp only [height]
        by_cases he : x.val % 2 = 0
        · simp [he]
        · have hlt : ¬ (x.val < 2 * k + 1) := by omega
          have hne : x.val ≠ 2 * k + 1 := by omega
          simp [he, hlt, hne]
    · dsimp only [f, H_wind]
      by_cases hle : x.val ≤ 2 * k + 1
      · rw [if_pos hle, H_incl_top hk A B x]
      · rw [if_neg hle]
        have hD : (Fin.last (4 * k + 2) : J k).val = 4 * k + 2 := by simp
        have hbgD : baseGap (2 * k + 1) (4 * k + 2) = (4 * k + 2 : Int) - 6 := by
          dsimp only [baseGap]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          push_cast; ring
        rw [hD, hbgD, ink_eq_iff]
        dsimp only [height]
        by_cases he : x.val % 2 = 0
        · simp only [he, ↓reduceIte]; omega
        · have hlt : ¬ (x.val < 2 * k + 1) := by omega
          have hne : x.val ≠ 2 * k + 1 := by omega
          simp only [he, ↓reduceIte, hlt, hne]; omega
    · dsimp only [f, H_wind]
      rw [if_pos (by simp), H_incl_left A B y]
  have hprop : ∀ p q : V k, edges true p q → f p ≠ f q := by
    intro p q he
    rcases he with ⟨hp, hq, hadj⟩
    by_cases hpl : p.1.val ≤ 2 * k + 1
    · by_cases hql : q.1.val ≤ 2 * k + 1
      · dsimp only [f, H_wind]
        rw [if_pos hpl, if_pos hql]
        exact ink_ne_of_abs_sub_eq_one (H_incl_edge A B ⟨hp, hq, hadj⟩)
      · have hpc : p.1.val = 2 * k + 1 := by
          rcases hadj with ⟨hx, _⟩ | ⟨_, hx | hx⟩
          · exfalso; rw [hx] at hpl; exact hql hpl
          · omega
          · omega
        have hqc : q.1.val = 2 * k + 2 := by
          rcases hadj with ⟨hx, _⟩ | ⟨_, hx | hx⟩
          · exfalso; rw [hx] at hpl; exact hql hpl
          · omega
          · omega
        have hy : p.2 = q.2 := by
          rcases hadj with ⟨hx, _⟩ | ⟨hy, _⟩
          · exfalso; rw [hx] at hpl; exact hql hpl
          · exact hy
        have hyc : p.2.val ≠ 2 * k + 1 := by
          rcases hp with h | h | h
          · exact Bool.noConfusion h
          · exact absurd hpc h
          · exact h
        dsimp only [f, H_wind]
        rw [if_pos hpl, if_neg hql, ← hy]
        intro hEq
        rw [ink_eq_iff] at hEq
        have hqeven : q.1.val % 2 = 0 := by omega
        have hpodd : p.1.val % 2 ≠ 0 := by omega
        have hpnlt : ¬ (p.1.val < 2 * k + 1) := by omega
        rw [if_pos hqeven, add_zero] at hEq
        dsimp only [H_incl, baseGap] at hEq
        simp only [hpodd, ↓reduceIte, hpnlt, hpc] at hEq
        by_cases h1 : p.2.val < 2 * k + 1
        · rw [if_pos h1, if_pos h1] at hEq; omega
        · by_cases h2 : p.2.val = 2 * k + 2
          · rw [if_neg h1, if_neg h1, if_neg hyc, if_pos h2] at hEq; omega
          · rw [if_neg h1, if_neg h1, if_neg hyc, if_neg h2] at hEq; omega
    · by_cases hql : q.1.val ≤ 2 * k + 1
      · have hqc : q.1.val = 2 * k + 1 := by
          rcases hadj with ⟨hx, _⟩ | ⟨_, hx | hx⟩
          · exfalso; rw [hx] at hpl; exact hpl hql
          · omega
          · omega
        have hpc : p.1.val = 2 * k + 2 := by
          rcases hadj with ⟨hx, _⟩ | ⟨_, hx | hx⟩
          · exfalso; rw [hx] at hpl; exact hpl hql
          · omega
          · omega
        have hy : p.2 = q.2 := by
          rcases hadj with ⟨hx, _⟩ | ⟨hy, _⟩
          · exfalso; rw [hx] at hpl; exact hpl hql
          · exact hy
        have hyc : q.2.val ≠ 2 * k + 1 := by
          rcases hq with h | h | h
          · exact Bool.noConfusion h
          · exact absurd hqc h
          · exact h
        dsimp only [f, H_wind]
        rw [if_neg hpl, if_pos hql, hy]
        intro hEq
        rw [ink_eq_iff] at hEq
        have hpeven : p.1.val % 2 = 0 := by omega
        have hqodd : q.1.val % 2 ≠ 0 := by omega
        have hqnlt : ¬ (q.1.val < 2 * k + 1) := by omega
        rw [if_pos hpeven, add_zero] at hEq
        dsimp only [H_incl, baseGap] at hEq
        simp only [hqodd, ↓reduceIte, hqnlt, hqc] at hEq
        by_cases h1 : q.2.val < 2 * k + 1
        · rw [if_pos h1, if_pos h1] at hEq; omega
        · by_cases h2 : q.2.val = 2 * k + 2
          · rw [if_neg h1, if_neg h1, if_neg hyc, if_pos h2] at hEq; omega
          · rw [if_neg h1, if_neg h1, if_neg hyc, if_neg h2] at hEq; omega
      · dsimp only [f, H_wind]
        rw [if_neg hpl, if_neg hql]
        apply ink_ne_of_abs_sub_eq_one
        rcases hadj with ⟨hx, hy | hy⟩ | ⟨hy, hx | hx⟩
        · rw [hx]
          have heq : (baseGap (2 * k + 1) p.2.val + if q.1.val % 2 = 0 then (0 : Int) else 1) -
              (baseGap (2 * k + 1) q.2.val + if q.1.val % 2 = 0 then 0 else 1) =
              baseGap (2 * k + 1) p.2.val - baseGap (2 * k + 1) (p.2.val + 1) := by rw [← hy]; ring
          rw [heq]; exact baseGap_step (by omega) p.2.val
        · rw [hx]
          have heq : (baseGap (2 * k + 1) p.2.val + if q.1.val % 2 = 0 then (0 : Int) else 1) -
              (baseGap (2 * k + 1) q.2.val + if q.1.val % 2 = 0 then 0 else 1) =
              -(baseGap (2 * k + 1) q.2.val - baseGap (2 * k + 1) (q.2.val + 1)) := by rw [← hy]; ring
          rw [heq, abs_neg]; exact baseGap_step (by omega) q.2.val
        · rw [hy]
          by_cases hp1 : p.1.val % 2 = 0
          · have hq1 : q.1.val % 2 ≠ 0 := by omega
            rw [if_pos hp1, if_neg hq1]
            have : (baseGap (2 * k + 1) q.2.val + 0) - (baseGap (2 * k + 1) q.2.val + 1) = -1 := by ring
            rw [this]; decide
          · have hq1 : q.1.val % 2 = 0 := by omega
            rw [if_neg hp1, if_pos hq1]
            have : (baseGap (2 * k + 1) q.2.val + 1) - (baseGap (2 * k + 1) q.2.val + 0) = 1 := by ring
            rw [this]; decide
        · rw [hy]
          by_cases hp1 : p.1.val % 2 = 0
          · have hq1 : q.1.val % 2 ≠ 0 := by omega
            rw [if_pos hp1, if_neg hq1]
            have : (baseGap (2 * k + 1) q.2.val + 0) - (baseGap (2 * k + 1) q.2.val + 1) = -1 := by ring
            rw [this]; decide
          · have hq1 : q.1.val % 2 = 0 := by omega
            rw [if_neg hp1, if_pos hq1]
            have : (baseGap (2 * k + 1) q.2.val + 1) - (baseGap (2 * k + 1) q.2.val + 0) = 1 := by ring
            rw [this]; decide
  refine ⟨f, hpin, hprop, ?_⟩
  rw [rim_eq_colSum_diff hpin]
  have hL : colSum f 0 = (4 * k + 2 : Int) :=
    colSum_zero_of_left (fun y => by dsimp only [f, H_wind]; rw [if_pos (by simp), H_incl_left])
  have hR : colSum f (Fin.last (4 * k + 2)) = (4 * k + 2 : Int) - 6 := by
    dsimp only [colSum]
    have hDgt : ¬ ((Fin.last (4 * k + 2) : J k).val ≤ 2 * k + 1) := by simp; omega
    have hDeven : (Fin.last (4 * k + 2) : J k).val % 2 = 0 := by simp; omega
    have hstep : ∀ y : Fin (4 * k + 2),
        step (f (Fin.last (4 * k + 2), y.castSucc)) (f (Fin.last (4 * k + 2), y.succ)) =
        baseGap (2 * k + 1) y.succ.val - baseGap (2 * k + 1) y.castSucc.val := by
      intro y
      dsimp only [f, H_wind]
      simp only [hDgt, hDeven, ↓reduceIte, add_zero]
      apply step_ink_of_abs_sub_eq_one
      have hy : y.succ.val = y.castSucc.val + 1 := by simp
      rw [hy]; exact baseGap_step (by omega) y.castSucc.val
    rw [Finset.sum_congr rfl (fun y _ => hstep y),
        fin_telescope (fun y : J k => baseGap (2 * k + 1) y.val)]
    have hbg0 : baseGap (2 * k + 1) (0 : J k).val = 0 := by
      change baseGap (2 * k + 1) 0 = 0
      dsimp only [baseGap]; rw [if_pos (by omega)]; rfl
    have hbgD : baseGap (2 * k + 1) (Fin.last (4 * k + 2) : J k).val = (4 * k + 2 : Int) - 6 := by
      have hDv : (Fin.last (4 * k + 2) : J k).val = 4 * k + 2 := by simp
      rw [hDv]
      dsimp only [baseGap]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      push_cast; ring
    rw [hbg0, hbgD]; ring
  rw [hL, hR]; ring

private lemma ite_congr_dec {α : Type} (P : Prop) {d1 d2 : Decidable P} (a b : α) :
    @ite α P d1 a b = @ite α P d2 a b := by
  rw [Subsingleton.elim d1 d2]

private lemma main_clean (k : Nat) (hk : 1 ≤ k)
    (A B : Finset (Fin k)) (S : Finset (J k)) (hole : Bool) :
    let a := fun x => ink (height false A x)
    let b := fun x => ink ((4 * k + 2 : Int) + height true B x)
    let fits := ∃ f : V k → Fin 3, pins S a b f ∧ ∀ p q : V k, edges hole p q → f p ≠ f q
    let lifted := ∃ H : V k → Int, pins S a b (fun p => ink (H p)) ∧
      ∀ p q : V k, edges hole p q → |H p - H q| = 1
    (fits ↔ ¬ locks S ∨ (hole = true ∧ B ⊆ A)) ∧
    (fits ↔ lifted) ∧
    (locks S → ∀ w : Int,
      (∃ f : V k → Fin 3, pins S a b f ∧ (∀ p q : V k, edges true p q → f p ≠ f q) ∧
        rim f = 6 * w) ↔ B ⊆ A ∧ (w = 0 ∨ w = -1)) := by
  dsimp only
  have hl2f : (∃ H : V k → Int,
      pins S (fun x => ink (height false A x))
        (fun x => ink ((4 * k + 2 : Int) + height true B x)) (fun p => ink (H p)) ∧
      ∀ p q : V k, edges hole p q → |H p - H q| = 1) →
      (∃ f : V k → Fin 3,
        pins S (fun x => ink (height false A x))
          (fun x => ink ((4 * k + 2 : Int) + height true B x)) f ∧
        ∀ p q : V k, edges hole p q → f p ≠ f q) := by
    rintro ⟨H, hpin, hH⟩
    exact ⟨fun p => ink (H p), hpin, fun p q he => ink_ne_of_abs_sub_eq_one (hH p q he)⟩
  have hcond2l : (¬ locks S ∨ (hole = true ∧ B ⊆ A)) →
      (∃ H : V k → Int,
        pins S (fun x => ink (height false A x))
          (fun x => ink ((4 * k + 2 : Int) + height true B x)) (fun p => ink (H p)) ∧
        ∀ p q : V k, edges hole p q → |H p - H q| = 1) := by
    rintro (hnlock | ⟨rfl, hBA⟩)
    · exact lifted_of_not_locks hk hole A B S hnlock
    · rcases lifted_incl hk S hBA with ⟨H, hpin, hH, _⟩
      exact ⟨H, hpin, hH⟩
  have hf2cond : (∃ f : V k → Fin 3,
      pins S (fun x => ink (height false A x))
        (fun x => ink ((4 * k + 2 : Int) + height true B x)) f ∧
      ∀ p q : V k, edges hole p q → f p ≠ f q) →
      (¬ locks S ∨ (hole = true ∧ B ⊆ A)) := by
    rintro ⟨f, hpin, hprop⟩
    by_cases hlock : locks S
    · right
      rcases necessity_of_locks hk hlock hpin hprop with ⟨hh, hBA, _⟩
      exact ⟨hh, hBA⟩
    · exact Or.inl hlock
  refine ⟨⟨hf2cond, fun h => hl2f (hcond2l h)⟩, ⟨fun h => hcond2l (hf2cond h), hl2f⟩, ?_⟩
  intro hlock w
  constructor
  · rintro ⟨f, hpin, hprop, hrim⟩
    rcases necessity_of_locks hk hlock hpin hprop with ⟨_, hBA, h0 | h6⟩
    · exact ⟨hBA, Or.inl (by omega)⟩
    · exact ⟨hBA, Or.inr (by omega)⟩
  · rintro ⟨hBA, rfl | rfl⟩
    · rcases lifted_incl hk S hBA with ⟨H, hpin, hH, hrim⟩
      exact ⟨fun p => ink (H p), hpin, fun p q he => ink_ne_of_abs_sub_eq_one (hH p q he), by omega⟩
    · rcases proper_wind_neg_one hk S hBA with ⟨f, hpin, hprop, hrim⟩
      exact ⟨f, hpin, hprop, by omega⟩

end PEqualNP.Outside.L_lib_2254

theorem PEqualNP.Outside.L_lib_2254 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ k : Nat, 1 ≤ k →
  let D := 4*k+2
  let c := 2*k+1
  let J := Fin (D+1)
  let W := J → Fin 3
  let V := J × J
  let ink := fun (t : Int) => Fin.ofNat 3 (t % 3).toNat
  let adj := fun (p q : V) =>
    (p.1 = q.1 ∧ (p.2.val+1 = q.2.val ∨ q.2.val+1 = p.2.val)) ∨
    (p.2 = q.2 ∧ (p.1.val+1 = q.1.val ∨ q.1.val+1 = p.1.val))
  let keep := fun (hole : Bool) (p : V) => hole = false ∨ p.1.val ≠ c ∨ p.2.val ≠ c
  let edges := fun (hole : Bool) (p q : V) => keep hole p ∧ keep hole q ∧ adj p q
  let pins := fun (S : Finset J) (a b : W) (f : V → Fin 3) =>
    (∀ x : J, f (x,0) = a x ∧ f (x,Fin.last D) = b x) ∧
    ∀ y ∈ S, f (0,y) = ink (y.val : Int)
  let fits := fun (hole : Bool) (S : Finset J) (a b : W) =>
    ∃ f : V → Fin 3, pins S a b f ∧ ∀ p q : V, edges hole p q → f p ≠ f q
  let lifted := fun (hole : Bool) (S : Finset J) (a b : W) =>
    ∃ H : V → Int, pins S a b (fun p => ink (H p)) ∧
      ∀ p q : V, edges hole p q → |H p - H q| = 1
  let locks := fun (S : Finset J) =>
    ∀ i j : J, 0 < i.val → j.val = i.val+1 → j.val < D → i ∈ S ∨ j ∈ S
  let step := fun (u v : Fin 3) => if (u.val+1) % 3 = v.val then (1 : Int) else -1
  let rim := fun (f : V → Fin 3) => ∑ i : Fin D,
    (step (f (i.castSucc,0)) (f (i.succ,0)) +
     step (f (Fin.last D,i.castSucc)) (f (Fin.last D,i.succ)) -
     step (f (i.castSucc,Fin.last D)) (f (i.succ,Fin.last D)) -
     step (f (0,i.castSucc)) (f (0,i.succ)))
  let height := fun (upper : Bool) (A : Finset (Fin k)) (x : J) =>
    if x.val % 2 = 0 then (0 : Int)
    else if x.val < c then
      (if ∃ i ∈ A, x.val = 2*i.val+1 then (1 : Int) else -1)
    else if x.val = c then (if upper then (1 : Int) else -1) else 1
  ∀ (A B : Finset (Fin k)) (S : Finset J) (hole : Bool),
    let a := fun x => ink (height false A x)
    let b := fun x => ink ((D : Int) + height true B x)
    (fits hole S a b ↔ ¬ locks S ∨ (hole = true ∧ B ⊆ A)) ∧
      (fits hole S a b ↔ lifted hole S a b) ∧
    (locks S → ∀ w : Int,
      (∃ f : V → Fin 3, pins S a b f ∧ (∀ p q : V, edges true p q → f p ≠ f q) ∧
        rim f = 6*w) ↔ B ⊆ A ∧ (w = 0 ∨ w = -1))) := by
  dsimp only
  intro k hk A B S hole
  have hstep_eq : ∀ u v : Fin 3,
      @ite Int ((u.val + 1) % 3 = v.val) (Classical.propDecidable _) 1 (-1) =
      PEqualNP.Outside.L_lib_2254.step u v := fun u v =>
    PEqualNP.Outside.L_lib_2254.ite_congr_dec _ 1 (-1)
  have hheight_eq : ∀ (upper : Bool) (X : Finset (Fin k)) (x : Fin (4 * k + 2 + 1)),
      @ite Int (x.val % 2 = 0) (Classical.propDecidable _) 0
        (@ite Int (x.val < 2 * k + 1) (Classical.propDecidable _)
          (@ite Int (∃ i ∈ X, x.val = 2 * i.val + 1) (Classical.propDecidable _) 1 (-1))
          (@ite Int (x.val = 2 * k + 1) (Classical.propDecidable _)
            (@ite Int (upper = true) (Classical.propDecidable _) 1 (-1)) 1)) =
      PEqualNP.Outside.L_lib_2254.height upper X x := by
    intro upper X x
    unfold PEqualNP.Outside.L_lib_2254.height
    simp only [PEqualNP.Outside.L_lib_2254.ite_congr_dec (d2 := Nat.decLt _ _),
               PEqualNP.Outside.L_lib_2254.ite_congr_dec (d2 := instDecidableEqBool _ _)]
    congr 1; congr 1
    exact PEqualNP.Outside.L_lib_2254.ite_congr_dec _ 1 (-1)
  have hheight_true_eq : ∀ (X : Finset (Fin k)) (x : Fin (4 * k + 2 + 1))
      {d1 : Decidable (x.val % 2 = 0)} {d2 : Decidable (x.val < 2 * k + 1)}
      {d3 : Decidable (∃ i ∈ X, x.val = 2 * i.val + 1)} {d4 : Decidable (x.val = 2 * k + 1)}
      {d5 : Decidable True},
      @ite Int (x.val % 2 = 0) d1 0
        (@ite Int (x.val < 2 * k + 1) d2
          (@ite Int (∃ i ∈ X, x.val = 2 * i.val + 1) d3 1 (-1))
          (@ite Int (x.val = 2 * k + 1) d4
            (@ite Int True d5 1 (-1)) 1)) =
      PEqualNP.Outside.L_lib_2254.height true X x := by
    intro X x d1 d2 d3 d4 d5
    unfold PEqualNP.Outside.L_lib_2254.height
    by_cases h1 : x.val % 2 = 0
    · simp only [h1, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : x.val < 2 * k + 1
      · simp only [h2, ↓reduceIte]
        by_cases h3 : ∃ i ∈ X, x.val = 2 * i.val + 1 <;> simp only [h3, ↓reduceIte]
      · simp only [h2, ↓reduceIte]
  have hD_cast : ((4 * k + 2 : Nat) : Int) = 4 * (k : Int) + 2 := by push_cast; rfl
  have hrim_eq : ∀ f : (Fin (4 * k + 2 + 1) × Fin (4 * k + 2 + 1)) → Fin 3,
      (∑ i : Fin (4 * k + 2),
        (@ite Int (((f (i.castSucc, 0)).val + 1) % 3 = (f (i.succ, 0)).val) (Classical.propDecidable _) 1 (-1) +
         @ite Int (((f (Fin.last (4 * k + 2), i.castSucc)).val + 1) % 3 = (f (Fin.last (4 * k + 2), i.succ)).val) (Classical.propDecidable _) 1 (-1) -
         @ite Int (((f (i.castSucc, Fin.last (4 * k + 2))).val + 1) % 3 = (f (i.succ, Fin.last (4 * k + 2))).val) (Classical.propDecidable _) 1 (-1) -
         @ite Int (((f (0, i.castSucc)).val + 1) % 3 = (f (0, i.succ)).val) (Classical.propDecidable _) 1 (-1))) =
      PEqualNP.Outside.L_lib_2254.rim f := fun f => by
    unfold PEqualNP.Outside.L_lib_2254.rim
    apply Finset.sum_congr rfl; intro i _
    rw [hstep_eq, hstep_eq, hstep_eq, hstep_eq]
  simp only [hheight_eq, hheight_true_eq, hrim_eq, hD_cast]
  exact PEqualNP.Outside.L_lib_2254.main_clean k hk A B S hole
