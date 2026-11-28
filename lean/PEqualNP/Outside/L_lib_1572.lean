import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1572

private def dOf (h : ℕ) : ℕ := h + 4
private def MOf (h : ℕ) : ℕ := 2 ^ (h + 3)
private def nOf (h : ℕ) : ℕ := (h + 4) + (h + 6) * 2 ^ (h + 3)

private lemma M_pos (h : ℕ) : 0 < MOf h := Nat.two_pow_pos (h + 3)

private def sVert (h : ℕ) (j : Fin (h + 4)) : Fin (nOf h) :=
  ⟨j.val, by
    have := j.isLt
    unfold nOf
    omega⟩

private def vVert (h : ℕ) (idx : Fin (MOf h)) (j : Fin (h + 4)) : Fin (nOf h) :=
  ⟨(h + 4) + idx.val * (h + 6) + j.val, by
    have h1 : idx.val + 1 ≤ 2 ^ (h + 3) := idx.isLt
    have h2 : j.val < h + 4 := j.isLt
    have h3 : idx.val * (h + 6) + (h + 6) ≤ 2 ^ (h + 3) * (h + 6) := by
      simpa [Nat.succ_mul] using Nat.mul_le_mul_right (h + 6) h1
    have h4 : 2 ^ (h + 3) * (h + 6) = (h + 6) * 2 ^ (h + 3) := Nat.mul_comm _ _
    unfold nOf
    omega⟩

private def pVert (h : ℕ) (idx : Fin (MOf h)) : Fin (nOf h) :=
  ⟨(h + 4) + idx.val * (h + 6) + (h + 4), by
    have h1 : idx.val + 1 ≤ 2 ^ (h + 3) := idx.isLt
    have h3 : idx.val * (h + 6) + (h + 6) ≤ 2 ^ (h + 3) * (h + 6) := by
      simpa [Nat.succ_mul] using Nat.mul_le_mul_right (h + 6) h1
    have h4 : 2 ^ (h + 3) * (h + 6) = (h + 6) * 2 ^ (h + 3) := Nat.mul_comm _ _
    unfold nOf
    omega⟩

private def qVert (h : ℕ) (idx : Fin (MOf h)) : Fin (nOf h) :=
  ⟨(h + 4) + idx.val * (h + 6) + (h + 5), by
    have h1 : idx.val + 1 ≤ 2 ^ (h + 3) := idx.isLt
    have h3 : idx.val * (h + 6) + (h + 6) ≤ 2 ^ (h + 3) * (h + 6) := by
      simpa [Nat.succ_mul] using Nat.mul_le_mul_right (h + 6) h1
    have h4 : 2 ^ (h + 3) * (h + 6) = (h + 6) * 2 ^ (h + 3) := Nat.mul_comm _ _
    unfold nOf
    omega⟩

private lemma sVert_inj (h : ℕ) : Function.Injective (sVert h) := by
  intro j1 j2 heq
  apply Fin.ext
  have := congrArg Fin.val heq
  simpa [sVert] using this

private lemma vVert_inj (h : ℕ) (idx : Fin (MOf h)) : Function.Injective (vVert h idx) := by
  intro j1 j2 heq
  apply Fin.ext
  have := congrArg Fin.val heq
  simp only [vVert] at this
  omega

private lemma sVert_lt_vVert (h : ℕ) (idx : Fin (MOf h)) (j1 j2 : Fin (h + 4)) :
    sVert h j1 < vVert h idx j2 := by
  simp only [Fin.lt_def, sVert, vVert]
  have := j1.isLt
  omega

private lemma sVert_lt_pVert (h : ℕ) (idx : Fin (MOf h)) (j : Fin (h + 4)) :
    sVert h j < pVert h idx := by
  simp only [Fin.lt_def, sVert, pVert]
  have := j.isLt
  omega

private lemma sVert_lt_qVert (h : ℕ) (idx : Fin (MOf h)) (j : Fin (h + 4)) :
    sVert h j < qVert h idx := by
  simp only [Fin.lt_def, sVert, qVert]
  have := j.isLt
  omega

private lemma vVert_lt_pVert (h : ℕ) (idx : Fin (MOf h)) (j : Fin (h + 4)) :
    vVert h idx j < pVert h idx := by
  simp only [Fin.lt_def, vVert, pVert]
  have := j.isLt
  omega

private lemma vVert_lt_qVert (h : ℕ) (idx : Fin (MOf h)) (j : Fin (h + 4)) :
    vVert h idx j < qVert h idx := by
  simp only [Fin.lt_def, vVert, qVert]
  have := j.isLt
  omega

private lemma pVert_lt_qVert (h : ℕ) (idx : Fin (MOf h)) :
    pVert h idx < qVert h idx := by
  simp only [Fin.lt_def, pVert, qVert]
  omega

private def Dset (h : ℕ) : Finset (Fin (nOf h)) := Finset.univ.image (sVert h)

private lemma mem_Dset_iff (h : ℕ) (v : Fin (nOf h)) : v ∈ Dset h ↔ v.val < h + 4 := by
  simp only [Dset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩; exact j.isLt
  · intro hv; exact ⟨⟨v.val, hv⟩, Fin.ext rfl⟩

private def block (h : ℕ) (idx : Fin (MOf h)) : Finset (Fin (nOf h)) :=
  insert (pVert h idx) (insert (qVert h idx) (Finset.univ.image (vVert h idx)))

private lemma mem_block_iff (h : ℕ) (idx : Fin (MOf h)) (v : Fin (nOf h)) :
    v ∈ block h idx ↔
      (h + 4) + idx.val * (h + 6) ≤ v.val ∧ v.val < (h + 4) + idx.val * (h + 6) + (h + 6) := by
  simp only [block, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | rfl | ⟨j, rfl⟩)
    · simp only [pVert]; omega
    · simp only [qVert]; omega
    · simp only [vVert]; have := j.isLt; omega
  · rintro ⟨hlo, hhi⟩
    by_cases hp : v.val = (h + 4) + idx.val * (h + 6) + (h + 4)
    · left; exact Fin.ext hp
    · by_cases hq : v.val = (h + 4) + idx.val * (h + 6) + (h + 5)
      · right; left; exact Fin.ext hq
      · right; right
        refine ⟨⟨v.val - ((h + 4) + idx.val * (h + 6)), by omega⟩, Fin.ext ?_⟩
        simp only [vVert]; omega

private lemma block_disjoint_D (h : ℕ) (idx : Fin (MOf h)) : Disjoint (Dset h) (block h idx) := by
  rw [Finset.disjoint_left]
  intro v hvD hvB
  rw [mem_Dset_iff] at hvD
  rw [mem_block_iff] at hvB
  omega

private lemma block_pairwise_disjoint (h : ℕ) {i1 i2 : Fin (MOf h)} (hne : i1 ≠ i2) :
    Disjoint (block h i1) (block h i2) := by
  rw [Finset.disjoint_left]
  intro v h1 h2
  rw [mem_block_iff] at h1 h2
  have hne' : i1.val ≠ i2.val := fun heq => hne (Fin.ext heq)
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · have hle : i1.val + 1 ≤ i2.val := hlt
    have hm : i1.val * (h + 6) + (h + 6) ≤ i2.val * (h + 6) := by
      simpa [Nat.succ_mul] using Nat.mul_le_mul_right (h + 6) hle
    omega
  · have hle : i2.val + 1 ≤ i1.val := hgt
    have hm : i2.val * (h + 6) + (h + 6) ≤ i1.val * (h + 6) := by
      simpa [Nat.succ_mul] using Nat.mul_le_mul_right (h + 6) hle
    omega

private lemma univ_eq_D_union_blocks (h : ℕ) :
    (Finset.univ : Finset (Fin (nOf h))) =
      Dset h ∪ Finset.univ.biUnion (block h) := by
  ext v
  simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, true_and, true_iff]
  by_cases hlt : v.val < h + 4
  · left; exact (mem_Dset_iff h v).mpr hlt
  · right
    have hge : h + 4 ≤ v.val := Nat.le_of_not_lt hlt
    have hdiv_lt : (v.val - (h + 4)) / (h + 6) < MOf h := by
      have hv := v.isLt
      unfold nOf at hv
      unfold MOf
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      have hcomm : 2 ^ (h + 3) * (h + 6) = (h + 6) * 2 ^ (h + 3) := Nat.mul_comm _ _
      omega
    refine ⟨⟨(v.val - (h + 4)) / (h + 6), hdiv_lt⟩, ?_⟩
    rw [mem_block_iff]
    have hdm := Nat.div_add_mod (v.val - (h + 4)) (h + 6)
    have hmod := Nat.mod_lt (v.val - (h + 4)) (show 0 < h + 6 by omega)
    have hmul : (v.val - (h + 4)) / (h + 6) * (h + 6) = (h + 6) * ((v.val - (h + 4)) / (h + 6)) :=
      Nat.mul_comm _ _
    dsimp only
    omega

private lemma sum_block (h : ℕ) (idx : Fin (MOf h)) (g : Fin (nOf h) → ℕ) :
    (block h idx).sum g =
      g (pVert h idx) + g (qVert h idx) + ∑ j : Fin (h + 4), g (vVert h idx j) := by
  unfold block
  have hpq : pVert h idx ≠ qVert h idx := ne_of_lt (pVert_lt_qVert h idx)
  have hpv : pVert h idx ∉ Finset.univ.image (vVert h idx) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro j heq
    exact ne_of_lt (vVert_lt_pVert h idx j) heq
  have hqv : qVert h idx ∉ Finset.univ.image (vVert h idx) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro j heq
    exact ne_of_lt (vVert_lt_qVert h idx j) heq
  rw [Finset.sum_insert (by simp [hpq, hpv]), Finset.sum_insert hqv,
    Finset.sum_image (fun j1 _ j2 _ heq => vVert_inj h idx heq)]
  ring

private lemma sum_univ_split (h : ℕ) (g : Fin (nOf h) → ℕ) :
    ∑ v : Fin (nOf h), g v =
      (∑ j : Fin (h + 4), g (sVert h j)) +
      ∑ idx : Fin (MOf h), (g (pVert h idx) + g (qVert h idx) + ∑ j : Fin (h + 4), g (vVert h idx j)) := by
  conv_lhs => rw [univ_eq_D_union_blocks h]
  have hdisj : Disjoint (Dset h) (Finset.univ.biUnion (block h)) := by
    rw [Finset.disjoint_biUnion_right]
    intro idx _
    exact block_disjoint_D h idx
  rw [Finset.sum_union hdisj]
  congr 1
  · unfold Dset
    exact Finset.sum_image (fun j1 _ j2 _ heq => sVert_inj h heq)
  · rw [Finset.sum_biUnion (fun i1 _ i2 _ hne => block_pairwise_disjoint h hne)]
    apply Finset.sum_congr rfl
    intro idx _
    exact sum_block h idx g

private lemma card_diff_D_eq_sum_blocks (h : ℕ) (T : Finset (Fin (nOf h))) :
    (T \ Dset h).card = ∑ idx : Fin (MOf h), (T ∩ block h idx).card := by
  have h1 : (T \ Dset h).card = ∑ v : Fin (nOf h), if v ∈ T ∧ v ∉ Dset h then 1 else 0 := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    congr 1; ext v; simp [Finset.mem_sdiff]
  rw [h1, sum_univ_split h]
  have hD0 : (∑ j : Fin (h + 4), if sVert h j ∈ T ∧ sVert h j ∉ Dset h then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero; intro j _
    have hm : sVert h j ∈ Dset h := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    simp [hm]
  rw [hD0, zero_add]
  apply Finset.sum_congr rfl
  intro idx _
  have hbi : (T ∩ block h idx).card = (block h idx).sum (fun v => if v ∈ T then 1 else 0) := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    congr 1; ext v; simp [and_comm]
  rw [hbi, sum_block h idx]
  have hpD : pVert h idx ∉ Dset h := Finset.disjoint_right.mp (block_disjoint_D h idx) (by simp [block])
  have hqD : qVert h idx ∉ Dset h := Finset.disjoint_right.mp (block_disjoint_D h idx) (by simp [block])
  have hvD : ∀ j : Fin (h + 4), vVert h idx j ∉ Dset h := fun j =>
    Finset.disjoint_right.mp (block_disjoint_D h idx) (by simp [block])
  simp only [hpD, hqD, hvD, not_false_eq_true, and_true]

private def decLbl (h : ℕ) (a : Fin (h + 4) → Bool) : Fin h → Bool :=
  fun i => xor (a ⟨i.val, by omega⟩) (a ⟨h, by omega⟩)

private def parLbl (h : ℕ) (a : Fin (h + 4) → Bool) : Bool :=
  xor (a ⟨h + 1, by omega⟩) (xor (a ⟨h + 2, by omega⟩) (a ⟨h + 3, by omega⟩))

private def okLbl (h : ℕ) (f : (Fin h → Bool) → Bool) (a : Fin (h + 4) → Bool) : Bool :=
  parLbl h a == f (decLbl h a)

private def negLbl (h : ℕ) (a : Fin (h + 4) → Bool) : Fin (h + 4) → Bool :=
  fun j => !(a j)

private lemma decLbl_neg (h : ℕ) (a : Fin (h + 4) → Bool) :
    decLbl h (negLbl h a) = decLbl h a := by
  funext i
  simp only [decLbl, negLbl]
  cases a ⟨i.val, by omega⟩ <;> cases a ⟨h, by omega⟩ <;> rfl

private lemma parLbl_neg (h : ℕ) (a : Fin (h + 4) → Bool) :
    parLbl h (negLbl h a) = !(parLbl h a) := by
  simp only [parLbl, negLbl]
  cases a ⟨h + 1, by omega⟩ <;> cases a ⟨h + 2, by omega⟩ <;> cases a ⟨h + 3, by omega⟩ <;> rfl

private lemma okLbl_neg (h : ℕ) (f : (Fin h → Bool) → Bool) (a : Fin (h + 4) → Bool) :
    okLbl h f (negLbl h a) = !(okLbl h f a) := by
  simp only [okLbl, decLbl_neg, parLbl_neg]
  cases parLbl h a <;> cases f (decLbl h a) <;> rfl

private def labelOf (h : ℕ) (f : (Fin h → Bool) → Bool) (idx : Fin (MOf h)) : Fin (h + 4) → Bool :=
  fun j =>
    if j.val < h + 3 then idx.val.testBit j.val
    else
      xor (f (fun i => xor (idx.val.testBit i.val) (idx.val.testBit h)))
        (xor (idx.val.testBit (h + 1)) (idx.val.testBit (h + 2)))

private lemma labelOf_ok (h : ℕ) (f : (Fin h → Bool) → Bool) (idx : Fin (MOf h)) :
    okLbl h f (labelOf h f idx) = true := by
  have hdec : decLbl h (labelOf h f idx) =
      fun i : Fin h => xor (idx.val.testBit i.val) (idx.val.testBit h) := by
    funext i
    simp only [decLbl, labelOf]
    have h1 : i.val < h + 3 := by omega
    have h2 : h < h + 3 := by omega
    simp [h1, h2]
  have hpar : parLbl h (labelOf h f idx) = f (decLbl h (labelOf h f idx)) := by
    rw [hdec]
    simp only [parLbl, labelOf]
    have h1 : h + 1 < h + 3 := by omega
    have h2 : h + 2 < h + 3 := by omega
    have h3 : ¬ (h + 3 < h + 3) := by omega
    simp only [h1, h2, h3, ↓reduceIte]
    cases idx.val.testBit (h + 1) <;> cases idx.val.testBit (h + 2) <;>
      cases f (fun i => xor (idx.val.testBit i.val) (idx.val.testBit h)) <;> rfl
  simp only [okLbl, hpar, beq_self_eq_true]

private lemma labelOf_inj (h : ℕ) (f : (Fin h → Bool) → Bool) :
    Function.Injective (labelOf h f) := by
  intro i1 i2 heq
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < h + 3
  · have hfun := congrFun heq ⟨k, by omega⟩
    simpa [labelOf, hk] using hfun
  · have h1 : i1.val < 2 ^ k := lt_of_lt_of_le i1.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : i2.val < 2 ^ k := lt_of_lt_of_le i2.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

private def bitsVal (m : ℕ) (a : Fin m → Bool) : ℕ :=
  ∑ j : Fin m, if a j then 2 ^ j.val else 0

private lemma bitsVal_lt (m : ℕ) (a : Fin m → Bool) : bitsVal m a < 2 ^ m := by
  induction m with
  | zero => simp [bitsVal]
  | succ m ih =>
    unfold bitsVal
    rw [Fin.sum_univ_castSucc]
    have h1 : (∑ i : Fin m, if a i.castSucc then 2 ^ i.castSucc.val else 0) < 2 ^ m := by
      simpa [bitsVal] using ih (fun i => a i.castSucc)
    have h2 : (if a (Fin.last m) then 2 ^ (Fin.last m).val else 0) ≤ 2 ^ m := by
      split_ifs <;> simp
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    omega

private lemma testBit_bitsVal (m : ℕ) (a : Fin m → Bool) (k : ℕ) (hk : k < m) :
    (bitsVal m a).testBit k = a ⟨k, hk⟩ := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    unfold bitsVal
    rw [Fin.sum_univ_castSucc]
    have hlo : (∑ i : Fin m, if a i.castSucc then 2 ^ i.castSucc.val else 0) < 2 ^ m := by
      simpa [bitsVal] using bitsVal_lt m (fun i => a i.castSucc)
    by_cases hkm : k < m
    · by_cases hlast : a (Fin.last m) = true
      · simp only [hlast, ↓reduceIte, Fin.val_last]
        have htb : ((∑ i : Fin m, if a i.castSucc then 2 ^ i.castSucc.val else 0) + 2 ^ m).testBit k =
            (∑ i : Fin m, if a i.castSucc then 2 ^ i.castSucc.val else 0).testBit k := by
          have hexp : 2 ^ m = (2 * 2 ^ (m - k - 1)) * 2 ^ k := by
            rw [← pow_succ', ← pow_add]; congr 1; omega
          have hdiv : ((∑ i : Fin m, if a i.castSucc then 2 ^ i.castSucc.val else 0) + 2 ^ m) / 2 ^ k =
              (∑ i : Fin m, if a i.castSucc then 2 ^ i.castSucc.val else 0) / 2 ^ k + 2 * 2 ^ (m - k - 1) := by
            rw [hexp, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
          rw [Nat.and_comm 1 _, Nat.and_comm 1 _, Nat.and_one_is_mod, Nat.and_one_is_mod,
            Nat.add_mul_mod_self_left]
        rw [htb]
        simpa [bitsVal] using ih (fun i => a i.castSucc) k hkm
      · simp only [hlast, Bool.false_eq_true, ↓reduceIte, add_zero]
        simpa [bitsVal] using ih (fun i => a i.castSucc) k hkm
    · have hk_eq : k = m := by omega
      subst hk_eq
      by_cases hlast : a (Fin.last k) = true
      · simp only [hlast, ↓reduceIte, Fin.val_last]
        have hdiv : ((∑ i : Fin k, if a i.castSucc then 2 ^ i.castSucc.val else 0) + 2 ^ k) / 2 ^ k = 1 := by
          rw [Nat.add_div_right _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hlo]
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
        have hfin : (⟨k, hk⟩ : Fin (k + 1)) = Fin.last k := Fin.ext rfl
        rw [hfin, hlast]; rfl
      · simp only [hlast, Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [Nat.testBit_lt_two_pow hlo]
        have hfin : (⟨k, hk⟩ : Fin (k + 1)) = Fin.last k := Fin.ext rfl
        rw [hfin]; cases h : a (Fin.last k) <;> simp_all

private lemma exists_labelOf_iff (h : ℕ) (f : (Fin h → Bool) → Bool) (a : Fin (h + 4) → Bool) :
    (∃ idx : Fin (MOf h), labelOf h f idx = a) ↔ okLbl h f a = true := by
  constructor
  · rintro ⟨idx, rfl⟩; exact labelOf_ok h f idx
  · intro hok
    let idx : Fin (MOf h) := ⟨bitsVal (h + 3) (fun j => a ⟨j.val, by omega⟩),
      bitsVal_lt (h + 3) (fun j => a ⟨j.val, by omega⟩)⟩
    refine ⟨idx, ?_⟩
    funext j
    have hlt_bit : ∀ (k : ℕ) (hk : k < h + 3), idx.val.testBit k = a ⟨k, by omega⟩ := by
      intro k hk
      simpa [idx] using testBit_bitsVal (h + 3) (fun j => a ⟨j.val, by omega⟩) k hk
    by_cases hj : j.val < h + 3
    · simp only [labelOf, hj, ↓reduceIte]
      exact hlt_bit j.val hj
    · have hj_eq : j.val = h + 3 := by omega
      simp only [labelOf, hj, ↓reduceIte]
      have hdec : (fun i : Fin h => xor (idx.val.testBit i.val) (idx.val.testBit h)) = decLbl h a := by
        funext i
        simp only [decLbl]
        rw [hlt_bit i.val (by omega), hlt_bit h (by omega)]
      rw [hdec, hlt_bit (h + 1) (by omega), hlt_bit (h + 2) (by omega)]
      simp only [okLbl, beq_iff_eq, parLbl] at hok
      have hfin : j = ⟨h + 3, by omega⟩ := Fin.ext hj_eq
      rw [hfin, ← hok]
      cases a ⟨h + 1, by omega⟩ <;> cases a ⟨h + 2, by omega⟩ <;> cases a ⟨h + 3, by omega⟩ <;> rfl

private def probeOf (h : ℕ) (x : Fin h → Bool) (j : Fin (h + 4)) : Bool :=
  if t : j.val < h then x ⟨j.val, t⟩ else decide (j.val = h + 1)

private lemma okLbl_probe (h : ℕ) (f : (Fin h → Bool) → Bool) (x : Fin h → Bool) :
    okLbl h f (probeOf h x) = true ↔ f x = true := by
  have hdec : decLbl h (probeOf h x) = x := by
    funext i
    simp only [decLbl, probeOf]
    have h1 : i.val < h := i.isLt
    have h2 : ¬ (h < h) := by omega
    have h3 : h ≠ h + 1 := by omega
    simp [h1, h2, h3]
  have hpar : parLbl h (probeOf h x) = true := by
    simp only [parLbl, probeOf]
    have h1 : ¬ (h + 1 < h) := by omega
    have h2 : ¬ (h + 2 < h) := by omega
    have h3 : ¬ (h + 3 < h) := by omega
    simp [h1, h2, h3]
  simp only [okLbl, hdec, hpar, beq_iff_eq]
  exact eq_comm

private def gadgetEdges (h : ℕ) (idx : Fin (MOf h)) (a : Fin (h + 4) → Bool) :
    Finset (Fin (nOf h) × Fin (nOf h)) :=
  Finset.univ.biUnion fun j : Fin (h + 4) =>
    {(sVert h j, vVert h idx j),
     (sVert h j, pVert h idx),
     (vVert h idx j, pVert h idx),
     if a j then (vVert h idx j, qVert h idx) else (sVert h j, qVert h idx)}

private def graphOf (h : ℕ) (f : (Fin h → Bool) → Bool) : Finset (Fin (nOf h) × Fin (nOf h)) :=
  Finset.univ.biUnion fun idx : Fin (MOf h) => gadgetEdges h idx (labelOf h f idx)

private lemma graphOf_lt (h : ℕ) (f : (Fin h → Bool) → Bool) :
    ∀ e ∈ graphOf h f, e.1 < e.2 := by
  intro e he
  simp only [graphOf, gadgetEdges, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with ⟨idx, j, rfl | rfl | rfl | heq⟩
  · exact sVert_lt_vVert h idx j j
  · exact sVert_lt_pVert h idx j
  · exact vVert_lt_pVert h idx j
  · split_ifs at heq
    · rw [heq]; exact vVert_lt_qVert h idx j
    · rw [heq]; exact sVert_lt_qVert h idx j

private lemma mem_graphOf_sv (h : ℕ) (f : (Fin h → Bool) → Bool) (idx : Fin (MOf h)) (j : Fin (h + 4)) :
    (sVert h j, vVert h idx j) ∈ graphOf h f := by
  simp only [graphOf, gadgetEdges, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  exact ⟨idx, j, Or.inl rfl⟩

private lemma mem_graphOf_sp (h : ℕ) (f : (Fin h → Bool) → Bool) (idx : Fin (MOf h)) (j : Fin (h + 4)) :
    (sVert h j, pVert h idx) ∈ graphOf h f := by
  simp only [graphOf, gadgetEdges, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  exact ⟨idx, j, Or.inr (Or.inl rfl)⟩

private lemma mem_graphOf_vp (h : ℕ) (f : (Fin h → Bool) → Bool) (idx : Fin (MOf h)) (j : Fin (h + 4)) :
    (vVert h idx j, pVert h idx) ∈ graphOf h f := by
  simp only [graphOf, gadgetEdges, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  exact ⟨idx, j, Or.inr (Or.inr (Or.inl rfl))⟩

private lemma mem_graphOf_vq (h : ℕ) (f : (Fin h → Bool) → Bool) (idx : Fin (MOf h)) (j : Fin (h + 4))
    (ha : labelOf h f idx j = true) :
    (vVert h idx j, qVert h idx) ∈ graphOf h f := by
  simp only [graphOf, gadgetEdges, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  exact ⟨idx, j, Or.inr (Or.inr (Or.inr (by simp [ha])))⟩

private lemma mem_graphOf_sq (h : ℕ) (f : (Fin h → Bool) → Bool) (idx : Fin (MOf h)) (j : Fin (h + 4))
    (ha : labelOf h f idx j = false) :
    (sVert h j, qVert h idx) ∈ graphOf h f := by
  simp only [graphOf, gadgetEdges, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  exact ⟨idx, j, Or.inr (Or.inr (Or.inr (by simp [ha])))⟩

private def weightOf (h : ℕ) (v : Fin (nOf h)) : ℕ :=
  if v ∈ Dset h then MOf h else 1

private lemma weightOf_s (h : ℕ) (j : Fin (h + 4)) : weightOf h (sVert h j) = MOf h := by
  simp [weightOf, Dset]

private lemma weightOf_v (h : ℕ) (idx : Fin (MOf h)) (j : Fin (h + 4)) :
    weightOf h (vVert h idx j) = 1 := by
  have hnd : vVert h idx j ∉ Dset h :=
    Finset.disjoint_right.mp (block_disjoint_D h idx) (by simp [block])
  simp [weightOf, hnd]

private lemma weightOf_p (h : ℕ) (idx : Fin (MOf h)) : weightOf h (pVert h idx) = 1 := by
  have hnd : pVert h idx ∉ Dset h :=
    Finset.disjoint_right.mp (block_disjoint_D h idx) (by simp [block])
  simp [weightOf, hnd]

private lemma weightOf_q (h : ℕ) (idx : Fin (MOf h)) : weightOf h (qVert h idx) = 1 := by
  have hnd : qVert h idx ∉ Dset h :=
    Finset.disjoint_right.mp (block_disjoint_D h idx) (by simp [block])
  simp [weightOf, hnd]

private lemma sum_weightOf (h : ℕ) :
    ∑ v : Fin (nOf h), weightOf h v = (h + 5) * MOf h * 2 := by
  rw [sum_univ_split h (weightOf h)]
  simp only [weightOf_s, weightOf_p, weightOf_q, weightOf_v, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

private lemma weighted_sum_by_blocks (h : ℕ) (g : Fin (nOf h) → ℕ) :
    ∑ v : Fin (nOf h), weightOf h v * g v =
      ∑ idx : Fin (MOf h),
        (g (pVert h idx) + g (qVert h idx) +
          ∑ j : Fin (h + 4), (g (sVert h j) + g (vVert h idx j))) := by
  rw [sum_univ_split h (fun v => weightOf h v * g v)]
  simp only [weightOf_s, weightOf_p, weightOf_q, weightOf_v, one_mul]
  have hD : (∑ j : Fin (h + 4), MOf h * g (sVert h j)) =
      ∑ _idx : Fin (MOf h), ∑ j : Fin (h + 4), g (sVert h j) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.mul_sum]
  rw [hD, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro idx _
  rw [Finset.sum_add_distrib]
  ring

private lemma lp_lower_bound (h : ℕ) (f : (Fin h → Bool) → Bool)
    (y : Fin (nOf h) → Fin 3)
    (hy : ∀ e ∈ graphOf h f, 2 ≤ (y e.1).val + (y e.2).val) :
    (h + 5) * MOf h * 2 ≤ ∑ v : Fin (nOf h), weightOf h v * (y v).val := by
  rw [weighted_sum_by_blocks h (fun v => (y v).val)]
  have hterm : ∀ idx : Fin (MOf h),
      2 * (h + 5) ≤ (y (pVert h idx)).val + (y (qVert h idx)).val +
        ∑ j : Fin (h + 4), ((y (sVert h j)).val + (y (vVert h idx j)).val) := by
    intro idx
    have hsv : ∀ j, 2 ≤ (y (sVert h j)).val + (y (vVert h idx j)).val :=
      fun j => hy _ (mem_graphOf_sv h f idx j)
    have hsp : ∀ j, 2 ≤ (y (sVert h j)).val + (y (pVert h idx)).val :=
      fun j => hy _ (mem_graphOf_sp h f idx j)
    have hvp : ∀ j, 2 ≤ (y (vVert h idx j)).val + (y (pVert h idx)).val :=
      fun j => hy _ (mem_graphOf_vp h f idx j)
    have hq_pair : ∀ j, (y (qVert h idx)).val = 0 →
        (y (sVert h j)).val = 2 ∨ (y (vVert h idx j)).val = 2 := by
      intro j hq0
      cases ha : labelOf h f idx j
      · have hsq := hy _ (mem_graphOf_sq h f idx j ha)
        dsimp only at hsq
        have hlt := (y (sVert h j)).isLt
        left; omega
      · have hvq := hy _ (mem_graphOf_vq h f idx j ha)
        dsimp only at hvq
        have hlt := (y (vVert h idx j)).isLt
        right; omega
    have hsum_ge : ∀ c : ℕ, (∀ j : Fin (h + 4), c ≤ (y (sVert h j)).val + (y (vVert h idx j)).val) →
        (h + 4) * c ≤ ∑ j : Fin (h + 4), ((y (sVert h j)).val + (y (vVert h idx j)).val) := by
      intro c hc
      calc (h + 4) * c = ∑ _j : Fin (h + 4), c := by simp
        _ ≤ ∑ j : Fin (h + 4), ((y (sVert h j)).val + (y (vVert h idx j)).val) :=
          Finset.sum_le_sum (fun j _ => hc j)
    have hp_lt := (y (pVert h idx)).isLt
    have hq_lt := (y (qVert h idx)).isLt
    by_cases hp0 : (y (pVert h idx)).val = 0
    · have h4 : (h + 4) * 4 ≤ ∑ j : Fin (h + 4), ((y (sVert h j)).val + (y (vVert h idx j)).val) :=
        hsum_ge 4 (fun j => by have := hsp j; have := hvp j; omega)
      omega
    · by_cases hp1 : (y (pVert h idx)).val = 1
      · by_cases hq0 : (y (qVert h idx)).val = 0
        · have h3 : (h + 4) * 3 ≤ ∑ j : Fin (h + 4), ((y (sVert h j)).val + (y (vVert h idx j)).val) :=
            hsum_ge 3 (fun j => by
              have := hsp j; have := hvp j
              rcases hq_pair j hq0 with hs2 | hv2 <;> omega)
          omega
        · have h2 := hsum_ge 2 hsv
          omega
      · have hp2 : (y (pVert h idx)).val = 2 := by omega
        have h2 := hsum_ge 2 hsv
        omega
  calc (h + 5) * MOf h * 2 = ∑ _idx : Fin (MOf h), (2 * (h + 5)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
    _ ≤ _ := Finset.sum_le_sum (fun idx _ => hterm idx)

private lemma cover_block_bound (h : ℕ) (f : (Fin h → Bool) → Bool)
    (C : Finset (Fin (nOf h))) (hC : ∀ e ∈ graphOf h f, e.1 ∈ C ∨ e.2 ∈ C)
    (idx : Fin (MOf h)) :
    let cost := (if pVert h idx ∈ C then 1 else 0) + (if qVert h idx ∈ C then 1 else 0) +
      ∑ j : Fin (h + 4), ((if sVert h j ∈ C then 1 else 0) + (if vVert h idx j ∈ C then 1 else 0))
    (h + 5 ≤ cost) ∧ (labelOf h f idx ≠ (fun j => decide (sVert h j ∉ C)) → h + 6 ≤ cost) := by
  dsimp only
  have hpair : ∀ j : Fin (h + 4),
      1 ≤ (if sVert h j ∈ C then 1 else 0) + (if vVert h idx j ∈ C then 1 else 0) := by
    intro j
    rcases hC _ (mem_graphOf_sv h f idx j) with hs | hv
    · simp [hs]
    · simp [hv]
  have hsum1 : h + 4 ≤ ∑ j : Fin (h + 4),
      ((if sVert h j ∈ C then 1 else 0) + (if vVert h idx j ∈ C then 1 else 0)) := by
    calc h + 4 = ∑ _j : Fin (h + 4), 1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun j _ => hpair j)
  by_cases hp : pVert h idx ∈ C
  · by_cases hq : qVert h idx ∈ C
    · simp only [hp, hq, ↓reduceIte]
      exact ⟨by omega, fun _ => by omega⟩
    · simp only [hp, hq, ↓reduceIte]
      refine ⟨by omega, ?_⟩
      intro hne
      have hex : ∃ j : Fin (h + 4), labelOf h f idx j ≠ decide (sVert h j ∉ C) := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      rcases hex with ⟨j0, hj0⟩
      have h2_j0 : 2 ≤ (if sVert h j0 ∈ C then 1 else 0) + (if vVert h idx j0 ∈ C then 1 else 0) := by
        cases ha : labelOf h f idx j0
        · have hsq := hC _ (mem_graphOf_sq h f idx j0 ha)
          have hs : sVert h j0 ∈ C := hsq.resolve_right hq
          have : decide (sVert h j0 ∉ C) = false := by simp [hs]
          exact absurd (ha.trans this.symm) hj0
        · have hvq := hC _ (mem_graphOf_vq h f idx j0 ha)
          have hv : vVert h idx j0 ∈ C := hvq.resolve_right hq
          have hs : sVert h j0 ∈ C := by
            by_contra hns
            have : decide (sVert h j0 ∉ C) = true := by simp [hns]
            exact hj0 (ha.trans this.symm)
          simp [hs, hv]
      have hsum_gt : h + 5 ≤ ∑ j : Fin (h + 4),
          ((if sVert h j ∈ C then 1 else 0) + (if vVert h idx j ∈ C then 1 else 0)) := by
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun j : Fin (h + 4) => (if sVert h j ∈ C then 1 else 0) + (if vVert h idx j ∈ C then 1 else 0))
          (Finset.mem_univ j0)
        have hrest : h + 3 ≤ ∑ j ∈ Finset.univ.erase j0,
            ((if sVert h j ∈ C then 1 else 0) + (if vVert h idx j ∈ C then 1 else 0)) := by
          calc h + 3 = (Finset.univ.erase j0).card := by simp
            _ = ∑ _j ∈ Finset.univ.erase j0, 1 := by simp
            _ ≤ _ := Finset.sum_le_sum (fun j _ => hpair j)
        omega
      omega
  · have hsum2 : 2 * (h + 4) ≤ ∑ j : Fin (h + 4),
        ((if sVert h j ∈ C then 1 else 0) + (if vVert h idx j ∈ C then 1 else 0)) := by
      calc 2 * (h + 4) = ∑ _j : Fin (h + 4), 2 := by simp [Nat.mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun j _ => by
          have hs : sVert h j ∈ C := (hC _ (mem_graphOf_sp h f idx j)).resolve_right hp
          have hv : vVert h idx j ∈ C := (hC _ (mem_graphOf_vp h f idx j)).resolve_right hp
          simp [hs, hv]
    exact ⟨by omega, fun _ => by omega⟩

private lemma cover_sum_lower (h : ℕ) (f : (Fin h → Bool) → Bool)
    (C : Finset (Fin (nOf h))) (hC : ∀ e ∈ graphOf h f, e.1 ∈ C ∨ e.2 ∈ C) :
    (h + 6) * MOf h - 1 ≤ C.sum (weightOf h) ∧
    (¬ okLbl h f (fun j => decide (sVert h j ∉ C)) = true → (h + 6) * MOf h ≤ C.sum (weightOf h)) := by
  have hCsum : C.sum (weightOf h) = ∑ v : Fin (nOf h), weightOf h v * (if v ∈ C then 1 else 0) := by
    have hf : Finset.univ.filter (fun v => v ∈ C) = C := by ext v; simp
    have hmul : C.sum (weightOf h) = ∑ v : Fin (nOf h), if v ∈ C then weightOf h v else 0 := by
      rw [← Finset.sum_filter, hf]
    rw [hmul]
    apply Finset.sum_congr rfl
    intro v _; split_ifs <;> simp
  rw [hCsum, weighted_sum_by_blocks h (fun v => if v ∈ C then 1 else 0)]
  let c : Fin (h + 4) → Bool := fun j => decide (sVert h j ∉ C)
  constructor
  · by_cases hok : okLbl h f c = true
    · rcases (exists_labelOf_iff h f c).mpr hok with ⟨idx0, hidx0⟩
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun idx : Fin (MOf h) =>
          (if pVert h idx ∈ C then 1 else 0) + (if qVert h idx ∈ C then 1 else 0) +
          ∑ j : Fin (h + 4), ((if sVert h j ∈ C then 1 else 0) + (if vVert h idx j ∈ C then 1 else 0)))
        (Finset.mem_univ idx0)
      have h0 := (cover_block_bound h f C hC idx0).1
      have hrest : (MOf h - 1) * (h + 6) ≤ ∑ idx ∈ Finset.univ.erase idx0,
          ((if pVert h idx ∈ C then 1 else 0) + (if qVert h idx ∈ C then 1 else 0) +
           ∑ j : Fin (h + 4), ((if sVert h j ∈ C then 1 else 0) + (if vVert h idx j ∈ C then 1 else 0))) := by
        calc (MOf h - 1) * (h + 6) = ∑ _idx ∈ Finset.univ.erase idx0, (h + 6) := by
              simp [Finset.card_erase_of_mem]
          _ ≤ _ := Finset.sum_le_sum fun idx hidx => by
              have hne : idx ≠ idx0 := (Finset.mem_erase.mp hidx).1
              have hne_lbl : labelOf h f idx ≠ c := fun heq =>
                hne (labelOf_inj h f (heq.trans hidx0.symm))
              exact (cover_block_bound h f C hC idx).2 hne_lbl
      have hM1 : 1 ≤ MOf h := M_pos h
      have hmul : (MOf h - 1) * (h + 6) + (h + 6) = (h + 6) * MOf h := by
        have := Nat.sub_add_cancel hM1
        calc (MOf h - 1) * (h + 6) + (h + 6) = ((MOf h - 1) + 1) * (h + 6) := by ring
          _ = MOf h * (h + 6) := by rw [this]
          _ = (h + 6) * MOf h := Nat.mul_comm _ _
      omega
    · have hall : (h + 6) * MOf h ≤ ∑ idx : Fin (MOf h),
          ((if pVert h idx ∈ C then 1 else 0) + (if qVert h idx ∈ C then 1 else 0) +
           ∑ j : Fin (h + 4), ((if sVert h j ∈ C then 1 else 0) + (if vVert h idx j ∈ C then 1 else 0))) := by
        calc (h + 6) * MOf h = ∑ _idx : Fin (MOf h), (h + 6) := by
              simp [Nat.mul_comm]
          _ ≤ _ := Finset.sum_le_sum fun idx _ =>
              (cover_block_bound h f C hC idx).2 (fun heq => hok (by dsimp only [c]; rw [← heq]; exact labelOf_ok h f idx))
      omega
  · intro hnotok
    calc (h + 6) * MOf h = ∑ _idx : Fin (MOf h), (h + 6) := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun idx _ =>
          (cover_block_bound h f C hC idx).2 (fun heq => hnotok (by rw [← heq]; exact labelOf_ok h f idx))

private def mkCover (h : ℕ) (c : Fin (h + 4) → Bool) (omitIdx : Option (Fin (MOf h))) :
    Finset (Fin (nOf h)) :=
  Finset.univ.filter fun v : Fin (nOf h) =>
    if hv : v.val < h + 4 then
      c ⟨v.val, hv⟩ = false
    else
      let off := (v.val - (h + 4)) % (h + 6)
      if hoff : off < h + 4 then
        c ⟨off, hoff⟩ = true
      else if off = h + 4 then
        True
      else
        omitIdx ≠ some ⟨(v.val - (h + 4)) / (h + 6), by
          have hv2 := v.isLt; unfold nOf at hv2; unfold MOf
          rw [Nat.div_lt_iff_lt_mul (by omega)]
          have hcomm : 2 ^ (h + 3) * (h + 6) = (h + 6) * 2 ^ (h + 3) := Nat.mul_comm _ _
          omega⟩

private lemma mem_mkCover_s (h : ℕ) (c : Fin (h + 4) → Bool) (omitIdx : Option (Fin (MOf h)))
    (j : Fin (h + 4)) :
    sVert h j ∈ mkCover h c omitIdx ↔ c j = false := by
  simp only [mkCover, Finset.mem_filter, Finset.mem_univ, true_and, sVert, j.isLt, ↓reduceDIte]

private lemma mem_mkCover_v (h : ℕ) (c : Fin (h + 4) → Bool) (omitIdx : Option (Fin (MOf h)))
    (idx : Fin (MOf h)) (j : Fin (h + 4)) :
    vVert h idx j ∈ mkCover h c omitIdx ↔ c j = true := by
  have hnot : ¬ ((vVert h idx j).val < h + 4) := by simp only [vVert]; omega
  have hoff : ((vVert h idx j).val - (h + 4)) % (h + 6) = j.val := by
    simp only [vVert]
    have hsub : h + 4 + idx.val * (h + 6) + j.val - (h + 4) = j.val + (h + 6) * idx.val := by
      have : idx.val * (h + 6) = (h + 6) * idx.val := Nat.mul_comm _ _
      omega
    rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  simp only [mkCover, Finset.mem_filter, Finset.mem_univ, true_and, hnot, ↓reduceDIte, hoff,
    j.isLt]

private lemma mem_mkCover_p (h : ℕ) (c : Fin (h + 4) → Bool) (omitIdx : Option (Fin (MOf h)))
    (idx : Fin (MOf h)) :
    pVert h idx ∈ mkCover h c omitIdx := by
  have hnot : ¬ ((pVert h idx).val < h + 4) := by simp only [pVert]; omega
  have hoff : ((pVert h idx).val - (h + 4)) % (h + 6) = h + 4 := by
    simp only [pVert]
    have hsub : h + 4 + idx.val * (h + 6) + (h + 4) - (h + 4) = (h + 4) + (h + 6) * idx.val := by
      have : idx.val * (h + 6) = (h + 6) * idx.val := Nat.mul_comm _ _
      omega
    rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hnlt : ¬ (h + 4 < h + 4) := by omega
  simp only [mkCover, Finset.mem_filter, Finset.mem_univ, true_and, hnot, ↓reduceDIte, hoff,
    hnlt, ↓reduceIte]

private lemma mem_mkCover_q (h : ℕ) (c : Fin (h + 4) → Bool) (omitIdx : Option (Fin (MOf h)))
    (idx : Fin (MOf h)) :
    qVert h idx ∈ mkCover h c omitIdx ↔ omitIdx ≠ some idx := by
  have hnot : ¬ ((qVert h idx).val < h + 4) := by simp only [qVert]; omega
  have hoff : ((qVert h idx).val - (h + 4)) % (h + 6) = h + 5 := by
    simp only [qVert]
    have hsub : h + 4 + idx.val * (h + 6) + (h + 5) - (h + 4) = (h + 5) + (h + 6) * idx.val := by
      have : idx.val * (h + 6) = (h + 6) * idx.val := Nat.mul_comm _ _
      omega
    rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hdiv : ((qVert h idx).val - (h + 4)) / (h + 6) = idx.val := by
    simp only [qVert]
    have hsub : h + 4 + idx.val * (h + 6) + (h + 5) - (h + 4) = (h + 5) + (h + 6) * idx.val := by
      have : idx.val * (h + 6) = (h + 6) * idx.val := Nat.mul_comm _ _
      omega
    rw [hsub, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  have hnlt : ¬ (h + 5 < h + 4) := by omega
  have hneq : ¬ (h + 5 = h + 4) := by omega
  simp only [mkCover, Finset.mem_filter, Finset.mem_univ, true_and, hnot, ↓reduceDIte, hoff,
    hnlt, hneq, ↓reduceIte]
  have hfin : (⟨((qVert h idx).val - (h + 4)) / (h + 6), by
      have hv2 := (qVert h idx).isLt; unfold nOf at hv2; unfold MOf
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      have hcomm : 2 ^ (h + 3) * (h + 6) = (h + 6) * 2 ^ (h + 3) := Nat.mul_comm _ _
      omega⟩ : Fin (MOf h)) = idx := Fin.ext hdiv
  rw [hfin]

private lemma mkCover_is_cover (h : ℕ) (f : (Fin h → Bool) → Bool)
    (c : Fin (h + 4) → Bool) (omitIdx : Option (Fin (MOf h)))
    (homit : ∀ idx0, omitIdx = some idx0 → labelOf h f idx0 = c) :
    ∀ e ∈ graphOf h f, e.1 ∈ mkCover h c omitIdx ∨ e.2 ∈ mkCover h c omitIdx := by
  intro e he
  simp only [graphOf, gadgetEdges, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with ⟨idx, j, rfl | rfl | rfl | heq⟩
  · cases hc : c j
    · left; exact (mem_mkCover_s h c omitIdx j).mpr hc
    · right; exact (mem_mkCover_v h c omitIdx idx j).mpr hc
  · right; exact mem_mkCover_p h c omitIdx idx
  · right; exact mem_mkCover_p h c omitIdx idx
  · by_cases hq : omitIdx = some idx
    · have hlbl : labelOf h f idx = c := homit idx hq
      rw [hlbl] at heq
      cases hc : c j
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at heq
        rw [heq]; left; exact (mem_mkCover_s h c omitIdx j).mpr hc
      · simp only [hc, ↓reduceIte] at heq
        rw [heq]; left; exact (mem_mkCover_v h c omitIdx idx j).mpr hc
    · have hmq : qVert h idx ∈ mkCover h c omitIdx := (mem_mkCover_q h c omitIdx idx).mpr hq
      split_ifs at heq <;> (rw [heq]; right; exact hmq)

private lemma mkCover_sum (h : ℕ) (c : Fin (h + 4) → Bool) (omitIdx : Option (Fin (MOf h))) :
    (mkCover h c omitIdx).sum (weightOf h) =
      match omitIdx with
      | none => (h + 6) * MOf h
      | some _ => (h + 6) * MOf h - 1 := by
  have hCsum : (mkCover h c omitIdx).sum (weightOf h) =
      ∑ v : Fin (nOf h), weightOf h v * (if v ∈ mkCover h c omitIdx then 1 else 0) := by
    have hf : Finset.univ.filter (fun v => v ∈ mkCover h c omitIdx) = mkCover h c omitIdx := by
      ext v; simp
    have hmul : (mkCover h c omitIdx).sum (weightOf h) =
        ∑ v : Fin (nOf h), if v ∈ mkCover h c omitIdx then weightOf h v else 0 := by
      rw [← Finset.sum_filter, hf]
    rw [hmul]
    apply Finset.sum_congr rfl
    intro v _; split_ifs <;> simp
  rw [hCsum, weighted_sum_by_blocks h (fun v => if v ∈ mkCover h c omitIdx then 1 else 0)]
  have hpair : ∀ idx (j : Fin (h + 4)),
      (if sVert h j ∈ mkCover h c omitIdx then 1 else 0) +
      (if vVert h idx j ∈ mkCover h c omitIdx then 1 else 0) = 1 := by
    intro idx j
    simp only [mem_mkCover_s, mem_mkCover_v]
    cases c j <;> simp
  have hterm : ∀ idx : Fin (MOf h),
      (if pVert h idx ∈ mkCover h c omitIdx then 1 else 0) +
      (if qVert h idx ∈ mkCover h c omitIdx then 1 else 0) +
      ∑ j : Fin (h + 4), ((if sVert h j ∈ mkCover h c omitIdx then 1 else 0) +
        (if vVert h idx j ∈ mkCover h c omitIdx then 1 else 0)) =
      if omitIdx = some idx then h + 5 else h + 6 := by
    intro idx
    have hsum : (∑ j : Fin (h + 4), ((if sVert h j ∈ mkCover h c omitIdx then 1 else 0) +
        (if vVert h idx j ∈ mkCover h c omitIdx then 1 else 0))) = h + 4 := by
      calc _ = ∑ _j : Fin (h + 4), 1 := Finset.sum_congr rfl (fun j _ => hpair idx j)
        _ = h + 4 := by simp
    rw [hsum]
    simp only [mem_mkCover_p, ↓reduceIte, mem_mkCover_q]
    by_cases hq : omitIdx = some idx <;> simp [hq] <;> omega
  have hrew : (∑ idx : Fin (MOf h),
      ((if pVert h idx ∈ mkCover h c omitIdx then 1 else 0) +
       (if qVert h idx ∈ mkCover h c omitIdx then 1 else 0) +
       ∑ j : Fin (h + 4), ((if sVert h j ∈ mkCover h c omitIdx then 1 else 0) +
         (if vVert h idx j ∈ mkCover h c omitIdx then 1 else 0)))) =
      ∑ idx : Fin (MOf h), (if omitIdx = some idx then h + 5 else h + 6) :=
    Finset.sum_congr rfl (fun idx _ => hterm idx)
  rw [hrew]
  cases omitIdx with
  | none =>
    simp [Nat.mul_comm]
  | some idx0 =>
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx0)]
    have hrest : (∑ idx ∈ Finset.univ.erase idx0,
        if some idx0 = some idx then h + 5 else h + 6) = (MOf h - 1) * (h + 6) := by
      have : ∀ idx ∈ Finset.univ.erase idx0,
          (if some idx0 = some idx then h + 5 else h + 6) = h + 6 := by
        intro idx hidx
        have hne : idx ≠ idx0 := (Finset.mem_erase.mp hidx).1
        simp [Ne.symm hne]
      rw [Finset.sum_congr rfl this]
      simp [Finset.card_erase_of_mem]
    rw [hrest]
    simp only [↓reduceIte]
    have hM1 : 1 ≤ MOf h := M_pos h
    have hmul : (MOf h - 1) * (h + 6) + (h + 6) = (h + 6) * MOf h := by
      have := Nat.sub_add_cancel hM1
      calc (MOf h - 1) * (h + 6) + (h + 6) = ((MOf h - 1) + 1) * (h + 6) := by ring
        _ = MOf h * (h + 6) := by rw [this]
        _ = (h + 6) * MOf h := Nat.mul_comm _ _
    omega

private lemma consistent_card (h : ℕ) (f : (Fin h → Bool) → Bool)
    (R U : Finset (Fin (h + 4))) (hRne : R.Nonempty) :
    (Finset.univ.filter fun idx : Fin (MOf h) =>
      (∀ j ∈ R, labelOf h f idx j = decide (j ∈ U)) ∨
      (∀ j ∈ R, labelOf h f idx j = !decide (j ∈ U))).card = 2 ^ ((h + 4) - R.card) := by
  let A : Finset (Fin (h + 4) → Bool) :=
    Finset.univ.filter (fun a : Fin (h + 4) → Bool => ∀ j ∈ R, a j = decide (j ∈ U))
  have hAcard : A.card = 2 ^ ((h + 4) - R.card) := by
    let compl : Finset (Fin (h + 4)) := Finset.univ \ R
    have hcard_compl : compl.card = (h + 4) - R.card := by
      simp [compl, Finset.card_sdiff, Finset.subset_univ]
    have hbij : A.card = (Finset.univ : Finset (compl → Bool)).card := by
      apply Finset.card_bij (fun a _ => fun j : compl => a j.1)
      · intro a _; exact Finset.mem_univ _
      · intro a1 ha1 a2 ha2 heq
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2
        funext j
        by_cases hj : j ∈ R
        · rw [ha1 j hj, ha2 j hj]
        · have hjc : j ∈ compl := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
          exact congrFun heq ⟨j, hjc⟩
      · intro g _
        let a : Fin (h + 4) → Bool := fun j =>
          if hj : j ∈ R then decide (j ∈ U) else g ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩
        refine ⟨a, ?_, ?_⟩
        · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          intro j hj; simp [a, hj]
        · funext ⟨j, hjc⟩
          have hj : j ∉ R := (Finset.mem_sdiff.mp hjc).2
          simp [a, hj]
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hcard_compl]
  rw [← hAcard]
  symm
  let pick : (Fin (h + 4) → Bool) → Fin (MOf h) := fun a =>
    if hok : okLbl h f a = true then
      ((exists_labelOf_iff h f a).mpr hok).choose
    else
      ((exists_labelOf_iff h f (negLbl h a)).mpr (by rw [okLbl_neg, Bool.eq_false_iff.mpr hok]; rfl)).choose
  have hpick_spec : ∀ a, labelOf h f (pick a) = a ∨ labelOf h f (pick a) = negLbl h a := by
    intro a
    unfold pick
    split_ifs with hok
    · left; exact ((exists_labelOf_iff h f a).mpr hok).choose_spec
    · right
      exact ((exists_labelOf_iff h f (negLbl h a)).mpr
        (by rw [okLbl_neg, Bool.eq_false_iff.mpr hok]; rfl)).choose_spec
  apply Finset.card_bij (fun a _ => pick a)
  · intro a ha
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hpick_spec a with h1 | h2
    · left; intro j hj; rw [h1]; exact ha j hj
    · right; intro j hj; rw [h2]; simp only [negLbl, ha j hj]
  · intro a1 ha1 a2 ha2 heq
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2
    have hlbl : labelOf h f (pick a1) = labelOf h f (pick a2) := congrArg (labelOf h f) heq
    rcases hRne with ⟨j0, hj0⟩
    rcases hpick_spec a1 with h1 | h1 <;> rcases hpick_spec a2 with h2 | h2
    · rw [h1, h2] at hlbl; exact hlbl
    · rw [h1, h2] at hlbl
      have hj := congrFun hlbl j0
      simp only [negLbl, ha1 j0 hj0, ha2 j0 hj0] at hj
      cases decide (j0 ∈ U) <;> simp at hj
    · rw [h1, h2] at hlbl
      have hj := congrFun hlbl j0
      simp only [negLbl, ha1 j0 hj0, ha2 j0 hj0] at hj
      cases decide (j0 ∈ U) <;> simp at hj
    · rw [h1, h2] at hlbl
      funext j
      have hj := congrFun hlbl j
      simp only [negLbl] at hj
      cases h1j : a1 j <;> cases h2j : a2 j <;> simp_all
  · intro idx hidx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
    rcases hidx with hpos | hneg
    · refine ⟨labelOf h f idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩, ?_⟩
      apply labelOf_inj h f
      have hok : okLbl h f (labelOf h f idx) = true := labelOf_ok h f idx
      unfold pick
      simp only [hok, ↓reduceDIte]
      exact ((exists_labelOf_iff h f (labelOf h f idx)).mpr hok).choose_spec
    · refine ⟨negLbl h (labelOf h f idx), ?_, ?_⟩
      · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, negLbl]
        intro j hj; rw [hneg j hj]; simp
      · apply labelOf_inj h f
        have hok : okLbl h f (negLbl h (labelOf h f idx)) = false := by
          rw [okLbl_neg, labelOf_ok h f idx]; rfl
        have hnot : ¬ (okLbl h f (negLbl h (labelOf h f idx)) = true) := by simp [hok]
        unfold pick
        simp only [hnot, ↓reduceDIte]
        have hnn : negLbl h (negLbl h (labelOf h f idx)) = labelOf h f idx := by
          funext j; simp [negLbl]
        have hspec := ((exists_labelOf_iff h f (negLbl h (negLbl h (labelOf h f idx)))).mpr
          (by rw [okLbl_neg, hok]; rfl)).choose_spec
        exact hspec.trans hnn

private lemma frame_iff (h : ℕ) (f : (Fin h → Bool) → Bool)
    (R U : Finset (Fin (h + 4))) (B : ℕ) :
    (∃ T S : Finset (Fin (nOf h)),
      (∀ e ∈ graphOf h f, e.1 ∉ T → e.2 ∉ T → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
      (∀ j, sVert h j ∉ T ↔ j ∈ R) ∧
      (∀ j ∈ R, sVert h j ∈ S ↔ j ∈ U) ∧
      (T \ Dset h).card ≤ B) ↔
    2 * MOf h ≤ B + 2 ^ ((h + 4) - R.card) := by
  by_cases hR : R = ∅
  · subst hR
    have hpow : 2 ^ ((h + 4) - (∅ : Finset (Fin (h + 4))).card) = 2 * MOf h := by
      simp only [Finset.card_empty, Nat.sub_zero, MOf]
      rw [show h + 4 = (h + 3) + 1 by omega, pow_succ]; ring
    rw [hpow]
    constructor
    · intro _; omega
    · intro _
      let T : Finset (Fin (nOf h)) := Dset h
      let S : Finset (Fin (nOf h)) := Finset.univ.filter fun v : Fin (nOf h) =>
        ¬ (v.val < h + 4) ∧ (v.val - (h + 4)) % (h + 6) < h + 4
      refine ⟨T, S, ?_, ?_, ?_, ?_⟩
      · intro e he h1 h2
        simp only [graphOf, gadgetEdges, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with ⟨idx, j, rfl | rfl | rfl | heq⟩
        · exact absurd (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩) h1
        · exact absurd (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩) h1
        · have hvS : vVert h idx j ∈ S := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, vVert]
            refine ⟨by omega, ?_⟩
            have hsub : h + 4 + idx.val * (h + 6) + j.val - (h + 4) = j.val + (h + 6) * idx.val := by
              have : idx.val * (h + 6) = (h + 6) * idx.val := Nat.mul_comm _ _; omega
            rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
            exact j.isLt
          have hpS : pVert h idx ∉ S := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, pVert, not_and, not_lt]
            intro _
            have hsub : h + 4 + idx.val * (h + 6) + (h + 4) - (h + 4) = (h + 4) + (h + 6) * idx.val := by
              have : idx.val * (h + 6) = (h + 6) * idx.val := Nat.mul_comm _ _; omega
            rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          simp [hvS, hpS]
        · split_ifs at heq with ha
          · rw [heq]
            have hvS : vVert h idx j ∈ S := by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, vVert]
              refine ⟨by omega, ?_⟩
              have hsub : h + 4 + idx.val * (h + 6) + j.val - (h + 4) = j.val + (h + 6) * idx.val := by
                have : idx.val * (h + 6) = (h + 6) * idx.val := Nat.mul_comm _ _; omega
              rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
              exact j.isLt
            have hqS : qVert h idx ∉ S := by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, qVert, not_and, not_lt]
              intro _
              have hsub : h + 4 + idx.val * (h + 6) + (h + 5) - (h + 4) = (h + 5) + (h + 6) * idx.val := by
                have : idx.val * (h + 6) = (h + 6) * idx.val := Nat.mul_comm _ _; omega
              rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
              omega
            simp [hvS, hqS]
          · rw [heq] at h1
            exact absurd (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩) h1
      · intro j
        have hm : sVert h j ∈ Dset h := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
        simp [T, hm]
      · intro j hj; exact False.elim (Finset.notMem_empty j hj)
      · simp [T]
  · have hRne : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr hR
    let consPred : Fin (MOf h) → Prop := fun idx =>
      (∀ j ∈ R, labelOf h f idx j = decide (j ∈ U)) ∨
      (∀ j ∈ R, labelOf h f idx j = !decide (j ∈ U))
    have hcons_card : (Finset.univ.filter consPred).card = 2 ^ ((h + 4) - R.card) :=
      consistent_card h f R U hRne
    constructor
    · rintro ⟨T, S, hbip, hTR, hSU, hTcard⟩
      rw [card_diff_D_eq_sum_blocks h T] at hTcard
      have hblk : ∀ idx : Fin (MOf h),
          (if consPred idx then 1 else 2) ≤ (T ∩ block h idx).card := by
        intro idx
        have hge1 : 1 ≤ (T ∩ block h idx).card := by
          rcases hRne with ⟨j0, hj0⟩
          have hs_notT : sVert h j0 ∉ T := (hTR j0).mpr hj0
          by_cases hpT : pVert h idx ∈ T
          · exact Finset.card_pos.mpr ⟨pVert h idx, Finset.mem_inter.mpr ⟨hpT, by simp [block]⟩⟩
          · by_cases hvT : vVert h idx j0 ∈ T
            · exact Finset.card_pos.mpr ⟨vVert h idx j0, Finset.mem_inter.mpr ⟨hvT, by simp [block]⟩⟩
            · exfalso
              have h1 := hbip _ (mem_graphOf_sv h f idx j0) hs_notT hvT
              have h2 := hbip _ (mem_graphOf_sp h f idx j0) hs_notT hpT
              have h3 := hbip _ (mem_graphOf_vp h f idx j0) hvT hpT
              tauto
        split_ifs with hcons
        · exact hge1
        · by_contra hlt2
          have hcard1 : (T ∩ block h idx).card = 1 := by omega
          rcases Finset.card_eq_one.mp hcard1 with ⟨z, hz⟩
          have hmem_z : ∀ w ∈ block h idx, w ∈ T ↔ w = z := by
            intro w hw
            constructor
            · intro hwT
              have : w ∈ T ∩ block h idx := Finset.mem_inter.mpr ⟨hwT, hw⟩
              rw [hz] at this; exact Finset.mem_singleton.mp this
            · intro hwz
              subst hwz
              have : w ∈ T ∩ block h idx := by rw [hz]; exact Finset.mem_singleton_self w
              exact (Finset.mem_inter.mp this).1
          have hnot1 : ∃ j1 ∈ R, labelOf h f idx j1 ≠ decide (j1 ∈ U) := by
            by_contra hall; push Not at hall; exact hcons (Or.inl hall)
          have hnot2 : ∃ j2 ∈ R, labelOf h f idx j2 ≠ !decide (j2 ∈ U) := by
            by_contra hall; push Not at hall; exact hcons (Or.inr hall)
          rcases hnot1 with ⟨j1, hj1, hne1⟩
          rcases hnot2 with ⟨j2, hj2, hne2⟩
          have hj12 : j1 ≠ j2 := by
            intro heq; subst heq
            cases labelOf h f idx j1 <;> cases decide (j1 ∈ U) <;> simp_all
          have hp_eq_z : pVert h idx = z := by
            by_contra hpnz
            have hp_notT : pVert h idx ∉ T := fun hT => hpnz ((hmem_z _ (by simp [block])).mp hT)
            have hv1_or_v2 : vVert h idx j1 ∉ T ∨ vVert h idx j2 ∉ T := by
              by_cases hv1 : vVert h idx j1 = z
              · right; intro hT
                have hv2 : vVert h idx j2 = z := (hmem_z _ (by simp [block])).mp hT
                exact hj12 (vVert_inj h idx (hv1.trans hv2.symm))
              · left; intro hT; exact hv1 ((hmem_z _ (by simp [block])).mp hT)
            rcases hv1_or_v2 with hv1 | hv2
            · have hs1 : sVert h j1 ∉ T := (hTR j1).mpr hj1
              have e1 := hbip _ (mem_graphOf_sv h f idx j1) hs1 hv1
              have e2 := hbip _ (mem_graphOf_sp h f idx j1) hs1 hp_notT
              have e3 := hbip _ (mem_graphOf_vp h f idx j1) hv1 hp_notT
              tauto
            · have hs2 : sVert h j2 ∉ T := (hTR j2).mpr hj2
              have e1 := hbip _ (mem_graphOf_sv h f idx j2) hs2 hv2
              have e2 := hbip _ (mem_graphOf_sp h f idx j2) hs2 hp_notT
              have e3 := hbip _ (mem_graphOf_vp h f idx j2) hv2 hp_notT
              tauto
          have hq_notT : qVert h idx ∉ T := by
            intro hT
            have hq_eq : qVert h idx = z := (hmem_z _ (by simp [block])).mp hT
            exact ne_of_lt (pVert_lt_qVert h idx) (hp_eq_z.trans hq_eq.symm)
          have hv_notT : ∀ j : Fin (h + 4), vVert h idx j ∉ T := by
            intro j hT
            have hv_eq : vVert h idx j = z := (hmem_z _ (by simp [block])).mp hT
            exact ne_of_lt (vVert_lt_pVert h idx j) (hv_eq.trans hp_eq_z.symm)
          have hcol : ∀ j ∈ R, (sVert h j ∈ S ↔ qVert h idx ∈ S) ↔ labelOf h f idx j = true := by
            intro j hj
            have hs_notT : sVert h j ∉ T := (hTR j).mpr hj
            cases ha : labelOf h f idx j
            · have e := hbip _ (mem_graphOf_sq h f idx j ha) hs_notT hq_notT
              simp only [Bool.false_eq_true, iff_false]
              tauto
            · have e1 := hbip _ (mem_graphOf_sv h f idx j) hs_notT (hv_notT j)
              have e2 := hbip _ (mem_graphOf_vq h f idx j ha) (hv_notT j) hq_notT
              simp only [iff_true]
              tauto
          by_cases hqS : qVert h idx ∈ S
          · have h1 := hcol j1 hj1
            have hu1 := hSU j1 hj1
            have heq1 : labelOf h f idx j1 = decide (j1 ∈ U) := by
              by_cases hj1U : j1 ∈ U
              · have : labelOf h f idx j1 = true := h1.mp ⟨fun _ => hqS, fun _ => hu1.mpr hj1U⟩
                simp [this, hj1U]
              · have : labelOf h f idx j1 ≠ true := fun ht => hj1U (hu1.mp ((h1.mpr ht).mpr hqS))
                have hf : labelOf h f idx j1 = false := Bool.eq_false_iff.mpr this
                simp [hf, hj1U]
            exact hne1 heq1
          · have h2 := hcol j2 hj2
            have hu2 := hSU j2 hj2
            have heq2 : labelOf h f idx j2 = !decide (j2 ∈ U) := by
              by_cases hj2U : j2 ∈ U
              · have : labelOf h f idx j2 ≠ true := fun ht => hqS ((h2.mpr ht).mp (hu2.mpr hj2U))
                have hf : labelOf h f idx j2 = false := Bool.eq_false_iff.mpr this
                simp [hf, hj2U]
              · have : labelOf h f idx j2 = true :=
                  h2.mp ⟨fun hs => False.elim (hj2U (hu2.mp hs)), fun hq => False.elim (hqS hq)⟩
                simp [this, hj2U]
            exact hne2 heq2
      have hsum_lb : ∑ idx : Fin (MOf h), (if consPred idx then 1 else 2) ≤ B :=
        le_trans (Finset.sum_le_sum (fun idx _ => hblk idx)) hTcard
      have hsum_eq : (∑ idx : Fin (MOf h), (if consPred idx then 1 else 2)) +
          (Finset.univ.filter consPred).card = 2 * MOf h := by
        have h1 : (Finset.univ.filter consPred).card =
            ∑ idx : Fin (MOf h), if consPred idx then 1 else 0 := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [h1, ← Finset.sum_add_distrib]
        have h2 : ∀ idx : Fin (MOf h),
            (if consPred idx then 1 else 2) + (if consPred idx then 1 else 0) = 2 := by
          intro idx; split_ifs <;> rfl
        rw [Finset.sum_congr rfl (fun idx _ => h2 idx)]
        simp [Nat.mul_comm]
      rw [hcons_card] at hsum_eq
      omega
    · intro hB
      let T : Finset (Fin (nOf h)) :=
        (Finset.univ.filter fun j : Fin (h + 4) => j ∉ R).image (sVert h) ∪
        Finset.univ.image (pVert h) ∪
        (Finset.univ.filter fun idx : Fin (MOf h) => ¬ consPred idx).image (qVert h)
      let qInS : Fin (MOf h) → Prop := fun idx =>
        ∀ j ∈ R, labelOf h f idx j = decide (j ∈ U)
      let S : Finset (Fin (nOf h)) :=
        U.image (sVert h) ∪
        (Finset.univ.filter qInS).image (qVert h) ∪
        Finset.univ.biUnion fun idx : Fin (MOf h) =>
          (Finset.univ.filter fun j : Fin (h + 4) =>
            if j ∈ R then j ∉ U else ¬ qInS idx).image (vVert h idx)
      have hTR : ∀ j : Fin (h + 4), sVert h j ∉ T ↔ j ∈ R := by
        intro j
        simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hnot
          by_contra hjR
          exact hnot (Or.inl (Or.inl ⟨j, hjR, rfl⟩))
        · intro hjR hmem
          rcases hmem with (⟨j', hj', heq⟩ | ⟨idx, heq⟩) | ⟨idx, _, heq⟩
          · exact hj' (sVert_inj h heq ▸ hjR)
          · exact ne_of_lt (sVert_lt_pVert h idx j) heq.symm
          · exact ne_of_lt (sVert_lt_qVert h idx j) heq.symm
      have hSU : ∀ j ∈ R, sVert h j ∈ S ↔ j ∈ U := by
        intro j _
        simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ((⟨j', hj', heq⟩ | ⟨idx, _, heq⟩) | ⟨idx, j', _, heq⟩)
          · exact sVert_inj h heq ▸ hj'
          · exact False.elim (ne_of_lt (sVert_lt_qVert h idx j) heq.symm)
          · exact False.elim (ne_of_lt (sVert_lt_vVert h idx j j') heq.symm)
        · intro hjU; exact Or.inl (Or.inl ⟨j, hjU, rfl⟩)
      have hvS : ∀ idx (j : Fin (h + 4)),
          vVert h idx j ∈ S ↔ (if j ∈ R then j ∉ U else ¬ qInS idx) := by
        intro idx j
        simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ((⟨j', _, heq⟩ | ⟨idx', _, heq⟩) | ⟨idx', j', hj', heq⟩)
          · exact False.elim (ne_of_lt (sVert_lt_vVert h idx j' j) heq)
          · have h1 : vVert h idx j ∈ block h idx := by simp [block]
            have h2 : qVert h idx' ∈ block h idx' := by simp [block]
            by_cases hidx : idx = idx'
            · subst hidx; exact False.elim (ne_of_lt (vVert_lt_qVert h idx j) heq.symm)
            · exact False.elim (Finset.disjoint_left.mp (block_pairwise_disjoint h hidx) h1 (heq ▸ h2))
          · have h1 : vVert h idx j ∈ block h idx := by simp [block]
            have h2 : vVert h idx' j' ∈ block h idx' := by simp [block]
            by_cases hidx : idx = idx'
            · subst hidx; exact vVert_inj h idx heq ▸ hj'
            · exact False.elim (Finset.disjoint_left.mp (block_pairwise_disjoint h hidx) h1 (heq ▸ h2))
        · intro hjP; exact Or.inr ⟨idx, j, hjP, rfl⟩
      have hqS : ∀ idx : Fin (MOf h), qVert h idx ∈ S ↔ qInS idx := by
        intro idx
        simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ((⟨j', _, heq⟩ | ⟨idx', h1, heq⟩) | ⟨idx', j', _, heq⟩)
          · exact False.elim (ne_of_lt (sVert_lt_qVert h idx j') heq)
          · have hidx : idx' = idx := by
              by_contra hne
              exact Finset.disjoint_left.mp (block_pairwise_disjoint h hne)
                (show qVert h idx' ∈ block h idx' by simp [block])
                (heq ▸ show qVert h idx ∈ block h idx by simp [block])
            exact hidx ▸ h1
          · by_cases hidx : idx' = idx
            · subst hidx; exact False.elim (ne_of_lt (vVert_lt_qVert h idx' j') heq)
            · exact False.elim (Finset.disjoint_left.mp (block_pairwise_disjoint h hidx)
                (show vVert h idx' j' ∈ block h idx' by simp [block])
                (heq ▸ show qVert h idx ∈ block h idx by simp [block]))
        · intro h1; exact Or.inl (Or.inr ⟨idx, h1, rfl⟩)
      have hpT : ∀ idx, pVert h idx ∈ T := fun idx =>
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨idx, Finset.mem_univ idx, rfl⟩))
      have hqT : ∀ idx, qVert h idx ∉ T → consPred idx := by
        intro idx hnot
        by_contra hnc
        exact hnot (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hnc⟩, rfl⟩))
      refine ⟨T, S, ?_, hTR, hSU, ?_⟩
      · intro e he h1 h2
        simp only [graphOf, gadgetEdges, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with ⟨idx, j, rfl | rfl | rfl | heq⟩
        · have hjR : j ∈ R := (hTR j).mp h1
          rw [hSU j hjR, hvS idx j]
          simp [hjR]
        · exact absurd (hpT idx) h2
        · exact absurd (hpT idx) h2
        · split_ifs at heq with ha
          · rw [heq] at h1 h2 ⊢
            have hcons := hqT idx h2
            rw [hvS idx j, hqS idx]
            by_cases hjR : j ∈ R
            · simp only [hjR, ↓reduceIte]
              rcases hcons with hpos | hneg
              · have hd := hpos j hjR
                rw [ha] at hd
                have hjU : j ∈ U := decide_eq_true_iff.mp hd.symm
                have hq_true : qInS idx := hpos
                simp [hjU, hq_true]
              · have hd := hneg j hjR
                rw [ha] at hd
                have hjU : j ∉ U := by
                  have hfalse : decide (j ∈ U) = false := by
                    cases h' : decide (j ∈ U)
                    · rfl
                    · rw [h'] at hd; cases hd
                  exact decide_eq_false_iff_not.mp hfalse
                have hq_false : ¬ qInS idx := by
                  intro hp
                  have := hp j hjR
                  rw [ha] at this
                  exact hjU (decide_eq_true_iff.mp this.symm)
                simp [hjU, hq_false]
            · simp [hjR]
          · rw [heq] at h1 h2 ⊢
            have haf : labelOf h f idx j = false := Bool.eq_false_iff.mpr ha
            have hjR : j ∈ R := (hTR j).mp h1
            have hcons := hqT idx h2
            rw [hSU j hjR, hqS idx]
            rcases hcons with hpos | hneg
            · have hd := hpos j hjR
              rw [haf] at hd
              have hjU : j ∉ U := decide_eq_false_iff_not.mp hd.symm
              have hq_true : qInS idx := hpos
              simp [hjU, hq_true]
            · have hd := hneg j hjR
              rw [haf] at hd
              have hjU : j ∈ U := by
                have htrue : decide (j ∈ U) = true := by
                  cases h' : decide (j ∈ U)
                  · rw [h'] at hd; cases hd
                  · rfl
                exact decide_eq_true_iff.mp htrue
              have hq_false : ¬ qInS idx := by
                intro hp
                have := hp j hjR
                rw [haf] at this
                exact (decide_eq_false_iff_not.mp this.symm) hjU
              simp [hjU, hq_false]
      · rw [card_diff_D_eq_sum_blocks h T]
        have hblk_le : ∀ idx : Fin (MOf h), (T ∩ block h idx).card ≤ if consPred idx then 1 else 2 := by
          intro idx
          have hsub : T ∩ block h idx ⊆ if consPred idx then {pVert h idx} else {pVert h idx, qVert h idx} := by
            intro v hv
            rcases Finset.mem_inter.mp hv with ⟨hvT, hvB⟩
            simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hvT
            rcases hvT with (⟨j, _, rfl⟩ | ⟨idx', rfl⟩) | ⟨idx', hnc, rfl⟩
            · exact False.elim (Finset.disjoint_left.mp (block_disjoint_D h idx)
                (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩) hvB)
            · have hidx : idx' = idx := by
                by_contra hne
                exact Finset.disjoint_left.mp (block_pairwise_disjoint h hne)
                  (show pVert h idx' ∈ block h idx' by simp [block]) hvB
              subst hidx; split_ifs <;> simp
            · have hidx : idx' = idx := by
                by_contra hne
                exact Finset.disjoint_left.mp (block_pairwise_disjoint h hne)
                  (show qVert h idx' ∈ block h idx' by simp [block]) hvB
              subst hidx; simp [hnc]
          calc (T ∩ block h idx).card ≤ (if consPred idx then ({pVert h idx} : Finset (Fin (nOf h)))
                else {pVert h idx, qVert h idx}).card := Finset.card_le_card hsub
            _ ≤ if consPred idx then 1 else 2 := by
                split_ifs
                · simp
                · exact Finset.card_le_two
        have hsum_eq : (∑ idx : Fin (MOf h), (if consPred idx then 1 else 2)) +
            (Finset.univ.filter consPred).card = 2 * MOf h := by
          have h1 : (Finset.univ.filter consPred).card =
              ∑ idx : Fin (MOf h), if consPred idx then 1 else 0 := by
            rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          rw [h1, ← Finset.sum_add_distrib]
          have h2 : ∀ idx : Fin (MOf h),
              (if consPred idx then 1 else 2) + (if consPred idx then 1 else 0) = 2 := by
            intro idx; split_ifs <;> rfl
          rw [Finset.sum_congr rfl (fun idx _ => h2 idx)]
          simp [Nat.mul_comm]
        rw [hcons_card] at hsum_eq
        calc ∑ idx : Fin (MOf h), (T ∩ block h idx).card
            ≤ ∑ idx : Fin (MOf h), (if consPred idx then 1 else 2) :=
              Finset.sum_le_sum (fun idx _ => hblk_le idx)
          _ ≤ B := by omega

private lemma encoding_lower_bound (h b : ℕ)
    (enc : ((Fin h → Bool) → Bool) → (Fin b → Bool))
    (ans : (Fin b → Bool) → (Fin h → Bool) → Bool)
    (hcor : ∀ f x, ans (enc f) x = true ↔ f x = true) :
    2 ^ h ≤ b := by
  have hinj : Function.Injective enc := by
    intro f1 f2 heq
    funext x
    have h1 := hcor f1 x
    have h2 := hcor f2 x
    rw [heq] at h1
    cases hf1 : f1 x <;> cases hf2 : f2 x <;> simp_all
  have hcard : Fintype.card ((Fin h → Bool) → Bool) ≤ Fintype.card (Fin b → Bool) :=
    Fintype.card_le_of_injective enc hinj
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  by_contra hlt
  have hlt' : b < 2 ^ h := Nat.lt_of_not_ge hlt
  have hpow : 2 ^ b < 2 ^ (2 ^ h) := Nat.pow_lt_pow_right (by omega) hlt'
  omega

private lemma decide_congr_inst {P : Prop} (d1 d2 : Decidable P) : @decide P d1 = @decide P d2 := by
  cases d1 <;> cases d2 <;> simp_all

private lemma dite_congr_inst {P : Prop} {α : Type*} (d1 d2 : Decidable P)
    (f : P → α) (g : ¬P → α) : @dite α P d1 f g = @dite α P d2 f g := by
  cases d1 <;> cases d2 <;> simp_all

private lemma image_congr_inst {α β : Type*} (d1 d2 : DecidableEq β) (f : α → β) (s : Finset α) :
    @Finset.image α β d1 f s = @Finset.image α β d2 f s := by
  ext x; simp [@Finset.mem_image α β d1, @Finset.mem_image α β d2]

private lemma sdiff_congr_inst {α : Type*} (d1 d2 : DecidableEq α) (s t : Finset α) :
    @SDiff.sdiff (Finset α) (@Finset.instSDiff α d1) s t =
    @SDiff.sdiff (Finset α) (@Finset.instSDiff α d2) s t := by
  ext x; simp [@Finset.mem_sdiff α d1, @Finset.mem_sdiff α d2]

end PEqualNP.Outside.L_lib_1572

theorem PEqualNP.Outside.L_lib_1572 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
let cover := fun {N : Nat} (G : Finset (Fin N × Fin N)) (C : Finset (Fin N)) =>
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
let bip := fun {N : Nat} (G : Finset (Fin N × Fin N)) (D S : Finset (Fin N)) =>
  ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)
let frame := fun {d n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin d → Fin n)
    (R U : Finset (Fin d)) (T S : Finset (Fin n)) =>
  bip G T S ∧ (∀ j, s j ∉ T ↔ j ∈ R) ∧ (∀ j ∈ R, s j ∈ S ↔ j ∈ U)
∀ h : Nat,
let X := Fin h → Bool
let F := X → Bool
let d := h+4
let M := 2^(d-1)
let n := d+(d+2)*M
let K := (d+2)*M-1
let probe := fun (x : X) (j : Fin d) =>
  if t : j.val < h then x ⟨j.val,t⟩ else decide (j.val=h+1)
∃ (s : Fin d → Fin n) (w : Fin n → Nat) (G : F → Finset (Fin n × Fin n)),
  let D := Finset.univ.image s
  let read := fun (f : F) (x : X) (B : Nat) => ∃ C, cover (G f) C ∧ C.sum w ≤ B ∧
    ∀ j, decide (s j ∉ C)=probe x j
  Function.Injective s ∧ (∀ v, w v=if v ∈ D then M else 1) ∧
  (∀ f, (∀ e ∈ G f, e.1 < e.2) ∧
    (∃ C, cover (G f) C ∧ C.sum w=K) ∧ (∀ C, cover (G f) C → K ≤ C.sum w) ∧
    (∀ y : Fin n → Fin 3, (∀ e ∈ G f, 2 ≤ (y e.1).val+(y e.2).val) →
      (d+1)*M*2 ≤ ∑ v : Fin n, w v * (y v).val) ∧
    (∑ v : Fin n, w v)=(d+1)*M*2 ∧
    (∀ R U : Finset (Fin d), U ⊆ R → ∀ B : Nat,
      (∃ T S, frame (G f) s R U T S ∧ (T \ D).card ≤ B) ↔
        2*M ≤ B + 2^(d-R.card)) ∧
    ∀ x : X, (read f x K ↔ f x=true) ∧ read f x (K+1)) ∧
  ∀ (b : Nat) (enc : F → (Fin b → Bool)) (ans : (Fin b → Bool) → X → Bool),
    (∀ f x, ans (enc f) x=true ↔ read f x K) → 2^h ≤ b) := by
  intro cover
  dsimp only
  intro h
  simp only [cover]
  have hreadK : ∀ (f : (Fin h → Bool) → Bool) (x : Fin h → Bool),
      (∃ C : Finset (Fin (PEqualNP.Outside.L_lib_1572.nOf h)),
        (∀ e ∈ PEqualNP.Outside.L_lib_1572.graphOf h f, e.1 ∈ C ∨ e.2 ∈ C) ∧
        C.sum (PEqualNP.Outside.L_lib_1572.weightOf h) ≤ (h + 6) * PEqualNP.Outside.L_lib_1572.MOf h - 1 ∧
        ∀ j : Fin (h + 4),
          decide (PEqualNP.Outside.L_lib_1572.sVert h j ∉ C) = PEqualNP.Outside.L_lib_1572.probeOf h x j) ↔
      f x = true := by
    intro f x
    constructor
    · rintro ⟨C, hcov, hle, hpr⟩
      have hpr' : (fun j => decide (PEqualNP.Outside.L_lib_1572.sVert h j ∉ C)) =
          PEqualNP.Outside.L_lib_1572.probeOf h x := by
        funext j
        have := hpr j
        by_cases hm : PEqualNP.Outside.L_lib_1572.sVert h j ∉ C <;> simp_all
      have hok : PEqualNP.Outside.L_lib_1572.okLbl h f (PEqualNP.Outside.L_lib_1572.probeOf h x) = true := by
        by_contra hnot
        have hge := (PEqualNP.Outside.L_lib_1572.cover_sum_lower h f C hcov).2 (by rw [hpr']; exact hnot)
        have hMpos := PEqualNP.Outside.L_lib_1572.M_pos h
        have hpos : 1 ≤ (h + 6) * PEqualNP.Outside.L_lib_1572.MOf h := by
          have := Nat.mul_le_mul_left (h + 6) hMpos; omega
        omega
      exact (PEqualNP.Outside.L_lib_1572.okLbl_probe h f x).mp hok
    · intro hfx
      have hok := (PEqualNP.Outside.L_lib_1572.okLbl_probe h f x).mpr hfx
      rcases (PEqualNP.Outside.L_lib_1572.exists_labelOf_iff h f (PEqualNP.Outside.L_lib_1572.probeOf h x)).mpr hok with
        ⟨idx0, hidx0⟩
      refine ⟨PEqualNP.Outside.L_lib_1572.mkCover h (PEqualNP.Outside.L_lib_1572.probeOf h x) (some idx0),
        PEqualNP.Outside.L_lib_1572.mkCover_is_cover h f _ (some idx0) (fun i hi => by cases hi; exact hidx0),
        by rw [PEqualNP.Outside.L_lib_1572.mkCover_sum], ?_⟩
      intro j
      have hm := PEqualNP.Outside.L_lib_1572.mem_mkCover_s h (PEqualNP.Outside.L_lib_1572.probeOf h x) (some idx0) j
      cases hp : PEqualNP.Outside.L_lib_1572.probeOf h x j <;> simp [hm, hp]
  have hrhs_eq : ∀ (x : Fin h → Bool) (j : Fin (h + 4)),
      @dite Bool (j.val < h) (Classical.propDecidable _) (fun t => x ⟨j.val, t⟩)
        (fun _ => @decide (j.val = h + 1) (Classical.propDecidable _)) =
      PEqualNP.Outside.L_lib_1572.probeOf h x j := by
    intro x j
    dsimp only [PEqualNP.Outside.L_lib_1572.probeOf]
    rw [PEqualNP.Outside.L_lib_1572.dite_congr_inst (Classical.propDecidable _) (Nat.decLt j.val h)]
    by_cases ht : j.val < h
    · simp only [ht, ↓reduceDIte]
    · simp only [ht, ↓reduceDIte]
      exact PEqualNP.Outside.L_lib_1572.decide_congr_inst _ _
  have hreadK_cls : ∀ (f : (Fin h → Bool) → Bool) (x : Fin h → Bool),
      (∃ C : Finset (Fin (PEqualNP.Outside.L_lib_1572.nOf h)),
        (∀ e ∈ PEqualNP.Outside.L_lib_1572.graphOf h f, e.1 ∈ C ∨ e.2 ∈ C) ∧
        C.sum (PEqualNP.Outside.L_lib_1572.weightOf h) ≤ (h + 4 + 2) * 2 ^ (h + 4 - 1) - 1 ∧
        ∀ j : Fin (h + 4),
          @decide (PEqualNP.Outside.L_lib_1572.sVert h j ∉ C) (Classical.propDecidable _) =
            @dite Bool (j.val < h) (Classical.propDecidable _) (fun t => x ⟨j.val, t⟩)
              (fun _ => @decide (j.val = h + 1) (Classical.propDecidable _))) ↔ f x = true := by
    intro f x
    have hKeq : (h + 4 + 2) * 2 ^ (h + 4 - 1) - 1 = (h + 6) * PEqualNP.Outside.L_lib_1572.MOf h - 1 := by
      simp [PEqualNP.Outside.L_lib_1572.MOf, show h + 4 + 2 = h + 6 by omega, show h + 4 - 1 = h + 3 by omega]
    rw [hKeq, ← hreadK f x]
    constructor
    · rintro ⟨C, h1, h2, h3⟩
      refine ⟨C, h1, h2, fun j => ?_⟩
      exact (PEqualNP.Outside.L_lib_1572.decide_congr_inst _ (Classical.propDecidable _)).trans
        ((h3 j).trans (hrhs_eq x j))
    · rintro ⟨C, h1, h2, h3⟩
      refine ⟨C, h1, h2, fun j => ?_⟩
      exact (PEqualNP.Outside.L_lib_1572.decide_congr_inst (Classical.propDecidable _) _).trans
        ((h3 j).trans (hrhs_eq x j).symm)
  refine ⟨PEqualNP.Outside.L_lib_1572.sVert h,
    PEqualNP.Outside.L_lib_1572.weightOf h,
    PEqualNP.Outside.L_lib_1572.graphOf h,
    PEqualNP.Outside.L_lib_1572.sVert_inj h, ?_, ?_, ?_⟩
  · intro v
    change PEqualNP.Outside.L_lib_1572.weightOf h v = _
    unfold PEqualNP.Outside.L_lib_1572.weightOf PEqualNP.Outside.L_lib_1572.Dset PEqualNP.Outside.L_lib_1572.MOf
    have himg : @Finset.image (Fin (h + 4)) (Fin (PEqualNP.Outside.L_lib_1572.nOf h))
        (fun a b => Classical.propDecidable (a = b)) (PEqualNP.Outside.L_lib_1572.sVert h) Finset.univ =
        Finset.univ.image (PEqualNP.Outside.L_lib_1572.sVert h) :=
      PEqualNP.Outside.L_lib_1572.image_congr_inst _ _ _ _
    have h41 : h + 4 - 1 = h + 3 := by omega
    by_cases hv : v ∈ Finset.univ.image (PEqualNP.Outside.L_lib_1572.sVert h)
    · have hv' : v ∈ @Finset.image (Fin (h + 4)) (Fin (PEqualNP.Outside.L_lib_1572.nOf h))
          (fun a b => Classical.propDecidable (a = b)) (PEqualNP.Outside.L_lib_1572.sVert h) Finset.univ := by
        rw [himg]; exact hv
      exact (if_pos hv).trans ((congrArg (2 ^ ·) h41.symm).trans
        (@if_pos _ (Classical.propDecidable _) hv' _ _ _).symm)
    · have hv' : v ∉ @Finset.image (Fin (h + 4)) (Fin (PEqualNP.Outside.L_lib_1572.nOf h))
          (fun a b => Classical.propDecidable (a = b)) (PEqualNP.Outside.L_lib_1572.sVert h) Finset.univ := by
        rw [himg]; exact hv
      exact (if_neg hv).trans (@if_neg _ (Classical.propDecidable _) hv' _ _ _).symm
  · intro f
    refine ⟨PEqualNP.Outside.L_lib_1572.graphOf_lt h f, ?_,
      fun C hC => (PEqualNP.Outside.L_lib_1572.cover_sum_lower h f C hC).1,
      PEqualNP.Outside.L_lib_1572.lp_lower_bound h f,
      PEqualNP.Outside.L_lib_1572.sum_weightOf h, ?_, ?_⟩
    · let idx0 : Fin (PEqualNP.Outside.L_lib_1572.MOf h) := ⟨0, PEqualNP.Outside.L_lib_1572.M_pos h⟩
      refine ⟨PEqualNP.Outside.L_lib_1572.mkCover h (PEqualNP.Outside.L_lib_1572.labelOf h f idx0) (some idx0),
        PEqualNP.Outside.L_lib_1572.mkCover_is_cover h f _ (some idx0) (fun i hi => by cases hi; rfl),
        PEqualNP.Outside.L_lib_1572.mkCover_sum h _ (some idx0)⟩
    · intro R U _ B
      have hfr := PEqualNP.Outside.L_lib_1572.frame_iff h f R U B
      dsimp only [PEqualNP.Outside.L_lib_1572.Dset, PEqualNP.Outside.L_lib_1572.MOf] at hfr
      have h41 : h + 4 - 1 = h + 3 := by omega
      have hcard_eq : ∀ T : Finset (Fin (PEqualNP.Outside.L_lib_1572.nOf h)),
          (@SDiff.sdiff (Finset (Fin (PEqualNP.Outside.L_lib_1572.nOf h)))
            (@Finset.instSDiff _ (fun a b => Classical.propDecidable (a = b))) T
            (@Finset.image (Fin (h + 4)) (Fin (PEqualNP.Outside.L_lib_1572.nOf h))
              (fun a b => Classical.propDecidable (a = b)) (PEqualNP.Outside.L_lib_1572.sVert h) Finset.univ)).card =
          (T \ Finset.univ.image (PEqualNP.Outside.L_lib_1572.sVert h)).card := by
        intro T
        rw [PEqualNP.Outside.L_lib_1572.sdiff_congr_inst _ (instDecidableEqFin _),
          PEqualNP.Outside.L_lib_1572.image_congr_inst _ (instDecidableEqFin _)]
      constructor
      · rintro ⟨T, S, ⟨h1, h2, h3⟩, h4⟩
        rw [h41]
        have h4' : (T \ Finset.univ.image (PEqualNP.Outside.L_lib_1572.sVert h)).card ≤ B :=
          le_trans (le_of_eq (hcard_eq T).symm) h4
        exact hfr.mp ⟨T, S, h1, h2, h3, h4'⟩
      · intro hle
        rw [h41] at hle
        rcases hfr.mpr hle with ⟨T, S, h1, h2, h3, h4⟩
        refine ⟨T, S, ⟨h1, h2, h3⟩, ?_⟩
        exact le_trans (le_of_eq (hcard_eq T)) h4
    · intro x
      refine ⟨hreadK_cls f x, ?_⟩
      refine ⟨PEqualNP.Outside.L_lib_1572.mkCover h (PEqualNP.Outside.L_lib_1572.probeOf h x) none,
        PEqualNP.Outside.L_lib_1572.mkCover_is_cover h f _ none (fun _ hi => by cases hi), ?_, ?_⟩
      · refine le_trans (le_of_eq (PEqualNP.Outside.L_lib_1572.mkCover_sum h _ none)) ?_
        dsimp only
        have hMpos := PEqualNP.Outside.L_lib_1572.M_pos h
        have hpos : 1 ≤ (h + 6) * PEqualNP.Outside.L_lib_1572.MOf h := by
          have := Nat.mul_le_mul_left (h + 6) hMpos; omega
        have hKeq : (h + 4 + 2) * 2 ^ (h + 4 - 1) = (h + 6) * PEqualNP.Outside.L_lib_1572.MOf h := by
          simp [PEqualNP.Outside.L_lib_1572.MOf, show h + 4 + 2 = h + 6 by omega, show h + 4 - 1 = h + 3 by omega]
        omega
      · intro j
        have hm := PEqualNP.Outside.L_lib_1572.mem_mkCover_s h (PEqualNP.Outside.L_lib_1572.probeOf h x) none j
        have hstd : decide (PEqualNP.Outside.L_lib_1572.sVert h j ∉
            PEqualNP.Outside.L_lib_1572.mkCover h (PEqualNP.Outside.L_lib_1572.probeOf h x) none) =
            PEqualNP.Outside.L_lib_1572.probeOf h x j := by
          cases hp : PEqualNP.Outside.L_lib_1572.probeOf h x j <;> simp [hm, hp]
        exact (PEqualNP.Outside.L_lib_1572.decide_congr_inst (Classical.propDecidable _) _).trans
          (hstd.trans (hrhs_eq x j).symm)
  · intro b enc ans hcor
    apply PEqualNP.Outside.L_lib_1572.encoding_lower_bound h b enc ans
    intro f x
    rw [hcor f x]
    exact hreadK_cls f x






