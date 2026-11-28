import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1583

private def bitsOf (K a : ℕ) : Finset (Fin K) :=
  Finset.univ.filter (fun b : Fin K => a.testBit b.val)

private def valOf (K : ℕ) (T : Finset (Fin K)) : ℕ :=
  ∑ b ∈ T, 2 ^ b.val

private lemma valOf_lt : ∀ (K : ℕ) (T : Finset (Fin K)), valOf K T < 2 ^ K := by
  intro K
  induction K with
  | zero =>
    intro T
    have : T = ∅ := Subsingleton.elim _ _
    subst this; simp [valOf]
  | succ K ih =>
    intro T
    let T' : Finset (Fin K) := Finset.univ.filter (fun i : Fin K => i.succ ∈ T)
    have hval : valOf (K + 1) T = (if (0 : Fin (K + 1)) ∈ T then 1 else 0) + 2 * valOf K T' := by
      unfold valOf
      have hfilt : T = Finset.univ.filter (fun i : Fin (K + 1) => i ∈ T) := by ext x; simp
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
    have hlt := ih T'
    rw [hval, pow_succ]
    split_ifs <;> omega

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
    have hdiv_lt : a / 2 < 2 ^ K := by rw [pow_succ] at ha; omega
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
    rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

private lemma bitsOf_valOf : ∀ (K : ℕ) (T : Finset (Fin K)), bitsOf K (valOf K T) = T := by
  intro K
  induction K with
  | zero => intro T; exact Subsingleton.elim _ _
  | succ K ih =>
    intro T
    let T' : Finset (Fin K) := Finset.univ.filter (fun i : Fin K => i.succ ∈ T)
    have hval : valOf (K + 1) T = (if (0 : Fin (K + 1)) ∈ T then 1 else 0) + 2 * valOf K T' := by
      unfold valOf
      have hfilt : T = Finset.univ.filter (fun i : Fin (K + 1) => i ∈ T) := by ext x; simp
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
      split_ifs with h0 <;> simp [h0]
    · intro i
      simp only [Fin.val_succ, Nat.testBit_succ]
      have hdiv : ((if (0 : Fin (K + 1)) ∈ T then 1 else 0) + 2 * valOf K T') / 2 = valOf K T' := by
        split_ifs <;> omega
      rw [hdiv]
      have hmem := Finset.ext_iff.mp (ih T') i
      simp only [bitsOf, T', Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact hmem

private lemma bitsOf_inj {K : ℕ} {a b : Fin (2 ^ K)} (h : bitsOf K a.val = bitsOf K b.val) : a = b := by
  apply Fin.ext
  rw [← valOf_bitsOf K a.val a.isLt, ← valOf_bitsOf K b.val b.isLt, h]

private lemma host_to_offers (k l h : ℕ) (u : Fin k → ℕ) (v : Fin l → ℕ)
    (F N : Finset (Fin k) → Finset (Fin l) → ℕ) (hNpos : ∀ X Y, 0 < N X Y)
    (n c : ℕ) (G : Finset (Fin n × Fin n)) (w : Fin n → ℕ) (D A I O : Finset (Fin n))
    (p : Fin k → Fin n) (q : Fin l → Fin n)
    (hDcard : D.card ≤ h) (hp_inj : Function.Injective p) (hq_inj : Function.Injective q)
    (hp : ∀ i, p i ∈ A ∧ p i ∉ D ∧ w (p i) = u i)
    (hq : ∀ j, q j ∉ A ∧ q j ∉ D ∧ w (q j) = v j)
    (hcut : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ A ↔ e.2 ∈ A))
    (hmin : ∀ X Y (C : Finset (Fin n)),
      (I ⊆ C ∧ Disjoint C O ∧ (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧
        (∀ i, i ∈ X ↔ p i ∈ C) ∧ (∀ j, j ∈ Y ↔ q j ∈ C)) →
      c + F X Y ≤ C.sum w)
    (hcnt : ∀ X Y, N X Y = (Finset.univ.filter (fun C : Finset (Fin n) =>
      (I ⊆ C ∧ Disjoint C O ∧ (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧
        (∀ i, i ∈ X ↔ p i ∈ C) ∧ (∀ j, j ∈ Y ↔ q j ∈ C)) ∧ C.sum w = c + F X Y)).card) :
    ∃ (a : Fin (2 ^ h) → Finset (Fin k) → ℤ × ℕ)
      (b : Fin (2 ^ h) → Finset (Fin l) → ℤ × ℕ),
      ∀ X Y,
        let red := (F X Y : ℤ) - ((X.sum u : ℕ) : ℤ) - ((Y.sum v : ℕ) : ℤ)
        (∀ i, ∀ U ∈ X.powerset, ∀ V ∈ Y.powerset,
          0 < (a i U).2 → 0 < (b i V).2 → red ≤ (a i U).1 + (b i V).1) ∧
        N X Y = ∑ i, ∑ U ∈ X.powerset, ∑ V ∈ Y.powerset,
          if (a i U).1 + (b i V).1 = red then (a i U).2 * (b i V).2 else 0 := by
  classical
  let P : Finset (Fin n) := Finset.univ.image p
  let Q : Finset (Fin n) := Finset.univ.image q
  let HA : Finset (Fin n) := (A \ D) \ P
  let HB : Finset (Fin n) := ((Finset.univ \ A) \ D) \ Q
  have hex_empty : ∃ C : Finset (Fin n),
      I ⊆ C ∧ Disjoint C O ∧ (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧
      (∀ i, p i ∉ C) ∧ (∀ j, q j ∉ C) := by
    have hpos := hNpos ∅ ∅
    rw [hcnt ∅ ∅, Finset.card_pos] at hpos
    rcases hpos with ⟨C, hC⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
    refine ⟨C, hC.1.1, hC.1.2.1, hC.1.2.2.1, ?_, ?_⟩
    · intro i; exact (hC.1.2.2.2.1 i).not.mp (Finset.notMem_empty i)
    · intro j; exact (hC.1.2.2.2.2 j).not.mp (Finset.notMem_empty j)
  have hex_univ : ∃ C : Finset (Fin n),
      I ⊆ C ∧ Disjoint C O ∧ (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧
      (∀ i, p i ∈ C) ∧ (∀ j, q j ∈ C) := by
    have hpos := hNpos Finset.univ Finset.univ
    rw [hcnt Finset.univ Finset.univ, Finset.card_pos] at hpos
    rcases hpos with ⟨C, hC⟩
    have hC' := (Finset.mem_filter.mp hC).2
    refine ⟨C, hC'.1.1, hC'.1.2.1, hC'.1.2.2.1, ?_, ?_⟩
    · intro i; exact (hC'.1.2.2.2.1 i).mp (Finset.mem_univ i)
    · intro j; exact (hC'.1.2.2.2.2 j).mp (Finset.mem_univ j)
  have hP_not_I : ∀ i, p i ∉ I := by
    rcases hex_empty with ⟨C, hIC, _, _, hCp, _⟩
    intro i hi; exact hCp i (hIC hi)
  have hQ_not_I : ∀ j, q j ∉ I := by
    rcases hex_empty with ⟨C, hIC, _, _, _, hCq⟩
    intro j hj; exact hCq j (hIC hj)
  have hP_not_O : ∀ i, p i ∉ O := by
    rcases hex_univ with ⟨C, _, hCO, _, hCp, _⟩
    intro i hi; exact Finset.disjoint_left.mp hCO (hCp i) hi
  have hQ_not_O : ∀ j, q j ∉ O := by
    rcases hex_univ with ⟨C, _, hCO, _, _, hCq⟩
    intro j hj; exact Finset.disjoint_left.mp hCO (hCq j) hj
  have hno_PP : ∀ e ∈ G, ¬ (e.1 ∈ P ∧ e.2 ∈ P) := by
    rcases hex_empty with ⟨C, _, _, hcov, hCp, _⟩
    rintro e he ⟨h1, h2⟩
    rw [Finset.mem_image] at h1 h2
    rcases h1 with ⟨i1, _, hi1⟩
    rcases h2 with ⟨i2, _, hi2⟩
    rcases hcov e he with h | h
    · exact hCp i1 (hi1 ▸ h)
    · exact hCp i2 (hi2 ▸ h)
  have hno_QQ : ∀ e ∈ G, ¬ (e.1 ∈ Q ∧ e.2 ∈ Q) := by
    rcases hex_empty with ⟨C, _, _, hcov, _, hCq⟩
    rintro e he ⟨h1, h2⟩
    rw [Finset.mem_image] at h1 h2
    rcases h1 with ⟨j1, _, hj1⟩
    rcases h2 with ⟨j2, _, hj2⟩
    rcases hcov e he with h | h
    · exact hCq j1 (hj1 ▸ h)
    · exact hCq j2 (hj2 ▸ h)
  let eD : D ≃ Fin D.card := D.equivFin
  let encZ : Finset (Fin n) → Fin (2 ^ h) := fun Z =>
    let S : Finset (Fin h) := Finset.univ.filter (fun r : Fin h =>
      ∃ hr : r.val < D.card, (eD.symm ⟨r.val, hr⟩ : Fin n) ∈ Z)
    ⟨valOf h S, valOf_lt h S⟩
  have hencZ_inj : ∀ Z₁ ∈ D.powerset, ∀ Z₂ ∈ D.powerset, encZ Z₁ = encZ Z₂ → Z₁ = Z₂ := by
    intro Z₁ hZ₁ Z₂ hZ₂ heq
    rw [Finset.mem_powerset] at hZ₁ hZ₂
    have hval := congrArg Fin.val heq
    dsimp only [encZ] at hval
    have hS := congrArg (bitsOf h) hval
    rw [bitsOf_valOf, bitsOf_valOf] at hS
    ext x
    by_cases hxD : x ∈ D
    · let idx := eD ⟨x, hxD⟩
      have hidx_lt : idx.val < h := lt_of_lt_of_le idx.isLt hDcard
      have hm := Finset.ext_iff.mp hS ⟨idx.val, hidx_lt⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      have hsym : (eD.symm ⟨idx.val, idx.isLt⟩ : Fin n) = x := by
        have : (⟨idx.val, idx.isLt⟩ : Fin D.card) = eD ⟨x, hxD⟩ := Fin.ext rfl
        rw [this, Equiv.symm_apply_apply]
      constructor
      · intro hx1
        rcases hm.mp ⟨idx.isLt, by rwa [hsym]⟩ with ⟨_, hx2⟩
        rwa [hsym] at hx2
      · intro hx2
        rcases hm.mpr ⟨idx.isLt, by rwa [hsym]⟩ with ⟨_, hx1⟩
        rwa [hsym] at hx1
    · exact ⟨fun h => absurd (hZ₁ h) hxD, fun h => absurd (hZ₂ h) hxD⟩
  let validZ : Finset (Fin n) → Prop := fun Z =>
    Z ⊆ D ∧ (I ∩ D) ⊆ Z ∧ Disjoint Z O ∧ ∀ e ∈ G, e.1 ∈ D → e.2 ∈ D → e.1 ∈ Z ∨ e.2 ∈ Z
  let validA : Finset (Fin n) → Finset (Fin n) → Prop := fun Z CA =>
    CA ⊆ HA ∧ (I ∩ HA) ⊆ CA ∧ Disjoint CA O ∧
      ∀ e ∈ G, (e.1 ∈ D ∪ HA) → (e.2 ∈ D ∪ HA) → (e.1 ∈ HA ∨ e.2 ∈ HA) →
        e.1 ∈ Z ∪ CA ∨ e.2 ∈ Z ∪ CA
  let validB : Finset (Fin n) → Finset (Fin n) → Prop := fun Z CB =>
    CB ⊆ HB ∧ (I ∩ HB) ⊆ CB ∧ Disjoint CB O ∧
      ∀ e ∈ G, (e.1 ∈ D ∪ HB) → (e.2 ∈ D ∪ HB) → (e.1 ∈ HB ∨ e.2 ∈ HB) →
        e.1 ∈ Z ∪ CB ∨ e.2 ∈ Z ∪ CB
  let reqA : Finset (Fin n) → Finset (Fin n) → Finset (Fin k) := fun Z CA =>
    Finset.univ.filter (fun i : Fin k =>
      ∃ e ∈ G, (e.1 = p i ∧ e.2 ∈ D ∪ HA ∧ e.2 ∉ Z ∪ CA) ∨
               (e.2 = p i ∧ e.1 ∈ D ∪ HA ∧ e.1 ∉ Z ∪ CA))
  let reqB : Finset (Fin n) → Finset (Fin n) → Finset (Fin l) := fun Z CB =>
    Finset.univ.filter (fun j : Fin l =>
      ∃ e ∈ G, (e.1 = q j ∧ e.2 ∈ D ∪ HB ∧ e.2 ∉ Z ∪ CB) ∨
               (e.2 = q j ∧ e.1 ∈ D ∪ HB ∧ e.1 ∉ Z ∪ CB))
  have hDP : Disjoint D P := by
    rw [Finset.disjoint_left]; intro x hxD hxP
    rcases Finset.mem_image.mp hxP with ⟨i, _, rfl⟩; exact (hp i).2.1 hxD
  have hDQ : Disjoint D Q := by
    rw [Finset.disjoint_left]; intro x hxD hxQ
    rcases Finset.mem_image.mp hxQ with ⟨j, _, rfl⟩; exact (hq j).2.1 hxD
  have hPQ : Disjoint P Q := by
    rw [Finset.disjoint_left]; intro x hxP hxQ
    rcases Finset.mem_image.mp hxP with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hxQ with ⟨j, _, heq⟩
    exact (hq j).1 (heq ▸ (hp i).1)
  have hDHA : Disjoint D HA := by
    rw [Finset.disjoint_left]; intro x hxD hxHA
    simp only [HA, Finset.mem_sdiff] at hxHA; exact hxHA.1.2 hxD
  have hDHB : Disjoint D HB := by
    rw [Finset.disjoint_left]; intro x hxD hxHB
    simp only [HB, Finset.mem_sdiff] at hxHB; exact hxHB.1.2 hxD
  have hPHA : Disjoint P HA := by
    rw [Finset.disjoint_left]; intro x hxP hxHA
    simp only [HA, Finset.mem_sdiff] at hxHA; exact hxHA.2 hxP
  have hPHB : Disjoint P HB := by
    rw [Finset.disjoint_left]; intro x hxP hxHB
    rcases Finset.mem_image.mp hxP with ⟨i, _, rfl⟩
    simp only [HB, Finset.mem_sdiff, Finset.mem_univ, true_and] at hxHB
    exact hxHB.1.1 (hp i).1
  have hQHA : Disjoint Q HA := by
    rw [Finset.disjoint_left]; intro x hxQ hxHA
    rcases Finset.mem_image.mp hxQ with ⟨j, _, rfl⟩
    simp only [HA, Finset.mem_sdiff] at hxHA
    exact (hq j).1 hxHA.1.1
  have hQHB : Disjoint Q HB := by
    rw [Finset.disjoint_left]; intro x hxQ hxHB
    simp only [HB, Finset.mem_sdiff] at hxHB; exact hxHB.2 hxQ
  have hHAHB : Disjoint HA HB := by
    rw [Finset.disjoint_left]; intro x hxHA hxHB
    simp only [HA, HB, Finset.mem_sdiff, Finset.mem_univ, true_and] at hxHA hxHB
    exact hxHB.1.1 hxHA.1.1
  have hpart : ∀ x : Fin n, x ∈ D ∨ x ∈ P ∨ x ∈ Q ∨ x ∈ HA ∨ x ∈ HB := by
    intro x
    by_cases hxD : x ∈ D
    · exact Or.inl hxD
    · by_cases hxA : x ∈ A
      · by_cases hxP : x ∈ P
        · exact Or.inr (Or.inl hxP)
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp [HA, hxA, hxD, hxP]))))
      · by_cases hxQ : x ∈ Q
        · exact Or.inr (Or.inr (Or.inl hxQ))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (by simp [HB, hxA, hxD, hxQ]))))
  let SA : Finset (Fin n) → Finset (Fin k) → Finset (Finset (Fin n)) := fun Z U =>
    HA.powerset.filter (fun CA => validA Z CA ∧ reqA Z CA = U)
  let SB : Finset (Fin n) → Finset (Fin l) → Finset (Finset (Fin n)) := fun Z V =>
    HB.powerset.filter (fun CB => validB Z CB ∧ reqB Z CB = V)
  let minA : Finset (Fin n) → Finset (Fin k) → ℕ := fun Z U =>
    if hne : (SA Z U).Nonempty then ((SA Z U).image (fun CA => CA.sum w)).min' (hne.image _) else 0
  let cntA : Finset (Fin n) → Finset (Fin k) → ℕ := fun Z U =>
    if (SA Z U).Nonempty then ((SA Z U).filter (fun CA => CA.sum w = minA Z U)).card else 0
  let minB : Finset (Fin n) → Finset (Fin l) → ℕ := fun Z V =>
    if hne : (SB Z V).Nonempty then ((SB Z V).image (fun CB => CB.sum w)).min' (hne.image _) else 0
  let cntB : Finset (Fin n) → Finset (Fin l) → ℕ := fun Z V =>
    if (SB Z V).Nonempty then ((SB Z V).filter (fun CB => CB.sum w = minB Z V)).card else 0
  let a : Fin (2 ^ h) → Finset (Fin k) → ℤ × ℕ := fun idx U =>
    if hex : ∃ Z ∈ D.powerset, validZ Z ∧ encZ Z = idx then
      let Z := hex.choose
      (((Z.sum w + minA Z U : ℕ) : ℤ) - (c : ℤ), cntA Z U)
    else (0, 0)
  let b : Fin (2 ^ h) → Finset (Fin l) → ℤ × ℕ := fun idx V =>
    if hex : ∃ Z ∈ D.powerset, validZ Z ∧ encZ Z = idx then
      let Z := hex.choose
      ((minB Z V : ℤ), cntB Z V)
    else (0, 0)
  have hchoose_eq : ∀ Z ∈ D.powerset, validZ Z →
      ∀ (hex : ∃ Z' ∈ D.powerset, validZ Z' ∧ encZ Z' = encZ Z), hex.choose = Z := by
    intro Z hZD _ hex
    exact hencZ_inj hex.choose hex.choose_spec.1 Z hZD hex.choose_spec.2.2
  have hmk_sum : ∀ (X : Finset (Fin k)) (Y : Finset (Fin l)) (Z CA CB : Finset (Fin n)),
      Z ⊆ D → CA ⊆ HA → CB ⊆ HB →
      (Z ∪ X.image p ∪ Y.image q ∪ CA ∪ CB).sum w =
        Z.sum w + X.sum u + Y.sum v + CA.sum w + CB.sum w := by
    intro X Y Z CA CB hZD hCA hCB
    have hXP : X.image p ⊆ P := Finset.image_subset_image (Finset.subset_univ X)
    have hYQ : Y.image q ⊆ Q := Finset.image_subset_image (Finset.subset_univ Y)
    have d1 : Disjoint Z (X.image p) := Disjoint.mono hZD hXP hDP
    have d2 : Disjoint (Z ∪ X.image p) (Y.image q) :=
      Finset.disjoint_union_left.mpr ⟨Disjoint.mono hZD hYQ hDQ, Disjoint.mono hXP hYQ hPQ⟩
    have d3 : Disjoint (Z ∪ X.image p ∪ Y.image q) CA :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨Disjoint.mono hZD hCA hDHA, Disjoint.mono hXP hCA hPHA⟩,
        Disjoint.mono hYQ hCA hQHA⟩
    have d4 : Disjoint (Z ∪ X.image p ∪ Y.image q ∪ CA) CB :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨Disjoint.mono hZD hCB hDHB, Disjoint.mono hXP hCB hPHB⟩,
        Disjoint.mono hYQ hCB hQHB⟩,
        Disjoint.mono hCA hCB hHAHB⟩
    rw [Finset.sum_union d4, Finset.sum_union d3, Finset.sum_union d2, Finset.sum_union d1]
    have hXu : (X.image p).sum w = X.sum u := by
      rw [Finset.sum_image (fun i _ j _ h => hp_inj h)]
      exact Finset.sum_congr rfl (fun i _ => (hp i).2.2)
    have hYv : (Y.image q).sum w = Y.sum v := by
      rw [Finset.sum_image (fun i _ j _ h => hq_inj h)]
      exact Finset.sum_congr rfl (fun j _ => (hq j).2.2)
    rw [hXu, hYv]
  have hmk_inter : ∀ (X : Finset (Fin k)) (Y : Finset (Fin l)) (Z CA CB : Finset (Fin n)),
      Z ⊆ D → CA ⊆ HA → CB ⊆ HB →
      let C := Z ∪ X.image p ∪ Y.image q ∪ CA ∪ CB
      C ∩ D = Z ∧ C ∩ HA = CA ∧ C ∩ HB = CB := by
    intro X Y Z CA CB hZD hCA hCB
    have hXP : X.image p ⊆ P := Finset.image_subset_image (Finset.subset_univ X)
    have hYQ : Y.image q ⊆ Q := Finset.image_subset_image (Finset.subset_univ Y)
    refine ⟨?_, ?_, ?_⟩
    · ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨((((h1 | h2) | h3) | h4) | h5), hxD⟩
        · exact h1
        · exact absurd (hXP h2) (Finset.disjoint_left.mp hDP hxD)
        · exact absurd (hYQ h3) (Finset.disjoint_left.mp hDQ hxD)
        · exact absurd (hCA h4) (Finset.disjoint_left.mp hDHA hxD)
        · exact absurd (hCB h5) (Finset.disjoint_left.mp hDHB hxD)
      · intro hxZ; exact ⟨Or.inl (Or.inl (Or.inl (Or.inl hxZ))), hZD hxZ⟩
    · ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨((((h1 | h2) | h3) | h4) | h5), hxHA⟩
        · exact absurd hxHA (Finset.disjoint_left.mp hDHA (hZD h1))
        · exact absurd hxHA (Finset.disjoint_left.mp hPHA (hXP h2))
        · exact absurd hxHA (Finset.disjoint_left.mp hQHA (hYQ h3))
        · exact h4
        · exact absurd (hCB h5) (Finset.disjoint_left.mp hHAHB hxHA)
      · intro hxCA; exact ⟨Or.inl (Or.inr hxCA), hCA hxCA⟩
    · ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨((((h1 | h2) | h3) | h4) | h5), hxHB⟩
        · exact absurd hxHB (Finset.disjoint_left.mp hDHB (hZD h1))
        · exact absurd hxHB (Finset.disjoint_left.mp hPHB (hXP h2))
        · exact absurd hxHB (Finset.disjoint_left.mp hQHB (hYQ h3))
        · exact absurd hxHB (Finset.disjoint_left.mp hHAHB (hCA h4))
        · exact h5
      · intro hxCB; exact ⟨Or.inr hxCB, hCB hxCB⟩
  have hmk_fits : ∀ (X : Finset (Fin k)) (Y : Finset (Fin l)) (Z CA CB : Finset (Fin n)),
      validZ Z → validA Z CA → validB Z CB → reqA Z CA ⊆ X → reqB Z CB ⊆ Y →
      let C := Z ∪ X.image p ∪ Y.image q ∪ CA ∪ CB
      I ⊆ C ∧ Disjoint C O ∧ (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧
      (∀ i, i ∈ X ↔ p i ∈ C) ∧ (∀ j, j ∈ Y ↔ q j ∈ C) := by
    intro X Y Z CA CB hZ hA hB hUX hVY
    let C := Z ∪ X.image p ∪ Y.image q ∪ CA ∪ CB
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x hxI
      rcases hpart x with hxD | hxP | hxQ | hxHA | hxHB
      · have := hZ.2.1 (Finset.mem_inter.mpr ⟨hxI, hxD⟩); simp [C, this]
      · rcases Finset.mem_image.mp hxP with ⟨i, _, rfl⟩; exact absurd hxI (hP_not_I i)
      · rcases Finset.mem_image.mp hxQ with ⟨j, _, rfl⟩; exact absurd hxI (hQ_not_I j)
      · have := hA.2.1 (Finset.mem_inter.mpr ⟨hxI, hxHA⟩); simp [C, this]
      · have := hB.2.1 (Finset.mem_inter.mpr ⟨hxI, hxHB⟩); simp [C, this]
    · rw [Finset.disjoint_left]
      intro x hxC hxO
      simp only [C, Finset.mem_union] at hxC
      rcases hxC with (((hxZ | hxP) | hxQ) | hxCA) | hxCB
      · exact Finset.disjoint_left.mp hZ.2.2.1 hxZ hxO
      · rcases Finset.mem_image.mp hxP with ⟨i, _, rfl⟩; exact hP_not_O i hxO
      · rcases Finset.mem_image.mp hxQ with ⟨j, _, rfl⟩; exact hQ_not_O j hxO
      · exact Finset.disjoint_left.mp hA.2.2.1 hxCA hxO
      · exact Finset.disjoint_left.mp hB.2.2.1 hxCB hxO
    · intro e he
      rcases hpart e.1 with h1D | h1P | h1Q | h1HA | h1HB <;>
      rcases hpart e.2 with h2D | h2P | h2Q | h2HA | h2HB
      · rcases hZ.2.2.2 e he h1D h2D with h | h <;> simp [C, h]
      · by_cases h1Z : e.1 ∈ Z
        · left; simp [C, h1Z]
        · right
          rcases Finset.mem_image.mp h2P with ⟨i, _, hi⟩
          have hi_req : i ∈ reqA Z CA := by
            simp only [reqA, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨e, he, Or.inr ⟨hi.symm, Finset.mem_union_left _ h1D, ?_⟩⟩
            intro hmem; rcases Finset.mem_union.mp hmem with h | h
            · exact h1Z h
            · exact Finset.disjoint_left.mp hDHA h1D (hA.1 h)
          have hiX : i ∈ X := hUX hi_req
          simp only [C, Finset.mem_union]; left; left; left; right
          exact Finset.mem_image.mpr ⟨i, hiX, hi⟩
      · by_cases h1Z : e.1 ∈ Z
        · left; simp [C, h1Z]
        · right
          rcases Finset.mem_image.mp h2Q with ⟨j, _, hj⟩
          have hj_req : j ∈ reqB Z CB := by
            simp only [reqB, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨e, he, Or.inr ⟨hj.symm, Finset.mem_union_left _ h1D, ?_⟩⟩
            intro hmem; rcases Finset.mem_union.mp hmem with h | h
            · exact h1Z h
            · exact Finset.disjoint_left.mp hDHB h1D (hB.1 h)
          have hjY : j ∈ Y := hVY hj_req
          simp only [C, Finset.mem_union]; left; left; right
          exact Finset.mem_image.mpr ⟨j, hjY, hj⟩
      · rcases hA.2.2.2 e he (Finset.mem_union_left _ h1D) (Finset.mem_union_right _ h2HA) (Or.inr h2HA) with h | h <;>
          (rcases Finset.mem_union.mp h with h' | h' <;> simp [C, h'])
      · rcases hB.2.2.2 e he (Finset.mem_union_left _ h1D) (Finset.mem_union_right _ h2HB) (Or.inr h2HB) with h | h <;>
          (rcases Finset.mem_union.mp h with h' | h' <;> simp [C, h'])
      · by_cases h2Z : e.2 ∈ Z
        · right; simp [C, h2Z]
        · left
          rcases Finset.mem_image.mp h1P with ⟨i, _, hi⟩
          have hi_req : i ∈ reqA Z CA := by
            simp only [reqA, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨e, he, Or.inl ⟨hi.symm, Finset.mem_union_left _ h2D, ?_⟩⟩
            intro hmem; rcases Finset.mem_union.mp hmem with h | h
            · exact h2Z h
            · exact Finset.disjoint_left.mp hDHA h2D (hA.1 h)
          have hiX : i ∈ X := hUX hi_req
          simp only [C, Finset.mem_union]; left; left; left; right
          exact Finset.mem_image.mpr ⟨i, hiX, hi⟩
      · exact absurd ⟨h1P, h2P⟩ (hno_PP e he)
      · exfalso
        rcases Finset.mem_image.mp h1P with ⟨i, _, hi⟩
        rcases Finset.mem_image.mp h2Q with ⟨j, _, hj⟩
        have hc := hcut e he (hi ▸ (hp i).2.1) (hj ▸ (hq j).2.1)
        exact (hq j).1 (hj ▸ hc.mp (hi ▸ (hp i).1))
      · by_cases h2CA : e.2 ∈ CA
        · right; simp [C, h2CA]
        · left
          rcases Finset.mem_image.mp h1P with ⟨i, _, hi⟩
          have hi_req : i ∈ reqA Z CA := by
            simp only [reqA, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨e, he, Or.inl ⟨hi.symm, Finset.mem_union_right _ h2HA, ?_⟩⟩
            intro hmem; rcases Finset.mem_union.mp hmem with h | h
            · exact Finset.disjoint_left.mp hDHA (hZ.1 h) h2HA
            · exact h2CA h
          have hiX : i ∈ X := hUX hi_req
          simp only [C, Finset.mem_union]; left; left; left; right
          exact Finset.mem_image.mpr ⟨i, hiX, hi⟩
      · exfalso
        rcases Finset.mem_image.mp h1P with ⟨i, _, hi⟩
        simp only [HB, Finset.mem_sdiff, Finset.mem_univ, true_and] at h2HB
        have hc := hcut e he (hi ▸ (hp i).2.1) h2HB.1.2
        exact h2HB.1.1 (hc.mp (hi ▸ (hp i).1))
      · by_cases h2Z : e.2 ∈ Z
        · right; simp [C, h2Z]
        · left
          rcases Finset.mem_image.mp h1Q with ⟨j, _, hj⟩
          have hj_req : j ∈ reqB Z CB := by
            simp only [reqB, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨e, he, Or.inl ⟨hj.symm, Finset.mem_union_left _ h2D, ?_⟩⟩
            intro hmem; rcases Finset.mem_union.mp hmem with h | h
            · exact h2Z h
            · exact Finset.disjoint_left.mp hDHB h2D (hB.1 h)
          have hjY : j ∈ Y := hVY hj_req
          simp only [C, Finset.mem_union]; left; left; right
          exact Finset.mem_image.mpr ⟨j, hjY, hj⟩
      · exfalso
        rcases Finset.mem_image.mp h1Q with ⟨j, _, hj⟩
        rcases Finset.mem_image.mp h2P with ⟨i, _, hi⟩
        have hc := hcut e he (hj ▸ (hq j).2.1) (hi ▸ (hp i).2.1)
        exact (hq j).1 (hj ▸ hc.mpr (hi ▸ (hp i).1))
      · exact absurd ⟨h1Q, h2Q⟩ (hno_QQ e he)
      · exfalso
        rcases Finset.mem_image.mp h1Q with ⟨j, _, hj⟩
        simp only [HA, Finset.mem_sdiff] at h2HA
        have hc := hcut e he (hj ▸ (hq j).2.1) h2HA.1.2
        exact (hq j).1 (hj ▸ hc.mpr h2HA.1.1)
      · by_cases h2CB : e.2 ∈ CB
        · right; simp [C, h2CB]
        · left
          rcases Finset.mem_image.mp h1Q with ⟨j, _, hj⟩
          have hj_req : j ∈ reqB Z CB := by
            simp only [reqB, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨e, he, Or.inl ⟨hj.symm, Finset.mem_union_right _ h2HB, ?_⟩⟩
            intro hmem; rcases Finset.mem_union.mp hmem with h | h
            · exact Finset.disjoint_left.mp hDHB (hZ.1 h) h2HB
            · exact h2CB h
          have hjY : j ∈ Y := hVY hj_req
          simp only [C, Finset.mem_union]; left; left; right
          exact Finset.mem_image.mpr ⟨j, hjY, hj⟩
      · rcases hA.2.2.2 e he (Finset.mem_union_right _ h1HA) (Finset.mem_union_left _ h2D) (Or.inl h1HA) with h | h <;>
          (rcases Finset.mem_union.mp h with h' | h' <;> simp [C, h'])
      · by_cases h1CA : e.1 ∈ CA
        · left; simp [C, h1CA]
        · right
          rcases Finset.mem_image.mp h2P with ⟨i, _, hi⟩
          have hi_req : i ∈ reqA Z CA := by
            simp only [reqA, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨e, he, Or.inr ⟨hi.symm, Finset.mem_union_right _ h1HA, ?_⟩⟩
            intro hmem; rcases Finset.mem_union.mp hmem with h | h
            · exact Finset.disjoint_left.mp hDHA (hZ.1 h) h1HA
            · exact h1CA h
          have hiX : i ∈ X := hUX hi_req
          simp only [C, Finset.mem_union]; left; left; left; right
          exact Finset.mem_image.mpr ⟨i, hiX, hi⟩
      · exfalso
        rcases Finset.mem_image.mp h2Q with ⟨j, _, hj⟩
        simp only [HA, Finset.mem_sdiff] at h1HA
        have hc := hcut e he h1HA.1.2 (hj ▸ (hq j).2.1)
        exact (hq j).1 (hj ▸ hc.mp h1HA.1.1)
      · rcases hA.2.2.2 e he (Finset.mem_union_right _ h1HA) (Finset.mem_union_right _ h2HA) (Or.inl h1HA) with h | h <;>
          (rcases Finset.mem_union.mp h with h' | h' <;> simp [C, h'])
      · exfalso
        simp only [HA, HB, Finset.mem_sdiff, Finset.mem_univ, true_and] at h1HA h2HB
        have hc := hcut e he h1HA.1.2 h2HB.1.2
        exact h2HB.1.1 (hc.mp h1HA.1.1)
      · rcases hB.2.2.2 e he (Finset.mem_union_right _ h1HB) (Finset.mem_union_left _ h2D) (Or.inl h1HB) with h | h <;>
          (rcases Finset.mem_union.mp h with h' | h' <;> simp [C, h'])
      · exfalso
        rcases Finset.mem_image.mp h2P with ⟨i, _, hi⟩
        simp only [HB, Finset.mem_sdiff, Finset.mem_univ, true_and] at h1HB
        have hc := hcut e he h1HB.1.2 (hi ▸ (hp i).2.1)
        exact h1HB.1.1 (hc.mpr (hi ▸ (hp i).1))
      · by_cases h1CB : e.1 ∈ CB
        · left; simp [C, h1CB]
        · right
          rcases Finset.mem_image.mp h2Q with ⟨j, _, hj⟩
          have hj_req : j ∈ reqB Z CB := by
            simp only [reqB, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨e, he, Or.inr ⟨hj.symm, Finset.mem_union_right _ h1HB, ?_⟩⟩
            intro hmem; rcases Finset.mem_union.mp hmem with h | h
            · exact Finset.disjoint_left.mp hDHB (hZ.1 h) h1HB
            · exact h1CB h
          have hjY : j ∈ Y := hVY hj_req
          simp only [C, Finset.mem_union]; left; left; right
          exact Finset.mem_image.mpr ⟨j, hjY, hj⟩
      · exfalso
        simp only [HA, HB, Finset.mem_sdiff, Finset.mem_univ, true_and] at h2HA h1HB
        have hc := hcut e he h1HB.1.2 h2HA.1.2
        exact h1HB.1.1 (hc.mpr h2HA.1.1)
      · rcases hB.2.2.2 e he (Finset.mem_union_right _ h1HB) (Finset.mem_union_right _ h2HB) (Or.inl h1HB) with h | h <;>
          (rcases Finset.mem_union.mp h with h' | h' <;> simp [C, h'])
    · intro i
      simp only [C, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hiX; left; left; left; right; exact ⟨i, hiX, rfl⟩
      · rintro ((((hZ' | ⟨i', hi', heq⟩) | ⟨j, _, heq⟩) | hCA') | hCB')
        · exact absurd (hZ.1 hZ') (hp i).2.1
        · exact hp_inj heq ▸ hi'
        · exact absurd (heq ▸ (hp i).1) (hq j).1
        · exact absurd (hA.1 hCA') (fun h => Finset.disjoint_left.mp hPHA (Finset.mem_image_of_mem p (Finset.mem_univ i)) h)
        · exact absurd (hB.1 hCB') (fun h => Finset.disjoint_left.mp hPHB (Finset.mem_image_of_mem p (Finset.mem_univ i)) h)
    · intro j
      simp only [C, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hjY; left; left; right; exact ⟨j, hjY, rfl⟩
      · rintro ((((hZ' | ⟨i, _, heq⟩) | ⟨j', hj', heq⟩) | hCA') | hCB')
        · exact absurd (hZ.1 hZ') (hq j).2.1
        · exact absurd (heq ▸ (hp i).1) (hq j).1
        · exact hq_inj heq ▸ hj'
        · exact absurd (hA.1 hCA') (fun h => Finset.disjoint_left.mp hQHA (Finset.mem_image_of_mem q (Finset.mem_univ j)) h)
        · exact absurd (hB.1 hCB') (fun h => Finset.disjoint_left.mp hQHB (Finset.mem_image_of_mem q (Finset.mem_univ j)) h)
  refine ⟨a, b, ?_⟩
  intro X Y
  dsimp only
  have hlower : ∀ idx : Fin (2 ^ h), ∀ U ∈ X.powerset, ∀ V ∈ Y.powerset,
      0 < (a idx U).2 → 0 < (b idx V).2 →
      (F X Y : ℤ) - ((X.sum u : ℕ) : ℤ) - ((Y.sum v : ℕ) : ℤ) ≤ (a idx U).1 + (b idx V).1 := by
    intro idx U hUX V hVY ha_pos hb_pos
    rw [Finset.mem_powerset] at hUX hVY
    dsimp only [a, b] at ha_pos hb_pos ⊢
    split_ifs at ha_pos hb_pos ⊢ with hex
    · set Z := hex.choose
      have hZ_spec := hex.choose_spec
      have hSA_ne : (SA Z U).Nonempty := by
        dsimp only [cntA] at ha_pos
        split_ifs at ha_pos with hne
        · exact hne
        · omega
      have hSB_ne : (SB Z V).Nonempty := by
        dsimp only [cntB] at hb_pos
        split_ifs at hb_pos with hne
        · exact hne
        · omega
      have hminA_mem : minA Z U ∈ (SA Z U).image (fun CA => CA.sum w) := by
        dsimp only [minA]; rw [dif_pos hSA_ne]; exact Finset.min'_mem _ _
      have hminB_mem : minB Z V ∈ (SB Z V).image (fun CB => CB.sum w) := by
        dsimp only [minB]; rw [dif_pos hSB_ne]; exact Finset.min'_mem _ _
      rcases Finset.mem_image.mp hminA_mem with ⟨CA, hCA_SA, hCA_sum⟩
      rcases Finset.mem_image.mp hminB_mem with ⟨CB, hCB_SB, hCB_sum⟩
      simp only [SA, Finset.mem_filter, Finset.mem_powerset] at hCA_SA
      simp only [SB, Finset.mem_filter, Finset.mem_powerset] at hCB_SB
      have hfits := hmk_fits X Y Z CA CB hZ_spec.2.1 hCA_SA.2.1 hCB_SB.2.1
        (hCA_SA.2.2 ▸ hUX) (hCB_SB.2.2 ▸ hVY)
      have hle := hmin X Y _ hfits
      rw [hmk_sum X Y Z CA CB (Finset.mem_powerset.mp hZ_spec.1) hCA_SA.1 hCB_SB.1,
        hCA_sum, hCB_sum] at hle
      omega
    · omega
  refine ⟨hlower, ?_⟩
  rw [hcnt X Y]
  let OptC := Finset.univ.filter (fun C : Finset (Fin n) =>
    (I ⊆ C ∧ Disjoint C O ∧ (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧
      (∀ i, i ∈ X ↔ p i ∈ C) ∧ (∀ j, j ∈ Y ↔ q j ∈ C)) ∧ C.sum w = c + F X Y)
  let red : ℤ := (F X Y : ℤ) - ((X.sum u : ℕ) : ℤ) - ((Y.sum v : ℕ) : ℤ)
  have hdecomp_opt : ∀ C ∈ OptC,
      let Z := C ∩ D
      let CA := C ∩ HA
      let CB := C ∩ HB
      let U := reqA Z CA
      let V := reqB Z CB
      Z ∈ D.powerset ∧ validZ Z ∧
      CA ∈ (SA Z U).filter (fun CA' => CA'.sum w = minA Z U) ∧
      CB ∈ (SB Z V).filter (fun CB' => CB'.sum w = minB Z V) ∧
      U ∈ X.powerset ∧ V ∈ Y.powerset ∧
      (a (encZ Z) U).1 + (b (encZ Z) V).1 = red ∧
      C = Z ∪ X.image p ∪ Y.image q ∪ CA ∪ CB := by
    intro C hC
    simp only [OptC, Finset.mem_filter, Finset.mem_univ, true_and] at hC
    rcases hC with ⟨⟨hIC, hCO, hcov, hCp, hCq⟩, hCsum⟩
    let Z := C ∩ D
    let CA := C ∩ HA
    let CB := C ∩ HB
    let U := reqA Z CA
    let V := reqB Z CB
    have hZD : Z ⊆ D := Finset.inter_subset_right
    have hCA_sub : CA ⊆ HA := Finset.inter_subset_right
    have hCB_sub : CB ⊆ HB := Finset.inter_subset_right
    have hC_eq : C = Z ∪ X.image p ∪ Y.image q ∪ CA ∪ CB := by
      ext x
      simp only [Z, CA, CB, Finset.mem_union, Finset.mem_inter, Finset.mem_image]
      constructor
      · intro hxC
        rcases hpart x with hxD | hxP | hxQ | hxHA | hxHB
        · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hxC, hxD⟩)))
        · rcases Finset.mem_image.mp hxP with ⟨i, _, rfl⟩
          exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, (hCp i).mpr hxC, rfl⟩)))
        · rcases Finset.mem_image.mp hxQ with ⟨j, _, rfl⟩
          exact Or.inl (Or.inl (Or.inr ⟨j, (hCq j).mpr hxC, rfl⟩))
        · exact Or.inl (Or.inr ⟨hxC, hxHA⟩)
        · exact Or.inr ⟨hxC, hxHB⟩
      · rintro ((((⟨h, _⟩ | ⟨i, hi, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨h, _⟩) | ⟨h, _⟩)
        · exact h
        · exact (hCp i).mp hi
        · exact (hCq j).mp hj
        · exact h
        · exact h
    have hZ_val : validZ Z := by
      refine ⟨hZD, Finset.subset_inter (Finset.inter_subset_left.trans hIC) Finset.inter_subset_right,
        Disjoint.mono_left Finset.inter_subset_left hCO, ?_⟩
      intro e he h1D h2D
      rcases hcov e he with h | h
      · exact Or.inl (Finset.mem_inter.mpr ⟨h, h1D⟩)
      · exact Or.inr (Finset.mem_inter.mpr ⟨h, h2D⟩)
    have hCA_val : validA Z CA := by
      refine ⟨hCA_sub, Finset.subset_inter (Finset.inter_subset_left.trans hIC) Finset.inter_subset_right,
        Disjoint.mono_left Finset.inter_subset_left hCO, ?_⟩
      intro e he h1 h2 _
      rcases hcov e he with h | h
      · left; rcases Finset.mem_union.mp h1 with hD | hHA
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h, hD⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h, hHA⟩)
      · right; rcases Finset.mem_union.mp h2 with hD | hHA
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h, hD⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h, hHA⟩)
    have hCB_val : validB Z CB := by
      refine ⟨hCB_sub, Finset.subset_inter (Finset.inter_subset_left.trans hIC) Finset.inter_subset_right,
        Disjoint.mono_left Finset.inter_subset_left hCO, ?_⟩
      intro e he h1 h2 _
      rcases hcov e he with h | h
      · left; rcases Finset.mem_union.mp h1 with hD | hHB
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h, hD⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h, hHB⟩)
      · right; rcases Finset.mem_union.mp h2 with hD | hHB
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h, hD⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h, hHB⟩)
    have hUX : U ⊆ X := by
      intro i hi
      simp only [U, reqA, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases hi with ⟨e, he, ⟨h1, h2, h2not⟩ | ⟨h2, h1, h1not⟩⟩
      · rcases hcov e he with h | h
        · exact (hCp i).mpr (h1 ▸ h)
        · exfalso; apply h2not
          rcases Finset.mem_union.mp h2 with hD | hHA
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h, hD⟩)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h, hHA⟩)
      · rcases hcov e he with h | h
        · exfalso; apply h1not
          rcases Finset.mem_union.mp h1 with hD | hHA
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h, hD⟩)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h, hHA⟩)
        · exact (hCp i).mpr (h2 ▸ h)
    have hVY : V ⊆ Y := by
      intro j hj
      simp only [V, reqB, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rcases hj with ⟨e, he, ⟨h1, h2, h2not⟩ | ⟨h2, h1, h1not⟩⟩
      · rcases hcov e he with h | h
        · exact (hCq j).mpr (h1 ▸ h)
        · exfalso; apply h2not
          rcases Finset.mem_union.mp h2 with hD | hHB
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h, hD⟩)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h, hHB⟩)
      · rcases hcov e he with h | h
        · exfalso; apply h1not
          rcases Finset.mem_union.mp h1 with hD | hHB
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h, hD⟩)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h, hHB⟩)
        · exact (hCq j).mpr (h2 ▸ h)
    have hCA_SA : CA ∈ SA Z U := by
      simp only [SA, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hCA_sub, hCA_val, rfl⟩
    have hCB_SB : CB ∈ SB Z V := by
      simp only [SB, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hCB_sub, hCB_val, rfl⟩
    have hminA_le : minA Z U ≤ CA.sum w := by
      dsimp only [minA]; rw [dif_pos ⟨CA, hCA_SA⟩]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hCA_SA)
    have hminB_le : minB Z V ≤ CB.sum w := by
      dsimp only [minB]; rw [dif_pos ⟨CB, hCB_SB⟩]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hCB_SB)
    have hexZ : ∃ Z' ∈ D.powerset, validZ Z' ∧ encZ Z' = encZ Z :=
      ⟨Z, Finset.mem_powerset.mpr hZD, hZ_val, rfl⟩
    have ha_val : (a (encZ Z) U).1 = ((Z.sum w + minA Z U : ℕ) : ℤ) - (c : ℤ) := by
      dsimp only [a]; rw [dif_pos hexZ,
        hchoose_eq Z (Finset.mem_powerset.mpr hZD) hZ_val hexZ]
    have hb_val : (b (encZ Z) V).1 = (minB Z V : ℤ) := by
      dsimp only [b]; rw [dif_pos hexZ,
        hchoose_eq Z (Finset.mem_powerset.mpr hZD) hZ_val hexZ]
    have ha_pos : 0 < (a (encZ Z) U).2 := by
      dsimp only [a]; rw [dif_pos hexZ,
        hchoose_eq Z (Finset.mem_powerset.mpr hZD) hZ_val hexZ]
      dsimp only [cntA]; rw [if_pos ⟨CA, hCA_SA⟩]
      have hm := Finset.min'_mem ((SA Z U).image (fun CA => CA.sum w)) (Finset.Nonempty.image ⟨CA, hCA_SA⟩ _)
      rcases Finset.mem_image.mp hm with ⟨CA0, hCA0, hsum0⟩
      refine Finset.card_pos.mpr ⟨CA0, Finset.mem_filter.mpr ⟨hCA0, ?_⟩⟩
      dsimp only [minA]; rw [dif_pos ⟨CA, hCA_SA⟩]; exact hsum0
    have hb_pos : 0 < (b (encZ Z) V).2 := by
      dsimp only [b]; rw [dif_pos hexZ,
        hchoose_eq Z (Finset.mem_powerset.mpr hZD) hZ_val hexZ]
      dsimp only [cntB]; rw [if_pos ⟨CB, hCB_SB⟩]
      have hm := Finset.min'_mem ((SB Z V).image (fun CB => CB.sum w)) (Finset.Nonempty.image ⟨CB, hCB_SB⟩ _)
      rcases Finset.mem_image.mp hm with ⟨CB0, hCB0, hsum0⟩
      refine Finset.card_pos.mpr ⟨CB0, Finset.mem_filter.mpr ⟨hCB0, ?_⟩⟩
      dsimp only [minB]; rw [dif_pos ⟨CB, hCB_SB⟩]; exact hsum0
    have hlow := hlower (encZ Z) U (Finset.mem_powerset.mpr hUX) V (Finset.mem_powerset.mpr hVY) ha_pos hb_pos
    rw [ha_val, hb_val] at hlow
    rw [hC_eq, hmk_sum X Y Z CA CB hZD hCA_sub hCB_sub] at hCsum
    have hCA_eq : CA.sum w = minA Z U := by omega
    have hCB_eq : CB.sum w = minB Z V := by omega
    have hred_eq : (a (encZ Z) U).1 + (b (encZ Z) V).1 = red := by
      rw [ha_val, hb_val]; dsimp only [red]; omega
    exact ⟨Finset.mem_powerset.mpr hZD, hZ_val,
      Finset.mem_filter.mpr ⟨hCA_SA, hCA_eq⟩, Finset.mem_filter.mpr ⟨hCB_SB, hCB_eq⟩,
      Finset.mem_powerset.mpr hUX, Finset.mem_powerset.mpr hVY, hred_eq, hC_eq⟩
  let proj : Finset (Fin n) → Fin (2 ^ h) × Finset (Fin k) × Finset (Fin l) := fun C =>
    (encZ (C ∩ D), reqA (C ∩ D) (C ∩ HA), reqB (C ∩ D) (C ∩ HB))
  let T : Finset (Fin (2 ^ h) × Finset (Fin k) × Finset (Fin l)) :=
    Finset.univ ×ˢ (X.powerset ×ˢ Y.powerset)
  have hmaps : ∀ C ∈ OptC, proj C ∈ T := by
    intro C hC
    have hd := hdecomp_opt C hC
    simp only [T, proj, Finset.mem_product, Finset.mem_univ, true_and]
    exact ⟨hd.2.2.2.2.1, hd.2.2.2.2.2.1⟩
  have hOpt_sum : OptC.card = ∑ t ∈ T, (OptC.filter (fun C => proj C = t)).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_congr rfl; intro t _; simp
  have hRHS_sum : (∑ i : Fin (2 ^ h), ∑ U ∈ X.powerset, ∑ V ∈ Y.powerset,
      if (a i U).1 + (b i V).1 = red then (a i U).2 * (b i V).2 else 0) =
      ∑ t ∈ T, if (a t.1 t.2.1).1 + (b t.1 t.2.2).1 = red then (a t.1 t.2.1).2 * (b t.1 t.2.2).2 else 0 := by
    simp only [T, Finset.sum_product]
  rw [hOpt_sum, hRHS_sum]
  apply Finset.sum_congr rfl
  rintro ⟨idx, U, V⟩ ht
  simp only [T, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_powerset] at ht
  rcases ht with ⟨hUX, hVY⟩
  by_cases hred : (a idx U).1 + (b idx V).1 = red
  · rw [if_pos hred]
    by_cases hex : ∃ Z ∈ D.powerset, validZ Z ∧ encZ Z = idx
    · set Z := hex.choose
      have hZD : Z ∈ D.powerset := hex.choose_spec.1
      have hZ_val : validZ Z := hex.choose_spec.2.1
      have hZ_enc : encZ Z = idx := hex.choose_spec.2.2
      have ha2 : (a idx U).2 = cntA Z U := by
        dsimp only [a]; rw [dif_pos hex]
      have hb2 : (b idx V).2 = cntB Z V := by
        dsimp only [b]; rw [dif_pos hex]
      have ha1 : (a idx U).1 = ((Z.sum w + minA Z U : ℕ) : ℤ) - (c : ℤ) := by
        dsimp only [a]; rw [dif_pos hex]
      have hb1 : (b idx V).1 = (minB Z V : ℤ) := by
        dsimp only [b]; rw [dif_pos hex]
      rw [ha2, hb2]
      let FA := (SA Z U).filter (fun CA => CA.sum w = minA Z U)
      let FB := (SB Z V).filter (fun CB => CB.sum w = minB Z V)
      have hcntA_eq : cntA Z U = FA.card := by
        dsimp only [cntA, FA]
        by_cases hne : (SA Z U).Nonempty
        · rw [ite_eq_left_iff.mpr (fun hn => absurd hne hn)]
        · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hne)]
          rw [Finset.not_nonempty_iff_eq_empty] at hne
          simp [hne]
      have hcntB_eq : cntB Z V = FB.card := by
        dsimp only [cntB, FB]
        by_cases hne : (SB Z V).Nonempty
        · rw [ite_eq_left_iff.mpr (fun hn => absurd hne hn)]
        · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hne)]
          rw [Finset.not_nonempty_iff_eq_empty] at hne
          simp [hne]
      rw [hcntA_eq, hcntB_eq, ← Finset.card_product]
      symm
      apply Finset.card_bij (fun (pr : Finset (Fin n) × Finset (Fin n)) _ =>
        Z ∪ X.image p ∪ Y.image q ∪ pr.1 ∪ pr.2)
      · rintro ⟨CA, CB⟩ hpr
        simp only [Finset.mem_product, FA, FB, SA, SB, Finset.mem_filter, Finset.mem_powerset] at hpr
        rcases hpr with ⟨⟨⟨hCA_sub, hCA_val, hCA_req⟩, hCA_sum⟩, ⟨⟨hCB_sub, hCB_val, hCB_req⟩, hCB_sum⟩⟩
        rw [Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · simp only [OptC, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hmk_fits X Y Z CA CB hZ_val hCA_val hCB_val (hCA_req ▸ hUX) (hCB_req ▸ hVY), ?_⟩
          rw [hmk_sum X Y Z CA CB (Finset.mem_powerset.mp hZD) hCA_sub hCB_sub, hCA_sum, hCB_sum]
          rw [ha1, hb1] at hred
          dsimp only [red] at hred
          omega
        · have hint := hmk_inter X Y Z CA CB (Finset.mem_powerset.mp hZD) hCA_sub hCB_sub
          simp only [proj, hint.1, hint.2.1, hint.2.2, hZ_enc, hCA_req, hCB_req]
      · rintro ⟨CA₁, CB₁⟩ h1 ⟨CA₂, CB₂⟩ h2 heq
        simp only [Finset.mem_product, FA, FB, SA, SB, Finset.mem_filter, Finset.mem_powerset] at h1 h2
        have hi1 := hmk_inter X Y Z CA₁ CB₁ (Finset.mem_powerset.mp hZD) h1.1.1.1 h1.2.1.1
        have hi2 := hmk_inter X Y Z CA₂ CB₂ (Finset.mem_powerset.mp hZD) h2.1.1.1 h2.2.1.1
        have hAeq : CA₁ = CA₂ := by rw [← hi1.2.1, ← hi2.2.1, heq]
        have hBeq : CB₁ = CB₂ := by rw [← hi1.2.2, ← hi2.2.2, heq]
        exact Prod.ext hAeq hBeq
      · intro C hC
        rw [Finset.mem_filter] at hC
        rcases hC with ⟨hCOpt, hproj⟩
        have hd := hdecomp_opt C hCOpt
        have h1 : encZ (C ∩ D) = idx := congrArg Prod.fst hproj
        have h2 : reqA (C ∩ D) (C ∩ HA) = U := congrArg (fun x => x.2.1) hproj
        have h3 : reqB (C ∩ D) (C ∩ HB) = V := congrArg (fun x => x.2.2) hproj
        have hZ_eq : C ∩ D = Z := hencZ_inj (C ∩ D) hd.1 Z hZD (h1.trans hZ_enc.symm)
        refine ⟨(C ∩ HA, C ∩ HB), ?_, ?_⟩
        · rw [Finset.mem_product]
          have hA_mem := hd.2.2.1
          have hB_mem := hd.2.2.2.1
          rw [h2, hZ_eq] at hA_mem
          rw [h3, hZ_eq] at hB_mem
          exact ⟨hA_mem, hB_mem⟩
        · dsimp only
          rw [← hZ_eq]
          exact hd.2.2.2.2.2.2.2.symm
    · have ha2 : (a idx U).2 = 0 := by
        dsimp only [a]; rw [dite_eq_right_iff.mpr (fun hp => absurd hp hex)]
      rw [ha2, zero_mul]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro C hC hproj
      have hd := hdecomp_opt C hC
      have h1 : encZ (C ∩ D) = idx := congrArg Prod.fst hproj
      exact hex ⟨C ∩ D, hd.1, hd.2.1, h1⟩
  · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hred)]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro C hC hproj
    have hd := hdecomp_opt C hC
    have h1 : encZ (C ∩ D) = idx := congrArg Prod.fst hproj
    have h2 : reqA (C ∩ D) (C ∩ HA) = U := congrArg (fun x => x.2.1) hproj
    have h3 : reqB (C ∩ D) (C ∩ HB) = V := congrArg (fun x => x.2.2) hproj
    have heq := hd.2.2.2.2.2.2.1
    rw [h1, h2, h3] at heq
    exact hred heq

private abbrev SAIdx (k h : ℕ) (a : Fin (2 ^ h) → Finset (Fin k) → ℤ × ℕ) :=
  Σ pr : Fin (2 ^ h) × Finset (Fin k), Fin (a pr.1 pr.2).2

private abbrev SBIdx (l h : ℕ) (b : Fin (2 ^ h) → Finset (Fin l) → ℤ × ℕ) :=
  Σ pr : Fin (2 ^ h) × Finset (Fin l), Fin (b pr.1 pr.2).2

private abbrev Vert (k l h : ℕ) (a : Fin (2 ^ h) → Finset (Fin k) → ℤ × ℕ)
    (b : Fin (2 ^ h) → Finset (Fin l) → ℤ × ℕ) :=
  Fin h ⊕ Fin k ⊕ Fin l ⊕ Unit ⊕ SAIdx k h a ⊕ SBIdx l h b

private def vCut {k l h : ℕ} {a b} (d : Fin h) : Vert k l h a b := Sum.inl d
private def vPortA {k l h : ℕ} {a b} (i : Fin k) : Vert k l h a b := Sum.inr (Sum.inl i)
private def vPortB {k l h : ℕ} {a b} (j : Fin l) : Vert k l h a b := Sum.inr (Sum.inr (Sum.inl j))
private def vPad {k l h : ℕ} {a b} : Vert k l h a b := Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))
private def vSelA {k l h : ℕ} {a b} (x : SAIdx k h a) : Vert k l h a b :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))
private def vSelB {k l h : ℕ} {a b} (y : SBIdx l h b) : Vert k l h a b :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr y))))

private lemma offers_to_host_true (k l h : ℕ) (u : Fin k → ℕ) (v : Fin l → ℕ)
    (F N : Finset (Fin k) → Finset (Fin l) → ℕ) (hNpos : ∀ X Y, 0 < N X Y)
    (a : Fin (2 ^ h) → Finset (Fin k) → ℤ × ℕ)
    (b : Fin (2 ^ h) → Finset (Fin l) → ℤ × ℕ)
    (hoff : ∀ X Y,
      let red := (F X Y : ℤ) - ((X.sum u : ℕ) : ℤ) - ((Y.sum v : ℕ) : ℤ)
      (∀ i, ∀ U ∈ X.powerset, ∀ V ∈ Y.powerset,
        0 < (a i U).2 → 0 < (b i V).2 → red ≤ (a i U).1 + (b i V).1) ∧
      N X Y = ∑ i, ∑ U ∈ X.powerset, ∑ V ∈ Y.powerset,
        if (a i U).1 + (b i V).1 = red then (a i U).2 * (b i V).2 else 0) :
    ∃ (n c : ℕ) (G : Finset (Fin n × Fin n)) (w : Fin n → ℕ) (D A : Finset (Fin n))
      (p : Fin k → Fin n) (q : Fin l → Fin n),
      D.card ≤ h ∧ Function.Injective p ∧ Function.Injective q ∧
      (∀ i, p i ∈ A ∧ p i ∉ D ∧ w (p i) = u i) ∧
      (∀ j, q j ∉ A ∧ q j ∉ D ∧ w (q j) = v j) ∧
      (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ A ↔ e.2 ∈ A)) ∧
      ∀ X Y,
        let fits := fun (C : Finset (Fin n)) =>
          (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧
          (∀ i, i ∈ X ↔ p i ∈ C) ∧ (∀ j, j ∈ Y ↔ q j ∈ C)
        (∀ C, fits C → c + F X Y ≤ C.sum w) ∧
        N X Y = (Finset.univ.filter (fun C => fits C ∧ C.sum w = c + F X Y)).card := by
  classical
  let V := Vert k l h a b
  let Bval : ℕ :=
    1 + (∑ i : Fin (2 ^ h), ∑ U : Finset (Fin k), (a i U).1.natAbs) +
        (∑ i : Fin (2 ^ h), ∑ W : Finset (Fin l), (b i W).1.natAbs) +
        (∑ X : Finset (Fin k), ∑ Y : Finset (Fin l), (F X Y + X.sum u + Y.sum v))
  have hBpos : 0 < Bval := by omega
  have ha_abs : ∀ i U, (a i U).1.natAbs < Bval := by
    intro i U
    have h1 : (a i U).1.natAbs ≤ ∑ U' : Finset (Fin k), (a i U').1.natAbs :=
      Finset.single_le_sum (f := fun U' : Finset (Fin k) => (a i U').1.natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ U)
    have h2 : (∑ U' : Finset (Fin k), (a i U').1.natAbs) ≤
        ∑ i' : Fin (2 ^ h), ∑ U' : Finset (Fin k), (a i' U').1.natAbs :=
      Finset.single_le_sum (f := fun i' : Fin (2 ^ h) => ∑ U' : Finset (Fin k), (a i' U').1.natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hb_abs : ∀ i W, (b i W).1.natAbs < Bval := by
    intro i W
    have h1 : (b i W).1.natAbs ≤ ∑ W' : Finset (Fin l), (b i W').1.natAbs :=
      Finset.single_le_sum (f := fun W' : Finset (Fin l) => (b i W').1.natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ W)
    have h2 : (∑ W' : Finset (Fin l), (b i W').1.natAbs) ≤
        ∑ i' : Fin (2 ^ h), ∑ W' : Finset (Fin l), (b i' W').1.natAbs :=
      Finset.single_le_sum (f := fun i' : Fin (2 ^ h) => ∑ W' : Finset (Fin l), (b i' W').1.natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hF_abs : ∀ X Y, F X Y + X.sum u + Y.sum v < Bval := by
    intro X Y
    have h1 : F X Y + X.sum u + Y.sum v ≤ ∑ Y' : Finset (Fin l), (F X Y' + X.sum u + Y'.sum v) :=
      Finset.single_le_sum (f := fun Y' : Finset (Fin l) => F X Y' + X.sum u + Y'.sum v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ Y)
    have h2 : (∑ Y' : Finset (Fin l), (F X Y' + X.sum u + Y'.sum v)) ≤
        ∑ X' : Finset (Fin k), ∑ Y' : Finset (Fin l), (F X' Y' + X'.sum u + Y'.sum v) :=
      Finset.single_le_sum (f := fun X' : Finset (Fin k) => ∑ Y' : Finset (Fin l), (F X' Y' + X'.sum u + Y'.sum v)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ X)
    omega
  let L : ℕ := 4 * Bval
  let K : ℕ := 2 * h * L + 4 * Bval
  let wV : V → ℕ
    | Sum.inl _ => 2 * L
    | Sum.inr (Sum.inl i) => u i
    | Sum.inr (Sum.inr (Sum.inl j)) => v j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => 4 * Bval
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))) =>
        ((K : ℤ) + (L : ℤ) * ((bitsOf h x.1.1.val).card : ℤ) - (a x.1.1 x.1.2).1).toNat
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr y)))) =>
        ((K : ℤ) + (L : ℤ) * ((bitsOf h y.1.1.val).card : ℤ) - (b y.1.1 y.1.2).1).toNat
  have hw_selA : ∀ x : SAIdx k h a,
      (wV (vSelA x) : ℤ) = (K : ℤ) + (L : ℤ) * ((bitsOf h x.1.1.val).card : ℤ) - (a x.1.1 x.1.2).1 := by
    intro x
    have hlt := ha_abs x.1.1 x.1.2
    have hge : (0 : ℤ) ≤ (K : ℤ) + (L : ℤ) * ((bitsOf h x.1.1.val).card : ℤ) - (a x.1.1 x.1.2).1 := by
      have : (a x.1.1 x.1.2).1 < (Bval : ℤ) := lt_of_le_of_lt Int.le_natAbs (Nat.cast_lt.mpr hlt)
      have hKL : (4 * Bval : ℤ) ≤ (K : ℤ) := by dsimp only [K]; omega
      have hL0 : (0 : ℤ) ≤ (L : ℤ) * ((bitsOf h x.1.1.val).card : ℤ) :=
        mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      linarith
    exact Int.toNat_of_nonneg hge
  have hw_selB : ∀ y : SBIdx l h b,
      (wV (vSelB y) : ℤ) = (K : ℤ) + (L : ℤ) * ((bitsOf h y.1.1.val).card : ℤ) - (b y.1.1 y.1.2).1 := by
    intro y
    have hlt := hb_abs y.1.1 y.1.2
    have hge : (0 : ℤ) ≤ (K : ℤ) + (L : ℤ) * ((bitsOf h y.1.1.val).card : ℤ) - (b y.1.1 y.1.2).1 := by
      have : (b y.1.1 y.1.2).1 < (Bval : ℤ) := lt_of_le_of_lt Int.le_natAbs (Nat.cast_lt.mpr hlt)
      have hKL : (4 * Bval : ℤ) ≤ (K : ℤ) := by dsimp only [K]; omega
      have hL0 : (0 : ℤ) ≤ (L : ℤ) * ((bitsOf h y.1.1.val).card : ℤ) :=
        mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      linarith
    exact Int.toNat_of_nonneg hge

  have hex_sels : Nonempty (SAIdx k h a) ∧ Nonempty (SBIdx l h b) := by
    have hpos := hNpos ∅ ∅
    have heq := (hoff ∅ ∅).2
    rw [heq] at hpos
    by_contra hnot
    have h0 : (∑ i : Fin (2 ^ h), ∑ U ∈ (∅ : Finset (Fin k)).powerset, ∑ W ∈ (∅ : Finset (Fin l)).powerset,
        if (a i U).1 + (b i W).1 = (F ∅ ∅ : ℤ) - ((Finset.sum ∅ u : ℕ) : ℤ) - ((Finset.sum ∅ v : ℕ) : ℤ)
        then (a i U).2 * (b i W).2 else 0) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      apply Finset.sum_eq_zero; intro U _
      apply Finset.sum_eq_zero; intro W _
      split_ifs
      · by_cases hA : 0 < (a i U).2
        · by_cases hB : 0 < (b i W).2
          · exfalso; exact hnot ⟨⟨⟨(i, U), ⟨0, hA⟩⟩⟩, ⟨⟨(i, W), ⟨0, hB⟩⟩⟩⟩
          · have hb0 : (b i W).2 = 0 := by omega
            simp [hb0]
        · have ha0 : (a i U).2 = 0 := by omega
          simp [ha0]
      · rfl
    omega
  let WA : ℕ := (Finset.univ : Finset (SAIdx k h a)).sum (fun x => wV (vSelA x))
  let WB : ℕ := (Finset.univ : Finset (SBIdx l h b)).sum (fun y => wV (vSelB y))
  have hc_ge : 2 * K ≤ WA + WB + 4 * Bval := by
    rcases hex_sels with ⟨⟨x0⟩, ⟨y0⟩⟩
    have h1 : wV (vSelA x0) ≤ WA :=
      Finset.single_le_sum (f := fun x : SAIdx k h a => wV (vSelA x)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x0)
    have h2 : wV (vSelB y0) ≤ WB :=
      Finset.single_le_sum (f := fun y : SBIdx l h b => wV (vSelB y)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ y0)
    have h1z := hw_selA x0
    have h2z := hw_selB y0
    have ha0 : (a x0.1.1 x0.1.2).1 < (Bval : ℤ) :=
      lt_of_le_of_lt Int.le_natAbs (Nat.cast_lt.mpr (ha_abs x0.1.1 x0.1.2))
    have hb0 : (b y0.1.1 y0.1.2).1 < (Bval : ℤ) :=
      lt_of_le_of_lt Int.le_natAbs (Nat.cast_lt.mpr (hb_abs y0.1.1 y0.1.2))
    have hL1 : (0 : ℤ) ≤ (L : ℤ) * ((bitsOf h x0.1.1.val).card : ℤ) :=
      mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hL2 : (0 : ℤ) ≤ (L : ℤ) * ((bitsOf h y0.1.1.val).card : ℤ) :=
      mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h1' : (wV (vSelA x0) : ℤ) ≤ (WA : ℤ) := Nat.cast_le.mpr h1
    have h2' : (wV (vSelB y0) : ℤ) ≤ (WB : ℤ) := Nat.cast_le.mpr h2
    have hz : ((2 * K : ℕ) : ℤ) ≤ ((WA + WB + 4 * Bval : ℕ) : ℤ) := by
      push_cast; linarith
    exact Nat.cast_le.mp hz
  let c : ℕ := WA + WB + 4 * Bval - 2 * K
  have hc_int : (c : ℤ) = (WA : ℤ) + (WB : ℤ) + 4 * (Bval : ℤ) - 2 * (K : ℤ) := by
    dsimp only [c]; omega

  let isEdge : V → V → Prop
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))), Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => True
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x₁)))), Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x₂)))) => x₁ ≠ x₂
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr y₁)))), Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr y₂)))) => y₁ ≠ y₂
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))), Sum.inr (Sum.inl i) => i ∈ x.1.2
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr y)))), Sum.inr (Sum.inr (Sum.inl j)) => j ∈ y.1.2
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))), Sum.inl d => d ∈ bitsOf h x.1.1.val
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr y)))), Sum.inl d => d ∈ bitsOf h y.1.1.val
    | _, _ => False
  let GV : Finset (V × V) := Finset.univ.filter (fun e => isEdge e.1 e.2)
  let DV : Finset V := Finset.univ.image vCut
  let AV : Finset V := Finset.univ.filter (fun z => match z with
    | Sum.inr (Sum.inl _) => True
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => True
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => True
    | _ => False)

  have hsum_split : ∀ (C : Finset V),
      C.sum wV =
        (Finset.univ.filter (fun d : Fin h => vCut d ∈ C)).card * (2 * L) +
        (Finset.univ.filter (fun i : Fin k => vPortA i ∈ C)).sum u +
        (Finset.univ.filter (fun j : Fin l => vPortB j ∈ C)).sum v +
        (if vPad ∈ C then 4 * Bval else 0) +
        (Finset.univ.filter (fun x : SAIdx k h a => vSelA x ∈ C)).sum (fun x => wV (vSelA x)) +
        (Finset.univ.filter (fun y : SBIdx l h b => vSelB y ∈ C)).sum (fun y => wV (vSelB y)) := by
    intro C
    have hfilt : C.sum wV = ∑ z : V, if z ∈ C then wV z else 0 := by
      rw [← Finset.sum_filter]
      congr 1; ext z; simp
    rw [hfilt]
    simp only [V, Vert, Fintype.sum_sum_type, Fintype.sum_unique]
    have h1 : (∑ d : Fin h, if vCut d ∈ C then wV (vCut d) else 0) =
        (Finset.univ.filter (fun d : Fin h => vCut d ∈ C)).card * (2 * L) := by
      rw [← Finset.sum_filter]; simp [wV, vCut]
    have h2 : (∑ i : Fin k, if vPortA i ∈ C then wV (vPortA i) else 0) =
        (Finset.univ.filter (fun i : Fin k => vPortA i ∈ C)).sum u := by
      rw [← Finset.sum_filter]; rfl
    have h3 : (∑ j : Fin l, if vPortB j ∈ C then wV (vPortB j) else 0) =
        (Finset.univ.filter (fun j : Fin l => vPortB j ∈ C)).sum v := by
      rw [← Finset.sum_filter]; rfl
    have h4 : (if vPad ∈ C then wV vPad else 0) = (if vPad ∈ C then 4 * Bval else 0) := rfl
    have h5 : (∑ x : SAIdx k h a, if vSelA x ∈ C then wV (vSelA x) else 0) =
        (Finset.univ.filter (fun x : SAIdx k h a => vSelA x ∈ C)).sum (fun x => wV (vSelA x)) := by
      rw [← Finset.sum_filter]
    have h6 : (∑ y : SBIdx l h b, if vSelB y ∈ C then wV (vSelB y) else 0) =
        (Finset.univ.filter (fun y : SBIdx l h b => vSelB y ∈ C)).sum (fun y => wV (vSelB y)) := by
      rw [← Finset.sum_filter]
    change (∑ d : Fin h, if vCut d ∈ C then wV (vCut d) else 0) +
      ((∑ i : Fin k, if vPortA i ∈ C then wV (vPortA i) else 0) +
       ((∑ j : Fin l, if vPortB j ∈ C then wV (vPortB j) else 0) +
        ((if vPad ∈ C then wV vPad else 0) +
         ((∑ x : SAIdx k h a, if vSelA x ∈ C then wV (vSelA x) else 0) +
          (∑ y : SBIdx l h b, if vSelB y ∈ C then wV (vSelB y) else 0))))) = _
    rw [h1, h2, h3, h4, h5, h6]
    ring

  have hmain_V : ∀ X Y,
      let fitsV := fun (C : Finset V) =>
        (∀ e ∈ GV, e.1 ∈ C ∨ e.2 ∈ C) ∧
        (∀ i, i ∈ X ↔ vPortA i ∈ C) ∧ (∀ j, j ∈ Y ↔ vPortB j ∈ C)
      (∀ C, fitsV C → c + F X Y ≤ C.sum wV) ∧
      N X Y = (Finset.univ.filter (fun C => fitsV C ∧ C.sum wV = c + F X Y)).card := by
    intro X Y
    let red : ℤ := (F X Y : ℤ) - ((X.sum u : ℕ) : ℤ) - ((Y.sum v : ℕ) : ℤ)
    have hred_abs : -(Bval : ℤ) < red ∧ red < (Bval : ℤ) := by
      have hF := hF_abs X Y
      dsimp only [red]; omega

    have hchar : ∀ C : Finset V,
        ((∀ e ∈ GV, e.1 ∈ C ∨ e.2 ∈ C) ∧
         (∀ i, i ∈ X ↔ vPortA i ∈ C) ∧ (∀ j, j ∈ Y ↔ vPortB j ∈ C)) →
        c + F X Y ≤ C.sum wV ∧
        (C.sum wV = c + F X Y ↔
          ∃ (x : SAIdx k h a) (y : SBIdx l h b),
            x.1.1 = y.1.1 ∧ x.1.2 ⊆ X ∧ y.1.2 ⊆ Y ∧
            (a x.1.1 x.1.2).1 + (b y.1.1 y.1.2).1 = red ∧
            (∀ d : Fin h, vCut d ∈ C ↔ d ∈ bitsOf h x.1.1.val) ∧
            (∀ x' : SAIdx k h a, vSelA x' ∈ C ↔ x' ≠ x) ∧
            (∀ y' : SBIdx l h b, vSelB y' ∈ C ↔ y' ≠ y) ∧
            vPad ∈ C) := by
      intro C ⟨hcov, hCX, hCY⟩
      have hpad : vPad ∈ C := by
        have hm : (vPad, vPad) ∈ GV := by simp [GV, isEdge, vPad]
        rcases hcov _ hm with h | h <;> exact h
      have hX_eq : Finset.univ.filter (fun i : Fin k => vPortA i ∈ C) = X := by
        ext i; simp [hCX i]
      have hY_eq : Finset.univ.filter (fun j : Fin l => vPortB j ∈ C) = Y := by
        ext j; simp [hCY j]
      let Z : Finset (Fin h) := Finset.univ.filter (fun d : Fin h => vCut d ∈ C)
      let CA : Finset (SAIdx k h a) := Finset.univ.filter (fun x : SAIdx k h a => vSelA x ∈ C)
      let CB : Finset (SBIdx l h b) := Finset.univ.filter (fun y : SBIdx l h b => vSelB y ∈ C)
      have hCsum := hsum_split C
      rw [hX_eq, hY_eq, ite_eq_left_iff.mpr (fun hn => absurd hpad hn)] at hCsum
      change C.sum wV = Z.card * (2 * L) + X.sum u + Y.sum v + 4 * Bval +
        CA.sum (fun x => wV (vSelA x)) + CB.sum (fun y => wV (vSelB y)) at hCsum

      have hA_om : (∀ x : SAIdx k h a, x ∈ CA) ∨ ∃ x : SAIdx k h a, ∀ x', x' ∈ CA ↔ x' ≠ x := by
        by_cases hall : ∀ x : SAIdx k h a, x ∈ CA
        · exact Or.inl hall
        · push_neg at hall
          rcases hall with ⟨x, hx⟩
          right; refine ⟨x, fun x' => ⟨fun h' heq => hx (heq ▸ h'), fun hne => ?_⟩⟩
          have hm : (vSelA x, vSelA x') ∈ GV := by simp [GV, isEdge, vSelA, Ne.symm hne]
          rcases hcov _ hm with h1 | h2
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h1⟩) hx
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x', h2⟩
      have hB_om : (∀ y : SBIdx l h b, y ∈ CB) ∨ ∃ y : SBIdx l h b, ∀ y', y' ∈ CB ↔ y' ≠ y := by
        by_cases hall : ∀ y : SBIdx l h b, y ∈ CB
        · exact Or.inl hall
        · push_neg at hall
          rcases hall with ⟨y, hy⟩
          right; refine ⟨y, fun y' => ⟨fun h' heq => hy (heq ▸ h'), fun hne => ?_⟩⟩
          have hm : (vSelB y, vSelB y') ∈ GV := by simp [GV, isEdge, vSelB, Ne.symm hne]
          rcases hcov _ hm with h1 | h2
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h1⟩) hy
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ y', h2⟩
      rcases hA_om with hA_all | ⟨x, hx_om⟩ <;> rcases hB_om with hB_all | ⟨y, hy_om⟩
      ·
        have hCA_eq : CA = Finset.univ := by ext x'; simp [hA_all x']
        have hCB_eq : CB = Finset.univ := by ext y'; simp [hB_all y']
        have hgt : c + F X Y < C.sum wV := by
          have hz : ((c + F X Y : ℕ) : ℤ) < ((C.sum wV : ℕ) : ℤ) := by
            rw [hCsum, hCA_eq, hCB_eq]
            simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
            rw [hc_int]
            have hKgt : (Bval : ℤ) < 2 * (K : ℤ) := by dsimp only [K]; omega
            have hZ0 : (0 : ℤ) ≤ (Z.card : ℤ) * (2 * (L : ℤ)) :=
              mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by omega) (Nat.cast_nonneg _))
            dsimp only [red] at hred_abs
            linarith
          exact_mod_cast hz
        refine ⟨le_of_lt hgt, ⟨fun h => absurd h (ne_of_gt hgt), ?_⟩⟩
        rintro ⟨x, _, _, _, _, _, _, hxC, _, _⟩
        have h1 := hA_all x
        simp only [CA, Finset.mem_filter, Finset.mem_univ, true_and] at h1
        exact False.elim ((hxC x).mp h1 rfl)
      ·
        have hCA_eq : CA = Finset.univ := by ext x'; simp [hA_all x']
        have hCB_eq : CB = Finset.univ.erase y := by ext y'; simp [hy_om y']
        have hBy_sub : bitsOf h y.1.1.val ⊆ Z := by
          intro d hd
          have hm : (vSelB y, vCut d) ∈ GV := by simp [GV, isEdge, vSelB, vCut, hd]
          rcases hcov _ hm with h1 | h2
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h1⟩) (fun hy => (hy_om y).mp hy rfl)
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ d, h2⟩
        have hZcard : (bitsOf h y.1.1.val).card ≤ Z.card := Finset.card_le_card hBy_sub
        have hCB_sum : CB.sum (fun y' => wV (vSelB y')) + wV (vSelB y) = WB := by
          rw [hCB_eq, add_comm]
          exact Finset.add_sum_erase Finset.univ (fun y' => wV (vSelB y')) (Finset.mem_univ y)
        have hgt : c + F X Y < C.sum wV := by
          have hz : ((c + F X Y : ℕ) : ℤ) < ((C.sum wV : ℕ) : ℤ) := by
            have hCB_sum_z : ((CB.sum (fun y' => wV (vSelB y')) : ℕ) : ℤ) + (wV (vSelB y) : ℤ) = (WB : ℤ) := by
              exact_mod_cast hCB_sum
            have hCBz : ((CB.sum (fun y' => wV (vSelB y')) : ℕ) : ℤ) = (WB : ℤ) - (wV (vSelB y) : ℤ) := by
              omega
            have hby := hb_abs y.1.1 y.1.2
            have hby_gt : -(Bval : ℤ) < (b y.1.1 y.1.2).1 := by omega
            have hwy := hw_selB y
            rw [hCsum, hCA_eq]
            simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
            rw [hCBz, hwy, hc_int]
            have hZL : (L : ℤ) * ((bitsOf h y.1.1.val).card : ℤ) ≤ (Z.card : ℤ) * (2 * (L : ℤ)) := by
              have h1 : ((bitsOf h y.1.1.val).card : ℤ) ≤ (Z.card : ℤ) := Nat.cast_le.mpr hZcard
              have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg L)
              have h3 : (0 : ℤ) ≤ (Z.card : ℤ) * (L : ℤ) := mul_nonneg (Nat.cast_nonneg Z.card) (Nat.cast_nonneg L)
              linarith
            have hK4 : (4 * Bval : ℤ) ≤ (K : ℤ) := by dsimp only [K]; omega
            dsimp only [red] at hred_abs
            linarith
          exact Nat.cast_lt.mp hz
        refine ⟨le_of_lt hgt, ⟨fun h => absurd h (ne_of_gt hgt), ?_⟩⟩
        rintro ⟨x, _, _, _, _, _, _, hxC, _, _⟩
        have h1 := hA_all x
        simp only [CA, Finset.mem_filter, Finset.mem_univ, true_and] at h1
        exact False.elim ((hxC x).mp h1 rfl)
      ·
        have hCA_eq : CA = Finset.univ.erase x := by ext x'; simp [hx_om x']
        have hCB_eq : CB = Finset.univ := by ext y'; simp [hB_all y']
        have hAx_sub : bitsOf h x.1.1.val ⊆ Z := by
          intro d hd
          have hm : (vSelA x, vCut d) ∈ GV := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩
          rcases hcov _ hm with h1 | h2
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h1⟩) (fun hx => (hx_om x).mp hx rfl)
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ d, h2⟩
        have hZcard : (bitsOf h x.1.1.val).card ≤ Z.card := Finset.card_le_card hAx_sub
        have hCA_sum : CA.sum (fun x' => wV (vSelA x')) + wV (vSelA x) = WA := by
          rw [hCA_eq, add_comm]
          exact Finset.add_sum_erase Finset.univ (fun x' => wV (vSelA x')) (Finset.mem_univ x)
        have hgt : c + F X Y < C.sum wV := by
          have hz : ((c + F X Y : ℕ) : ℤ) < ((C.sum wV : ℕ) : ℤ) := by
            have hCA_sum_z : ((CA.sum (fun x' => wV (vSelA x')) : ℕ) : ℤ) + (wV (vSelA x) : ℤ) = (WA : ℤ) := by
              exact_mod_cast hCA_sum
            have hCAz : ((CA.sum (fun x' => wV (vSelA x')) : ℕ) : ℤ) = (WA : ℤ) - (wV (vSelA x) : ℤ) := by
              omega
            have hax := ha_abs x.1.1 x.1.2
            have hax_gt : -(Bval : ℤ) < (a x.1.1 x.1.2).1 := by omega
            have hwx := hw_selA x
            rw [hCsum, hCB_eq]
            simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
            rw [hCAz, hwx, hc_int]
            have hZL : (L : ℤ) * ((bitsOf h x.1.1.val).card : ℤ) ≤ (Z.card : ℤ) * (2 * (L : ℤ)) := by
              have h1 : ((bitsOf h x.1.1.val).card : ℤ) ≤ (Z.card : ℤ) := Nat.cast_le.mpr hZcard
              have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg L)
              have h3 : (0 : ℤ) ≤ (Z.card : ℤ) * (L : ℤ) := mul_nonneg (Nat.cast_nonneg Z.card) (Nat.cast_nonneg L)
              linarith
            have hK4 : (4 * Bval : ℤ) ≤ (K : ℤ) := by dsimp only [K]; omega
            dsimp only [red] at hred_abs
            linarith
          exact Nat.cast_lt.mp hz
        refine ⟨le_of_lt hgt, ⟨fun h => absurd h (ne_of_gt hgt), ?_⟩⟩
        rintro ⟨_, y, _, _, _, _, _, _, hyC, _⟩
        have h1 := hB_all y
        simp only [CB, Finset.mem_filter, Finset.mem_univ, true_and] at h1
        exact False.elim ((hyC y).mp h1 rfl)
      ·
        have hCA_eq : CA = Finset.univ.erase x := by ext x'; simp [hx_om x']
        have hCB_eq : CB = Finset.univ.erase y := by ext y'; simp [hy_om y']
        have hUx : x.1.2 ⊆ X := by
          intro i hi
          have hm : (vSelA x, vPortA i) ∈ GV := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
          rcases hcov _ hm with h1 | h2
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h1⟩) (fun hx => (hx_om x).mp hx rfl)
          · exact (hCX i).mpr h2
        have hVy : y.1.2 ⊆ Y := by
          intro j hj
          have hm : (vSelB y, vPortB j) ∈ GV := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
          rcases hcov _ hm with h1 | h2
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h1⟩) (fun hy => (hy_om y).mp hy rfl)
          · exact (hCY j).mpr h2
        have hAx_sub : bitsOf h x.1.1.val ⊆ Z := by
          intro d hd
          have hm : (vSelA x, vCut d) ∈ GV := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩
          rcases hcov _ hm with h1 | h2
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h1⟩) (fun hx => (hx_om x).mp hx rfl)
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ d, h2⟩
        have hBy_sub : bitsOf h y.1.1.val ⊆ Z := by
          intro d hd
          have hm : (vSelB y, vCut d) ∈ GV := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩
          rcases hcov _ hm with h1 | h2
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h1⟩) (fun hy => (hy_om y).mp hy rfl)
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ d, h2⟩
        have hZx : (bitsOf h x.1.1.val).card ≤ Z.card := Finset.card_le_card hAx_sub
        have hZy : (bitsOf h y.1.1.val).card ≤ Z.card := Finset.card_le_card hBy_sub
        have hCA_sum : CA.sum (fun x' => wV (vSelA x')) + wV (vSelA x) = WA := by
          rw [hCA_eq, add_comm]
          exact Finset.add_sum_erase Finset.univ (fun x' => wV (vSelA x')) (Finset.mem_univ x)
        have hCB_sum : CB.sum (fun y' => wV (vSelB y')) + wV (vSelB y) = WB := by
          rw [hCB_eq, add_comm]
          exact Finset.add_sum_erase Finset.univ (fun y' => wV (vSelB y')) (Finset.mem_univ y)
        have hdiff_eq : ((C.sum wV : ℕ) : ℤ) - ((c + F X Y : ℕ) : ℤ) =
            (L : ℤ) * (2 * (Z.card : ℤ) - ((bitsOf h x.1.1.val).card : ℤ) - ((bitsOf h y.1.1.val).card : ℤ)) +
            ((a x.1.1 x.1.2).1 + (b y.1.1 y.1.2).1 - red) := by
          have hCA_sum_z : ((CA.sum (fun x' => wV (vSelA x')) : ℕ) : ℤ) + (wV (vSelA x) : ℤ) = (WA : ℤ) := by
            exact_mod_cast hCA_sum
          have hCB_sum_z : ((CB.sum (fun y' => wV (vSelB y')) : ℕ) : ℤ) + (wV (vSelB y) : ℤ) = (WB : ℤ) := by
            exact_mod_cast hCB_sum
          have hCAz : ((CA.sum (fun x' => wV (vSelA x')) : ℕ) : ℤ) = (WA : ℤ) - (wV (vSelA x) : ℤ) := by omega
          have hCBz : ((CB.sum (fun y' => wV (vSelB y')) : ℕ) : ℤ) = (WB : ℤ) - (wV (vSelB y) : ℤ) := by omega
          rw [hCsum]
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
          rw [hCAz, hCBz, hw_selA x, hw_selB y, hc_int]
          dsimp only [red]
          ring
        have hax_bound : -(Bval : ℤ) < (a x.1.1 x.1.2).1 := by
          have h1 := ha_abs x.1.1 x.1.2; omega
        have hby_bound : -(Bval : ℤ) < (b y.1.1 y.1.2).1 := by
          have h1 := hb_abs y.1.1 y.1.2; omega
        by_cases hZeq : 2 * Z.card = (bitsOf h x.1.1.val).card + (bitsOf h y.1.1.val).card
        · have hZx_eq : Z = bitsOf h x.1.1.val :=
            (Finset.eq_of_subset_of_card_le hAx_sub (by omega)).symm
          have hZy_eq : Z = bitsOf h y.1.1.val :=
            (Finset.eq_of_subset_of_card_le hBy_sub (by omega)).symm
          have hixy : x.1.1 = y.1.1 := bitsOf_inj (hZx_eq.symm.trans hZy_eq)
          have ha_pos : 0 < (a x.1.1 x.1.2).2 := by have := x.2.isLt; omega
          have hb_pos : 0 < (b x.1.1 y.1.2).2 := by rw [hixy]; have := y.2.isLt; omega
          have hlow0 := (hoff X Y).1 x.1.1 x.1.2 (Finset.mem_powerset.mpr hUx) y.1.2
            (Finset.mem_powerset.mpr hVy) ha_pos hb_pos
          have hlow : red ≤ (a x.1.1 x.1.2).1 + (b y.1.1 y.1.2).1 := by
            rw [← hixy]; exact hlow0
          have hL0 : (2 * (Z.card : ℤ) - ((bitsOf h x.1.1.val).card : ℤ) - ((bitsOf h y.1.1.val).card : ℤ)) = 0 := by
            omega
          rw [hL0, mul_zero, zero_add] at hdiff_eq
          have hle : c + F X Y ≤ C.sum wV := by
            have hz : ((c + F X Y : ℕ) : ℤ) ≤ ((C.sum wV : ℕ) : ℤ) := by linarith
            exact Nat.cast_le.mp hz
          refine ⟨hle, ?_⟩
          constructor
          · intro heq
            have h0 : (a x.1.1 x.1.2).1 + (b y.1.1 y.1.2).1 = red := by
              have : ((C.sum wV : ℕ) : ℤ) - ((c + F X Y : ℕ) : ℤ) = 0 := by omega
              linarith
            refine ⟨x, y, hixy, hUx, hVy, h0, ?_, ?_, ?_, hpad⟩
            · intro d
              have hm := Finset.ext_iff.mp hZx_eq d
              exact ⟨fun h => hm.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ d, h⟩),
                fun h => (Finset.mem_filter.mp (hm.mpr h)).2⟩
            · intro x'
              exact ⟨fun h => (hx_om x').mp (Finset.mem_filter.mpr ⟨Finset.mem_univ x', h⟩),
                fun h => (Finset.mem_filter.mp ((hx_om x').mpr h)).2⟩
            · intro y'
              exact ⟨fun h => (hy_om y').mp (Finset.mem_filter.mpr ⟨Finset.mem_univ y', h⟩),
                fun h => (Finset.mem_filter.mp ((hy_om y').mpr h)).2⟩
          · rintro ⟨x', y', _, _, _, hsum0, _, hx'C, hy'C, _⟩
            have hxx' : x' = x := by
              by_contra hne
              exact (hx'C x').mp (Finset.mem_filter.mp ((hx_om x').mpr hne)).2 rfl
            have hyy' : y' = y := by
              by_contra hne
              exact (hy'C y').mp (Finset.mem_filter.mp ((hy_om y').mpr hne)).2 rfl
            subst hxx'; subst hyy'
            have hz : ((C.sum wV : ℕ) : ℤ) = ((c + F X Y : ℕ) : ℤ) := by linarith
            exact Nat.cast_inj.mp hz
        · have hZgt : (bitsOf h x.1.1.val).card + (bitsOf h y.1.1.val).card + 1 ≤ 2 * Z.card := by omega
          have hgt : c + F X Y < C.sum wV := by
            have hz : ((c + F X Y : ℕ) : ℤ) < ((C.sum wV : ℕ) : ℤ) := by
              have h1 : (1 : ℤ) ≤ 2 * (Z.card : ℤ) - ((bitsOf h x.1.1.val).card : ℤ) - ((bitsOf h y.1.1.val).card : ℤ) := by
                omega
              have hLge : (L : ℤ) ≤ (L : ℤ) * (2 * (Z.card : ℤ) - ((bitsOf h x.1.1.val).card : ℤ) - ((bitsOf h y.1.1.val).card : ℤ)) :=
                le_mul_of_one_le_right (Nat.cast_nonneg L) h1
              have hL4 : (L : ℤ) = 4 * (Bval : ℤ) := by dsimp only [L]; simp only [Nat.cast_mul, Nat.cast_ofNat]
              linarith
            exact Nat.cast_lt.mp hz
          refine ⟨le_of_lt hgt, ⟨fun h => absurd h (ne_of_gt hgt), ?_⟩⟩
          rintro ⟨x', y', hixy', _, _, _, hZC, hx'C, hy'C, _⟩
          exfalso
          have hxx' : x' = x := by
            by_contra hne
            exact (hx'C x').mp (Finset.mem_filter.mp ((hx_om x').mpr hne)).2 rfl
          have hyy' : y' = y := by
            by_contra hne
            exact (hy'C y').mp (Finset.mem_filter.mp ((hy_om y').mpr hne)).2 rfl
          subst hxx'; subst hyy'
          have hZ_eq : Z = bitsOf h x'.1.1.val := by
            ext d
            exact ⟨fun h => (hZC d).mp (Finset.mem_filter.mp h).2,
              fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ d, (hZC d).mpr h⟩⟩
          rw [hZ_eq, hixy'] at hZeq
          omega
    refine ⟨fun C hC => (hchar C hC).1, ?_⟩

    rw [(hoff X Y).2]
    let OptV := Finset.univ.filter (fun C : Finset V =>
      ((∀ e ∈ GV, e.1 ∈ C ∨ e.2 ∈ C) ∧
       (∀ i, i ∈ X ↔ vPortA i ∈ C) ∧ (∀ j, j ∈ Y ↔ vPortB j ∈ C)) ∧ C.sum wV = c + F X Y)
    let GoodPairs : Finset (SAIdx k h a × SBIdx l h b) :=
      Finset.univ.filter (fun pr =>
        pr.1.1.1 = pr.2.1.1 ∧ pr.1.1.2 ⊆ X ∧ pr.2.1.2 ⊆ Y ∧
        (a pr.1.1.1 pr.1.1.2).1 + (b pr.2.1.1 pr.2.1.2).1 = red)
    have hcard_pairs : GoodPairs.card =
        ∑ i : Fin (2 ^ h), ∑ U ∈ X.powerset, ∑ W ∈ Y.powerset,
          if (a i U).1 + (b i W).1 = red then (a i U).2 * (b i W).2 else 0 := by
      let T : Finset (Fin (2 ^ h) × Finset (Fin k) × Finset (Fin l)) :=
        Finset.univ ×ˢ (X.powerset ×ˢ Y.powerset)
      let proj : SAIdx k h a × SBIdx l h b → Fin (2 ^ h) × Finset (Fin k) × Finset (Fin l) :=
        fun pr => (pr.1.1.1, pr.1.1.2, pr.2.1.2)
      have hmaps : ∀ pr ∈ GoodPairs, proj pr ∈ T := by
        intro pr hpr
        simp only [GoodPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hpr
        simp only [T, proj, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_powerset]
        exact ⟨hpr.2.1, hpr.2.2.1⟩
      have hfib : GoodPairs.card = ∑ t ∈ T, (GoodPairs.filter (fun pr => proj pr = t)).card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
        apply Finset.sum_congr rfl; intro t _; simp
      have hRHS : (∑ i : Fin (2 ^ h), ∑ U ∈ X.powerset, ∑ W ∈ Y.powerset,
          if (a i U).1 + (b i W).1 = red then (a i U).2 * (b i W).2 else 0) =
          ∑ t ∈ T, if (a t.1 t.2.1).1 + (b t.1 t.2.2).1 = red then (a t.1 t.2.1).2 * (b t.1 t.2.2).2 else 0 := by
        simp only [T, Finset.sum_product]
      rw [hfib, hRHS]
      apply Finset.sum_congr rfl
      rintro ⟨i, U, W⟩ ht
      simp only [T, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_powerset] at ht
      by_cases hred : (a i U).1 + (b i W).1 = red
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hred hn)]
        have hbij : (GoodPairs.filter (fun pr => proj pr = (i, U, W))).card =
            ((Finset.univ : Finset (Fin (a i U).2)) ×ˢ (Finset.univ : Finset (Fin (b i W).2))).card := by
          symm
          apply Finset.card_bij (fun (rs : Fin (a i U).2 × Fin (b i W).2) _ =>
            (⟨(i, U), rs.1⟩, ⟨(i, W), rs.2⟩))
          · intro rs _
            rw [Finset.mem_filter]
            refine ⟨?_, rfl⟩
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, rfl, ht.1, ht.2, hred⟩
          · rintro ⟨r1, s1⟩ _ ⟨r2, s2⟩ _ heq
            cases heq; rfl
          · rintro ⟨⟨⟨i1, U1⟩, r1⟩, ⟨⟨i2, W2⟩, s2⟩⟩ hpr
            simp only [GoodPairs, proj, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hpr
            rcases hpr with ⟨⟨hi12, _, _, _⟩, rfl, rfl, rfl⟩
            subst hi12
            exact ⟨(r1, s2), Finset.mem_product.mpr ⟨Finset.mem_univ r1, Finset.mem_univ s2⟩, rfl⟩
        rw [hbij, Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
      · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hred)]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro ⟨⟨⟨i1, U1⟩, r1⟩, ⟨⟨i2, W2⟩, s2⟩⟩ hpr hproj
        simp only [GoodPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hpr
        simp only [proj, Prod.mk.injEq] at hproj
        rcases hproj with ⟨rfl, rfl, rfl⟩
        have heq := hpr.2.2.2
        rw [← hpr.1] at heq
        exact hred heq
    rw [← hcard_pairs]

    apply Finset.card_bij (fun pr _ =>
      Finset.univ.filter (fun z : V => match z with
        | Sum.inl d => d ∈ bitsOf h pr.1.1.1.val
        | Sum.inr (Sum.inl i) => i ∈ X
        | Sum.inr (Sum.inr (Sum.inl j)) => j ∈ Y
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => True
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x')))) => x' ≠ pr.1
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr y')))) => y' ≠ pr.2))
    · rintro ⟨x, y⟩ hpr
      simp only [GoodPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hpr
      rcases hpr with ⟨hixy, hUx, hVy, hsum0⟩
      let C := Finset.univ.filter (fun z : V => match z with
        | Sum.inl d => d ∈ bitsOf h x.1.1.val
        | Sum.inr (Sum.inl i) => i ∈ X
        | Sum.inr (Sum.inr (Sum.inl j)) => j ∈ Y
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => True
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x')))) => x' ≠ x
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr y')))) => y' ≠ y)
      have hfitsC : (∀ e ∈ GV, e.1 ∈ C ∨ e.2 ∈ C) ∧
          (∀ i, i ∈ X ↔ vPortA i ∈ C) ∧ (∀ j, j ∈ Y ↔ vPortB j ∈ C) := by
        refine ⟨?_, fun i => by simp [C, vPortA], fun j => by simp [C, vPortB]⟩
        rintro ⟨v1, v2⟩ he
        have he' : isEdge v1 v2 := (Finset.mem_filter.mp he).2
        rcases v1 with d1 | i1 | j1 | ⟨⟩ | x1 | y1
        · cases he'
        · cases he'
        · cases he'
        · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩
        · rcases v2 with d2 | i2 | j2 | ⟨⟩ | x2 | y2
          · by_cases hx1 : x1 = x
            · subst hx1; right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'⟩
            · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩
          · by_cases hx1 : x1 = x
            · subst hx1; right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUx he'⟩
            · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩
          · cases he'
          · cases he'
          · by_cases hx1 : x1 = x
            · subst hx1; right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm he'⟩
            · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩
          · cases he'
        · rcases v2 with d2 | i2 | j2 | ⟨⟩ | x2 | y2
          · by_cases hy1 : y1 = y
            · subst hy1; right
              have hd2 : d2 ∈ bitsOf h x.1.1.val := by rw [hixy]; exact he'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd2⟩
            · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1⟩
          · cases he'
          · by_cases hy1 : y1 = y
            · subst hy1; right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hVy he'⟩
            · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1⟩
          · cases he'
          · cases he'
          · by_cases hy1 : y1 = y
            · subst hy1; right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm he'⟩
            · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hfitsC, ((hchar C hfitsC).2).mpr ⟨x, y, hixy, hUx, hVy, hsum0, ?_, ?_, ?_, ?_⟩⟩
      · intro d; exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
      · intro x'; exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
      · intro y'; exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩
    · rintro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ heq
      have h1 := Finset.ext_iff.mp heq (vSelA x1)
      have h2 := Finset.ext_iff.mp heq (vSelB y1)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, vSelA, vSelB, ne_eq, not_true_eq_false,
        false_iff, not_not] at h1 h2
      exact Prod.ext h1 h2
    · intro C hC
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
      rcases ((hchar C hC.1).2).mp hC.2 with ⟨x, y, hixy, hUx, hVy, hsum0, hZC, hxC, hyC, hpad⟩
      refine ⟨(x, y), ?_, ?_⟩
      · simp only [GoodPairs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hixy, hUx, hVy, hsum0⟩
      · ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases z with d | i | j | ⟨⟩ | x' | y'
        · exact (hZC d).symm
        · exact hC.1.2.1 i
        · exact hC.1.2.2 j
        · exact ⟨fun _ => hpad, fun _ => trivial⟩
        · exact (hxC x').symm
        · exact (hyC y').symm

  let n : ℕ := Fintype.card V
  let eqv : V ≃ Fin n := Fintype.equivFin V
  let G : Finset (Fin n × Fin n) := GV.image (fun e => (eqv e.1, eqv e.2))
  let w : Fin n → ℕ := fun z => wV (eqv.symm z)
  let D : Finset (Fin n) := DV.image eqv
  let A : Finset (Fin n) := AV.image eqv
  let p : Fin k → Fin n := fun i => eqv (vPortA i)
  let q : Fin l → Fin n := fun j => eqv (vPortB j)
  refine ⟨n, c, G, w, D, A, p, q, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hD1 : D.card = DV.card := Finset.card_image_of_injective DV eqv.injective
    have hD2 : DV.card = h := by
      have hinj : Function.Injective (vCut (k := k) (l := l) (h := h) (a := a) (b := b)) :=
        fun _ _ hd => Sum.inl.inj hd
      dsimp only [DV]
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    omega
  · intro i₁ i₂ h; exact Sum.inl.inj (Sum.inr.inj (eqv.injective h))
  · intro j₁ j₂ h; exact Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (eqv.injective h)))
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨vPortA i, by simp [AV, vPortA], rfl⟩
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨z, hz, heq⟩
      have hzeq := eqv.injective heq
      rcases Finset.mem_image.mp hz with ⟨d, _, rfl⟩
      exact Sum.inl_ne_inr hzeq
    · simp only [w, p, Equiv.symm_apply_apply]; rfl
  · intro j
    refine ⟨?_, ?_, ?_⟩
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨z, hz, heq⟩
      have hzeq := eqv.injective heq
      rw [hzeq] at hz
      exact (Finset.mem_filter.mp hz).2
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨z, hz, heq⟩
      have hzeq := eqv.injective heq
      rcases Finset.mem_image.mp hz with ⟨d, _, rfl⟩
      exact Sum.inl_ne_inr hzeq
    · simp only [w, q, Equiv.symm_apply_apply]; rfl
  · intro e he h1D h2D
    rcases Finset.mem_image.mp he with ⟨⟨v1, v2⟩, hv, rfl⟩
    have hv' : isEdge v1 v2 := (Finset.mem_filter.mp hv).2
    have hmemA : ∀ z : V, eqv z ∈ A ↔ z ∈ AV := fun z =>
      ⟨fun h => by rcases Finset.mem_image.mp h with ⟨z', hz', heq⟩; exact eqv.injective heq ▸ hz',
       fun h => Finset.mem_image_of_mem eqv h⟩
    rw [hmemA v1, hmemA v2]
    rcases v1 with d1 | i1 | j1 | ⟨⟩ | x1 | y1
    · cases hv'
    · cases hv'
    · cases hv'
    · rcases v2 with d2 | i2 | j2 | ⟨⟩ | x2 | y2
      · cases hv'
      · cases hv'
      · cases hv'
      · exact Iff.rfl
      · cases hv'
      · cases hv'
    · rcases v2 with d2 | i2 | j2 | ⟨⟩ | x2 | y2
      · exfalso; exact h2D (Finset.mem_image.mpr ⟨vCut d2, Finset.mem_image_of_mem _ (Finset.mem_univ d2), rfl⟩)
      · exact ⟨fun _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩,
               fun _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩⟩
      · cases hv'
      · cases hv'
      · exact ⟨fun _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩,
               fun _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩⟩
      · cases hv'
    · rcases v2 with d2 | i2 | j2 | ⟨⟩ | x2 | y2
      · exfalso; exact h2D (Finset.mem_image.mpr ⟨vCut d2, Finset.mem_image_of_mem _ (Finset.mem_univ d2), rfl⟩)
      · cases hv'
      · exact ⟨fun h => False.elim (Finset.mem_filter.mp h).2, fun h => False.elim (Finset.mem_filter.mp h).2⟩
      · cases hv'
      · cases hv'
      · exact ⟨fun h => False.elim (Finset.mem_filter.mp h).2, fun h => False.elim (Finset.mem_filter.mp h).2⟩
  · intro X Y
    have hXY := hmain_V X Y
    have hfits_iff : ∀ C : Finset (Fin n),
        ((∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧ (∀ i, i ∈ X ↔ p i ∈ C) ∧ (∀ j, j ∈ Y ↔ q j ∈ C)) ↔
        ((∀ e ∈ GV, e.1 ∈ C.image eqv.symm ∨ e.2 ∈ C.image eqv.symm) ∧
         (∀ i, i ∈ X ↔ vPortA i ∈ C.image eqv.symm) ∧ (∀ j, j ∈ Y ↔ vPortB j ∈ C.image eqv.symm)) := by
      intro C
      have hmem : ∀ z : V, z ∈ C.image eqv.symm ↔ eqv z ∈ C := by
        intro z; simp only [Finset.mem_image]
        exact ⟨fun ⟨a, ha, h⟩ => by rw [← h, Equiv.apply_symm_apply]; exact ha,
               fun h => ⟨eqv z, h, Equiv.symm_apply_apply eqv z⟩⟩
      constructor
      · rintro ⟨hcov, h1, h2⟩
        refine ⟨fun e he => ?_, fun i => by rw [hmem]; exact h1 i, fun j => by rw [hmem]; exact h2 j⟩
        rw [hmem e.1, hmem e.2]
        exact hcov (eqv e.1, eqv e.2) (Finset.mem_image_of_mem _ he)
      · rintro ⟨hcov, h1, h2⟩
        refine ⟨fun e he => ?_, fun i => by rw [← hmem]; exact h1 i, fun j => by rw [← hmem]; exact h2 j⟩
        rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
        rcases hcov e' he' with h | h
        · left; exact (hmem e'.1).mp h
        · right; exact (hmem e'.2).mp h
    have hsum_eq : ∀ C : Finset (Fin n), C.sum w = (C.image eqv.symm).sum wV := by
      intro C
      rw [Finset.sum_image (fun a _ b _ h => eqv.symm.injective h)]
    refine ⟨fun C hC => ?_, ?_⟩
    · rw [hsum_eq C]
      exact hXY.1 (C.image eqv.symm) ((hfits_iff C).mp hC)
    · rw [hXY.2]
      apply Finset.card_bij (fun CV _ => CV.image eqv)
      · intro CV hCV
        have hCV' := (Finset.mem_filter.mp hCV).2
        have himg : (CV.image eqv).image eqv.symm = CV := by
          ext z
          constructor
          · intro hz
            rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
            rcases Finset.mem_image.mp ha with ⟨b, hb, rfl⟩
            simpa only [Equiv.symm_apply_apply] using hb
          · intro hz
            exact Finset.mem_image.mpr ⟨eqv z, Finset.mem_image_of_mem eqv hz, eqv.symm_apply_apply z⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hfits_iff _).mpr (by rw [himg]; exact hCV'.1), by rw [hsum_eq, himg]; exact hCV'.2⟩
      · intro C₁ _ C₂ _ heq
        ext z
        have hm := Finset.ext_iff.mp heq (eqv z)
        constructor
        · intro hz
          rcases Finset.mem_image.mp (hm.mp (Finset.mem_image_of_mem eqv hz)) with ⟨b, hb, hbe⟩
          exact eqv.injective hbe ▸ hb
        · intro hz
          rcases Finset.mem_image.mp (hm.mpr (Finset.mem_image_of_mem eqv hz)) with ⟨b, hb, hbe⟩
          exact eqv.injective hbe ▸ hb
      · intro C hC
        have hC' := (Finset.mem_filter.mp hC).2
        refine ⟨C.image eqv.symm, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hfits_iff C).mp hC'.1, by rw [← hsum_eq C]; exact hC'.2⟩
        · ext z
          constructor
          · intro hz
            rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
            rcases Finset.mem_image.mp ha with ⟨b, hb, rfl⟩
            simpa only [Equiv.apply_symm_apply] using hb
          · intro hz
            exact Finset.mem_image.mpr ⟨eqv.symm z, Finset.mem_image_of_mem eqv.symm hz, eqv.apply_symm_apply z⟩

end PEqualNP.Outside.L_lib_1583

theorem PEqualNP.Outside.L_lib_1583 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k l h : Nat) (u : Fin k → Nat) (v : Fin l → Nat)
  (F N : Finset (Fin k) → Finset (Fin l) → Nat), (∀ X Y, 0 < N X Y) →
let red := fun (X : Finset (Fin k)) (Y : Finset (Fin l)) =>
  (F X Y : Int) - ((X.sum u : Nat) : Int) - ((Y.sum v : Nat) : Int)
let host := fun (clean : Bool) =>
  ∃ (n c : Nat) (G : Finset (Fin n × Fin n)) (w : Fin n → Nat) (D A I O : Finset (Fin n))
    (p : Fin k → Fin n) (q : Fin l → Fin n),
    D.card ≤ h ∧ Function.Injective p ∧ Function.Injective q ∧
    (∀ i, p i ∈ A ∧ p i ∉ D ∧ w (p i) = u i) ∧
    (∀ j, q j ∉ A ∧ q j ∉ D ∧ w (q j) = v j) ∧
    (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ A ↔ e.2 ∈ A)) ∧
    (clean = true → I = ∅ ∧ O = ∅) ∧
    ∀ X Y,
      let fits := fun (C : Finset (Fin n)) => I ⊆ C ∧ Disjoint C O ∧
        (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧
        (∀ i, i ∈ X ↔ p i ∈ C) ∧ (∀ j, j ∈ Y ↔ q j ∈ C)
      (∀ C, fits C → c + F X Y ≤ C.sum w) ∧
      N X Y = (Finset.univ.filter (fun C => fits C ∧ C.sum w = c + F X Y)).card
let offers := ∃ (a : Fin (2 ^ h) → Finset (Fin k) → Int × Nat)
  (b : Fin (2 ^ h) → Finset (Fin l) → Int × Nat),
  ∀ X Y,
    (∀ i, ∀ U ∈ X.powerset, ∀ V ∈ Y.powerset,
      0 < (a i U).2 → 0 < (b i V).2 → red X Y ≤ (a i U).1 + (b i V).1) ∧
    N X Y = ∑ i, ∑ U ∈ X.powerset, ∑ V ∈ Y.powerset,
      if (a i U).1 + (b i V).1 = red X Y then (a i U).2 * (b i V).2 else 0
(host false ↔ offers) ∧ (offers → host true)) := by
  intro k l h u v F N hNpos
  dsimp only
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨n, c, G, w, D, A, I, O, p, q, hD, hp_inj, hq_inj, hp, hq, hcut, _, hXY⟩
    have hcnt' : ∀ X Y, N X Y = (Finset.univ.filter (fun C : Finset (Fin n) =>
        (I ⊆ C ∧ Disjoint C O ∧ (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧
          (∀ i, i ∈ X ↔ p i ∈ C) ∧ (∀ j, j ∈ Y ↔ q j ∈ C)) ∧ C.sum w = c + F X Y)).card := by
      intro X Y
      rw [(hXY X Y).2]
      congr 1; ext C; simp
    rcases PEqualNP.Outside.L_lib_1583.host_to_offers k l h u v F N hNpos n c G w D A I O p q
        hD hp_inj hq_inj hp hq hcut (fun X Y => (hXY X Y).1) hcnt' with ⟨a, b, hoff⟩
    refine ⟨a, b, fun X Y => ⟨(hoff X Y).1, ?_⟩⟩
    rw [(hoff X Y).2]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro U _
    apply Finset.sum_congr rfl; intro W _
    by_cases heq : (a i U).1 + (b i W).1 = (F X Y : ℤ) - ((X.sum u : ℕ) : ℤ) - ((Y.sum v : ℕ) : ℤ) <;>
      simp [heq]
  · rintro ⟨a, b, hoff⟩
    have hoff' : ∀ X Y,
        let red := (F X Y : ℤ) - ((X.sum u : ℕ) : ℤ) - ((Y.sum v : ℕ) : ℤ)
        (∀ i, ∀ U ∈ X.powerset, ∀ V ∈ Y.powerset,
          0 < (a i U).2 → 0 < (b i V).2 → red ≤ (a i U).1 + (b i V).1) ∧
        N X Y = ∑ i, ∑ U ∈ X.powerset, ∑ V ∈ Y.powerset,
          if (a i U).1 + (b i V).1 = red then (a i U).2 * (b i V).2 else 0 := by
      intro X Y
      refine ⟨(hoff X Y).1, ?_⟩
      rw [(hoff X Y).2]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro U _
      apply Finset.sum_congr rfl; intro W _
      by_cases heq : (a i U).1 + (b i W).1 = (F X Y : ℤ) - ((X.sum u : ℕ) : ℤ) - ((Y.sum v : ℕ) : ℤ) <;>
        simp [heq]
    rcases PEqualNP.Outside.L_lib_1583.offers_to_host_true k l h u v F N hNpos a b hoff' with
      ⟨n, c, G, w, D, A, p, q, hD, hp_inj, hq_inj, hp, hq, hcut, hXY⟩
    refine ⟨n, c, G, w, D, A, ∅, ∅, p, q, hD, hp_inj, hq_inj, hp, hq, hcut, fun h => Bool.noConfusion h, ?_⟩
    intro X Y
    refine ⟨fun C hC => (hXY X Y).1 C hC.2.2, ?_⟩
    rw [(hXY X Y).2]
    congr 1; ext C; simp
  · rintro ⟨a, b, hoff⟩
    have hoff' : ∀ X Y,
        let red := (F X Y : ℤ) - ((X.sum u : ℕ) : ℤ) - ((Y.sum v : ℕ) : ℤ)
        (∀ i, ∀ U ∈ X.powerset, ∀ V ∈ Y.powerset,
          0 < (a i U).2 → 0 < (b i V).2 → red ≤ (a i U).1 + (b i V).1) ∧
        N X Y = ∑ i, ∑ U ∈ X.powerset, ∑ V ∈ Y.powerset,
          if (a i U).1 + (b i V).1 = red then (a i U).2 * (b i V).2 else 0 := by
      intro X Y
      refine ⟨(hoff X Y).1, ?_⟩
      rw [(hoff X Y).2]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro U _
      apply Finset.sum_congr rfl; intro W _
      by_cases heq : (a i U).1 + (b i W).1 = (F X Y : ℤ) - ((X.sum u : ℕ) : ℤ) - ((Y.sum v : ℕ) : ℤ) <;>
        simp [heq]
    rcases PEqualNP.Outside.L_lib_1583.offers_to_host_true k l h u v F N hNpos a b hoff' with
      ⟨n, c, G, w, D, A, p, q, hD, hp_inj, hq_inj, hp, hq, hcut, hXY⟩
    refine ⟨n, c, G, w, D, A, ∅, ∅, p, q, hD, hp_inj, hq_inj, hp, hq, hcut, fun _ => ⟨rfl, rfl⟩, ?_⟩
    intro X Y
    refine ⟨fun C hC => (hXY X Y).1 C hC.2.2, ?_⟩
    rw [(hXY X Y).2]
    congr 1; ext C; simp
