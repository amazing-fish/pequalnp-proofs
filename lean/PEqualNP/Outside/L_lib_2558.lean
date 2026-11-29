import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2558

def step3 (a b : Fin 3) : ℤ :=
  if (a.val + 1) % 3 = b.val then 1 else -1

private lemma step3_antisymm {a b : Fin 3} (hne : a ≠ b) : step3 a b + step3 b a = 0 := by
  fin_cases a <;> fin_cases b <;> simp_all [step3]

private lemma step3_mod3 {a b : Fin 3} (hne : a ≠ b) :
    ((a.val : ℤ) + step3 a b) % 3 = (b.val : ℤ) := by
  fin_cases a <;> fin_cases b <;> simp_all [step3]

private def trin : ℕ → ℤ → ℕ
  | 0, r => if r = 0 then 1 else 0
  | h + 1, r => trin h (r - 1) + trin h r + trin h (r + 1)

private lemma trin_neg (h : ℕ) : ∀ r : ℤ, trin h (-r) = trin h r := by
  induction h with
  | zero => intro r; simp [trin]
  | succ h ih =>
    intro r
    dsimp only [trin]
    have h1 : -r - 1 = -(r + 1) := by omega
    have h2 : -r + 1 = -(r - 1) := by omega
    rw [h1, h2, ih (r + 1), ih r, ih (r - 1)]
    omega

private lemma trin_eq_zero_of_gt (h : ℕ) : ∀ r : ℤ, (h : ℤ) < |r| → trin h r = 0 := by
  induction h with
  | zero =>
    intro r hr; dsimp only [trin]; rw [if_neg]; intro h0; subst h0; simp at hr
  | succ h ih =>
    intro r hr; dsimp only [trin]
    have h1 : (h : ℤ) < |r - 1| := by
      rcases le_or_gt 0 r with h0 | h0
      · rw [abs_of_nonneg h0] at hr; rw [abs_of_nonneg (by omega)]; omega
      · rw [abs_of_neg h0] at hr; rw [abs_of_neg (by omega)]; omega
    have h2 : (h : ℤ) < |r| := by omega
    have h3 : (h : ℤ) < |r + 1| := by
      rcases le_or_gt 0 r with h0 | h0
      · rw [abs_of_nonneg h0] at hr; rw [abs_of_nonneg (by omega)]; omega
      · rw [abs_of_neg h0] at hr; rw [abs_of_neg (by omega)]; omega
    rw [ih _ h1, ih _ h2, ih _ h3]

private lemma trin_antitone (h : ℕ) : ∀ r : ℤ, 0 ≤ r → trin h (r + 1) ≤ trin h r := by
  induction h with
  | zero =>
    intro r hr; dsimp only [trin]; split_ifs <;> omega
  | succ h ih =>
    intro r hr; dsimp only [trin]
    have hstep1 : r + 1 - 1 = r := by omega
    rw [hstep1]
    have hle : trin h (r + 1 + 1) ≤ trin h (r - 1) := by
      rcases eq_or_lt_of_le hr with rfl | hpos
      · have hneg : trin h (0 - 1) = trin h 1 := by simpa using trin_neg h 1
        rw [hneg]; exact ih 1 (by omega)
      · have h1 := ih (r - 1) (by omega)
        have h2 := ih r (by omega)
        have h3 := ih (r + 1) (by omega)
        have ha : r - 1 + 1 = r := by omega
        rw [ha] at h1; omega
    omega

private lemma trin_antitone_le (h : ℕ) {r1 r2 : ℤ} (h1 : 0 ≤ r1) (hle : r1 ≤ r2) :
    trin h r2 ≤ trin h r1 := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ r2 - r1 by omega)
  have hr2 : r2 = r1 + k := by omega
  rw [hr2]; clear hk hr2 hle r2
  induction k with
  | zero => simp
  | succ k ih =>
    have : r1 + ((k + 1 : ℕ) : ℤ) = (r1 + k) + 1 := by push_cast; omega
    rw [this]; exact le_trans (trin_antitone h (r1 + k) (by omega)) ih

private lemma trin_pos_of_le (h : ℕ) : ∀ r : ℤ, |r| ≤ h → 0 < trin h r := by
  induction h with
  | zero =>
    intro r hr; rw [Nat.cast_zero, abs_le] at hr
    have : r = 0 := by omega
    subst this; simp [trin]
  | succ h ih =>
    intro r hr; dsimp only [trin]
    rcases lt_trichotomy r 0 with hneg | rfl | hpos
    · have hle : |r + 1| ≤ h := by
        rw [abs_of_neg hneg] at hr
        rw [abs_of_nonpos (show r + 1 ≤ 0 by omega)]; omega
      have := ih (r + 1) hle; omega
    · have := ih 0 (by simp); omega
    · have hle : |r - 1| ≤ h := by
        rw [abs_of_pos hpos] at hr
        rw [abs_of_nonneg (show 0 ≤ r - 1 by omega)]; omega
      have := ih (r - 1) hle; omega

private lemma trin_eq_card_walks (h : ℕ) : ∀ r : ℤ,
    trin h r = (Finset.univ.filter (fun v : Fin h → Fin 3 =>
      (∑ i : Fin h, (((v i).val : ℤ) - 1)) = r)).card := by
  induction h with
  | zero =>
    intro r; dsimp only [trin]
    by_cases hr : r = 0
    · subst hr; simp
    · rw [if_neg hr]; symm; apply Finset.card_eq_zero.mpr; rw [Finset.filter_eq_empty_iff]
      intro v _; simp [Ne.symm hr]
  | succ h ih =>
    intro r; dsimp only [trin]
    rw [ih (r - 1), ih r, ih (r + 1)]
    let S (c : Fin 3) := Finset.univ.filter (fun v : Fin (h + 1) → Fin 3 =>
      (∑ i : Fin (h + 1), (((v i).val : ℤ) - 1)) = r ∧ v ⟨h, Nat.lt_succ_self h⟩ = c)
    have hunion : Finset.univ.filter (fun v : Fin (h + 1) → Fin 3 =>
        (∑ i : Fin (h + 1), (((v i).val : ℤ) - 1)) = r) = S 0 ∪ S 1 ∪ S 2 := by
      ext v; simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hv
        have hc : v ⟨h, Nat.lt_succ_self h⟩ = 0 ∨ v ⟨h, Nat.lt_succ_self h⟩ = 1 ∨ v ⟨h, Nat.lt_succ_self h⟩ = 2 := by
          generalize v ⟨h, Nat.lt_succ_self h⟩ = x; fin_cases x <;> simp
        rcases hc with h0 | h1 | h2
        · exact Or.inl (Or.inl ⟨hv, h0⟩)
        · exact Or.inl (Or.inr ⟨hv, h1⟩)
        · exact Or.inr ⟨hv, h2⟩
      · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
    have hd01 : Disjoint (S 0) (S 1) := by
      rw [Finset.disjoint_left]; intro v h0 h1; rw [Finset.mem_filter] at h0 h1
      have := h0.2.2.symm.trans h1.2.2; exact absurd this (by decide)
    have hd012 : Disjoint (S 0 ∪ S 1) (S 2) := by
      rw [Finset.disjoint_left]; intro v h01 h2; rw [Finset.mem_union] at h01; rw [Finset.mem_filter] at h2
      rcases h01 with h0 | h1
      · rw [Finset.mem_filter] at h0; have := h0.2.2.symm.trans h2.2.2; exact absurd this (by decide)
      · rw [Finset.mem_filter] at h1; have := h1.2.2.symm.trans h2.2.2; exact absurd this (by decide)
    have hcard_c : ∀ c : Fin 3, (S c).card =
        (Finset.univ.filter (fun w : Fin h → Fin 3 =>
          (∑ i : Fin h, (((w i).val : ℤ) - 1)) = r - ((c.val : ℤ) - 1))).card := by
      intro c
      apply Finset.card_bij (fun v _ => fun i : Fin h => v i.castSucc)
      · intro v hv; rw [Finset.mem_filter] at hv ⊢; refine ⟨Finset.mem_univ _, ?_⟩
        have hsp := Fin.sum_univ_castSucc (fun i : Fin (h + 1) => ((v i).val : ℤ) - 1)
        have hlast : Fin.last h = ⟨h, Nat.lt_succ_self h⟩ := rfl
        rw [hlast, hv.2.2] at hsp; rw [hv.2.1] at hsp; linarith
      · intro v1 hv1 v2 hv2 heq
        rw [Finset.mem_filter] at hv1 hv2
        funext i
        by_cases hi : i.val < h
        · have : i = (⟨i.val, hi⟩ : Fin h).castSucc := Fin.ext rfl
          rw [this]; exact congrFun heq ⟨i.val, hi⟩
        · have heqi : i = ⟨h, Nat.lt_succ_self h⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
          rw [heqi, hv1.2.2, hv2.2.2]
      · intro w hw; rw [Finset.mem_filter] at hw
        let v : Fin (h + 1) → Fin 3 := fun i => if hi : i.val < h then w ⟨i.val, hi⟩ else c
        refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · have hsp := Fin.sum_univ_castSucc (fun i : Fin (h + 1) => ((v i).val : ℤ) - 1)
          have h1 : (∑ i : Fin h, (((v i.castSucc).val : ℤ) - 1)) = ∑ i : Fin h, (((w i).val : ℤ) - 1) := by
            apply Finset.sum_congr rfl; intro i _; dsimp only [v]
            rw [dif_pos (show i.castSucc.val < h from i.isLt)]; rfl
          have h2 : v (Fin.last h) = c := by dsimp only [v]; rw [dif_neg (by simp)]
          rw [hsp, h1, h2, hw.2]; omega
        · dsimp only [v]; rw [dif_neg (by simp)]
        · funext i; dsimp only [v]; rw [dif_pos (show i.castSucc.val < h from i.isLt)]; rfl
    rw [hunion, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01,
        hcard_c 0, hcard_c 1, hcard_c 2]
    have h0 : r - (((0 : Fin 3).val : ℤ) - 1) = r + 1 := by simp
    have h1 : r - (((1 : Fin 3).val : ℤ) - 1) = r := by simp
    have h2 : r - (((2 : Fin 3).val : ℤ) - 1) = r - 1 := by simp
    rw [h0, h1, h2]; omega

private def walkStep (ab : Fin 3 × Fin 3) (u : Fin 3) : Fin 3 × Fin 3 :=
  if u = 0 then (ab.1 + 2, ab.2 + 2)
  else if u = 1 then (ab.2, ab.1)
  else (ab.1 + 1, ab.2 + 1)

private def isLadder (h : ℕ) (L : Fin 2 → Fin (h + 1) → Fin 3) : Prop :=
  L 0 0 = 1 ∧ L 1 0 = 0 ∧
  L 0 ⟨h, Nat.lt_succ_self h⟩ = 0 ∧ L 1 ⟨h, Nat.lt_succ_self h⟩ = 1 ∧
  (∀ y : Fin (h + 1), L 0 y ≠ L 1 y) ∧
  (∀ y : Fin h, L 0 ⟨y.val, by omega⟩ ≠ L 0 ⟨y.val + 1, by omega⟩ ∧
    L 1 ⟨y.val, by omega⟩ ≠ L 1 ⟨y.val + 1, by omega⟩)

private def ladderDisp (h : ℕ) (L : Fin 2 → Fin (h + 1) → Fin 3) : ℤ :=
  ∑ j ∈ Finset.range h, step3 (L 1 (Fin.ofNat (h + 1) j)) (L 1 (Fin.ofNat (h + 1) (j + 1)))

private def walkState {h : ℕ} (v : Fin h → Fin 3) : (j : ℕ) → j ≤ h → Fin 3 × Fin 3
  | 0, _ => (1, 0)
  | j + 1, hj => walkStep (walkState v j (by omega)) (v ⟨j, by omega⟩)

private lemma walkStep_props (a b u : Fin 3) (hne : a ≠ b) :
    let p := walkStep (a, b) u
    p.1 ≠ p.2 ∧ a ≠ p.1 ∧ b ≠ p.2 ∧
    2 * step3 b p.2 = 2 * ((u.val : ℤ) - 1) + (step3 p.1 p.2 - step3 a b) ∧
    step3 p.1 p.2 = (if ((u.val : ℤ) - 1 - 1) % 2 = 0 then step3 a b else -step3 a b) := by
  fin_cases a <;> fin_cases b <;> fin_cases u <;> simp_all [walkStep, step3]

private lemma walkStep_unique (a b a' b' : Fin 3) (hne : a ≠ b) (hne' : a' ≠ b')
    (ha : a ≠ a') (hb : b ≠ b') :
    ∃! u : Fin 3, walkStep (a, b) u = (a', b') := by
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;> simp_all [walkStep, ExistsUnique] <;> decide

private lemma walkState_invariants {h : ℕ} (v : Fin h → Fin 3) :
    ∀ (j : ℕ) (hj : j ≤ h),
      let st := walkState v j hj
      let disp : ℤ := ∑ i : Fin j,
        step3 (walkState v i.val (by omega)).2 (walkState v (i.val + 1) (by omega)).2
      let V : ℤ := ∑ i : Fin j, (((v ⟨i.val, by omega⟩).val : ℤ) - 1)
      st.1 ≠ st.2 ∧
      2 * disp = 2 * V + (step3 st.1 st.2 + 1) ∧
      step3 st.1 st.2 = (if (V - (j : ℤ)) % 2 = 0 then -1 else 1) ∧
      (st.2.val : ℤ) = disp % 3 := by
  intro j
  induction j with
  | zero =>
    intro hj; dsimp only [walkState]; simp [step3]
  | succ j ih =>
    intro hj
    obtain ⟨hne, hdisp, hs, hmod⟩ := ih (by omega)
    set st := walkState v j (by omega)
    set u := v ⟨j, by omega⟩
    obtain ⟨hne', ha', hb', hstep_disp, hstep_s⟩ := walkStep_props st.1 st.2 u hne
    have hst_succ : walkState v (j + 1) hj = walkStep st u := rfl
    have hV_succ : (∑ i : Fin (j + 1), (((v ⟨i.val, by omega⟩).val : ℤ) - 1)) =
        (∑ i : Fin j, (((v ⟨i.val, by omega⟩).val : ℤ) - 1)) + ((u.val : ℤ) - 1) := by
      have hsp := Fin.sum_univ_castSucc (fun i : Fin (j + 1) => ((v ⟨i.val, by omega⟩).val : ℤ) - 1)
      exact hsp
    have hdisp_succ : (∑ i : Fin (j + 1),
        step3 (walkState v i.val (by omega)).2 (walkState v (i.val + 1) (by omega)).2) =
        (∑ i : Fin j, step3 (walkState v i.val (by omega)).2 (walkState v (i.val + 1) (by omega)).2) +
        step3 st.2 (walkStep st u).2 := by
      exact Fin.sum_univ_castSucc (fun i : Fin (j + 1) =>
        step3 (walkState v i.val (by omega)).2 (walkState v (i.val + 1) (by omega)).2)
    refine ⟨hne', ?_, ?_, ?_⟩
    · rw [hst_succ, hdisp_succ, hV_succ]; linarith
    · rw [hst_succ, hV_succ, hstep_s, hs]
      have hu : ((u.val : ℤ) - 1) = -1 ∨ ((u.val : ℤ) - 1) = 0 ∨ ((u.val : ℤ) - 1) = 1 := by
        have := u.isLt; omega
      rcases hu with h0 | h0 | h0 <;> (rw [h0]; push_cast; split_ifs <;> omega)
    · rw [hst_succ, hdisp_succ]
      have hm1 := step3_mod3 hb'
      rw [show (st.1, st.2) = st from Prod.mk.eta] at hm1
      rw [← hm1, hmod, Int.emod_add_emod]

open Classical in
private lemma ladder_count_eq_trin (h : ℕ) (k : ℤ) :
    (Finset.univ.filter (fun L : Fin 2 → Fin (h + 1) → Fin 3 =>
      isLadder h L ∧ ladderDisp h L = 1 + 3 * k)).card =
    if (3 * k - (h : ℤ)) % 2 ≠ 0 then trin h (3 * k) else 0 := by
  by_cases hpar : (3 * k - (h : ℤ)) % 2 ≠ 0
  · rw [if_pos hpar, trin_eq_card_walks h (3 * k)]
    symm
    let toL (v : Fin h → Fin 3) : Fin 2 → Fin (h + 1) → Fin 3 :=
      fun x y => if x = 0 then (walkState v y.val (Nat.le_of_lt_succ y.isLt)).1
                 else (walkState v y.val (Nat.le_of_lt_succ y.isLt)).2
    apply Finset.card_bij (fun v _ => toL v)
    · intro v hv; rw [Finset.mem_filter] at hv ⊢; refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · obtain ⟨hne_h, hdisp_h, hs_h, hmod_h⟩ := walkState_invariants v h (le_refl h)
        have hVeq : (∑ i : Fin h, (((v ⟨i.val, by omega⟩).val : ℤ) - 1)) = 3 * k := by
          convert hv.2 using 1
        rw [hVeq] at hdisp_h hs_h
        have hs1 : step3 (walkState v h (le_refl h)).1 (walkState v h (le_refl h)).2 = 1 := by
          rw [hs_h, if_neg hpar]
        have hdisp_eq : (∑ i : Fin h,
            step3 (walkState v i.val (by omega)).2 (walkState v (i.val + 1) (by omega)).2) = 1 + 3 * k := by omega
        have hst2_eq : (walkState v h (le_refl h)).2 = 1 := by
          apply Fin.ext; have : ((walkState v h (le_refl h)).2.val : ℤ) = 1 := by rw [hmod_h, hdisp_eq]; omega
          omega
        have hst1_eq : (walkState v h (le_refl h)).1 = 0 := by
          have hstep : step3 (walkState v h (le_refl h)).1 1 = 1 := by rw [← hst2_eq]; exact hs1
          generalize (walkState v h (le_refl h)).1 = a at hstep
          fin_cases a <;> simp [step3] at hstep ⊢
        refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
        · dsimp only [toL]; rw [if_pos rfl]; exact hst1_eq
        · dsimp only [toL]; rw [if_neg (by decide)]; exact hst2_eq
        · intro y; dsimp only [toL]; rw [if_pos rfl, if_neg (by decide)]
          exact (walkState_invariants v y.val (Nat.le_of_lt_succ y.isLt)).1
        · intro y; simp only [toL, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
          have hne_y := (walkState_invariants v y.val (by omega)).1
          obtain ⟨_, ha, hb, _, _⟩ := walkStep_props _ _ (v y) hne_y
          exact ⟨ha, hb⟩
      · obtain ⟨_, hdisp_h, hs_h, _⟩ := walkState_invariants v h (le_refl h)
        have hVeq : (∑ i : Fin h, (((v ⟨i.val, by omega⟩).val : ℤ) - 1)) = 3 * k := by convert hv.2 using 1
        rw [hVeq] at hdisp_h hs_h
        have hs1 : step3 (walkState v h (le_refl h)).1 (walkState v h (le_refl h)).2 = 1 := by rw [hs_h, if_neg hpar]
        have hdisp_eq : (∑ i : Fin h,
            step3 (walkState v i.val (by omega)).2 (walkState v (i.val + 1) (by omega)).2) = 1 + 3 * k := by omega
        rw [← hdisp_eq]; dsimp only [ladderDisp, toL]
        rw [← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl; intro j _
        simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
        have h1 : (Fin.ofNat (h + 1) j.val).val = j.val := Nat.mod_eq_of_lt (by omega)
        have h2 : (Fin.ofNat (h + 1) (j.val + 1)).val = j.val + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [h1, h2]
    · intro v1 _ v2 _ heq
      have hst : ∀ (j : ℕ) (hj : j ≤ h), walkState v1 j hj = walkState v2 j hj := by
        intro j hj
        have h0 := congrFun (congrFun heq 0) ⟨j, by omega⟩
        have h1 := congrFun (congrFun heq 1) ⟨j, by omega⟩
        dsimp only [toL] at h0 h1; rw [if_pos rfl] at h0; rw [if_neg (by decide)] at h1
        exact Prod.ext h0 h1
      funext j
      have hne := (walkState_invariants v1 j.val (by omega)).1
      have hstep : walkStep (walkState v1 j.val (by omega)) (v1 j) =
                   walkStep (walkState v1 j.val (by omega)) (v2 j) := by
        have := hst (j.val + 1) j.isLt
        dsimp only [walkState] at this; rw [hst j.val (by omega)] at this ⊢; exact this
      obtain ⟨_, ha, hb, _, _⟩ := walkStep_props _ _ (v1 j) hne
      obtain ⟨hne', _, _, _, _⟩ := walkStep_props _ _ (v1 j) hne
      obtain ⟨u, _, huniq⟩ := walkStep_unique _ _ _ _ hne hne' ha hb
      exact (huniq (v1 j) rfl).trans (huniq (v2 j) hstep.symm).symm
    · intro L hL; rw [Finset.mem_filter] at hL
      rcases hL.2 with ⟨⟨h00, h10, h0h, h1h, hrow, hcol⟩, hdisp⟩
      let v : Fin h → Fin 3 := fun j =>
        Classical.choose (walkStep_unique (L 0 ⟨j.val, by omega⟩) (L 1 ⟨j.val, by omega⟩)
          (L 0 ⟨j.val + 1, by omega⟩) (L 1 ⟨j.val + 1, by omega⟩)
          (hrow _) (hrow _) (hcol j).1 (hcol j).2)
      have hv_spec : ∀ j : Fin h, walkStep (L 0 ⟨j.val, by omega⟩, L 1 ⟨j.val, by omega⟩) (v j) =
          (L 0 ⟨j.val + 1, by omega⟩, L 1 ⟨j.val + 1, by omega⟩) := fun j =>
        (Classical.choose_spec (walkStep_unique (L 0 ⟨j.val, by omega⟩) (L 1 ⟨j.val, by omega⟩)
          (L 0 ⟨j.val + 1, by omega⟩) (L 1 ⟨j.val + 1, by omega⟩)
          (hrow _) (hrow _) (hcol j).1 (hcol j).2)).1
      have hst_eq : ∀ (j : ℕ) (hj : j ≤ h), walkState v j hj = (L 0 ⟨j, by omega⟩, L 1 ⟨j, by omega⟩) := by
        intro j; induction j with
        | zero => intro _; dsimp only [walkState]; exact Prod.ext h00.symm h10.symm
        | succ j ih =>
          intro hj; dsimp only [walkState]; rw [ih (by omega)]; exact hv_spec ⟨j, by omega⟩
      have htoL : toL v = L := by
        funext x y; dsimp only [toL]; rw [hst_eq y.val (Nat.le_of_lt_succ y.isLt)]
        fin_cases x <;> simp
      refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, htoL⟩
      obtain ⟨_, hdisp_h, _, _⟩ := walkState_invariants v h (le_refl h)
      have hst_h := hst_eq h (le_refl h)
      rw [hst_h, h0h, h1h] at hdisp_h
      have hstep01 : step3 0 1 = 1 := by decide
      rw [hstep01] at hdisp_h
      have hdisp_eq : (∑ i : Fin h,
          step3 (walkState v i.val (by omega)).2 (walkState v (i.val + 1) (by omega)).2) = 1 + 3 * k := by
        rw [← hdisp]; dsimp only [ladderDisp]; rw [← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl; intro j _
        rw [hst_eq j.val (by omega), hst_eq (j.val + 1) (by omega)]
        have h1 : Fin.ofNat (h + 1) j.val = ⟨j.val, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
        have h2 : Fin.ofNat (h + 1) (j.val + 1) = ⟨j.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [h1, h2]
      rw [hdisp_eq] at hdisp_h
      have : (∑ i : Fin h, (((v ⟨i.val, by omega⟩).val : ℤ) - 1)) = ∑ i : Fin h, (((v i).val : ℤ) - 1) := rfl
      omega
  · rw [if_neg hpar]; apply Finset.card_eq_zero.mpr; rw [Finset.filter_eq_empty_iff]
    intro L _ hL; rcases hL with ⟨⟨h00, h10, h0h, h1h, hrow, hcol⟩, hdisp⟩
    let v : Fin h → Fin 3 := fun j =>
      Classical.choose (walkStep_unique (L 0 ⟨j.val, by omega⟩) (L 1 ⟨j.val, by omega⟩)
        (L 0 ⟨j.val + 1, by omega⟩) (L 1 ⟨j.val + 1, by omega⟩)
        (hrow _) (hrow _) (hcol j).1 (hcol j).2)
    have hv_spec : ∀ j : Fin h, walkStep (L 0 ⟨j.val, by omega⟩, L 1 ⟨j.val, by omega⟩) (v j) =
        (L 0 ⟨j.val + 1, by omega⟩, L 1 ⟨j.val + 1, by omega⟩) := fun j =>
      (Classical.choose_spec (walkStep_unique (L 0 ⟨j.val, by omega⟩) (L 1 ⟨j.val, by omega⟩)
        (L 0 ⟨j.val + 1, by omega⟩) (L 1 ⟨j.val + 1, by omega⟩)
        (hrow _) (hrow _) (hcol j).1 (hcol j).2)).1
    have hst_eq : ∀ (j : ℕ) (hj : j ≤ h), walkState v j hj = (L 0 ⟨j, by omega⟩, L 1 ⟨j, by omega⟩) := by
      intro j; induction j with
      | zero => intro _; dsimp only [walkState]; exact Prod.ext h00.symm h10.symm
      | succ j ih =>
        intro hj; dsimp only [walkState]; rw [ih (by omega)]; exact hv_spec ⟨j, by omega⟩
    obtain ⟨_, hdisp_h, hs_h, _⟩ := walkState_invariants v h (le_refl h)
    have hst_h := hst_eq h (le_refl h)
    rw [hst_h, h0h, h1h] at hdisp_h hs_h
    have hstep01 : step3 0 1 = 1 := by decide
    rw [hstep01] at hdisp_h hs_h
    have hdisp_eq : (∑ i : Fin h,
        step3 (walkState v i.val (by omega)).2 (walkState v (i.val + 1) (by omega)).2) = 1 + 3 * k := by
      rw [← hdisp]; dsimp only [ladderDisp]; rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl; intro j _
      rw [hst_eq j.val (by omega), hst_eq (j.val + 1) (by omega)]
      have h1 : Fin.ofNat (h + 1) j.val = ⟨j.val, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
      have h2 : Fin.ofNat (h + 1) (j.val + 1) = ⟨j.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [h1, h2]
    rw [hdisp_eq] at hdisp_h
    have hV : (∑ i : Fin h, (((v ⟨i.val, by omega⟩).val : ℤ) - 1)) = 3 * k := by omega
    rw [hV] at hs_h; push_neg at hpar; rw [if_pos hpar] at hs_h; omega

private lemma ladderDisp_props (h : ℕ) {L : Fin 2 → Fin (h + 1) → Fin 3} (hL : isLadder h L) :
    ∃ k : ℤ, ladderDisp h L = 1 + 3 * k ∧ (3 * k - (h : ℤ)) % 2 ≠ 0 ∧ |3 * k| ≤ h := by
  classical
  rcases hL with ⟨h00, h10, h0h, h1h, hrow, hcol⟩
  let v : Fin h → Fin 3 := fun j =>
    Classical.choose (walkStep_unique (L 0 ⟨j.val, by omega⟩) (L 1 ⟨j.val, by omega⟩)
      (L 0 ⟨j.val + 1, by omega⟩) (L 1 ⟨j.val + 1, by omega⟩)
      (hrow _) (hrow _) (hcol j).1 (hcol j).2)
  have hv_spec : ∀ j : Fin h, walkStep (L 0 ⟨j.val, by omega⟩, L 1 ⟨j.val, by omega⟩) (v j) =
      (L 0 ⟨j.val + 1, by omega⟩, L 1 ⟨j.val + 1, by omega⟩) := fun j =>
    (Classical.choose_spec (walkStep_unique (L 0 ⟨j.val, by omega⟩) (L 1 ⟨j.val, by omega⟩)
      (L 0 ⟨j.val + 1, by omega⟩) (L 1 ⟨j.val + 1, by omega⟩)
      (hrow _) (hrow _) (hcol j).1 (hcol j).2)).1
  have hst_eq : ∀ (j : ℕ) (hj : j ≤ h), walkState v j hj = (L 0 ⟨j, by omega⟩, L 1 ⟨j, by omega⟩) := by
    intro j; induction j with
    | zero => intro _; dsimp only [walkState]; exact Prod.ext h00.symm h10.symm
    | succ j ih =>
      intro hj; dsimp only [walkState]; rw [ih (by omega)]; exact hv_spec ⟨j, by omega⟩
  obtain ⟨_, hdisp_h, hs_h, hmod_h⟩ := walkState_invariants v h (le_refl h)
  rw [hst_eq h (le_refl h), h0h, h1h] at hdisp_h hs_h hmod_h
  have hstep01 : step3 0 1 = 1 := by decide
  rw [hstep01] at hdisp_h hs_h
  have hdisp_eq : ladderDisp h L = ∑ i : Fin h,
      step3 (walkState v i.val (by omega)).2 (walkState v (i.val + 1) (by omega)).2 := by
    dsimp only [ladderDisp]; rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl; intro j _
    rw [hst_eq j.val (by omega), hst_eq (j.val + 1) (by omega)]
    have h1 : Fin.ofNat (h + 1) j.val = ⟨j.val, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
    have h2 : Fin.ofNat (h + 1) (j.val + 1) = ⟨j.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [h1, h2]
  set V : ℤ := ∑ i : Fin h, (((v ⟨i.val, by omega⟩).val : ℤ) - 1)
  have hdisp_V : ladderDisp h L = 1 + V := by rw [hdisp_eq]; omega
  have hmod3 : V % 3 = 0 := by rw [← hdisp_eq, hdisp_V] at hmod_h; simp at hmod_h; omega
  have hpar : (V - (h : ℤ)) % 2 ≠ 0 := by intro he; rw [if_pos he] at hs_h; omega
  have hV_bd : |V| ≤ h := by
    have h1 : |V| ≤ ∑ i : Fin h, |((v ⟨i.val, by omega⟩).val : ℤ) - 1| := Finset.abs_sum_le_sum_abs _ _
    have h2 : (∑ i : Fin h, |((v ⟨i.val, by omega⟩).val : ℤ) - 1|) ≤ ∑ _i : Fin h, (1 : ℤ) := by
      apply Finset.sum_le_sum; intro i _; have := (v ⟨i.val, by omega⟩).isLt
      rcases (show (v ⟨i.val, by omega⟩).val = 0 ∨ (v ⟨i.val, by omega⟩).val = 1 ∨ (v ⟨i.val, by omega⟩).val = 2 by omega) with h0 | h0 | h0 <;> (rw [h0]; simp)
    have h3 : (∑ _i : Fin h, (1 : ℤ)) = (h : ℤ) := by simp
    linarith
  have hV3 : 3 * (V / 3) = V := by omega
  exact ⟨V / 3, by omega, by omega, by rw [hV3]; exact hV_bd⟩

private def Kshift (n : ℕ) (u : ℤ) : ℕ :=
  ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
    if (k - (n : ℤ)) % 2 ≠ 0 then trin (3 * n) (3 * k) * trin (3 * n) (3 * (k + 2 * u)) else 0

def KshiftMod (n : ℕ) (r : Fin (2 * n)) : ℕ :=
  Kshift n (if r.val ≤ n then (r.val : ℤ) else (r.val : ℤ) - (2 * n : ℤ))

private lemma Kshift_eq_zero_of_ge (n : ℕ) {u : ℤ} (hu : (n : ℤ) ≤ |u|) : Kshift n u = 0 := by
  dsimp only [Kshift]; apply Finset.sum_eq_zero; intro k hk
  rw [Finset.mem_Icc] at hk
  split_ifs with hpar
  · have hlt : |k| < n := by
      have h1 : k ≠ n := by intro h; subst h; simp at hpar
      have h2 : k ≠ -(n : ℤ) := by intro h; subst h; apply hpar; omega
      rw [abs_lt]; constructor <;> omega
    have hgt : ((3 * n : ℕ) : ℤ) < |3 * (k + 2 * u)| := by
      rw [abs_lt] at hlt
      rcases le_or_gt 0 u with h0 | h0
      · rw [abs_of_nonneg h0] at hu
        rw [abs_of_pos (by omega)]; push_cast; omega
      · rw [abs_of_neg h0] at hu
        rw [abs_of_neg (by omega)]; push_cast; omega
    rw [trin_eq_zero_of_gt (3 * n) (3 * (k + 2 * u)) hgt, mul_zero]
  · rfl

private lemma Kshift_neg (n : ℕ) (u : ℤ) : Kshift n (-u) = Kshift n u := by
  dsimp only [Kshift]
  apply Finset.sum_bij (fun k _ => -k)
  · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
  · intro k1 _ k2 _ h; omega
  · intro k hk; rw [Finset.mem_Icc] at hk; exact ⟨-k, Finset.mem_Icc.mpr (by omega), by omega⟩
  · intro k _
    have hpar_iff : ((-k - (n : ℤ)) % 2 ≠ 0) ↔ ((k - (n : ℤ)) % 2 ≠ 0) := by omega
    by_cases hp : (k - (n : ℤ)) % 2 ≠ 0
    · rw [if_pos hp, if_pos (hpar_iff.mpr hp)]
      have h1 : 3 * (-k) = -(3 * k) := by ring
      have h2 : 3 * (-k + 2 * u) = -(3 * (k + 2 * (-u))) := by ring
      rw [h1, h2, trin_neg, trin_neg]
    · rw [if_neg hp, if_neg (mt hpar_iff.mp hp)]

private lemma Kshift_zero_pos {n : ℕ} (hn : 0 < n) : 0 < Kshift n 0 := by
  dsimp only [Kshift]
  let k0 : ℤ := if (n : ℤ) % 2 = 0 then 1 else 0
  have hk0_mem : k0 ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
    rw [Finset.mem_Icc]; dsimp only [k0]; split_ifs <;> omega
  have hk0_par : (k0 - (n : ℤ)) % 2 ≠ 0 := by dsimp only [k0]; split_ifs <;> omega
  have hle := Finset.single_le_sum (f := fun k : ℤ =>
    if (k - (n : ℤ)) % 2 ≠ 0 then trin (3 * n) (3 * k) * trin (3 * n) (3 * (k + 2 * 0)) else 0)
    (fun _ _ => Nat.zero_le _) hk0_mem
  rw [if_pos hk0_par] at hle
  have ht : 0 < trin (3 * n) (3 * k0) := trin_pos_of_le (3 * n) (3 * k0) (by
    dsimp only [k0]; split_ifs <;> (push_cast; rw [abs_of_nonneg (by omega)]; omega))
  have : 0 < trin (3 * n) (3 * k0) * trin (3 * n) (3 * (k0 + 2 * 0)) := by
    simpa using Nat.mul_pos ht ht
  omega

open Classical in
private lemma block_pair_count {n : ℕ} (hn : 0 < n) (r : Fin (2 * n)) :
    (Finset.univ.filter (fun pL : (Fin 2 → Fin (3 * n + 1) → Fin 3) × (Fin 2 → Fin (3 * n + 1) → Fin 3) =>
      isLadder (3 * n) pL.1 ∧ isLadder (3 * n) pL.2 ∧
      (ladderDisp (3 * n) pL.2 - ladderDisp (3 * n) pL.1) % (6 * ((2 * n : ℕ) : ℤ)) =
        (6 * ((n : ℤ) + (r.val : ℤ))) % (6 * ((2 * n : ℕ) : ℤ)))).card =
    KshiftMod n ⟨(r.val + n) % (2 * n), Nat.mod_lt _ (by omega)⟩ := by
  revert r
  set p := 2 * n
  intro r
  set u0 : ℤ := if (r.val + n) % p ≤ n then ((r.val + n) % p : ℤ) else ((r.val + n) % p : ℤ) - (p : ℤ)
  have hu0_eq : KshiftMod n ⟨(r.val + n) % p, Nat.mod_lt _ (by omega)⟩ = Kshift n u0 := rfl
  rw [hu0_eq]
  have hu0_mod : (6 * u0) % (6 * (p : ℤ)) = (6 * ((n : ℤ) + (r.val : ℤ))) % (6 * (p : ℤ)) := by
    have hrn : (((r.val + n) % p : ℕ) : ℤ) % (p : ℤ) = ((n : ℤ) + (r.val : ℤ)) % (p : ℤ) := by
      have h1 : ((r.val + n : ℕ) : ℤ) = (n : ℤ) + (r.val : ℤ) := by push_cast; omega
      rw [← h1]; exact_mod_cast Nat.mod_mod (r.val + n) p
    rw [Int.mul_emod_mul_of_pos _ _ (by norm_num : (0 : ℤ) < 6),
        Int.mul_emod_mul_of_pos _ _ (by norm_num : (0 : ℤ) < 6)]
    congr 1
    dsimp only [u0]; split_ifs
    · exact hrn
    · rw [Int.sub_emod_right]; exact hrn
  have hu0_range : -(n : ℤ) < u0 ∧ u0 ≤ (n : ℤ) := by
    have hlt : (((r.val + n) % p : ℕ) : ℤ) < (p : ℤ) := by exact_mod_cast Nat.mod_lt (r.val + n) (by omega)
    have hcast : (((r.val + n) % p : ℕ) : ℤ) = ((r.val : ℤ) + (n : ℤ)) % (p : ℤ) := by push_cast; rfl
    have hp2 : (p : ℤ) = 2 * (n : ℤ) := by dsimp only [p]; push_cast; ring
    dsimp only [u0]; split_ifs with hle
    · have hle' : (((r.val + n) % p : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast hle
      omega
    · have hgt' : (n : ℤ) < (((r.val + n) % p : ℕ) : ℤ) := by exact_mod_cast Nat.lt_of_not_ge hle
      omega

  let S := Finset.univ.filter (fun pL : (Fin 2 → Fin (3 * n + 1) → Fin 3) × (Fin 2 → Fin (3 * n + 1) → Fin 3) =>
    isLadder (3 * n) pL.1 ∧ isLadder (3 * n) pL.2 ∧
    (ladderDisp (3 * n) pL.2 - ladderDisp (3 * n) pL.1) % (6 * (p : ℤ)) = (6 * ((n : ℤ) + (r.val : ℤ))) % (6 * (p : ℤ)))
  have hpart : S.card = ∑ kL ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      (S.filter (fun pL => ladderDisp (3 * n) pL.1 = 1 + 3 * kL)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext pL; simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
      constructor
      · intro hpL; have hpL' := (Finset.mem_filter.mp hpL).2
        obtain ⟨kL, hkL, _, hbd⟩ := ladderDisp_props (3 * n) hpL'.1
        rw [abs_le] at hbd; push_cast at hbd
        exact ⟨kL, ⟨by omega, by omega⟩, hpL, hkL⟩
      · rintro ⟨_, _, hpL, _⟩; exact hpL
    · intro k1 _ k2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro pL h1 h2
      rw [Finset.mem_filter] at h1 h2; apply hne; omega
  rw [hpart]; dsimp only [Kshift]
  apply Finset.sum_congr rfl; intro kL hkL; rw [Finset.mem_Icc] at hkL
  have hpar_iff : ((3 * kL - ((3 * n : ℕ) : ℤ)) % 2 ≠ 0) ↔ ((kL - (n : ℤ)) % 2 ≠ 0) := by push_cast; omega
  by_cases hpar : (kL - (n : ℤ)) % 2 ≠ 0
  · rw [if_pos hpar]
    have hdisp_iff : ∀ pL : (Fin 2 → Fin (3 * n + 1) → Fin 3) × (Fin 2 → Fin (3 * n + 1) → Fin 3),
        (pL ∈ S.filter (fun pL => ladderDisp (3 * n) pL.1 = 1 + 3 * kL)) ↔
        (isLadder (3 * n) pL.1 ∧ ladderDisp (3 * n) pL.1 = 1 + 3 * kL) ∧
        (isLadder (3 * n) pL.2 ∧ ladderDisp (3 * n) pL.2 = 1 + 3 * (kL + 2 * u0)) := by
      intro pL; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, h2, hmod⟩, hd1⟩
        obtain ⟨kR, hd2, hparR, hbdR⟩ := ladderDisp_props (3 * n) h2
        rw [abs_le] at hbdR; push_cast at hbdR
        refine ⟨⟨h1, hd1⟩, h2, ?_⟩
        rw [hd1, hd2] at hmod
        have hdiff_par : (kR - kL) % 2 = 0 := by push_cast at hparR; omega
        have hkL_lt : -(n : ℤ) < kL ∧ kL < (n : ℤ) := by
          have h1' : kL ≠ n := by intro h; subst h; simp at hpar
          have h2' : kL ≠ -(n : ℤ) := by intro h; subst h; apply hpar; omega
          omega
        have hkR_lt : -(n : ℤ) < kR ∧ kR < (n : ℤ) := by
          have h1' : kR ≠ n := by intro h; subst h; push_cast at hparR; omega
          have h2' : kR ≠ -(n : ℤ) := by intro h; subst h; push_cast at hparR; omega
          omega
        have hq_eq : (kR - kL) / 2 = u0 := by
          have h1' : (6 * ((kR - kL) / 2)) % (6 * (p : ℤ)) = (6 * u0) % (6 * (p : ℤ)) := by
            rw [hu0_mod, ← hmod]; congr 1; omega
          have h2' : -(n : ℤ) < (kR - kL) / 2 ∧ (kR - kL) / 2 < (n : ℤ) := by omega
          have h3' : 6 * (p : ℤ) = 12 * (n : ℤ) := by dsimp only [p]; push_cast; ring
          have hdv : (6 * (p : ℤ)) ∣ (6 * ((kR - kL) / 2) - 6 * u0) :=
            Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, h1', sub_self, Int.zero_emod])
          obtain ⟨q, hq⟩ := hdv
          have hq0 : q = 0 := by nlinarith
          subst hq0; omega
        rw [hd2]; congr 1; omega
      · rintro ⟨⟨h1, hd1⟩, ⟨h2, hd2⟩⟩
        refine ⟨⟨h1, h2, ?_⟩, hd1⟩
        rw [hd1, hd2, ← hu0_mod]; congr 1; ring
    have hprod_eq : S.filter (fun pL => ladderDisp (3 * n) pL.1 = 1 + 3 * kL) =
        (Finset.univ.filter (fun L => isLadder (3 * n) L ∧ ladderDisp (3 * n) L = 1 + 3 * kL)) ×ˢ
        (Finset.univ.filter (fun L => isLadder (3 * n) L ∧ ladderDisp (3 * n) L = 1 + 3 * (kL + 2 * u0))) := by
      ext pL; rw [hdisp_iff, Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
      simp
    rw [hprod_eq, Finset.card_product, ladder_count_eq_trin, ladder_count_eq_trin,
        if_pos (hpar_iff.mpr hpar), if_pos (by push_cast; omega)]
  · rw [if_neg hpar]; apply Finset.card_eq_zero.mpr; rw [Finset.filter_eq_empty_iff]
    intro pL hpL hd1
    have hL1 := (Finset.mem_filter.mp hpL).2.1
    obtain ⟨k1, hk1, hpar1, _⟩ := ladderDisp_props (3 * n) hL1
    have : k1 = kL := by omega
    subst this; exact hpar (hpar_iff.mp hpar1)

def gridBot (n i : ℕ) : ℕ := 1 + i * (3 * n + 1)

private lemma gridBot_le {n m i : ℕ} (hi : i ≤ m) : gridBot n i ≤ gridBot n m := by
  dsimp only [gridBot]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) 1

private lemma gridBot_add_le {n m i j : ℕ} (hi : i < m) (hj : j ≤ 3 * n) :
    gridBot n i + j ≤ gridBot n m := by
  dsimp only [gridBot]
  have h1 : (i + 1) * (3 * n + 1) ≤ m * (3 * n + 1) := Nat.mul_le_mul_right _ hi
  linarith

def gridOk (n m : ℕ) [NeZero m] (f : Fin 5 → Fin (gridBot n m + 1) → Fin 3)
    (word : Fin m → Fin (2 * n)) (t : Fin (2 * n)) : Prop :=
  (∀ x ≤ 4, ∀ y ≤ gridBot n m,
    (¬ (∀ i < m, ¬ (x = 2 ∧ gridBot n i < y ∧ y < gridBot n i + 3 * n)) →
      f (Fin.ofNat 5 x) (Fin.ofNat (gridBot n m + 1) y) = 0) ∧
    ((∀ i < m, ¬ (x = 2 ∧ gridBot n i < y ∧ y < gridBot n i + 3 * n)) →
      (x < 4 → (∀ i < m, ¬ (x + 1 = 2 ∧ gridBot n i < y ∧ y < gridBot n i + 3 * n)) →
        f (Fin.ofNat 5 x) (Fin.ofNat (gridBot n m + 1) y) ≠ f (Fin.ofNat 5 (x + 1)) (Fin.ofNat (gridBot n m + 1) y)) ∧
      (y < gridBot n m → (∀ i < m, ¬ (x = 2 ∧ gridBot n i < y + 1 ∧ y + 1 < gridBot n i + 3 * n)) →
        f (Fin.ofNat 5 x) (Fin.ofNat (gridBot n m + 1) y) ≠ f (Fin.ofNat 5 x) (Fin.ofNat (gridBot n m + 1) (y + 1))))) ∧
  (∀ x ≤ 4, x ≠ 2 →
    f (Fin.ofNat 5 x) (Fin.ofNat (gridBot n m + 1) 0) = (if x = 0 ∨ x = 4 then (0 : Fin 3) else 1) ∧
    f (Fin.ofNat 5 x) (Fin.ofNat (gridBot n m + 1) (gridBot n m)) = (if x = 0 ∨ x = 4 then (1 : Fin 3) else 0) ∧
    ∀ i < m,
      f (Fin.ofNat 5 x) (Fin.ofNat (gridBot n m + 1) (gridBot n i)) = (if x = 0 ∨ x = 4 then (1 : Fin 3) else 0) ∧
      f (Fin.ofNat 5 x) (Fin.ofNat (gridBot n m + 1) (gridBot n i + 3 * n)) = (if x = 0 ∨ x = 4 then (0 : Fin 3) else 1)) ∧
  (∀ i < m,
    ((∑ x ∈ Finset.range 2,
        (step3 (f (Fin.ofNat 5 (1 + x)) (Fin.ofNat (gridBot n m + 1) (gridBot n i)))
               (f (Fin.ofNat 5 (2 + x)) (Fin.ofNat (gridBot n m + 1) (gridBot n i))) -
         step3 (f (Fin.ofNat 5 (1 + x)) (Fin.ofNat (gridBot n m + 1) (gridBot n i + 3 * n)))
               (f (Fin.ofNat 5 (2 + x)) (Fin.ofNat (gridBot n m + 1) (gridBot n i + 3 * n))))) +
     (∑ j ∈ Finset.range (3 * n),
        (step3 (f (Fin.ofNat 5 3) (Fin.ofNat (gridBot n m + 1) (gridBot n i + j)))
               (f (Fin.ofNat 5 3) (Fin.ofNat (gridBot n m + 1) (gridBot n i + j + 1))) -
         step3 (f (Fin.ofNat 5 1) (Fin.ofNat (gridBot n m + 1) (gridBot n i + j)))
               (f (Fin.ofNat 5 1) (Fin.ofNat (gridBot n m + 1) (gridBot n i + j + 1)))))) % (6 * ((2 * n : ℕ) : ℤ)) =
      (6 * ((n : ℤ) - ((word (Fin.ofNat m i)).val : ℤ) + (t.val : ℤ))) % (6 * ((2 * n : ℕ) : ℤ)))

private lemma fin_ofNat_mk {k x : ℕ} [NeZero k] (hx : x < k) :
    Fin.ofNat k x = ⟨x, hx⟩ := Fin.ext (Nat.mod_eq_of_lt hx)

private lemma gridLive_ne2 (n m x y : ℕ) (hx : x ≠ 2) :
    ∀ i < m, ¬ (x = 2 ∧ gridBot n i < y ∧ y < gridBot n i + 3 * n) :=
  fun _ _ h' => hx h'.1

private lemma gridLive_0 (n m : ℕ) :
    ∀ i < m, ¬ (2 = 2 ∧ gridBot n i < 0 ∧ 0 < gridBot n i + 3 * n) := by
  intro i _ ⟨_, h1, _⟩; dsimp only [gridBot] at h1; omega

private lemma gridLive_bot (n m q : ℕ) :
    ∀ i < m, ¬ (2 = 2 ∧ gridBot n i < gridBot n q ∧ gridBot n q < gridBot n i + 3 * n) := by
  intro i _ ⟨_, h1, h2⟩; dsimp only [gridBot] at h1 h2
  rcases lt_or_ge i q with hlt | hge
  · have : (i + 1) * (3 * n + 1) ≤ q * (3 * n + 1) := Nat.mul_le_mul_right _ hlt
    linarith
  · have : q * (3 * n + 1) ≤ i * (3 * n + 1) := Nat.mul_le_mul_right _ hge
    linarith

private lemma gridLive_top (n m q : ℕ) :
    ∀ i < m, ¬ (2 = 2 ∧ gridBot n i < gridBot n q + 3 * n ∧ gridBot n q + 3 * n < gridBot n i + 3 * n) := by
  intro i _ ⟨_, h1, h2⟩; dsimp only [gridBot] at h1 h2
  rcases lt_trichotomy i q with hlt | rfl | hgt
  · have : (i + 1) * (3 * n + 1) ≤ q * (3 * n + 1) := Nat.mul_le_mul_right _ hlt
    linarith
  · omega
  · have : (q + 1) * (3 * n + 1) ≤ i * (3 * n + 1) := Nat.mul_le_mul_right _ hgt
    linarith

private def gridToMid (n m : ℕ) (f : Fin 5 → Fin (gridBot n m + 1) → Fin 3) :
    Fin (m + 1) → Fin 3 × Fin 3 := fun q =>
  if hq : q.val = 0 then
    (f 2 ⟨0, Nat.succ_pos _⟩, f 2 ⟨gridBot n 0, Nat.lt_succ_of_le (gridBot_le (Nat.zero_le m))⟩)
  else
    (f 2 ⟨gridBot n (q.val - 1) + 3 * n, Nat.lt_succ_of_le (gridBot_add_le (by omega) (le_refl _))⟩,
     f 2 ⟨gridBot n q.val, Nat.lt_succ_of_le (gridBot_le (Nat.le_of_lt_succ q.isLt))⟩)

private def gridToBlk (n m : ℕ) (f : Fin 5 → Fin (gridBot n m + 1) → Fin 3) (i : Fin m) :
    (Fin 2 → Fin (3 * n + 1) → Fin 3) × (Fin 2 → Fin (3 * n + 1) → Fin 3) :=
  (fun x j => f (if x = 0 then 0 else 1)
      ⟨gridBot n i.val + j.val, Nat.lt_succ_of_le (gridBot_add_le i.isLt (Nat.le_of_lt_succ j.isLt))⟩,
   fun x j => f (if x = 0 then 4 else 3)
      ⟨gridBot n i.val + j.val, Nat.lt_succ_of_le (gridBot_add_le i.isLt (Nat.le_of_lt_succ j.isLt))⟩)

private def gridOfMidBlk (n m : ℕ)
    (M : Fin (m + 1) → Fin 3 × Fin 3)
    (B : Fin m → (Fin 2 → Fin (3 * n + 1) → Fin 3) × (Fin 2 → Fin (3 * n + 1) → Fin 3)) :
    Fin 5 → Fin (gridBot n m + 1) → Fin 3 := fun x y =>
  if hy0 : y.val = 0 then
    if x = 2 then (M ⟨0, Nat.succ_pos _⟩).1 else if x = 0 ∨ x = 4 then 0 else 1
  else if hyY : y.val = gridBot n m then
    if x = 2 then (M ⟨m, Nat.lt_succ_self m⟩).2 else if x = 0 ∨ x = 4 then 1 else 0
  else
    let i := (y.val - 1) / (3 * n + 1)
    let j := (y.val - 1) % (3 * n + 1)
    have hi : i < m := by
      dsimp only [i]; rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 3 * n + 1)]
      have hy : y.val < gridBot n m := by have := y.isLt; omega
      dsimp only [gridBot] at hy; omega
    have hj : j < 3 * n + 1 := Nat.mod_lt _ (by omega)
    if x = 0 then (B ⟨i, hi⟩).1 0 ⟨j, hj⟩
    else if x = 1 then (B ⟨i, hi⟩).1 1 ⟨j, hj⟩
    else if x = 3 then (B ⟨i, hi⟩).2 1 ⟨j, hj⟩
    else if x = 4 then (B ⟨i, hi⟩).2 0 ⟨j, hj⟩
    else
      if j = 0 then (M ⟨i, Nat.lt_succ_of_lt hi⟩).2
      else if j = 3 * n then (M ⟨i + 1, Nat.succ_lt_succ hi⟩).1
      else 0

private lemma gridOk_toMid {n m : ℕ} [NeZero m]
    {f : Fin 5 → Fin (gridBot n m + 1) → Fin 3}
    {word : Fin m → Fin (2 * n)} {t : Fin (2 * n)}
    (hf : gridOk n m f word t) (q : Fin (m + 1)) :
    let ab := gridToMid n m f q
    ab.1 ≠ 1 ∧ ab.2 ≠ 0 ∧ ab.1 ≠ ab.2 := by
  have hm : 0 < m := NeZero.pos m
  rcases hf with ⟨hloc, hbd, _⟩
  dsimp only [gridToMid]; split_ifs with hq
  · have h0 := hloc 2 (by omega) 0 (Nat.zero_le _)
    have h1 := hloc 1 (by omega) 0 (Nat.zero_le _)
    have hb1 := hbd 1 (by omega) (by omega)
    have hb0Y : gridBot n 0 ≤ gridBot n m := gridBot_le (Nat.zero_le m)
    have h2 := hloc 1 (by omega) (gridBot n 0) hb0Y
    have h10 : f 1 ⟨0, Nat.succ_pos _⟩ = 1 := by
      have := hb1.1; rw [fin_ofNat_mk (k := 5) (by omega), fin_ofNat_mk (Nat.succ_pos _)] at this; exact this
    have h11 : f 1 ⟨gridBot n 0, Nat.lt_succ_of_le hb0Y⟩ = 0 := by
      have := (hb1.2.2 0 hm).1; rw [fin_ofNat_mk (k := 5) (by omega), fin_ofNat_mk (Nat.lt_succ_of_le hb0Y)] at this; exact this
    have hne1 : f 1 ⟨0, Nat.succ_pos _⟩ ≠ f 2 ⟨0, Nat.succ_pos _⟩ := by
      have := (h1.2 (gridLive_ne2 n m 1 0 (by omega))).1 (by omega) (gridLive_0 n m)
      rw [fin_ofNat_mk (k := 5) (by omega), fin_ofNat_mk (k := 5) (by omega), fin_ofNat_mk (Nat.succ_pos _)] at this; exact this
    have hne2 : f 1 ⟨gridBot n 0, Nat.lt_succ_of_le hb0Y⟩ ≠ f 2 ⟨gridBot n 0, Nat.lt_succ_of_le hb0Y⟩ := by
      have := (h2.2 (gridLive_ne2 n m 1 _ (by omega))).1 (by omega) (gridLive_bot n m 0)
      rw [fin_ofNat_mk (k := 5) (by omega), fin_ofNat_mk (k := 5) (by omega), fin_ofNat_mk (Nat.lt_succ_of_le hb0Y)] at this; exact this
    have hne12 : f 2 ⟨0, Nat.succ_pos _⟩ ≠ f 2 ⟨gridBot n 0, Nat.lt_succ_of_le hb0Y⟩ := by
      have h01 : (0 : ℕ) + 1 = gridBot n 0 := by dsimp only [gridBot]; omega
      have hlt : 0 < gridBot n m := by dsimp only [gridBot]; omega
      have := (h0.2 (gridLive_0 n m)).2 hlt (by rw [h01]; exact gridLive_bot n m 0)
      rw [h01, fin_ofNat_mk (k := 5) (by omega), fin_ofNat_mk (Nat.succ_pos _), fin_ofNat_mk (Nat.lt_succ_of_le hb0Y)] at this
      exact this
    rw [h10] at hne1; rw [h11] at hne2
    exact ⟨Ne.symm hne1, Ne.symm hne2, hne12⟩
  · have hq1 : q.val - 1 < m := by omega
    have hqm : q.val ≤ m := Nat.le_of_lt_succ q.isLt
    have hb1 := hbd 1 (by omega) (by omega)
    have htop_y : gridBot n (q.val - 1) + 3 * n ≤ gridBot n m := gridBot_add_le hq1 (le_refl _)
    have hbot_y : gridBot n q.val ≤ gridBot n m := gridBot_le hqm
    have hnext : gridBot n (q.val - 1) + 3 * n + 1 = gridBot n q.val := by
      dsimp only [gridBot]; have : q.val - 1 + 1 = q.val := by omega
      calc 1 + (q.val - 1) * (3 * n + 1) + 3 * n + 1 = 1 + ((q.val - 1) + 1) * (3 * n + 1) := by ring
        _ = 1 + q.val * (3 * n + 1) := by rw [this]
    have h1top : f 1 ⟨gridBot n (q.val - 1) + 3 * n, Nat.lt_succ_of_le htop_y⟩ = 1 := by
      have := (hb1.2.2 (q.val - 1) hq1).2
      rw [fin_ofNat_mk (k := 5) (by omega), fin_ofNat_mk (Nat.lt_succ_of_le htop_y)] at this; exact this
    have h1bot : f 1 ⟨gridBot n q.val, Nat.lt_succ_of_le hbot_y⟩ = 0 := by
      rcases lt_or_eq_of_le hqm with hlt | heq
      · have := (hb1.2.2 q.val hlt).1
        rw [fin_ofNat_mk (k := 5) (by omega), fin_ofNat_mk (Nat.lt_succ_of_le hbot_y)] at this; exact this
      · have := hb1.2.1
        rw [fin_ofNat_mk (k := 5) (by omega), fin_ofNat_mk (Nat.lt_succ_self _)] at this
        have hfin : (⟨gridBot n q.val, Nat.lt_succ_of_le hbot_y⟩ : Fin (gridBot n m + 1)) =
            ⟨gridBot n m, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp only; rw [heq])
        rw [hfin]; exact this
    have hne1 : f 1 ⟨gridBot n (q.val - 1) + 3 * n, Nat.lt_succ_of_le htop_y⟩ ≠
        f 2 ⟨gridBot n (q.val - 1) + 3 * n, Nat.lt_succ_of_le htop_y⟩ := by
      have := ((hloc 1 (by omega) _ htop_y).2 (gridLive_ne2 n m 1 _ (by omega))).1 (by omega) (gridLive_top n m _)
      rw [fin_ofNat_mk (k := 5) (by omega), fin_ofNat_mk (k := 5) (by omega), fin_ofNat_mk (Nat.lt_succ_of_le htop_y)] at this; exact this
    have hne2 : f 1 ⟨gridBot n q.val, Nat.lt_succ_of_le hbot_y⟩ ≠
        f 2 ⟨gridBot n q.val, Nat.lt_succ_of_le hbot_y⟩ := by
      have := ((hloc 1 (by omega) _ hbot_y).2 (gridLive_ne2 n m 1 _ (by omega))).1 (by omega) (gridLive_bot n m _)
      rw [fin_ofNat_mk (k := 5) (by omega), fin_ofNat_mk (k := 5) (by omega), fin_ofNat_mk (Nat.lt_succ_of_le hbot_y)] at this; exact this
    have hne12 : f 2 ⟨gridBot n (q.val - 1) + 3 * n, Nat.lt_succ_of_le htop_y⟩ ≠
        f 2 ⟨gridBot n q.val, Nat.lt_succ_of_le hbot_y⟩ := by
      have hlt : gridBot n (q.val - 1) + 3 * n < gridBot n m := by omega
      have := ((hloc 2 (by omega) _ htop_y).2 (gridLive_top n m _)).2 hlt (by rw [hnext]; exact gridLive_bot n m _)
      rw [hnext, fin_ofNat_mk (k := 5) (by omega), fin_ofNat_mk (Nat.lt_succ_of_le htop_y),
          fin_ofNat_mk (Nat.lt_succ_of_le hbot_y)] at this
      exact this
    rw [h1top] at hne1; rw [h1bot] at hne2
    exact ⟨Ne.symm hne1, Ne.symm hne2, hne12⟩

private lemma gridOk_toBlk {n m : ℕ} [NeZero m]
    {f : Fin 5 → Fin (gridBot n m + 1) → Fin 3}
    {word : Fin m → Fin (2 * n)} {t : Fin (2 * n)}
    (hf : gridOk n m f word t) (i : Fin m) :
    let pL := gridToBlk n m f i
    isLadder (3 * n) pL.1 ∧ isLadder (3 * n) pL.2 ∧
    (ladderDisp (3 * n) pL.2 - ladderDisp (3 * n) pL.1) % (6 * ((2 * n : ℕ) : ℤ)) =
      (6 * ((n : ℤ) - ((word i).val : ℤ) + (t.val : ℤ))) % (6 * ((2 * n : ℕ) : ℤ)) := by
  rcases hf with ⟨hloc, hbd, hrise⟩
  have hby : gridBot n i.val ≤ gridBot n m := gridBot_le (le_of_lt i.isLt)
  have hty : gridBot n i.val + 3 * n ≤ gridBot n m := gridBot_add_le i.isLt (le_refl _)
  refine ⟨?_, ?_, ?_⟩
  · have hb0 := (hbd 0 (by omega) (by omega)).2.2 i.val i.isLt
    have hb1 := (hbd 1 (by omega) (by omega)).2.2 i.val i.isLt
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := hb0.1; rw [fin_ofNat_mk (k := 5) (by omega), fin_ofNat_mk (Nat.lt_succ_of_le hby)] at this; exact this
    · have := hb1.1; rw [fin_ofNat_mk (k := 5) (by omega), fin_ofNat_mk (Nat.lt_succ_of_le hby)] at this; exact this
    · have := hb0.2; rw [fin_ofNat_mk (k := 5) (by omega), fin_ofNat_mk (Nat.lt_succ_of_le hty)] at this; exact this
    · have := hb1.2; rw [fin_ofNat_mk (k := 5) (by omega), fin_ofNat_mk (Nat.lt_succ_of_le hty)] at this; exact this
    · intro j; dsimp only [gridToBlk]; simp only [ite_true, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      have hjy : gridBot n i.val + j.val ≤ gridBot n m := gridBot_add_le i.isLt (Nat.le_of_lt_succ j.isLt)
      have := ((hloc 0 (by omega) _ hjy).2 (gridLive_ne2 n m 0 _ (by omega))).1 (by omega) (gridLive_ne2 n m 1 _ (by omega))
      rw [fin_ofNat_mk (k := 5) (by omega), fin_ofNat_mk (k := 5) (by omega), fin_ofNat_mk (Nat.lt_succ_of_le hjy)] at this; exact this
    · intro j; dsimp only [gridToBlk]; simp only [ite_true, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      have hjy1 : gridBot n i.val + (j.val + 1) ≤ gridBot n m := gridBot_add_le i.isLt j.isLt
      have hjy : gridBot n i.val + j.val < gridBot n m := by omega
      have h0 := ((hloc 0 (by omega) _ (le_of_lt hjy)).2 (gridLive_ne2 n m 0 _ (by omega))).2 hjy (gridLive_ne2 n m 0 _ (by omega))
      have h1 := ((hloc 1 (by omega) _ (le_of_lt hjy)).2 (gridLive_ne2 n m 1 _ (by omega))).2 hjy (gridLive_ne2 n m 1 _ (by omega))
      rw [fin_ofNat_mk (k := 5) (by omega), fin_ofNat_mk (Nat.lt_succ_of_le (le_of_lt hjy)),
          show gridBot n i.val + j.val + 1 = gridBot n i.val + (j.val + 1) by omega,
          fin_ofNat_mk (Nat.lt_succ_of_le hjy1)] at h0 h1
      exact ⟨h0, h1⟩
  · have hb4 := (hbd 4 (by omega) (by omega)).2.2 i.val i.isLt
    have hb3 := (hbd 3 (by omega) (by omega)).2.2 i.val i.isLt
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := hb4.1; rw [fin_ofNat_mk (k := 5) (by omega), fin_ofNat_mk (Nat.lt_succ_of_le hby)] at this; exact this
    · have := hb3.1; rw [fin_ofNat_mk (k := 5) (by omega), fin_ofNat_mk (Nat.lt_succ_of_le hby)] at this; exact this
    · have := hb4.2; rw [fin_ofNat_mk (k := 5) (by omega), fin_ofNat_mk (Nat.lt_succ_of_le hty)] at this; exact this
    · have := hb3.2; rw [fin_ofNat_mk (k := 5) (by omega), fin_ofNat_mk (Nat.lt_succ_of_le hty)] at this; exact this
    · intro j; dsimp only [gridToBlk]; simp only [ite_true, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      have hjy : gridBot n i.val + j.val ≤ gridBot n m := gridBot_add_le i.isLt (Nat.le_of_lt_succ j.isLt)
      have := ((hloc 3 (by omega) _ hjy).2 (gridLive_ne2 n m 3 _ (by omega))).1 (by omega) (gridLive_ne2 n m 4 _ (by omega))
      rw [fin_ofNat_mk (k := 5) (by omega), fin_ofNat_mk (k := 5) (by omega), fin_ofNat_mk (Nat.lt_succ_of_le hjy)] at this
      exact Ne.symm this
    · intro j; dsimp only [gridToBlk]; simp only [ite_true, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      have hjy1 : gridBot n i.val + (j.val + 1) ≤ gridBot n m := gridBot_add_le i.isLt j.isLt
      have hjy : gridBot n i.val + j.val < gridBot n m := by omega
      have h4 := ((hloc 4 (by omega) _ (le_of_lt hjy)).2 (gridLive_ne2 n m 4 _ (by omega))).2 hjy (gridLive_ne2 n m 4 _ (by omega))
      have h3 := ((hloc 3 (by omega) _ (le_of_lt hjy)).2 (gridLive_ne2 n m 3 _ (by omega))).2 hjy (gridLive_ne2 n m 3 _ (by omega))
      rw [fin_ofNat_mk (k := 5) (by omega), fin_ofNat_mk (Nat.lt_succ_of_le (le_of_lt hjy)),
          show gridBot n i.val + j.val + 1 = gridBot n i.val + (j.val + 1) by omega,
          fin_ofNat_mk (Nat.lt_succ_of_le hjy1)] at h4 h3
      exact ⟨h4, h3⟩
  · have hri := hrise i.val i.isLt
    have hofi : Fin.ofNat m i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [hofi] at hri
    have hb1 := (hbd 1 (by omega) (by omega)).2.2 i.val i.isLt
    have hb3 := (hbd 3 (by omega) (by omega)).2.2 i.val i.isLt
    have hne_b : f (Fin.ofNat 5 1) (Fin.ofNat (gridBot n m + 1) (gridBot n i.val)) ≠
        f (Fin.ofNat 5 2) (Fin.ofNat (gridBot n m + 1) (gridBot n i.val)) :=
      ((hloc 1 (by omega) _ hby).2 (gridLive_ne2 n m 1 _ (by omega))).1 (by omega) (gridLive_bot n m _)
    have hne_t : f (Fin.ofNat 5 1) (Fin.ofNat (gridBot n m + 1) (gridBot n i.val + 3 * n)) ≠
        f (Fin.ofNat 5 2) (Fin.ofNat (gridBot n m + 1) (gridBot n i.val + 3 * n)) :=
      ((hloc 1 (by omega) _ hty).2 (gridLive_ne2 n m 1 _ (by omega))).1 (by omega) (gridLive_top n m _)
    have hhoriz0 : (∑ x ∈ Finset.range 2,
        (step3 (f (Fin.ofNat 5 (1 + x)) (Fin.ofNat (gridBot n m + 1) (gridBot n i.val)))
               (f (Fin.ofNat 5 (2 + x)) (Fin.ofNat (gridBot n m + 1) (gridBot n i.val))) -
         step3 (f (Fin.ofNat 5 (1 + x)) (Fin.ofNat (gridBot n m + 1) (gridBot n i.val + 3 * n)))
               (f (Fin.ofNat 5 (2 + x)) (Fin.ofNat (gridBot n m + 1) (gridBot n i.val + 3 * n))))) = 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]; simp only [add_zero]
      have hc1b : f (Fin.ofNat 5 1) (Fin.ofNat (gridBot n m + 1) (gridBot n i.val)) = 0 := by simpa using hb1.1
      have hc3b : f (Fin.ofNat 5 3) (Fin.ofNat (gridBot n m + 1) (gridBot n i.val)) = 0 := by simpa using hb3.1
      have hc1t : f (Fin.ofNat 5 1) (Fin.ofNat (gridBot n m + 1) (gridBot n i.val + 3 * n)) = 1 := by simpa using hb1.2
      have hc3t : f (Fin.ofNat 5 3) (Fin.ofNat (gridBot n m + 1) (gridBot n i.val + 3 * n)) = 1 := by simpa using hb3.2
      rw [hc1b, hc3b, hc1t, hc3t]
      rw [hc1b] at hne_b; rw [hc1t] at hne_t
      have hsb := step3_antisymm hne_b
      have hst := step3_antisymm hne_t
      linarith
    rw [hhoriz0, zero_add] at hri
    have hdiff_eq : ladderDisp (3 * n) (gridToBlk n m f i).2 - ladderDisp (3 * n) (gridToBlk n m f i).1 =
        ∑ j ∈ Finset.range (3 * n),
          (step3 (f (Fin.ofNat 5 3) (Fin.ofNat (gridBot n m + 1) (gridBot n i.val + j)))
                 (f (Fin.ofNat 5 3) (Fin.ofNat (gridBot n m + 1) (gridBot n i.val + j + 1))) -
           step3 (f (Fin.ofNat 5 1) (Fin.ofNat (gridBot n m + 1) (gridBot n i.val + j)))
                 (f (Fin.ofNat 5 1) (Fin.ofNat (gridBot n m + 1) (gridBot n i.val + j + 1)))) := by
      dsimp only [ladderDisp, gridToBlk]; rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j hj; rw [Finset.mem_range] at hj
      have hj1 : Fin.ofNat (3 * n + 1) j = ⟨j, by omega⟩ := fin_ofNat_mk (by omega)
      have hj2 : Fin.ofNat (3 * n + 1) (j + 1) = ⟨j + 1, by omega⟩ := fin_ofNat_mk (by omega)
      have hy1 : gridBot n i.val + j ≤ gridBot n m := gridBot_add_le i.isLt (le_of_lt hj)
      have hy2 : gridBot n i.val + (j + 1) ≤ gridBot n m := gridBot_add_le i.isLt hj
      simp only [hj1, hj2, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      rw [fin_ofNat_mk (k := 5) (by omega), fin_ofNat_mk (k := 5) (by omega),
          fin_ofNat_mk (Nat.lt_succ_of_le hy1),
          show gridBot n i.val + j + 1 = gridBot n i.val + (j + 1) by omega,
          fin_ofNat_mk (Nat.lt_succ_of_le hy2)]
      rfl
    rw [hdiff_eq]; exact hri

private lemma gridOk_inj {n m : ℕ} [NeZero m]
    {f1 f2 : Fin 5 → Fin (gridBot n m + 1) → Fin 3}
    {word : Fin m → Fin (2 * n)} {t : Fin (2 * n)}
    (hf1 : gridOk n m f1 word t) (hf2 : gridOk n m f2 word t)
    (hM : gridToMid n m f1 = gridToMid n m f2)
    (hB : gridToBlk n m f1 = gridToBlk n m f2) : f1 = f2 := by
  funext x y
  by_cases hy0 : y.val = 0
  · have hy' : y = ⟨0, Nat.succ_pos _⟩ := Fin.ext hy0
    by_cases hx2 : x = 2
    · subst hx2; rw [hy']
      have := congrArg Prod.fst (congrFun hM ⟨0, Nat.succ_pos _⟩)
      dsimp only [gridToMid] at this; rw [dif_pos rfl, dif_pos rfl] at this; exact this
    · have hb1 := (hf1.2.1 x.val (Nat.le_of_lt_succ x.isLt) (fun h => hx2 (Fin.ext h))).1
      have hb2 := (hf2.2.1 x.val (Nat.le_of_lt_succ x.isLt) (fun h => hx2 (Fin.ext h))).1
      rw [fin_ofNat_mk x.isLt, fin_ofNat_mk (Nat.succ_pos _)] at hb1 hb2
      rw [hy', hb1, hb2]
  · by_cases hyY : y.val = gridBot n m
    · have hy' : y = ⟨gridBot n m, Nat.lt_succ_self _⟩ := Fin.ext hyY
      by_cases hx2 : x = 2
      · subst hx2; rw [hy']
        have := congrArg Prod.snd (congrFun hM ⟨m, Nat.lt_succ_self m⟩)
        dsimp only [gridToMid] at this; rw [dif_neg (NeZero.ne m), dif_neg (NeZero.ne m)] at this; exact this
      · have hb1 := (hf1.2.1 x.val (Nat.le_of_lt_succ x.isLt) (fun h => hx2 (Fin.ext h))).2.1
        have hb2 := (hf2.2.1 x.val (Nat.le_of_lt_succ x.isLt) (fun h => hx2 (Fin.ext h))).2.1
        rw [fin_ofNat_mk x.isLt, fin_ofNat_mk (Nat.lt_succ_self _)] at hb1 hb2
        rw [hy', hb1, hb2]
    · let i := (y.val - 1) / (3 * n + 1)
      let j := (y.val - 1) % (3 * n + 1)
      have hi : i < m := by
        dsimp only [i]; rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 3 * n + 1)]
        have hy : y.val < gridBot n m := by have := y.isLt; omega
        dsimp only [gridBot] at hy; omega
      have hj : j < 3 * n + 1 := Nat.mod_lt _ (by omega)
      have hy_eq : gridBot n i + j = y.val := by
        dsimp only [gridBot, i, j]
        have hdm := Nat.div_add_mod (y.val - 1) (3 * n + 1)
        rw [mul_comm] at hdm
        have h1 : 1 ≤ y.val := Nat.pos_of_ne_zero hy0
        omega
      have hfy : y = ⟨gridBot n i + j, Nat.lt_succ_of_le (gridBot_add_le hi (Nat.le_of_lt_succ hj))⟩ :=
        Fin.ext hy_eq.symm
      rw [hfy]
      fin_cases x
      · exact congrFun (congrFun (congrArg Prod.fst (congrFun hB ⟨i, hi⟩)) 0) ⟨j, hj⟩
      · exact congrFun (congrFun (congrArg Prod.fst (congrFun hB ⟨i, hi⟩)) 1) ⟨j, hj⟩
      · by_cases hj0 : j = 0
        · have := congrArg Prod.snd (congrFun hM ⟨i, Nat.lt_succ_of_lt hi⟩)
          dsimp only [gridToMid] at this
          by_cases hi0 : i = 0
          · rw [dif_pos hi0, dif_pos hi0] at this
            have hidx : (⟨gridBot n i + j, Nat.lt_succ_of_le (gridBot_add_le hi (Nat.le_of_lt_succ hj))⟩ : Fin (gridBot n m + 1)) =
                ⟨gridBot n 0, Nat.lt_succ_of_le (gridBot_le (Nat.zero_le m))⟩ := Fin.ext (by dsimp only; rw [hi0, hj0]; omega)
            rw [hidx]; exact this
          · rw [dif_neg hi0, dif_neg hi0] at this
            have hidx : (⟨gridBot n i + j, Nat.lt_succ_of_le (gridBot_add_le hi (Nat.le_of_lt_succ hj))⟩ : Fin (gridBot n m + 1)) =
                ⟨gridBot n i, Nat.lt_succ_of_le (gridBot_le (le_of_lt hi))⟩ := Fin.ext (by dsimp only; rw [hj0]; omega)
            rw [hidx]; exact this
        · by_cases hjh : j = 3 * n
          · have := congrArg Prod.fst (congrFun hM ⟨i + 1, Nat.succ_lt_succ hi⟩)
            dsimp only [gridToMid] at this; rw [dif_neg (by simp), dif_neg (by simp)] at this
            have hidx : (⟨gridBot n i + j, Nat.lt_succ_of_le (gridBot_add_le hi (Nat.le_of_lt_succ hj))⟩ : Fin (gridBot n m + 1)) =
                ⟨gridBot n (i + 1 - 1) + 3 * n, Nat.lt_succ_of_le (gridBot_add_le (by rw [Nat.add_sub_cancel]; exact hi) (le_refl _))⟩ :=
              Fin.ext (by dsimp only; rw [hjh, Nat.add_sub_cancel])
            rw [hidx]; exact this
          · have hdead : ¬ (∀ q < m, ¬ (2 = 2 ∧ gridBot n q < gridBot n i + j ∧ gridBot n i + j < gridBot n q + 3 * n)) :=
              fun hlive => hlive i hi ⟨rfl, by omega, by omega⟩
            have hy_le : gridBot n i + j ≤ gridBot n m := gridBot_add_le hi (Nat.le_of_lt_succ hj)
            have h1 := (hf1.1 2 (by omega) (gridBot n i + j) hy_le).1 hdead
            have h2 := (hf2.1 2 (by omega) (gridBot n i + j) hy_le).1 hdead
            rw [fin_ofNat_mk (k := 5) (by omega), fin_ofNat_mk (Nat.lt_succ_of_le hy_le)] at h1 h2
            rw [h1, h2]
      · exact congrFun (congrFun (congrArg Prod.snd (congrFun hB ⟨i, hi⟩)) 1) ⟨j, hj⟩
      · exact congrFun (congrFun (congrArg Prod.snd (congrFun hB ⟨i, hi⟩)) 0) ⟨j, hj⟩

private lemma gridOfMidBlk_eval_in (n m : ℕ)
    (M : Fin (m + 1) → Fin 3 × Fin 3)
    (B : Fin m → (Fin 2 → Fin (3 * n + 1) → Fin 3) × (Fin 2 → Fin (3 * n + 1) → Fin 3))
    (x : Fin 5) (i : Fin m) (j : Fin (3 * n + 1)) :
    gridOfMidBlk n m M B x ⟨gridBot n i.val + j.val, Nat.lt_succ_of_le (gridBot_add_le i.isLt (Nat.le_of_lt_succ j.isLt))⟩ =
      if x = 0 then (B i).1 0 j
      else if x = 1 then (B i).1 1 j
      else if x = 3 then (B i).2 1 j
      else if x = 4 then (B i).2 0 j
      else if j.val = 0 then (M ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).2
      else if j.val = 3 * n then (M ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).1
      else 0 := by
  have hy0 : gridBot n i.val + j.val ≠ 0 := by dsimp only [gridBot]; omega
  have hyY : gridBot n i.val + j.val ≠ gridBot n m := by
    dsimp only [gridBot]
    have h1 : (i.val + 1) * (3 * n + 1) ≤ m * (3 * n + 1) := Nat.mul_le_mul_right _ i.isLt
    have h2 := j.isLt; linarith
  have hdiv : (gridBot n i.val + j.val - 1) / (3 * n + 1) = i.val := by
    dsimp only [gridBot]
    have h1 : 1 + i.val * (3 * n + 1) + j.val - 1 = j.val + (3 * n + 1) * i.val := by ring_nf; omega
    rw [h1, Nat.add_mul_div_left _ _ (Nat.succ_pos _), Nat.div_eq_of_lt j.isLt, zero_add]
  have hmod : (gridBot n i.val + j.val - 1) % (3 * n + 1) = j.val := by
    dsimp only [gridBot]
    have h1 : 1 + i.val * (3 * n + 1) + j.val - 1 = j.val + (3 * n + 1) * i.val := by ring_nf; omega
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  dsimp only [gridOfMidBlk]; rw [dif_neg hy0, dif_neg hyY]
  have hi_eq : (⟨(gridBot n i.val + j.val - 1) / (3 * n + 1), by rw [hdiv]; exact i.isLt⟩ : Fin m) = i := Fin.ext hdiv
  have hj_eq : (⟨(gridBot n i.val + j.val - 1) % (3 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (3 * n + 1)) = j := Fin.ext hmod
  simp only [hi_eq, hj_eq, hdiv, hmod]

private lemma gridOfMidBlk_ok {n m : ℕ} (hn : 0 < n) [NeZero m]
    (word : Fin m → Fin (2 * n)) (t : Fin (2 * n))
    (M : Fin (m + 1) → Fin 3 × Fin 3)
    (B : Fin m → (Fin 2 → Fin (3 * n + 1) → Fin 3) × (Fin 2 → Fin (3 * n + 1) → Fin 3))
    (hMp : ∀ q : Fin (m + 1), (M q).1 ≠ 1 ∧ (M q).2 ≠ 0 ∧ (M q).1 ≠ (M q).2)
    (hBp : ∀ i : Fin m, isLadder (3 * n) (B i).1 ∧ isLadder (3 * n) (B i).2 ∧
      (ladderDisp (3 * n) (B i).2 - ladderDisp (3 * n) (B i).1) % (6 * ((2 * n : ℕ) : ℤ)) =
        (6 * ((n : ℤ) - ((word i).val : ℤ) + (t.val : ℤ))) % (6 * ((2 * n : ℕ) : ℤ))) :
    gridOk n m (gridOfMidBlk n m M B) word t ∧
    gridToMid n m (gridOfMidBlk n m M B) = M ∧
    gridToBlk n m (gridOfMidBlk n m M B) = B := by
  have hm : 0 < m := NeZero.pos m
  have hf_0 : ∀ x : Fin 5, gridOfMidBlk n m M B x ⟨0, Nat.succ_pos _⟩ =
      if x = 2 then (M ⟨0, Nat.succ_pos _⟩).1 else if x = 0 ∨ x = 4 then 0 else 1 := fun x => by
    dsimp only [gridOfMidBlk]; rw [dif_pos rfl]
  have hf_Y : ∀ x : Fin 5, gridOfMidBlk n m M B x ⟨gridBot n m, Nat.lt_succ_self _⟩ =
      if x = 2 then (M ⟨m, Nat.lt_succ_self m⟩).2 else if x = 0 ∨ x = 4 then 1 else 0 := fun x => by
    dsimp only [gridOfMidBlk]; rw [dif_neg (by dsimp only [gridBot]; omega), dif_pos rfl]
  have hf_in := gridOfMidBlk_eval_in n m M B
  have htoM : gridToMid n m (gridOfMidBlk n m M B) = M := by
    funext q; dsimp only [gridToMid]; split_ifs with hq
    · have hq0 : q = ⟨0, Nat.succ_pos _⟩ := Fin.ext hq
      rw [hq0]; refine Prod.ext (by simpa using hf_0 2) (by simpa using hf_in 2 ⟨0, hm⟩ ⟨0, Nat.succ_pos _⟩)
    · have hq1 : q.val - 1 < m := by omega
      refine Prod.ext ?_ ?_
      · have := hf_in 2 ⟨q.val - 1, hq1⟩ ⟨3 * n, Nat.lt_succ_self _⟩
        have hsub : q.val - 1 + 1 = q.val := by omega
        simpa [show 3 * n ≠ 0 by omega, hsub] using this
      · rcases lt_or_eq_of_le (Nat.le_of_lt_succ q.isLt) with hlt | heq
        · simpa using hf_in 2 ⟨q.val, hlt⟩ ⟨0, Nat.succ_pos _⟩
        · have hYq : (⟨gridBot n q.val, Nat.lt_succ_of_le (gridBot_le (Nat.le_of_lt_succ q.isLt))⟩ : Fin (gridBot n m + 1)) =
              ⟨gridBot n m, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp only; rw [heq])
          rw [hYq, hf_Y 2]; simp [show q = ⟨m, Nat.lt_succ_self m⟩ from Fin.ext heq]
  have htoB : gridToBlk n m (gridOfMidBlk n m M B) = B := by
    funext i; refine Prod.ext ?_ ?_
    · funext x j; dsimp only [gridToBlk]; fin_cases x
      · simpa using hf_in 0 i j
      · simpa using hf_in 1 i j
    · funext x j; dsimp only [gridToBlk]; fin_cases x
      · simpa using hf_in 4 i j
      · simpa using hf_in 3 i j
  refine ⟨⟨?_, ?_, ?_⟩, htoM, htoB⟩
  ·
    intro x hx y hy
    constructor
    · intro hdead
      rw [fin_ofNat_mk (k := 5) (by omega : x < 5), fin_ofNat_mk (Nat.lt_succ_of_le hy)]
      push_neg at hdead; rcases hdead with ⟨i, hi, rfl, h1, h2⟩
      let j := y - gridBot n i
      have hj : j < 3 * n + 1 := by omega
      have hfy : (⟨y, Nat.lt_succ_of_le hy⟩ : Fin (gridBot n m + 1)) =
          ⟨gridBot n i + j, Nat.lt_succ_of_le (gridBot_add_le hi (Nat.le_of_lt_succ hj))⟩ :=
        Fin.ext (by dsimp only [j]; omega)
      rw [hfy]; simpa [show j ≠ 0 by omega, show j ≠ 3 * n by omega] using hf_in 2 ⟨i, hi⟩ ⟨j, hj⟩
    · intro hlive
      constructor
      · intro hx4 hlive1
        rw [fin_ofNat_mk (k := 5) (by omega : x < 5), fin_ofNat_mk (k := 5) (by omega : x + 1 < 5),
            fin_ofNat_mk (Nat.lt_succ_of_le hy)]
        by_cases hy0 : y = 0
        · subst hy0
          rw [hf_0 ⟨x, by omega⟩, hf_0 ⟨x + 1, by omega⟩]
          have hM0 := (hMp 0).1
          have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> (simp [hM0, Ne.symm hM0]; try decide)
        · by_cases hyY : y = gridBot n m
          · subst hyY
            rw [hf_Y ⟨x, by omega⟩, hf_Y ⟨x + 1, by omega⟩]
            have hMm := (hMp ⟨m, Nat.lt_succ_self m⟩).2.1
            have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
            rcases this with rfl | rfl | rfl | rfl <;> (simp [hMm, Ne.symm hMm]; try decide)
          · let i := (y - 1) / (3 * n + 1)
            let j := (y - 1) % (3 * n + 1)
            have hi : i < m := by
              dsimp only [i]; rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 3 * n + 1)]
              have hylt : y < gridBot n m := by omega
              dsimp only [gridBot] at hylt; omega
            have hj : j < 3 * n + 1 := Nat.mod_lt _ (by omega)
            have hy_eq : gridBot n i + j = y := by
              dsimp only [gridBot, i, j]
              have hdm := Nat.div_add_mod (y - 1) (3 * n + 1)
              rw [mul_comm] at hdm
              have h1 : 1 ≤ y := Nat.pos_of_ne_zero hy0
              omega
            have hfy : (⟨y, Nat.lt_succ_of_le hy⟩ : Fin (gridBot n m + 1)) =
                ⟨gridBot n i + j, Nat.lt_succ_of_le (gridBot_add_le hi (Nat.le_of_lt_succ hj))⟩ := Fin.ext hy_eq.symm
            rw [hfy, hf_in ⟨x, by omega⟩ ⟨i, hi⟩ ⟨j, hj⟩, hf_in ⟨x + 1, by omega⟩ ⟨i, hi⟩ ⟨j, hj⟩]
            have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
            rcases this with rfl | rfl | rfl | rfl
            · simp; exact (hBp ⟨i, hi⟩).1.2.2.2.2.1 ⟨j, hj⟩
            · have hj_b : j = 0 ∨ j = 3 * n := by
                by_contra hnot; push_neg at hnot; exact hlive1 i hi ⟨rfl, by omega, by omega⟩
              rcases hj_b with hj0 | hjh
              · simp [hj0]; rw [(hBp ⟨i, hi⟩).1.2.1]; exact Ne.symm (hMp ⟨i, Nat.lt_succ_of_lt hi⟩).2.1
              · simp [hjh, show 3 * n ≠ 0 by omega]; rw [(hBp ⟨i, hi⟩).1.2.2.2.1]; exact Ne.symm (hMp ⟨i + 1, Nat.succ_lt_succ hi⟩).1
            · have hj_b : j = 0 ∨ j = 3 * n := by
                by_contra hnot; push_neg at hnot; exact hlive i hi ⟨rfl, by omega, by omega⟩
              rcases hj_b with hj0 | hjh
              · simp [hj0]; rw [(hBp ⟨i, hi⟩).2.1.2.1]; exact (hMp ⟨i, Nat.lt_succ_of_lt hi⟩).2.1
              · simp [hjh, show 3 * n ≠ 0 by omega]; rw [(hBp ⟨i, hi⟩).2.1.2.2.2.1]; exact (hMp ⟨i + 1, Nat.succ_lt_succ hi⟩).1
            · simp; exact Ne.symm ((hBp ⟨i, hi⟩).2.1.2.2.2.2.1 ⟨j, hj⟩)
      · intro hyY hlive1
        rw [fin_ofNat_mk (k := 5) (by omega : x < 5), fin_ofNat_mk (Nat.lt_succ_of_le hy), fin_ofNat_mk (Nat.lt_succ_of_le hyY)]
        by_cases hy0 : y = 0
        · subst hy0
          have hy1 : (⟨1, Nat.lt_succ_of_le hyY⟩ : Fin (gridBot n m + 1)) =
              ⟨gridBot n 0 + 0, Nat.lt_succ_of_le (gridBot_add_le hm (Nat.zero_le _))⟩ :=
            Fin.ext (by dsimp only [gridBot]; omega)
          rw [hf_0 ⟨x, by omega⟩, hy1, hf_in ⟨x, by omega⟩ ⟨0, hm⟩ ⟨0, Nat.succ_pos _⟩]
          have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl
          · have h := (hBp 0).1.1; simp [h]
          · have h := (hBp 0).1.2.1; simp [h]
          · simp; exact (hMp ⟨0, Nat.succ_pos _⟩).2.2
          · have h := (hBp 0).2.1.2.1; simp [h]
          · have h := (hBp 0).2.1.1; simp [h]
        · let i := (y - 1) / (3 * n + 1)
          let j := (y - 1) % (3 * n + 1)
          have hi : i < m := by
            dsimp only [i]; rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 3 * n + 1)]
            dsimp only [gridBot] at hyY; omega
          have hj : j < 3 * n + 1 := Nat.mod_lt _ (by omega)
          have hy_eq : gridBot n i + j = y := by
            dsimp only [gridBot, i, j]
            have hdm := Nat.div_add_mod (y - 1) (3 * n + 1)
            rw [mul_comm] at hdm
            have h1 : 1 ≤ y := Nat.pos_of_ne_zero hy0
            omega
          have hfy : (⟨y, Nat.lt_succ_of_le hy⟩ : Fin (gridBot n m + 1)) =
              ⟨gridBot n i + j, Nat.lt_succ_of_le (gridBot_add_le hi (Nat.le_of_lt_succ hj))⟩ := Fin.ext hy_eq.symm
          by_cases hjh : j < 3 * n
          · have hfy1 : (⟨y + 1, Nat.lt_succ_of_le hyY⟩ : Fin (gridBot n m + 1)) =
                ⟨gridBot n i + (j + 1), Nat.lt_succ_of_le (gridBot_add_le hi hjh)⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hfy, hfy1, hf_in ⟨x, by omega⟩ ⟨i, hi⟩ ⟨j, hj⟩, hf_in ⟨x, by omega⟩ ⟨i, hi⟩ ⟨j + 1, Nat.succ_lt_succ hjh⟩]
            have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl
            · simp; exact ((hBp ⟨i, hi⟩).1.2.2.2.2.2 ⟨j, hjh⟩).1
            · simp; exact ((hBp ⟨i, hi⟩).1.2.2.2.2.2 ⟨j, hjh⟩).2
            · exfalso
              rcases Nat.eq_zero_or_pos j with hj0 | hjpos
              · exact hlive1 i hi ⟨rfl, by omega, by omega⟩
              · exact hlive i hi ⟨rfl, by omega, by omega⟩
            · simp; exact ((hBp ⟨i, hi⟩).2.1.2.2.2.2.2 ⟨j, hjh⟩).2
            · simp; exact ((hBp ⟨i, hi⟩).2.1.2.2.2.2.2 ⟨j, hjh⟩).1
          · have hj_eq : j = 3 * n := by omega
            have hfy_top : (⟨y, Nat.lt_succ_of_le hy⟩ : Fin (gridBot n m + 1)) =
                ⟨gridBot n i + 3 * n, Nat.lt_succ_of_le (gridBot_add_le hi (le_refl _))⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hfy_top, hf_in ⟨x, by omega⟩ ⟨i, hi⟩ ⟨3 * n, Nat.lt_succ_self _⟩]
            by_cases him : i + 1 < m
            · have hfy1 : (⟨y + 1, Nat.lt_succ_of_le hyY⟩ : Fin (gridBot n m + 1)) =
                  ⟨gridBot n (i + 1) + 0, Nat.lt_succ_of_le (gridBot_add_le him (Nat.zero_le _))⟩ :=
                Fin.ext (by dsimp only [gridBot] at hy_eq ⊢; nlinarith)
              rw [hfy1, hf_in ⟨x, by omega⟩ ⟨i + 1, him⟩ ⟨0, Nat.succ_pos _⟩]
              have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
              rcases this with rfl | rfl | rfl | rfl | rfl
              · simp [(hBp ⟨i, hi⟩).1.2.2.1, (hBp ⟨i + 1, him⟩).1.1]
              · simp [(hBp ⟨i, hi⟩).1.2.2.2.1, (hBp ⟨i + 1, him⟩).1.2.1]
              · simp [show 3 * n ≠ 0 by omega]; exact (hMp ⟨i + 1, Nat.succ_lt_succ hi⟩).2.2
              · simp [(hBp ⟨i, hi⟩).2.1.2.2.2.1, (hBp ⟨i + 1, him⟩).2.1.2.1]
              · simp [(hBp ⟨i, hi⟩).2.1.2.2.1, (hBp ⟨i + 1, him⟩).2.1.1]
            · have hi_eq : i + 1 = m := by omega
              have hfy1 : (⟨y + 1, Nat.lt_succ_of_le hyY⟩ : Fin (gridBot n m + 1)) =
                  ⟨gridBot n m, Nat.lt_succ_self _⟩ :=
                Fin.ext (by dsimp only [gridBot] at hy_eq ⊢; rw [← hi_eq]; nlinarith)
              rw [hfy1, hf_Y ⟨x, by omega⟩]
              have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
              rcases this with rfl | rfl | rfl | rfl | rfl
              · simp [(hBp ⟨i, hi⟩).1.2.2.1]
              · simp [(hBp ⟨i, hi⟩).1.2.2.2.1]
              · simp [show 3 * n ≠ 0 by omega, hi_eq]; exact (hMp ⟨m, Nat.lt_succ_self m⟩).2.2
              · simp [(hBp ⟨i, hi⟩).2.1.2.2.2.1]
              · simp [(hBp ⟨i, hi⟩).2.1.2.2.1]
  ·
    intro x hx hx2
    have : x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · refine ⟨by rw [fin_ofNat_mk (k := 5) (by omega : 0 < 5), fin_ofNat_mk (Nat.succ_pos _)]; simpa using hf_0 0,
              by rw [fin_ofNat_mk (k := 5) (by omega : 0 < 5), fin_ofNat_mk (Nat.lt_succ_self _)]; simpa using hf_Y 0, fun i hi => ?_⟩
      have hby := gridBot_le (n := n) (le_of_lt hi)
      have hty := gridBot_add_le (n := n) hi (le_refl _)
      exact ⟨by rw [fin_ofNat_mk (k := 5) (by omega : 0 < 5), fin_ofNat_mk (Nat.lt_succ_of_le hby)]; simpa [(hBp ⟨i, hi⟩).1.1] using hf_in 0 ⟨i, hi⟩ ⟨0, Nat.succ_pos _⟩,
             by rw [fin_ofNat_mk (k := 5) (by omega : 0 < 5), fin_ofNat_mk (Nat.lt_succ_of_le hty)]; simpa [(hBp ⟨i, hi⟩).1.2.2.1] using hf_in 0 ⟨i, hi⟩ ⟨3 * n, Nat.lt_succ_self _⟩⟩
    · refine ⟨by rw [fin_ofNat_mk (k := 5) (by omega : 1 < 5), fin_ofNat_mk (Nat.succ_pos _)]; simpa using hf_0 1,
              by rw [fin_ofNat_mk (k := 5) (by omega : 1 < 5), fin_ofNat_mk (Nat.lt_succ_self _)]; simpa using hf_Y 1, fun i hi => ?_⟩
      have hby := gridBot_le (n := n) (le_of_lt hi)
      have hty := gridBot_add_le (n := n) hi (le_refl _)
      exact ⟨by rw [fin_ofNat_mk (k := 5) (by omega : 1 < 5), fin_ofNat_mk (Nat.lt_succ_of_le hby)]; simpa [(hBp ⟨i, hi⟩).1.2.1] using hf_in 1 ⟨i, hi⟩ ⟨0, Nat.succ_pos _⟩,
             by rw [fin_ofNat_mk (k := 5) (by omega : 1 < 5), fin_ofNat_mk (Nat.lt_succ_of_le hty)]; simpa [(hBp ⟨i, hi⟩).1.2.2.2.1] using hf_in 1 ⟨i, hi⟩ ⟨3 * n, Nat.lt_succ_self _⟩⟩
    · refine ⟨by rw [fin_ofNat_mk (k := 5) (by omega : 3 < 5), fin_ofNat_mk (Nat.succ_pos _)]; simpa using hf_0 3,
              by rw [fin_ofNat_mk (k := 5) (by omega : 3 < 5), fin_ofNat_mk (Nat.lt_succ_self _)]; simpa using hf_Y 3, fun i hi => ?_⟩
      have hby := gridBot_le (n := n) (le_of_lt hi)
      have hty := gridBot_add_le (n := n) hi (le_refl _)
      exact ⟨by rw [fin_ofNat_mk (k := 5) (by omega : 3 < 5), fin_ofNat_mk (Nat.lt_succ_of_le hby)]; simpa [(hBp ⟨i, hi⟩).2.1.2.1] using hf_in 3 ⟨i, hi⟩ ⟨0, Nat.succ_pos _⟩,
             by rw [fin_ofNat_mk (k := 5) (by omega : 3 < 5), fin_ofNat_mk (Nat.lt_succ_of_le hty)]; simpa [(hBp ⟨i, hi⟩).2.1.2.2.2.1] using hf_in 3 ⟨i, hi⟩ ⟨3 * n, Nat.lt_succ_self _⟩⟩
    · refine ⟨by rw [fin_ofNat_mk (k := 5) (by omega : 4 < 5), fin_ofNat_mk (Nat.succ_pos _)]; simpa using hf_0 4,
              by rw [fin_ofNat_mk (k := 5) (by omega : 4 < 5), fin_ofNat_mk (Nat.lt_succ_self _)]; simpa using hf_Y 4, fun i hi => ?_⟩
      have hby := gridBot_le (n := n) (le_of_lt hi)
      have hty := gridBot_add_le (n := n) hi (le_refl _)
      exact ⟨by rw [fin_ofNat_mk (k := 5) (by omega : 4 < 5), fin_ofNat_mk (Nat.lt_succ_of_le hby)]; simpa [(hBp ⟨i, hi⟩).2.1.1] using hf_in 4 ⟨i, hi⟩ ⟨0, Nat.succ_pos _⟩,
             by rw [fin_ofNat_mk (k := 5) (by omega : 4 < 5), fin_ofNat_mk (Nat.lt_succ_of_le hty)]; simpa [(hBp ⟨i, hi⟩).2.1.2.2.1] using hf_in 4 ⟨i, hi⟩ ⟨3 * n, Nat.lt_succ_self _⟩⟩
  ·
    intro i hi
    have hofi : Fin.ofNat m i = ⟨i, hi⟩ := fin_ofNat_mk hi
    rw [hofi]
    have hby := gridBot_le (n := n) (le_of_lt hi)
    have hty := gridBot_add_le (n := n) hi (le_refl _)
    have hhoriz0 : (∑ x ∈ Finset.range 2,
        (step3 (gridOfMidBlk n m M B (Fin.ofNat 5 (1 + x)) (Fin.ofNat (gridBot n m + 1) (gridBot n i)))
               (gridOfMidBlk n m M B (Fin.ofNat 5 (2 + x)) (Fin.ofNat (gridBot n m + 1) (gridBot n i))) -
         step3 (gridOfMidBlk n m M B (Fin.ofNat 5 (1 + x)) (Fin.ofNat (gridBot n m + 1) (gridBot n i + 3 * n)))
               (gridOfMidBlk n m M B (Fin.ofNat 5 (2 + x)) (Fin.ofNat (gridBot n m + 1) (gridBot n i + 3 * n))))) = 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]; simp only [add_zero]
      have hc1b : gridOfMidBlk n m M B (Fin.ofNat 5 1) (Fin.ofNat (gridBot n m + 1) (gridBot n i)) = 0 := by
        rw [fin_ofNat_mk (k := 5) (by omega : 1 < 5), fin_ofNat_mk (Nat.lt_succ_of_le hby)]
        simpa [(hBp ⟨i, hi⟩).1.2.1] using hf_in 1 ⟨i, hi⟩ ⟨0, Nat.succ_pos _⟩
      have hc3b : gridOfMidBlk n m M B (Fin.ofNat 5 3) (Fin.ofNat (gridBot n m + 1) (gridBot n i)) = 0 := by
        rw [fin_ofNat_mk (k := 5) (by omega : 3 < 5), fin_ofNat_mk (Nat.lt_succ_of_le hby)]
        simpa [(hBp ⟨i, hi⟩).2.1.2.1] using hf_in 3 ⟨i, hi⟩ ⟨0, Nat.succ_pos _⟩
      have hc2b : gridOfMidBlk n m M B (Fin.ofNat 5 2) (Fin.ofNat (gridBot n m + 1) (gridBot n i)) = (M ⟨i, Nat.lt_succ_of_lt hi⟩).2 := by
        rw [fin_ofNat_mk (k := 5) (by omega : 2 < 5), fin_ofNat_mk (Nat.lt_succ_of_le hby)]
        simpa using hf_in 2 ⟨i, hi⟩ ⟨0, Nat.succ_pos _⟩
      have hc1t : gridOfMidBlk n m M B (Fin.ofNat 5 1) (Fin.ofNat (gridBot n m + 1) (gridBot n i + 3 * n)) = 1 := by
        rw [fin_ofNat_mk (k := 5) (by omega : 1 < 5), fin_ofNat_mk (Nat.lt_succ_of_le hty)]
        simpa [(hBp ⟨i, hi⟩).1.2.2.2.1] using hf_in 1 ⟨i, hi⟩ ⟨3 * n, Nat.lt_succ_self _⟩
      have hc3t : gridOfMidBlk n m M B (Fin.ofNat 5 3) (Fin.ofNat (gridBot n m + 1) (gridBot n i + 3 * n)) = 1 := by
        rw [fin_ofNat_mk (k := 5) (by omega : 3 < 5), fin_ofNat_mk (Nat.lt_succ_of_le hty)]
        simpa [(hBp ⟨i, hi⟩).2.1.2.2.2.1] using hf_in 3 ⟨i, hi⟩ ⟨3 * n, Nat.lt_succ_self _⟩
      have hc2t : gridOfMidBlk n m M B (Fin.ofNat 5 2) (Fin.ofNat (gridBot n m + 1) (gridBot n i + 3 * n)) = (M ⟨i + 1, Nat.succ_lt_succ hi⟩).1 := by
        rw [fin_ofNat_mk (k := 5) (by omega : 2 < 5), fin_ofNat_mk (Nat.lt_succ_of_le hty)]
        simpa [show 3 * n ≠ 0 by omega] using hf_in 2 ⟨i, hi⟩ ⟨3 * n, Nat.lt_succ_self _⟩
      rw [hc1b, hc3b, hc2b, hc1t, hc3t, hc2t]
      have hsb := step3_antisymm (Ne.symm (hMp ⟨i, Nat.lt_succ_of_lt hi⟩).2.1)
      have hst := step3_antisymm (Ne.symm (hMp ⟨i + 1, Nat.succ_lt_succ hi⟩).1)
      linarith
    rw [hhoriz0, zero_add]
    have hvert : (∑ j ∈ Finset.range (3 * n),
        (step3 (gridOfMidBlk n m M B (Fin.ofNat 5 3) (Fin.ofNat (gridBot n m + 1) (gridBot n i + j)))
               (gridOfMidBlk n m M B (Fin.ofNat 5 3) (Fin.ofNat (gridBot n m + 1) (gridBot n i + j + 1))) -
         step3 (gridOfMidBlk n m M B (Fin.ofNat 5 1) (Fin.ofNat (gridBot n m + 1) (gridBot n i + j)))
               (gridOfMidBlk n m M B (Fin.ofNat 5 1) (Fin.ofNat (gridBot n m + 1) (gridBot n i + j + 1))))) =
        ladderDisp (3 * n) (B ⟨i, hi⟩).2 - ladderDisp (3 * n) (B ⟨i, hi⟩).1 := by
      dsimp only [ladderDisp]; rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j hj; rw [Finset.mem_range] at hj
      have hj1 : Fin.ofNat (3 * n + 1) j = ⟨j, by omega⟩ := fin_ofNat_mk (by omega)
      have hj2 : Fin.ofNat (3 * n + 1) (j + 1) = ⟨j + 1, by omega⟩ := fin_ofNat_mk (by omega)
      have hy1 : gridBot n i + j ≤ gridBot n m := gridBot_add_le hi (le_of_lt hj)
      have hy2 : gridBot n i + (j + 1) ≤ gridBot n m := gridBot_add_le hi hj
      rw [hj1, hj2, fin_ofNat_mk (k := 5) (by omega : 3 < 5), fin_ofNat_mk (k := 5) (by omega : 1 < 5),
          fin_ofNat_mk (Nat.lt_succ_of_le hy1),
          show gridBot n i + j + 1 = gridBot n i + (j + 1) by omega,
          fin_ofNat_mk (Nat.lt_succ_of_le hy2)]
      have h31 : gridOfMidBlk n m M B ⟨3, by omega⟩ ⟨gridBot n i + j, Nat.lt_succ_of_le hy1⟩ = (B ⟨i, hi⟩).2 1 ⟨j, by omega⟩ := by
        simpa using hf_in 3 ⟨i, hi⟩ ⟨j, by omega⟩
      have h32 : gridOfMidBlk n m M B ⟨3, by omega⟩ ⟨gridBot n i + (j + 1), Nat.lt_succ_of_le hy2⟩ = (B ⟨i, hi⟩).2 1 ⟨j + 1, by omega⟩ := by
        simpa using hf_in 3 ⟨i, hi⟩ ⟨j + 1, by omega⟩
      have h11 : gridOfMidBlk n m M B ⟨1, by omega⟩ ⟨gridBot n i + j, Nat.lt_succ_of_le hy1⟩ = (B ⟨i, hi⟩).1 1 ⟨j, by omega⟩ := by
        simpa using hf_in 1 ⟨i, hi⟩ ⟨j, by omega⟩
      have h12 : gridOfMidBlk n m M B ⟨1, by omega⟩ ⟨gridBot n i + (j + 1), Nat.lt_succ_of_le hy2⟩ = (B ⟨i, hi⟩).1 1 ⟨j + 1, by omega⟩ := by
        simpa using hf_in 1 ⟨i, hi⟩ ⟨j + 1, by omega⟩
      rw [h31, h32, h11, h12]
    rw [hvert]; exact (hBp ⟨i, hi⟩).2.2

open Classical in
private lemma mass_eq_factorized {n m : ℕ} (hn : 0 < n) [NeZero m]
    (word : Fin m → Fin (2 * n)) (t : Fin (2 * n)) :
    (Finset.univ.filter (fun f => gridOk n m f word t)).card =
      3 ^ (m + 1) * ∏ i : Fin m,
        KshiftMod n ⟨((t.val + 2 * n - (word i).val) + n) % (2 * n), Nat.mod_lt _ (by omega)⟩ := by
  let MidPair := Finset.univ.filter (fun ab : Fin 3 × Fin 3 => ab.1 ≠ 1 ∧ ab.2 ≠ 0 ∧ ab.1 ≠ ab.2)
  have hMidCard : MidPair.card = 3 := by decide
  let Blk (i : Fin m) := Finset.univ.filter
    (fun pL : (Fin 2 → Fin (3 * n + 1) → Fin 3) × (Fin 2 → Fin (3 * n + 1) → Fin 3) =>
      isLadder (3 * n) pL.1 ∧ isLadder (3 * n) pL.2 ∧
      (ladderDisp (3 * n) pL.2 - ladderDisp (3 * n) pL.1) % (6 * ((2 * n : ℕ) : ℤ)) =
        (6 * ((n : ℤ) - ((word i).val : ℤ) + (t.val : ℤ))) % (6 * ((2 * n : ℕ) : ℤ)))
  have hBlkCard : ∀ i : Fin m, (Blk i).card =
      KshiftMod n ⟨((t.val + 2 * n - (word i).val) + n) % (2 * n), Nat.mod_lt _ (by omega)⟩ := by
    intro i
    let r : Fin (2 * n) := ⟨(t.val + 2 * n - (word i).val) % (2 * n), Nat.mod_lt _ (by omega)⟩
    have hmod_eq : (6 * ((n : ℤ) + (r.val : ℤ))) % (6 * ((2 * n : ℕ) : ℤ)) =
        (6 * ((n : ℤ) - ((word i).val : ℤ) + (t.val : ℤ))) % (6 * ((2 * n : ℕ) : ℤ)) := by
      have hw : (word i).val < 2 * n := (word i).isLt
      have hr : (r.val : ℤ) % ((2 * n : ℕ) : ℤ) = ((t.val : ℤ) - ((word i).val : ℤ)) % ((2 * n : ℕ) : ℤ) := by
        have h1 : (r.val : ℤ) = ((t.val + 2 * n - (word i).val : ℕ) : ℤ) % ((2 * n : ℕ) : ℤ) := by
          dsimp only [r]; exact_mod_cast rfl
        have h2 : ((t.val + 2 * n - (word i).val : ℕ) : ℤ) = ((t.val : ℤ) - ((word i).val : ℤ)) + ((2 * n : ℕ) : ℤ) := by omega
        rw [h1, h2, Int.emod_emod, Int.add_emod_right]
      rw [Int.mul_emod_mul_of_pos _ _ (by norm_num : (0 : ℤ) < 6),
          Int.mul_emod_mul_of_pos _ _ (by norm_num : (0 : ℤ) < 6)]
      congr 1; rw [Int.add_emod, hr, ← Int.add_emod]; congr 1; ring
    have hset : Blk i = Finset.univ.filter (fun pL =>
        isLadder (3 * n) pL.1 ∧ isLadder (3 * n) pL.2 ∧
        (ladderDisp (3 * n) pL.2 - ladderDisp (3 * n) pL.1) % (6 * ((2 * n : ℕ) : ℤ)) =
          (6 * ((n : ℤ) + (r.val : ℤ))) % (6 * ((2 * n : ℕ) : ℤ))) := by
      ext pL; simp only [Blk, Finset.mem_filter, Finset.mem_univ, true_and, hmod_eq]
    rw [hset, block_pair_count hn r]
    congr 1; apply Fin.ext; dsimp only [r]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  let Target := (Fintype.piFinset (fun _ : Fin (m + 1) => MidPair)) ×ˢ
                (Fintype.piFinset (fun i : Fin m => Blk i))
  have hTargetCard : Target.card = 3 ^ (m + 1) * ∏ i : Fin m,
      KshiftMod n ⟨((t.val + 2 * n - (word i).val) + n) % (2 * n), Nat.mod_lt _ (by omega)⟩ := by
    dsimp only [Target]; rw [Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset]
    simp [hMidCard, hBlkCard]
  rw [← hTargetCard]
  apply Finset.card_bij (fun f _ => (gridToMid n m f, gridToBlk n m f))
  · intro f hf; rw [Finset.mem_filter] at hf
    dsimp only [Target]; rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
    exact ⟨fun q => Finset.mem_filter.mpr ⟨Finset.mem_univ _, gridOk_toMid hf.2 q⟩,
           fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, gridOk_toBlk hf.2 i⟩⟩
  · intro f1 hf1 f2 hf2 heq
    rw [Finset.mem_filter] at hf1 hf2
    exact gridOk_inj hf1.2 hf2.2 (congrArg Prod.fst heq) (congrArg Prod.snd heq)
  · rintro ⟨M, B⟩ hMB
    dsimp only [Target] at hMB; rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at hMB
    obtain ⟨hok, htoM, htoB⟩ := gridOfMidBlk_ok hn word t M B
      (fun q => (Finset.mem_filter.mp (hMB.1 q)).2) (fun i => (Finset.mem_filter.mp (hMB.2 i)).2)
    exact ⟨gridOfMidBlk n m M B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hok⟩, Prod.ext htoM htoB⟩

private lemma indicator_autocorr_antitone (R1 R2 : ℕ) (u : ℕ) :
    (∑ j ∈ Finset.Icc (-(R1 + R2 + u + 1 : ℤ)) (R1 + R2 + u + 1 : ℤ),
      (if |j| ≤ (R1 : ℤ) then (1 : ℕ) else 0) * (if |j + (u + 1 : ℕ)| ≤ (R2 : ℤ) then 1 else 0)) ≤
    (∑ j ∈ Finset.Icc (-(R1 + R2 + u + 1 : ℤ)) (R1 + R2 + u + 1 : ℤ),
      (if |j| ≤ (R1 : ℤ) then (1 : ℕ) else 0) * (if |j + (u : ℕ)| ≤ (R2 : ℤ) then 1 else 0)) := by

  have hcard : ∀ (w : ℕ), w ≤ u + 1 →
      (∑ j ∈ Finset.Icc (-(R1 + R2 + u + 1 : ℤ)) (R1 + R2 + u + 1 : ℤ),
        (if |j| ≤ (R1 : ℤ) then (1 : ℕ) else 0) * (if |j + (w : ℕ)| ≤ (R2 : ℤ) then 1 else 0)) =
      (Finset.Icc (max (-(R1 : ℤ)) (-(R2 : ℤ) - (w : ℤ))) (min (R1 : ℤ) ((R2 : ℤ) - (w : ℤ)))).card := by
    intro w hw
    have hsub : Finset.Icc (max (-(R1 : ℤ)) (-(R2 : ℤ) - (w : ℤ))) (min (R1 : ℤ) ((R2 : ℤ) - (w : ℤ))) =
        (Finset.Icc (-(R1 + R2 + u + 1 : ℤ)) (R1 + R2 + u + 1 : ℤ)).filter
          (fun j : ℤ => |j| ≤ (R1 : ℤ) ∧ |j + (w : ℤ)| ≤ (R2 : ℤ)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_filter, abs_le]
      omega
    rw [hsub, Finset.card_filter]
    apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp_all
  rw [hcard (u + 1) (le_refl _), hcard u (by omega)]
  simp only [Int.card_Icc]; omega

private lemma indicator_half_autocorr_antitone (R1 R2 : ℕ) (u : ℕ) :
    (∑ j ∈ Finset.Icc (-(R1 + R2 + u + 2 : ℤ)) (R1 + R2 + u + 2 : ℤ),
      (if -(R1 : ℤ) - 1 ≤ j ∧ j ≤ (R1 : ℤ) then (1 : ℕ) else 0) *
      (if -(R2 : ℤ) - 1 ≤ j + (u + 1 : ℕ) ∧ j + (u + 1 : ℕ) ≤ (R2 : ℤ) then 1 else 0)) ≤
    (∑ j ∈ Finset.Icc (-(R1 + R2 + u + 2 : ℤ)) (R1 + R2 + u + 2 : ℤ),
      (if -(R1 : ℤ) - 1 ≤ j ∧ j ≤ (R1 : ℤ) then (1 : ℕ) else 0) *
      (if -(R2 : ℤ) - 1 ≤ j + (u : ℕ) ∧ j + (u : ℕ) ≤ (R2 : ℤ) then 1 else 0)) := by
  have hcard : ∀ (w : ℕ), w ≤ u + 1 →
      (∑ j ∈ Finset.Icc (-(R1 + R2 + u + 2 : ℤ)) (R1 + R2 + u + 2 : ℤ),
        (if -(R1 : ℤ) - 1 ≤ j ∧ j ≤ (R1 : ℤ) then (1 : ℕ) else 0) *
        (if -(R2 : ℤ) - 1 ≤ j + (w : ℕ) ∧ j + (w : ℕ) ≤ (R2 : ℤ) then 1 else 0)) =
      (Finset.Icc (max (-(R1 : ℤ) - 1) (-(R2 : ℤ) - 1 - (w : ℤ))) (min (R1 : ℤ) ((R2 : ℤ) - (w : ℤ)))).card := by
    intro w hw
    have hsub : Finset.Icc (max (-(R1 : ℤ) - 1) (-(R2 : ℤ) - 1 - (w : ℤ))) (min (R1 : ℤ) ((R2 : ℤ) - (w : ℤ))) =
        (Finset.Icc (-(R1 + R2 + u + 2 : ℤ)) (R1 + R2 + u + 2 : ℤ)).filter
          (fun j : ℤ => (-(R1 : ℤ) - 1 ≤ j ∧ j ≤ (R1 : ℤ)) ∧ (-(R2 : ℤ) - 1 ≤ j + (w : ℤ) ∧ j + (w : ℤ) ≤ (R2 : ℤ))) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
    rw [hsub, Finset.card_filter]
    apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp_all
  rw [hcard (u + 1) (le_refl _), hcard u (by omega)]
  simp only [Int.card_Icc]; omega

private lemma Kshift_antitone (n : ℕ) (u : ℕ) : Kshift n (u + 1 : ℕ) ≤ Kshift n (u : ℕ) := by

  by_cases hn0 : n = 0
  · subst hn0; simp [Kshift]
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  set M := n + u + 2
  rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
  ·
    let a : ℤ → ℕ := fun j => trin (3 * n) (3 * (2 * j + 1))
    have ha_sym : ∀ j : ℤ, a (-1 - j) = a j := by
      intro j; dsimp only [a]; have : 3 * (2 * (-1 - j) + 1) = -(3 * (2 * j + 1)) := by ring
      rw [this, trin_neg]
    have ha_anti : ∀ R : ℕ, a (R + 1 : ℕ) ≤ a (R : ℕ) := by
      intro R; dsimp only [a]; exact trin_antitone_le (3 * n) (by omega) (by push_cast; omega)
    have ha_zero : ∀ j : ℤ, (r : ℤ) ≤ j → a j = 0 := by
      intro j hj; dsimp only [a]; exact trin_eq_zero_of_gt (3 * n) _ (by rw [abs_of_nonneg (by omega)]; omega)
    have ha_layer : ∀ j : ℤ, a j = ∑ R ∈ Finset.range r, (a R - a (R + 1 : ℕ)) *
        (if -(R : ℤ) - 1 ≤ j ∧ j ≤ (R : ℤ) then 1 else 0) := by
      intro j

      wlog hj : 0 ≤ j generalizing j
      · have hsym := this (-1 - j) (by omega)
        rw [ha_sym] at hsym; rw [hsym]
        apply Finset.sum_congr rfl; intro R _; congr 1; split_ifs <;> omega
      obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hj
      have htel : ∀ t : ℕ, a q = a (q + t : ℕ) + ∑ R ∈ Finset.Ico q (q + t), (a R - a (R + 1 : ℕ)) := by
        intro t; induction t with
        | zero => simp
        | succ t ih =>
          rw [show q + (t + 1) = (q + t) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
          have hle := ha_anti (q + t)
          omega
      by_cases hqr : q < r
      · have h1 := htel (r - q)
        have hsub : q + (r - q) = r := by omega
        rw [hsub, ha_zero r (le_refl _), zero_add] at h1
        rw [h1]
        have h2 : (∑ R ∈ Finset.range r, (a R - a (R + 1 : ℕ)) *
            (if -(R : ℤ) - 1 ≤ (q : ℤ) ∧ (q : ℤ) ≤ (R : ℤ) then 1 else 0)) =
            ∑ R ∈ (Finset.range r).filter (fun R => q ≤ R), (a R - a (R + 1 : ℕ)) := by
          rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro R _; split_ifs <;> omega
        rw [h2]; congr 1; ext R; simp [Finset.mem_Ico, Finset.mem_range]; omega
      · rw [ha_zero q (by omega)]; symm; apply Finset.sum_eq_zero; intro R hR
        rw [Finset.mem_range] at hR; rw [if_neg (by omega), mul_zero]
    have hK_eq : ∀ (w : ℕ), w ≤ u + 1 →
        Kshift n (w : ℕ) = ∑ j ∈ Finset.Icc (-(2 * r + u + 2 : ℤ)) (2 * r + u + 2 : ℤ), a j * a (j + (w : ℕ)) := by
      intro w hw; dsimp only [Kshift]
      rw [← Finset.sum_filter]
      symm
      rw [← Finset.sum_subset (s₁ := Finset.Icc (-(r : ℤ)) ((r : ℤ) - 1))
        (by intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega)
        (by intro j _ hj; rw [Finset.mem_Icc] at hj; push_neg at hj
            rcases lt_or_ge j (-(r : ℤ)) with hlt | hge
            · have : a j = 0 := by rw [← ha_sym j]; exact ha_zero _ (by omega)
              rw [this, zero_mul]
            · rw [ha_zero j (by omega), zero_mul])]
      apply Finset.sum_bij (fun j _ => 2 * j + 1)
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_filter, Finset.mem_Icc]; omega
      · intro j1 _ j2 _ h; omega
      · intro k hk; rw [Finset.mem_filter, Finset.mem_Icc] at hk
        refine ⟨(k - 1) / 2, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro j _; dsimp only [a]; congr 2; ring
    have hexpand : ∀ w : ℕ, (∑ j ∈ Finset.Icc (-(2 * r + u + 2 : ℤ)) (2 * r + u + 2 : ℤ), a j * a (j + (w : ℕ))) =
        ∑ j ∈ Finset.Icc (-(2 * r + u + 2 : ℤ)) (2 * r + u + 2 : ℤ),
          (∑ R1 ∈ Finset.range r, (a R1 - a (R1 + 1 : ℕ)) * (if -(R1 : ℤ) - 1 ≤ j ∧ j ≤ (R1 : ℤ) then 1 else 0)) *
          (∑ R2 ∈ Finset.range r, (a R2 - a (R2 + 1 : ℕ)) * (if -(R2 : ℤ) - 1 ≤ j + (w : ℕ) ∧ j + (w : ℕ) ≤ (R2 : ℤ) then 1 else 0)) := fun w =>
      Finset.sum_congr rfl fun j _ => by rw [ha_layer j, ha_layer (j + (w : ℕ))]
    rw [hK_eq (u + 1) (le_refl _), hK_eq u (by omega), hexpand (u + 1), hexpand u]
    have hswap : ∀ w : ℕ, (∑ j ∈ Finset.Icc (-(2 * r + u + 2 : ℤ)) (2 * r + u + 2 : ℤ),
        (∑ R1 ∈ Finset.range r, (a R1 - a (R1 + 1 : ℕ)) * (if -(R1 : ℤ) - 1 ≤ j ∧ j ≤ (R1 : ℤ) then 1 else 0)) *
        (∑ R2 ∈ Finset.range r, (a R2 - a (R2 + 1 : ℕ)) * (if -(R2 : ℤ) - 1 ≤ j + (w : ℕ) ∧ j + (w : ℕ) ≤ (R2 : ℤ) then 1 else 0))) =
        ∑ R1 ∈ Finset.range r, ∑ R2 ∈ Finset.range r, (a R1 - a (R1 + 1 : ℕ)) * (a R2 - a (R2 + 1 : ℕ)) *
          ∑ j ∈ Finset.Icc (-(2 * r + u + 2 : ℤ)) (2 * r + u + 2 : ℤ),
            (if -(R1 : ℤ) - 1 ≤ j ∧ j ≤ (R1 : ℤ) then 1 else 0) *
            (if -(R2 : ℤ) - 1 ≤ j + (w : ℕ) ∧ j + (w : ℕ) ≤ (R2 : ℤ) then 1 else 0) := by
      intro w
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro R1 _
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro R2 _
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hswap (u + 1), hswap u]
    apply Finset.sum_le_sum; intro R1 hR1; apply Finset.sum_le_sum; intro R2 hR2
    rw [Finset.mem_range] at hR1 hR2
    apply Nat.mul_le_mul_left
    have hdom : ∀ w : ℕ, w ≤ u + 1 →
        (∑ j ∈ Finset.Icc (-(2 * r + u + 2 : ℤ)) (2 * r + u + 2 : ℤ),
          (if -(R1 : ℤ) - 1 ≤ j ∧ j ≤ (R1 : ℤ) then (1 : ℕ) else 0) *
          (if -(R2 : ℤ) - 1 ≤ j + (w : ℕ) ∧ j + (w : ℕ) ≤ (R2 : ℤ) then 1 else 0)) =
        (∑ j ∈ Finset.Icc (-(R1 + R2 + u + 2 : ℤ)) (R1 + R2 + u + 2 : ℤ),
          (if -(R1 : ℤ) - 1 ≤ j ∧ j ≤ (R1 : ℤ) then (1 : ℕ) else 0) *
          (if -(R2 : ℤ) - 1 ≤ j + (w : ℕ) ∧ j + (w : ℕ) ≤ (R2 : ℤ) then 1 else 0)) := by
      intro w hw; symm
      apply Finset.sum_subset (by intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega)
      intro j _ hj; rw [Finset.mem_Icc] at hj; split_ifs <;> omega
    rw [hdom (u + 1) (le_refl _), hdom u (by omega)]
    exact indicator_half_autocorr_antitone R1 R2 u
  ·
    let a : ℤ → ℕ := fun j => trin (3 * n) (3 * (2 * j))
    have ha_sym : ∀ j : ℤ, a (-j) = a j := by
      intro j; dsimp only [a]; have : 3 * (2 * (-j)) = -(3 * (2 * j)) := by ring
      rw [this, trin_neg]
    have ha_anti : ∀ R : ℕ, a (R + 1 : ℕ) ≤ a (R : ℕ) := by
      intro R; dsimp only [a]; exact trin_antitone_le (3 * n) (by omega) (by push_cast; omega)
    have ha_zero : ∀ j : ℤ, (r + 1 : ℤ) ≤ j → a j = 0 := by
      intro j hj; dsimp only [a]; exact trin_eq_zero_of_gt (3 * n) _ (by rw [abs_of_nonneg (by omega)]; omega)
    have ha_layer : ∀ j : ℤ, a j = ∑ R ∈ Finset.range (r + 1), (a R - a (R + 1 : ℕ)) *
        (if |j| ≤ (R : ℤ) then 1 else 0) := by
      intro j
      wlog hj : 0 ≤ j generalizing j
      · have hsym := this (-j) (by omega)
        rw [ha_sym] at hsym; rw [hsym]
        apply Finset.sum_congr rfl; intro R _; rw [abs_neg]
      obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hj
      have htel : ∀ t : ℕ, a q = a (q + t : ℕ) + ∑ R ∈ Finset.Ico q (q + t), (a R - a (R + 1 : ℕ)) := by
        intro t; induction t with
        | zero => simp
        | succ t ih =>
          rw [show q + (t + 1) = (q + t) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
          have hle := ha_anti (q + t)
          omega
      by_cases hqr : q < r + 1
      · have h1 := htel (r + 1 - q)
        have hsub : q + (r + 1 - q) = r + 1 := by omega
        rw [hsub, ha_zero (r + 1 : ℕ) (by push_cast; omega), zero_add] at h1
        rw [h1]
        have h2 : (∑ R ∈ Finset.range (r + 1), (a R - a (R + 1 : ℕ)) * (if |(q : ℤ)| ≤ (R : ℤ) then 1 else 0)) =
            ∑ R ∈ (Finset.range (r + 1)).filter (fun R => q ≤ R), (a R - a (R + 1 : ℕ)) := by
          rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro R _
          rw [abs_of_nonneg (Int.natCast_nonneg q)]; split_ifs <;> omega
        rw [h2]; congr 1; ext R; simp [Finset.mem_Ico, Finset.mem_range]; omega
      · rw [ha_zero q (by omega)]; symm; apply Finset.sum_eq_zero; intro R hR
        rw [Finset.mem_range] at hR; rw [abs_of_nonneg (Int.natCast_nonneg q), if_neg (by omega), mul_zero]
    have hK_eq : ∀ (w : ℕ), w ≤ u + 1 →
        Kshift n (w : ℕ) = ∑ j ∈ Finset.Icc (-(2 * r + u + 3 : ℤ)) (2 * r + u + 3 : ℤ), a j * a (j + (w : ℕ)) := by
      intro w hw; dsimp only [Kshift]
      rw [← Finset.sum_filter]
      symm
      rw [← Finset.sum_subset (s₁ := Finset.Icc (-(r : ℤ)) (r : ℤ))
        (by intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega)
        (by intro j _ hj; rw [Finset.mem_Icc] at hj; push_neg at hj
            rcases lt_or_ge j (-(r : ℤ)) with hlt | hge
            · have : a j = 0 := by rw [← ha_sym j]; exact ha_zero _ (by omega)
              rw [this, zero_mul]
            · rw [ha_zero j (by omega), zero_mul])]
      apply Finset.sum_bij (fun j _ => 2 * j)
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_filter, Finset.mem_Icc]; omega
      · intro j1 _ j2 _ h; omega
      · intro k hk; rw [Finset.mem_filter, Finset.mem_Icc] at hk
        refine ⟨k / 2, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro j _; dsimp only [a]; congr 2; ring
    have hexpand : ∀ w : ℕ, (∑ j ∈ Finset.Icc (-(2 * r + u + 3 : ℤ)) (2 * r + u + 3 : ℤ), a j * a (j + (w : ℕ))) =
        ∑ j ∈ Finset.Icc (-(2 * r + u + 3 : ℤ)) (2 * r + u + 3 : ℤ),
          (∑ R1 ∈ Finset.range (r + 1), (a R1 - a (R1 + 1 : ℕ)) * (if |j| ≤ (R1 : ℤ) then 1 else 0)) *
          (∑ R2 ∈ Finset.range (r + 1), (a R2 - a (R2 + 1 : ℕ)) * (if |j + (w : ℕ)| ≤ (R2 : ℤ) then 1 else 0)) := fun w =>
      Finset.sum_congr rfl fun j _ => by rw [ha_layer j, ha_layer (j + (w : ℕ))]
    rw [hK_eq (u + 1) (le_refl _), hK_eq u (by omega), hexpand (u + 1), hexpand u]
    have hswap : ∀ w : ℕ, (∑ j ∈ Finset.Icc (-(2 * r + u + 3 : ℤ)) (2 * r + u + 3 : ℤ),
        (∑ R1 ∈ Finset.range (r + 1), (a R1 - a (R1 + 1 : ℕ)) * (if |j| ≤ (R1 : ℤ) then 1 else 0)) *
        (∑ R2 ∈ Finset.range (r + 1), (a R2 - a (R2 + 1 : ℕ)) * (if |j + (w : ℕ)| ≤ (R2 : ℤ) then 1 else 0))) =
        ∑ R1 ∈ Finset.range (r + 1), ∑ R2 ∈ Finset.range (r + 1), (a R1 - a (R1 + 1 : ℕ)) * (a R2 - a (R2 + 1 : ℕ)) *
          ∑ j ∈ Finset.Icc (-(2 * r + u + 3 : ℤ)) (2 * r + u + 3 : ℤ),
            (if |j| ≤ (R1 : ℤ) then 1 else 0) * (if |j + (w : ℕ)| ≤ (R2 : ℤ) then 1 else 0) := by
      intro w
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro R1 _
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro R2 _
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hswap (u + 1), hswap u]
    apply Finset.sum_le_sum; intro R1 hR1; apply Finset.sum_le_sum; intro R2 hR2
    rw [Finset.mem_range] at hR1 hR2
    apply Nat.mul_le_mul_left
    have hdom : ∀ w : ℕ, w ≤ u + 1 →
        (∑ j ∈ Finset.Icc (-(2 * r + u + 3 : ℤ)) (2 * r + u + 3 : ℤ),
          (if |j| ≤ (R1 : ℤ) then (1 : ℕ) else 0) * (if |j + (w : ℕ)| ≤ (R2 : ℤ) then 1 else 0)) =
        (∑ j ∈ Finset.Icc (-(R1 + R2 + u + 1 : ℤ)) (R1 + R2 + u + 1 : ℤ),
          (if |j| ≤ (R1 : ℤ) then (1 : ℕ) else 0) * (if |j + (w : ℕ)| ≤ (R2 : ℤ) then 1 else 0)) := by
      intro w hw; symm
      apply Finset.sum_subset (by intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega)
      intro j _ hj; rw [Finset.mem_Icc] at hj; split_ifs <;> (try simp only [abs_le] at *; omega)
    rw [hdom (u + 1) (le_refl _), hdom u (by omega)]
    exact indicator_autocorr_antitone R1 R2 u

private lemma Kshift_antitone_le (n : ℕ) {u1 u2 : ℕ} (hle : u1 ≤ u2) : Kshift n u2 ≤ Kshift n u1 := by
  induction hle with
  | refl => exact le_refl _
  | step _ ih => exact le_trans (Kshift_antitone n _) ih

private lemma alt_sum_le_peak {n : ℕ} (hn : 0 < n) (f : ℕ → ℝ)
    (hanti : ∀ u < n, f (u + 1) ≤ f u) (hzero : f n = 0) :
    (∑ r : Fin (2 * n), (-1 : ℝ) ^ r.val * f (if r.val ≤ n then r.val else 2 * n - r.val)) ≤ f 0 := by
  have hsplit : (∑ r : Fin (2 * n), (-1 : ℝ) ^ r.val * f (if r.val ≤ n then r.val else 2 * n - r.val)) =
      f 0 + 2 * ∑ u ∈ Finset.Ico 1 n, (-1 : ℝ) ^ u * f u := by
    let g1 : ℕ → Fin (2 * n) := fun u => ⟨u % (2 * n), Nat.mod_lt _ (by omega)⟩
    let g2 : ℕ → Fin (2 * n) := fun u => ⟨(2 * n - u) % (2 * n), Nat.mod_lt _ (by omega)⟩
    have hg1 : ∀ u ∈ Finset.Ico 1 n, (g1 u).val = u := fun u hu => by
      rw [Finset.mem_Ico] at hu; exact Nat.mod_eq_of_lt (by omega)
    have hg2 : ∀ u ∈ Finset.Ico 1 n, (g2 u).val = 2 * n - u := fun u hu => by
      rw [Finset.mem_Ico] at hu; exact Nat.mod_eq_of_lt (by omega)
    have h1 : (Finset.univ : Finset (Fin (2 * n))) =
        {⟨0, by omega⟩, ⟨n, by omega⟩} ∪ ((Finset.Ico 1 n).image g1) ∪ ((Finset.Ico 1 n).image g2) := by
      ext r; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, true_iff]
      rcases Nat.eq_zero_or_pos r.val with h0 | hp
      · left; left; left; exact Fin.ext h0
      · rcases lt_trichotomy r.val n with hlt | heq | hgt
        · left; right; exact ⟨r.val, Finset.mem_Ico.mpr ⟨hp, hlt⟩, Fin.ext (hg1 r.val (Finset.mem_Ico.mpr ⟨hp, hlt⟩))⟩
        · left; left; right; exact Fin.ext heq
        · right
          have hmem : 2 * n - r.val ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          exact ⟨2 * n - r.val, hmem, Fin.ext (by rw [hg2 _ hmem]; omega)⟩
    have hd1 : Disjoint ({⟨0, by omega⟩, ⟨n, by omega⟩} : Finset (Fin (2 * n))) ((Finset.Ico 1 n).image g1) := by
      rw [Finset.disjoint_left]; intro r h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at h1 h2
      rcases h2 with ⟨u, hu, rfl⟩; have hv := hg1 u hu; rw [Finset.mem_Ico] at hu
      rcases h1 with h1 | h1 <;> (have := congrArg Fin.val h1; dsimp only at this; omega)
    have hd2 : Disjoint ({⟨0, by omega⟩, ⟨n, by omega⟩} ∪ (Finset.Ico 1 n).image g1) ((Finset.Ico 1 n).image g2) := by
      rw [Finset.disjoint_left]; intro r h1 h2
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at h1 h2
      rcases h2 with ⟨u, hu, rfl⟩; have hvu := hg2 u hu; rw [Finset.mem_Ico] at hu
      rcases h1 with (h1 | h1) | ⟨v, hv, h1⟩
      · have := congrArg Fin.val h1; dsimp only at this; omega
      · have := congrArg Fin.val h1; dsimp only at this; omega
      · have hvv := hg1 v hv; rw [Finset.mem_Ico] at hv; have := congrArg Fin.val h1; omega
    have hne0n : (⟨0, by omega⟩ : Fin (2 * n)) ≠ ⟨n, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
    conv_lhs => rw [h1]
    rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_pair hne0n]
    have hi1 : Set.InjOn g1 (Finset.Ico 1 n) := by
      intro a ha b hb h; have := congrArg Fin.val h; rw [hg1 a ha, hg1 b hb] at this; exact this
    have hi2 : Set.InjOn g2 (Finset.Ico 1 n) := by
      intro a ha b hb h; have := congrArg Fin.val h; rw [hg2 a ha, hg2 b hb] at this
      simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb; omega
    rw [Finset.sum_image hi1, Finset.sum_image hi2]
    simp only [pow_zero, one_mul, Nat.zero_le, ↓reduceIte, le_refl, hzero, mul_zero, add_zero]
    have hs1 : (∑ u ∈ Finset.Ico 1 n, (-1 : ℝ) ^ (g1 u).val * f (if (g1 u).val ≤ n then (g1 u).val else 2 * n - (g1 u).val)) =
        ∑ u ∈ Finset.Ico 1 n, (-1 : ℝ) ^ u * f u := by
      apply Finset.sum_congr rfl; intro u hu; rw [hg1 u hu]; rw [Finset.mem_Ico] at hu; rw [if_pos (le_of_lt hu.2)]
    have hs2 : (∑ u ∈ Finset.Ico 1 n, (-1 : ℝ) ^ (g2 u).val * f (if (g2 u).val ≤ n then (g2 u).val else 2 * n - (g2 u).val)) =
        ∑ u ∈ Finset.Ico 1 n, (-1 : ℝ) ^ u * f u := by
      apply Finset.sum_congr rfl; intro u hu; rw [hg2 u hu]; rw [Finset.mem_Ico] at hu
      rw [if_neg (by omega), show 2 * n - (2 * n - u) = u by omega]
      have hpow : (-1 : ℝ) ^ (2 * n - u) = (-1 : ℝ) ^ u := by
        have h1 : 2 * n - u + u = 2 * n := by omega
        have h2 : (-1 : ℝ) ^ (2 * n - u) * (-1 : ℝ) ^ u = 1 := by
          rw [← pow_add, h1, pow_mul]; norm_num
        have h3 : (-1 : ℝ) ^ u * (-1 : ℝ) ^ u = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
        linear_combination h2 * (-1 : ℝ) ^ u - h3 * (-1 : ℝ) ^ (2 * n - u)
      rw [hpow]
    rw [hs1, hs2]; ring
  rw [hsplit]
  have hnonpos : ∑ u ∈ Finset.Ico 1 n, (-1 : ℝ) ^ u * f u ≤ 0 := by

    have hfront : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ n → a % 2 = 1 →
        ∑ u ∈ Finset.Ico a b, (-1 : ℝ) ^ u * f u ≤ 0 := by
      intro a b ha hab hbn hodd
      have hlen : ∀ d : ℕ, ∀ a' : ℕ, 1 ≤ a' → a' + d ≤ n → a' % 2 = 1 →
          ∑ u ∈ Finset.Ico a' (a' + d), (-1 : ℝ) ^ u * f u ≤ 0 := by
        intro d
        induction d using Nat.strong_induction_on with
        | _ d ih =>
          intro a' ha' had hodd'
          rcases d with _ | _ | d
          · simp
          · simp only [Nat.Ico_succ_singleton, Finset.sum_singleton]
            obtain ⟨j, hj⟩ := Nat.odd_iff.mpr hodd'
            have h1 : (-1 : ℝ) ^ a' = -1 := by rw [hj, pow_add, pow_mul]; norm_num
            rw [h1]
            have hfnn : 0 ≤ f a' := by
              rw [← hzero]
              have hdec : ∀ t : ℕ, a' + t ≤ n → f (a' + t) ≤ f a' := by
                intro t; induction t with
                | zero => intro _; simp
                | succ t iht => intro ht; exact le_trans (hanti (a' + t) (by omega)) (iht (by omega))
              have := hdec (n - a') (by omega); rwa [show a' + (n - a') = n by omega] at this
            linarith
          · have hsp : Finset.Ico a' (a' + (d + 2)) = {a', a' + 1} ∪ Finset.Ico (a' + 2) (a' + (d + 2)) := by
              ext u; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; omega
            have hdisj : Disjoint ({a', a' + 1} : Finset ℕ) (Finset.Ico (a' + 2) (a' + (d + 2))) := by
              rw [Finset.disjoint_left]; intro u h1 h2
              simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico] at h1 h2; omega
            rw [hsp, Finset.sum_union hdisj, Finset.sum_pair (by omega)]
            obtain ⟨j, hj⟩ := Nat.odd_iff.mpr hodd'
            have h1 : (-1 : ℝ) ^ a' = -1 := by rw [hj, pow_add, pow_mul]; norm_num
            have h2 : (-1 : ℝ) ^ (a' + 1) = 1 := by
              rw [hj, show 2 * j + 1 + 1 = 2 * (j + 1) by omega, pow_mul]; norm_num
            rw [h1, h2]
            have hstep := hanti a' (by omega)
            have htail := ih d (by omega) (a' + 2) (by omega) (by omega) (by omega)
            rw [show a' + 2 + d = a' + (d + 2) by omega] at htail
            linarith
      have := hlen (b - a) a ha (by omega) hodd
      rwa [show a + (b - a) = b by omega] at this
    exact hfront 1 n (le_refl 1) hn (le_refl n) rfl
  linarith

private noncomputable def dftZeta (n ξ : ℕ) (z : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (z : ℂ) / ((2 * n : ℕ) : ℂ))

private lemma dftZeta_per {n : ℕ} (hn : 0 < n) (ξ : ℕ) {z1 z2 : ℤ}
    (hmod : z1 % ((2 * n : ℕ) : ℤ) = z2 % ((2 * n : ℕ) : ℤ)) :
    dftZeta n ξ z1 = dftZeta n ξ z2 := by
  have hdv : ((2 * n : ℕ) : ℤ) ∣ (z1 - z2) :=
    Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
  obtain ⟨q, hq⟩ := hdv
  have h1 : z1 = z2 + ((2 * n : ℕ) : ℤ) * q := by omega
  dsimp only [dftZeta]; rw [h1]; push_cast
  have hp0 : ((2 * n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : 2 * ↑Real.pi * Complex.I * ↑ξ * (↑z2 + 2 * ↑n * ↑q) / (2 * ↑n) =
      2 * ↑Real.pi * Complex.I * ↑ξ * ↑z2 / (2 * ↑n) + ↑((ξ : ℤ) * q) * (2 * ↑Real.pi * Complex.I) := by
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma dftZeta_orth {n : ℕ} (hn : 0 < n) (z : ℤ) :
    (∑ ξ : Fin (2 * n), dftZeta n ξ.val z) =
      if z % ((2 * n : ℕ) : ℤ) = 0 then ((2 * n : ℕ) : ℂ) else 0 := by
  by_cases hz : z % ((2 * n : ℕ) : ℤ) = 0
  · rw [if_pos hz]
    have h1 : ∀ ξ : Fin (2 * n), dftZeta n ξ.val z = 1 := fun ξ => by
      rw [dftZeta_per hn ξ.val (z2 := 0) (by simpa using hz)]; simp [dftZeta]
    simp [h1]
  · rw [if_neg hz]
    let ω : ℂ := dftZeta n 1 z
    have hp0 : ((2 * n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hω_ne : ω ≠ 1 := by
      intro h1; dsimp only [ω, dftZeta] at h1
      rw [Complex.exp_eq_one_iff] at h1; rcases h1 with ⟨k, hk⟩
      have hpi : (2 : ℂ) * ↑Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hz_eq : (z : ℂ) = (k : ℂ) * ((2 * n : ℕ) : ℂ) := by
        have hmul := congrArg (· * ((2 * n : ℕ) : ℂ)) hk
        simp only [Nat.cast_one, mul_one, div_mul_cancel₀ _ hp0] at hmul
        exact mul_left_cancel₀ hpi (by linear_combination hmul)
      have hz_int : z = k * ((2 * n : ℕ) : ℤ) := by exact_mod_cast hz_eq
      apply hz; rw [hz_int, Int.mul_emod_left]
    have hω_p : ω ^ (2 * n) = 1 := by
      dsimp only [ω, dftZeta]; rw [← Complex.exp_nat_mul]
      have harg : ((2 * n : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I * ↑(1 : ℕ) * ↑z / ((2 * n : ℕ) : ℂ)) =
          (z : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        simp only [Nat.cast_one, mul_one]; field_simp
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom : (∑ ξ : Fin (2 * n), dftZeta n ξ.val z) = ∑ ξ ∈ Finset.range (2 * n), ω ^ ξ := by
      rw [Fin.sum_univ_eq_sum_range (fun ξ : ℕ => dftZeta n ξ z)]
      apply Finset.sum_congr rfl; intro ξ _
      dsimp only [ω, dftZeta]; rw [← Complex.exp_nat_mul]; congr 1; simp only [Nat.cast_one, mul_one]; ring
    rw [hgeom]
    have hmul : (ω - 1) * ∑ ξ ∈ Finset.range (2 * n), ω ^ ξ = 0 := by
      rw [mul_geom_sum, hω_p, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hω_ne)

private lemma S_half_mul_conj {n : ℕ} (hn : 0 < n) (ξ : ℕ) :
    let S_half : ℂ := ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      if (k - (n : ℤ)) % 2 ≠ 0 then
        (trin (3 * n) (3 * k) : ℂ) * Complex.exp (Real.pi * Complex.I * (ξ : ℂ) * (k : ℂ) / ((2 * n : ℕ) : ℂ))
      else 0
    S_half * starRingEnd ℂ S_half =
      ∑ kL ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), ∑ kR ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        if (kR - (n : ℤ)) % 2 ≠ 0 ∧ (kL - (n : ℤ)) % 2 ≠ 0 then
          (trin (3 * n) (3 * kR) : ℂ) * (trin (3 * n) (3 * kL) : ℂ) * dftZeta n ξ ((kR - kL) / 2)
        else 0 := by
  intro S_half
  have hp0 : ((2 * n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [S_half]; rw [map_sum, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro kL _
  apply Finset.sum_congr rfl; intro kR _
  by_cases h1 : (kR - (n : ℤ)) % 2 ≠ 0 <;> by_cases h2 : (kL - (n : ℤ)) % 2 ≠ 0
  · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, map_mul, Complex.conj_natCast, ← Complex.exp_conj]
    have hconj : (starRingEnd ℂ) (↑Real.pi * Complex.I * ↑ξ * ↑kL / ((2 * n : ℕ) : ℂ)) =
        -(↑Real.pi * Complex.I * ↑ξ * ↑kL / ((2 * n : ℕ) : ℂ)) := by
      simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring
    rw [hconj]
    have heven : 2 * ((kR - kL) / 2) = kR - kL := by omega
    have hcast : (2 : ℂ) * (((kR - kL) / 2 : ℤ) : ℂ) = (kR : ℂ) - (kL : ℂ) := by exact_mod_cast heven
    have hexp : Complex.exp (↑Real.pi * Complex.I * ↑ξ * ↑kR / ((2 * n : ℕ) : ℂ)) *
        Complex.exp (-(↑Real.pi * Complex.I * ↑ξ * ↑kL / ((2 * n : ℕ) : ℂ))) = dftZeta n ξ ((kR - kL) / 2) := by
      rw [← Complex.exp_add]; dsimp only [dftZeta]; congr 1
      have hnum : ↑Real.pi * Complex.I * ↑ξ * (kR : ℂ) + -(↑Real.pi * Complex.I * ↑ξ * (kL : ℂ)) =
          2 * ↑Real.pi * Complex.I * ↑ξ * (((kR - kL) / 2 : ℤ) : ℂ) := by
        calc ↑Real.pi * Complex.I * ↑ξ * (kR : ℂ) + -(↑Real.pi * Complex.I * ↑ξ * (kL : ℂ))
            = ↑Real.pi * Complex.I * ↑ξ * ((kR : ℂ) - (kL : ℂ)) := by ring
          _ = ↑Real.pi * Complex.I * ↑ξ * (2 * (((kR - kL) / 2 : ℤ) : ℂ)) := by rw [← hcast]
          _ = 2 * ↑Real.pi * Complex.I * ↑ξ * (((kR - kL) / 2 : ℤ) : ℂ) := by ring
      rw [← neg_div, ← add_div, hnum]
    rw [← hexp]; ring
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

private lemma KshiftMod_dft_eq_normSq {n : ℕ} (hn : 0 < n) (ξ : ℕ) :
    ∃ S : ℂ, (∑ r : Fin (2 * n), (KshiftMod n r : ℂ) * dftZeta n ξ r.val) = S * starRingEnd ℂ S := by
  let S_half : ℂ := ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
    if (k - (n : ℤ)) % 2 ≠ 0 then
      (trin (3 * n) (3 * k) : ℂ) * Complex.exp (Real.pi * Complex.I * (ξ : ℂ) * (k : ℂ) / ((2 * n : ℕ) : ℂ))
    else 0
  refine ⟨S_half, ?_⟩
  rw [S_half_mul_conj hn ξ]
  have hK_sum : (∑ r : Fin (2 * n), (KshiftMod n r : ℂ) * dftZeta n ξ r.val) =
      ∑ u ∈ Finset.Icc (-(n : ℤ) + 1) (n : ℤ), (Kshift n u : ℂ) * dftZeta n ξ u := by
    apply Finset.sum_bij (fun r _ => if r.val ≤ n then (r.val : ℤ) else (r.val : ℤ) - ((2 * n : ℕ) : ℤ))
    · intro r _; rw [Finset.mem_Icc]; split_ifs <;> omega
    · intro r1 _ r2 _ h; split_ifs at h <;> (apply Fin.ext; omega)
    · intro u hu; rw [Finset.mem_Icc] at hu
      by_cases hu0 : 0 ≤ u
      · have huN : (u.toNat : ℤ) = u := Int.toNat_of_nonneg hu0
        refine ⟨⟨u.toNat, by omega⟩, Finset.mem_univ _, ?_⟩
        dsimp only; rw [if_pos (by omega), huN]
      · have huN : ((u + (2 * n : ℕ)).toNat : ℤ) = u + (2 * n : ℕ) := Int.toNat_of_nonneg (by omega)
        refine ⟨⟨(u + (2 * n : ℕ)).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
        dsimp only; rw [if_neg (by omega), huN]; ring
    · intro r _; dsimp only [KshiftMod]; congr 1; apply dftZeta_per hn ξ
      split_ifs
      · rfl
      · rw [Int.sub_emod_right]
  rw [hK_sum]; dsimp only [Kshift]; simp_rw [Nat.cast_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro kL hkL; rw [Finset.mem_Icc] at hkL
  by_cases hparL : (kL - (n : ℤ)) % 2 ≠ 0
  · have hkL_lt : -(n : ℤ) < kL ∧ kL < (n : ℤ) := by
      have h1 : kL ≠ n := by intro h; subst h; simp at hparL
      have h2 : kL ≠ -(n : ℤ) := by intro h; subst h; apply hparL; omega
      omega
    have h1 : (∑ u ∈ Finset.Icc (-(n : ℤ) + 1) (n : ℤ),
        ((if (kL - (n : ℤ)) % 2 ≠ 0 then trin (3 * n) (3 * kL) * trin (3 * n) (3 * (kL + 2 * u)) else 0 : ℕ) : ℂ) * dftZeta n ξ u) =
        ∑ u ∈ (Finset.Icc (-(n : ℤ) + 1) (n : ℤ)).filter (fun u => -(n : ℤ) ≤ kL + 2 * u ∧ kL + 2 * u ≤ (n : ℤ)),
          (trin (3 * n) (3 * kL) : ℂ) * (trin (3 * n) (3 * (kL + 2 * u)) : ℂ) * dftZeta n ξ u := by
      rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro u _
      rw [if_pos hparL]; split_ifs with hbd
      · push_cast; rfl
      · have hgt : ((3 * n : ℕ) : ℤ) < |3 * (kL + 2 * u)| := by
          rcases lt_or_ge (kL + 2 * u) (-(n : ℤ)) with hlt | hge
          · rw [abs_of_neg (by omega)]; push_cast; omega
          · have : (n : ℤ) < kL + 2 * u := by omega
            rw [abs_of_pos (by omega)]; push_cast; omega
        rw [trin_eq_zero_of_gt (3 * n) (3 * (kL + 2 * u)) hgt, mul_zero]; simp
    have h2 : (∑ kR ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        if (kR - (n : ℤ)) % 2 ≠ 0 ∧ (kL - (n : ℤ)) % 2 ≠ 0 then
          (trin (3 * n) (3 * kR) : ℂ) * (trin (3 * n) (3 * kL) : ℂ) * dftZeta n ξ ((kR - kL) / 2)
        else 0) =
        ∑ kR ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun kR => (kR - (n : ℤ)) % 2 ≠ 0),
          (trin (3 * n) (3 * kR) : ℂ) * (trin (3 * n) (3 * kL) : ℂ) * dftZeta n ξ ((kR - kL) / 2) := by
      rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro kR _; simp [hparL]
    rw [h1, h2]
    apply Finset.sum_bij (fun u _ => kL + 2 * u)
    · intro u hu; rw [Finset.mem_filter, Finset.mem_Icc] at hu ⊢; omega
    · intro u1 _ u2 _ h; omega
    · intro kR hkR; rw [Finset.mem_filter, Finset.mem_Icc] at hkR
      have hkR_lt : -(n : ℤ) < kR ∧ kR < (n : ℤ) := by
        have h1 : kR ≠ n := by intro h; subst h; simp at hkR
        have h2 : kR ≠ -(n : ℤ) := by intro h; subst h; exact hkR.2 (by omega)
        omega
      refine ⟨(kR - kL) / 2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), by omega⟩, by omega⟩
    · intro u _; rw [show (kL + 2 * u - kL) / 2 = u by omega]; ring
  · have h1 : (∑ u ∈ Finset.Icc (-(n : ℤ) + 1) (n : ℤ),
        ((if (kL - (n : ℤ)) % 2 ≠ 0 then trin (3 * n) (3 * kL) * trin (3 * n) (3 * (kL + 2 * u)) else 0 : ℕ) : ℂ) * dftZeta n ξ u) = 0 := by
      apply Finset.sum_eq_zero; intro u _; simp [hparL]
    have h2 : (∑ kR ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        if (kR - (n : ℤ)) % 2 ≠ 0 ∧ (kL - (n : ℤ)) % 2 ≠ 0 then
          (trin (3 * n) (3 * kR) : ℂ) * (trin (3 * n) (3 * kL) : ℂ) * dftZeta n ξ ((kR - kL) / 2)
        else 0) = 0 := by
      apply Finset.sum_eq_zero; intro kR _; simp [hparL]
    rw [h1, h2]

private lemma dftZeta_re_im (n ξ : ℕ) (r : Fin (2 * n)) :
    (dftZeta n ξ r.val).re = Real.cos (2 * Real.pi * ξ * r.val / (2 * n)) ∧
    (dftZeta n ξ r.val).im = Real.sin (2 * Real.pi * ξ * r.val / (2 * n)) := by
  dsimp only [dftZeta]
  have harg : (2 : ℂ) * ↑Real.pi * Complex.I * ↑ξ * ↑(r.val : ℤ) / ((2 * n : ℕ) : ℂ) =
      ((2 * Real.pi * ξ * r.val / (2 * n) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg]
  exact ⟨Complex.exp_ofReal_mul_I_re _, Complex.exp_ofReal_mul_I_im _⟩

private lemma KshiftMod_dft_nonneg {n : ℕ} (hn : 0 < n) (ξ : ℕ) :
    0 ≤ ∑ r : Fin (2 * n), (KshiftMod n r : ℝ) * Real.cos (2 * Real.pi * ξ * r.val / (2 * n)) ∧
    (∑ r : Fin (2 * n), (KshiftMod n r : ℝ) * Real.sin (2 * Real.pi * ξ * r.val / (2 * n))) = 0 := by
  obtain ⟨S, hsum_eq⟩ := KshiftMod_dft_eq_normSq hn ξ
  have hre : (∑ r : Fin (2 * n), (KshiftMod n r : ℝ) * Real.cos (2 * Real.pi * ξ * r.val / (2 * n))) =
      (∑ r : Fin (2 * n), (KshiftMod n r : ℂ) * dftZeta n ξ r.val).re := by
    rw [Complex.re_sum]; apply Finset.sum_congr rfl; intro r _
    rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, (dftZeta_re_im n ξ r).1]
  have him : (∑ r : Fin (2 * n), (KshiftMod n r : ℝ) * Real.sin (2 * Real.pi * ξ * r.val / (2 * n))) =
      (∑ r : Fin (2 * n), (KshiftMod n r : ℂ) * dftZeta n ξ r.val).im := by
    rw [Complex.im_sum]; apply Finset.sum_congr rfl; intro r _
    rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero, (dftZeta_re_im n ξ r).2]
  rw [hre, him, hsum_eq, Complex.mul_conj]
  exact ⟨by simp [Complex.normSq_nonneg], by simp⟩

private noncomputable def KhatVal (n : ℕ) (ξ : Fin (2 * n)) : ℝ :=
  ∑ r : Fin (2 * n), (KshiftMod n r : ℝ) * Real.cos (2 * Real.pi * ξ.val * r.val / (2 * n))

private lemma KhatVal_eq_complex {n : ℕ} (hn : 0 < n) (ξ : Fin (2 * n)) :
    (KhatVal n ξ : ℂ) = ∑ r : Fin (2 * n), (KshiftMod n r : ℂ) * dftZeta n ξ.val r.val := by
  apply Complex.ext
  · simp only [Complex.ofReal_re, Complex.re_sum]; dsimp only [KhatVal]
    apply Finset.sum_congr rfl; intro r _
    rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, (dftZeta_re_im n ξ.val r).1]
  · simp only [Complex.ofReal_im, Complex.im_sum]; symm
    rw [← (KshiftMod_dft_nonneg hn ξ.val).2]
    apply Finset.sum_congr rfl; intro r _
    rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero, (dftZeta_re_im n ξ.val r).2]

private lemma KshiftMod_fourier_inv {n : ℕ} (hn : 0 < n) (r : Fin (2 * n)) :
    (KshiftMod n r : ℂ) = (((2 * n : ℕ) : ℂ)⁻¹) * ∑ ξ : Fin (2 * n), (KhatVal n ξ : ℂ) * dftZeta n ξ.val (-(r.val : ℤ)) := by
  have hp0 : ((2 * n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [KhatVal_eq_complex hn, Finset.sum_mul]; rw [Finset.sum_comm]
  have hinner : ∀ u : Fin (2 * n), (∑ ξ : Fin (2 * n), (KshiftMod n u : ℂ) * dftZeta n ξ.val u.val * dftZeta n ξ.val (-(r.val : ℤ))) =
      if u = r then ((2 * n : ℕ) : ℂ) * (KshiftMod n r : ℂ) else 0 := by
    intro u
    have hprod : ∀ ξ : Fin (2 * n), (KshiftMod n u : ℂ) * dftZeta n ξ.val u.val * dftZeta n ξ.val (-(r.val : ℤ)) =
        (KshiftMod n u : ℂ) * dftZeta n ξ.val ((u.val : ℤ) - (r.val : ℤ)) := fun ξ => by
      rw [mul_assoc]; congr 1; dsimp only [dftZeta]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp_rw [hprod, ← Finset.mul_sum, dftZeta_orth hn]
    have hiff : (((u.val : ℤ) - (r.val : ℤ)) % ((2 * n : ℕ) : ℤ) = 0) ↔ u = r := by
      constructor
      · intro h
        obtain ⟨q, hq⟩ := Int.dvd_iff_emod_eq_zero.mpr h
        have hu : (u.val : ℤ) < ((2 * n : ℕ) : ℤ) := by exact_mod_cast u.isLt
        have hr : (r.val : ℤ) < ((2 * n : ℕ) : ℤ) := by exact_mod_cast r.isLt
        have hq0 : q = 0 := by nlinarith
        subst hq0; apply Fin.ext; omega
      · intro h; subst h; simp
    by_cases hu : u = r
    · rw [if_pos hu, if_pos (hiff.mpr hu), hu]; ring
    · rw [if_neg hu, if_neg (mt hiff.mp hu), mul_zero]
  simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h2n : ((2 * n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * n ≠ 0)
  rw [← mul_assoc, inv_mul_cancel₀ h2n, one_mul]

private lemma KshiftMod_shift_fourier {n : ℕ} (hn : 0 < n) (t v : Fin (2 * n)) :
    (KshiftMod n ⟨(t.val + 2 * n - v.val) % (2 * n), Nat.mod_lt _ (by omega)⟩ : ℂ) =
    (((2 * n : ℕ) : ℂ)⁻¹) * ∑ ξ : Fin (2 * n),
      (KhatVal n ξ : ℂ) * dftZeta n ξ.val (v.val : ℤ) * dftZeta n t.val (-(ξ.val : ℤ)) := by
  have hinv := KshiftMod_fourier_inv hn ⟨(t.val + 2 * n - v.val) % (2 * n), Nat.mod_lt _ (by omega)⟩
  rw [hinv]
  apply congrArg ((((2 * n : ℕ) : ℂ)⁻¹) * ·)
  apply Finset.sum_congr rfl; intro ξ _
  have hmod : -(((t.val + 2 * n - v.val) % (2 * n) : ℕ) : ℤ) % ((2 * n : ℕ) : ℤ) =
      ((v.val : ℤ) - (t.val : ℤ)) % ((2 * n : ℕ) : ℤ) := by
    have hw := v.isLt
    have hcast : (((t.val + 2 * n - v.val) % (2 * n) : ℕ) : ℤ) =
        ((t.val + 2 * n - v.val : ℕ) : ℤ) % ((2 * n : ℕ) : ℤ) := by exact_mod_cast rfl
    have hsub : ((t.val + 2 * n - v.val : ℕ) : ℤ) = (t.val : ℤ) - (v.val : ℤ) + ((2 * n : ℕ) : ℤ) := by omega
    rw [hcast, hsub, Int.add_emod_right]
    have hneg : -(((t.val : ℤ) - (v.val : ℤ)) % ((2 * n : ℕ) : ℤ)) ≡ -((t.val : ℤ) - (v.val : ℤ)) [ZMOD ((2 * n : ℕ) : ℤ)] :=
      Int.ModEq.neg (Int.mod_modEq _ _)
    simpa [Int.ModEq, neg_sub] using hneg
  rw [dftZeta_per hn ξ.val hmod, mul_assoc]
  apply congrArg ((KhatVal n ξ : ℂ) * ·)
  dsimp only [dftZeta]; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma KshiftMod_prod_fourier {n m : ℕ} (hn : 0 < n) (v : Fin m → Fin (2 * n)) (t : Fin (2 * n)) :
    (∏ i : Fin m, (KshiftMod n ⟨(t.val + 2 * n - (v i).val) % (2 * n), Nat.mod_lt _ (by omega)⟩ : ℂ)) =
    ((((2 * n : ℕ) : ℂ)⁻¹) ^ m) * ∑ ξ : Fin m → Fin (2 * n),
      (∏ i : Fin m, (KhatVal n (ξ i) : ℂ) * dftZeta n (ξ i).val ((v i).val : ℤ)) *
      dftZeta n t.val (-(∑ i : Fin m, ((ξ i).val : ℤ))) := by
  have hprod : (∏ i : Fin m, (KshiftMod n ⟨(t.val + 2 * n - (v i).val) % (2 * n), Nat.mod_lt _ (by omega)⟩ : ℂ)) =
      ∏ i : Fin m, ((((2 * n : ℕ) : ℂ)⁻¹) *
        ∑ ξ : Fin (2 * n), (KhatVal n ξ : ℂ) * dftZeta n ξ.val ((v i).val : ℤ) * dftZeta n t.val (-(ξ.val : ℤ))) :=
    Finset.prod_congr rfl fun i _ => KshiftMod_shift_fourier hn t (v i)
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1; rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl; intro ξ _
  rw [Finset.prod_mul_distrib]; congr 1
  dsimp only [dftZeta]; rw [← Complex.exp_sum]; congr 1
  have hsum_eq : (∑ x : Fin m, 2 * ↑Real.pi * Complex.I * ↑t.val * ↑(-(↑(ξ x) : ℤ)) / ((2 * n : ℕ) : ℂ)) =
      2 * ↑Real.pi * Complex.I * ↑t.val * ↑(-(∑ i : Fin m, ((ξ i).val : ℤ))) / ((2 * n : ℕ) : ℂ) := by
    rw [← Finset.sum_div, ← Finset.mul_sum]; congr 2; push_cast; simp [Finset.sum_neg_distrib]
  exact hsum_eq

private lemma parity_word_expand {n m : ℕ} (hn : 0 < n) (v : Fin m → Fin (2 * n)) :
    (∑ t : Fin (2 * n), ((-1 : ℂ) ^ t.val) * ∏ i : Fin m,
      (KshiftMod n ⟨(t.val + 2 * n - (v i).val) % (2 * n), Nat.mod_lt _ (by omega)⟩ : ℂ)) =
    ((((2 * n : ℕ) : ℂ)⁻¹) ^ m) * ∑ ξ : Fin m → Fin (2 * n),
      (∏ i : Fin m, (KhatVal n (ξ i) : ℂ) * dftZeta n (ξ i).val ((v i).val : ℤ)) *
      (if ((n : ℤ) - ∑ i : Fin m, ((ξ i).val : ℤ)) % ((2 * n : ℕ) : ℤ) = 0 then ((2 * n : ℕ) : ℂ) else 0) := by
  have hsub : (∑ t : Fin (2 * n), ((-1 : ℂ) ^ t.val) * ∏ i : Fin m,
      (KshiftMod n ⟨(t.val + 2 * n - (v i).val) % (2 * n), Nat.mod_lt _ (by omega)⟩ : ℂ)) =
      ∑ t : Fin (2 * n), (-1 : ℂ) ^ t.val * (((((2 * n : ℕ) : ℂ)⁻¹) ^ m) * ∑ ξ : Fin m → Fin (2 * n),
        (∏ i : Fin m, (KhatVal n (ξ i) : ℂ) * dftZeta n (ξ i).val ((v i).val : ℤ)) *
        dftZeta n t.val (-(∑ i : Fin m, ((ξ i).val : ℤ)))) :=
    Finset.sum_congr rfl fun t _ => by rw [KshiftMod_prod_fourier hn v t]
  rw [hsub]
  have hmul : (∑ t : Fin (2 * n), (-1 : ℂ) ^ t.val * (((((2 * n : ℕ) : ℂ)⁻¹) ^ m) * ∑ ξ : Fin m → Fin (2 * n),
      (∏ i : Fin m, (KhatVal n (ξ i) : ℂ) * dftZeta n (ξ i).val ((v i).val : ℤ)) * dftZeta n t.val (-(∑ i : Fin m, ((ξ i).val : ℤ))))) =
      ((((2 * n : ℕ) : ℂ)⁻¹) ^ m) * ∑ ξ : Fin m → Fin (2 * n),
        (∏ i : Fin m, (KhatVal n (ξ i) : ℂ) * dftZeta n (ξ i).val ((v i).val : ℤ)) *
        ∑ t : Fin (2 * n), (-1 : ℂ) ^ t.val * dftZeta n t.val (-(∑ i : Fin m, ((ξ i).val : ℤ))) := by
    simp_rw [mul_left_comm ((-1 : ℂ) ^ _), ← Finset.mul_sum]; congr 1
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ξ _
    apply Finset.sum_congr rfl; intro t _; ring
  rw [hmul]; congr 1; apply Finset.sum_congr rfl; intro ξ _; congr 1
  have hneg1 : ∀ t : Fin (2 * n), (-1 : ℂ) ^ t.val = dftZeta n t.val (n : ℤ) := fun t => by
    dsimp only [dftZeta]
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : (2 : ℂ) * ↑Real.pi * Complex.I * ↑t.val * ↑(n : ℤ) / ((2 * n : ℕ) : ℂ) = (t.val : ℂ) * (↑Real.pi * Complex.I) := by
      push_cast; field_simp
    rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  have hsum_t : (∑ t : Fin (2 * n), (-1 : ℂ) ^ t.val * dftZeta n t.val (-(∑ i : Fin m, ((ξ i).val : ℤ)))) =
      ∑ t : Fin (2 * n), dftZeta n t.val ((n : ℤ) - ∑ i : Fin m, ((ξ i).val : ℤ)) := by
    apply Finset.sum_congr rfl; intro t _; rw [hneg1 t]; dsimp only [dftZeta]
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hsum_t, dftZeta_orth hn]

private lemma parity_word_le_const {n m : ℕ} (hn : 0 < n) (word : Fin m → Fin (2 * n)) :
    |∑ t : Fin (2 * n), (-1 : ℝ) ^ t.val * ∏ i : Fin m,
      (KshiftMod n ⟨((t.val + 2 * n - (word i).val) + n) % (2 * n), Nat.mod_lt _ (by omega)⟩ : ℝ)| ≤
    ∑ r : Fin (2 * n), (-1 : ℝ) ^ r.val * (KshiftMod n r : ℝ) ^ m := by
  let vW : Fin m → Fin (2 * n) := fun i => ⟨((word i).val + n) % (2 * n), Nat.mod_lt _ (by omega)⟩
  have hvW_eq : ∀ (t : Fin (2 * n)) (i : Fin m),
      (⟨((t.val + 2 * n - (word i).val) + n) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n)) =
      ⟨(t.val + 2 * n - (vW i).val) % (2 * n), Nat.mod_lt _ (by omega)⟩ := by
    intro t i; apply Fin.ext; dsimp only [vW]
    have ht := t.isLt; have hw := (word i).isLt
    have hlt : ((word i).val + n) % (2 * n) < 2 * n := Nat.mod_lt _ (by omega)
    have h1 : (((t.val + 2 * n - (word i).val + n : ℕ) : ℤ) % ((2 * n : ℕ) : ℤ)) =
        (((t.val + 2 * n - ((word i).val + n) % (2 * n) : ℕ) : ℤ) % ((2 * n : ℕ) : ℤ)) := by
      have hm1 : ((((word i).val + n) % (2 * n) : ℕ) : ℤ) ≡ ((word i).val + n : ℤ) [ZMOD ((2 * n : ℕ) : ℤ)] := by
        simp [Int.ModEq]
      have hL : ((t.val + 2 * n - (word i).val + n : ℕ) : ℤ) =
          (t.val : ℤ) - (((word i).val : ℤ) + (n : ℤ)) + 2 * ((2 * n : ℕ) : ℤ) := by omega
      have hR : ((t.val + 2 * n - ((word i).val + n) % (2 * n) : ℕ) : ℤ) =
          (t.val : ℤ) - ((((word i).val + n) % (2 * n) : ℕ) : ℤ) + ((2 * n : ℕ) : ℤ) := by omega
      rw [hL, hR, Int.add_mul_emod_self_right, Int.add_emod_right]
      exact (Int.ModEq.sub_left (t.val : ℤ) hm1).symm
    exact_mod_cast h1
  have hL_norm : |∑ t : Fin (2 * n), (-1 : ℝ) ^ t.val * ∏ i : Fin m,
      (KshiftMod n ⟨((t.val + 2 * n - (word i).val) + n) % (2 * n), Nat.mod_lt _ (by omega)⟩ : ℝ)| =
      ‖∑ t : Fin (2 * n), ((-1 : ℂ) ^ t.val) * ∏ i : Fin m,
        (KshiftMod n ⟨(t.val + 2 * n - (vW i).val) % (2 * n), Nat.mod_lt _ (by omega)⟩ : ℂ)‖ := by
    simp_rw [hvW_eq]; rw [← Real.norm_eq_abs, ← Complex.norm_real]; congr 1; push_cast; rfl
  have hR_eq : ((∑ r : Fin (2 * n), (-1 : ℝ) ^ r.val * (KshiftMod n r : ℝ) ^ m : ℝ) : ℂ) =
      ∑ t : Fin (2 * n), ((-1 : ℂ) ^ t.val) * ∏ i : Fin m,
        (KshiftMod n ⟨(t.val + 2 * n - (⟨0, by omega⟩ : Fin (2 * n)).val) % (2 * n), Nat.mod_lt _ (by omega)⟩ : ℂ) := by
    push_cast; apply Finset.sum_congr rfl; intro t _
    congr 1; rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 3; apply Fin.ext; simp [Nat.mod_eq_of_lt t.isLt]
  rw [hL_norm, parity_word_expand hn vW]
  have hR_val : (∑ r : Fin (2 * n), (-1 : ℝ) ^ r.val * (KshiftMod n r : ℝ) ^ m) =
      ((((2 * n : ℕ) : ℝ)⁻¹) ^ m) * ∑ ξ : Fin m → Fin (2 * n),
        (∏ i : Fin m, KhatVal n (ξ i)) *
        (if ((n : ℤ) - ∑ i : Fin m, ((ξ i).val : ℤ)) % ((2 * n : ℕ) : ℤ) = 0 then ((2 * n : ℕ) : ℝ) else 0) := by
    have h0 := parity_word_expand hn (fun _ : Fin m => (⟨0, by omega⟩ : Fin (2 * n)))
    rw [← hR_eq] at h0
    have hre := congrArg Complex.re h0
    simp only [Complex.ofReal_re] at hre; rw [hre]
    have hz0 : ∀ ξ : Fin (2 * n), dftZeta n ξ.val (((⟨0, by omega⟩ : Fin (2 * n)).val : ℤ)) = 1 := fun ξ => by simp [dftZeta]
    simp_rw [hz0, mul_one]
    have hcast : ((((2 * n : ℕ) : ℂ)⁻¹) ^ m) * ∑ ξ : Fin m → Fin (2 * n),
        (∏ i : Fin m, (KhatVal n (ξ i) : ℂ)) *
        (if ((n : ℤ) - ∑ i : Fin m, ((ξ i).val : ℤ)) % ((2 * n : ℕ) : ℤ) = 0 then ((2 * n : ℕ) : ℂ) else 0) =
        (((((2 * n : ℕ) : ℝ)⁻¹) ^ m * ∑ ξ : Fin m → Fin (2 * n),
          (∏ i : Fin m, KhatVal n (ξ i)) *
          (if ((n : ℤ) - ∑ i : Fin m, ((ξ i).val : ℤ)) % ((2 * n : ℕ) : ℤ) = 0 then ((2 * n : ℕ) : ℝ) else 0) : ℝ) : ℂ) := by
      push_cast; congr 1; apply Finset.sum_congr rfl; intro ξ _; congr 1; split_ifs <;> simp
    rw [hcast, Complex.ofReal_re]
  rw [hR_val, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) m)
  calc ‖∑ ξ : Fin m → Fin (2 * n), (∏ i : Fin m, (KhatVal n (ξ i) : ℂ) * dftZeta n (ξ i).val ((vW i).val : ℤ)) *
        (if ((n : ℤ) - ∑ i : Fin m, ((ξ i).val : ℤ)) % ((2 * n : ℕ) : ℤ) = 0 then ((2 * n : ℕ) : ℂ) else 0)‖
      ≤ ∑ ξ : Fin m → Fin (2 * n), ‖(∏ i : Fin m, (KhatVal n (ξ i) : ℂ) * dftZeta n (ξ i).val ((vW i).val : ℤ)) *
        (if ((n : ℤ) - ∑ i : Fin m, ((ξ i).val : ℤ)) % ((2 * n : ℕ) : ℤ) = 0 then ((2 * n : ℕ) : ℂ) else 0)‖ := norm_sum_le _ _
    _ = ∑ ξ : Fin m → Fin (2 * n), (∏ i : Fin m, KhatVal n (ξ i)) *
        (if ((n : ℤ) - ∑ i : Fin m, ((ξ i).val : ℤ)) % ((2 * n : ℕ) : ℤ) = 0 then ((2 * n : ℕ) : ℝ) else 0) := by
        apply Finset.sum_congr rfl; intro ξ _
        rw [norm_mul, norm_prod]
        have h1 : (∏ i : Fin m, ‖(KhatVal n (ξ i) : ℂ) * dftZeta n (ξ i).val ((vW i).val : ℤ)‖) = ∏ i : Fin m, KhatVal n (ξ i) := by
          apply Finset.prod_congr rfl; intro i _
          have hnn : 0 ≤ KhatVal n (ξ i) := (KshiftMod_dft_nonneg hn (ξ i).val).1
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
          have hζ1 : ‖dftZeta n (ξ i).val ((vW i).val : ℤ)‖ = 1 := by
            dsimp only [dftZeta]
            have harg : (2 : ℂ) * ↑Real.pi * Complex.I * ↑(ξ i).val * ↑((vW i).val : ℤ) / ((2 * n : ℕ) : ℂ) =
                ((2 * Real.pi * (ξ i).val * (vW i).val / (2 * n) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [harg, Complex.norm_exp_ofReal_mul_I]
          rw [hζ1, mul_one]
        rw [h1]; congr 1; split_ifs <;> simp

noncomputable def gKern (n m : ℕ) (r : Fin (2 * n)) : ℝ :=
  (KshiftMod n r : ℝ) ^ m / ∑ u : Fin (2 * n), (KshiftMod n u : ℝ) ^ m

private lemma gKern_denom_pos {n m : ℕ} (hn : 0 < n) :
    0 < ∑ u : Fin (2 * n), (KshiftMod n u : ℝ) ^ m := by
  have h0 : 0 < (KshiftMod n ⟨0, by omega⟩ : ℝ) ^ m := by
    apply pow_pos; exact_mod_cast Kshift_zero_pos hn
  have hle := Finset.single_le_sum (f := fun u : Fin (2 * n) => (KshiftMod n u : ℝ) ^ m)
    (fun u _ => pow_nonneg (Nat.cast_nonneg _) m) (Finset.mem_univ ⟨0, by omega⟩)
  linarith

private lemma gKern_nonneg (n m : ℕ) (r : Fin (2 * n)) : 0 ≤ gKern n m r :=
  div_nonneg (pow_nonneg (Nat.cast_nonneg _) m)
    (Finset.sum_nonneg (fun _ _ => pow_nonneg (Nat.cast_nonneg _) m))

private lemma gKern_sum_one {n m : ℕ} (hn : 0 < n) : ∑ r : Fin (2 * n), gKern n m r = 1 := by
  dsimp only [gKern]; rw [← Finset.sum_div]; exact div_self (ne_of_gt (gKern_denom_pos hn))

private lemma gKern_parity_nonneg {n m : ℕ} (hn : 0 < n) :
    0 ≤ ∑ r : Fin (2 * n), (-1 : ℝ) ^ r.val * gKern n m r := by
  have h0 := parity_word_le_const (m := m) hn (fun _ => ⟨0, by omega⟩)
  have hnn : 0 ≤ ∑ r : Fin (2 * n), (-1 : ℝ) ^ r.val * (KshiftMod n r : ℝ) ^ m := le_trans (abs_nonneg _) h0
  have heq : (∑ r : Fin (2 * n), (-1 : ℝ) ^ r.val * gKern n m r) =
      (∑ r : Fin (2 * n), (-1 : ℝ) ^ r.val * (KshiftMod n r : ℝ) ^ m) /
        ∑ u : Fin (2 * n), (KshiftMod n u : ℝ) ^ m := by
    dsimp only [gKern]; rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro r _; ring
  rw [heq]; exact div_nonneg hnn (le_of_lt (gKern_denom_pos hn))

private lemma gKern_parity_le_peak {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    (∑ r : Fin (2 * n), (-1 : ℝ) ^ r.val * gKern n m r) ≤ gKern n m ⟨0, by omega⟩ := by
  have hden := gKern_denom_pos (m := m) hn
  let f : ℕ → ℝ := fun u => (Kshift n u : ℝ) ^ m / ∑ v : Fin (2 * n), (KshiftMod n v : ℝ) ^ m
  have hanti : ∀ u < n, f (u + 1) ≤ f u := fun u _ => by
    dsimp only [f]; apply div_le_div_of_nonneg_right _ (le_of_lt hden)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Kshift_antitone n u) m
  have hzero : f n = 0 := by
    dsimp only [f]
    rw [Kshift_eq_zero_of_ge n (by simp), Nat.cast_zero, zero_pow (by omega), zero_div]
  have hmatch : ∀ r : Fin (2 * n), gKern n m r = f (if r.val ≤ n then r.val else 2 * n - r.val) := by
    intro r; dsimp only [gKern, KshiftMod, f]; congr 2
    split_ifs with hle
    · rfl
    · have : (r.val : ℤ) - (2 * n : ℤ) = -((2 * n - r.val : ℕ) : ℤ) := by omega
      rw [this, Kshift_neg]
  simp_rw [hmatch]; exact alt_sum_le_peak hn f hanti hzero

private lemma sum_trin_shift (h : ℕ) (c : ℤ) (hc : |c| ≤ 1) (f : ℤ → ℝ) :
    ∑ r ∈ Finset.Icc (-((h + 1 : ℕ) : ℤ)) ((h + 1 : ℕ) : ℤ), (trin h (r - c) : ℝ) * f r =
    ∑ s ∈ Finset.Icc (-(h : ℤ)) (h : ℤ), (trin h s : ℝ) * f (s + c) := by
  have hsub : Finset.Icc (-(h : ℤ) + c) ((h : ℤ) + c) ⊆
      Finset.Icc (-((h + 1 : ℕ) : ℤ)) ((h + 1 : ℕ) : ℤ) := by
    intro r hr; rw [Finset.mem_Icc] at hr ⊢; rw [abs_le] at hc; push_cast; omega
  rw [← Finset.sum_subset hsub]
  · symm
    apply Finset.sum_nbij' (fun s => s + c) (fun r => r - c)
    · intro s hs; rw [Finset.mem_Icc] at hs ⊢; omega
    · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
    · intro s _; ring
    · intro r _; ring
    · intro s _; simp
  · intro r _ hnot
    rw [Finset.mem_Icc] at hnot
    have hgt : (h : ℤ) < |r - c| := by
      rcases lt_or_ge (r - c) (-(h : ℤ)) with hlt | hge
      · rw [abs_of_neg (by omega)]; omega
      · have hgt' : (h : ℤ) < r - c := by omega
        rw [abs_of_pos (by omega)]; omega
    rw [trin_eq_zero_of_gt h (r - c) hgt, Nat.cast_zero, zero_mul]

private lemma trin_fourier (h : ℕ) (θ : ℝ) :
    ∑ r ∈ Finset.Icc (-(h : ℤ)) (h : ℤ), (trin h r : ℝ) * Real.cos ((r : ℝ) * θ) =
      (1 + 2 * Real.cos θ) ^ h := by
  induction h with
  | zero => simp [trin]
  | succ h ih =>
    have hsplit : (∑ r ∈ Finset.Icc (-((h + 1 : ℕ) : ℤ)) ((h + 1 : ℕ) : ℤ),
        (trin (h + 1) r : ℝ) * Real.cos ((r : ℝ) * θ)) =
        (∑ r ∈ Finset.Icc (-((h + 1 : ℕ) : ℤ)) ((h + 1 : ℕ) : ℤ),
          (trin h (r - 1) : ℝ) * Real.cos ((r : ℝ) * θ)) +
        (∑ r ∈ Finset.Icc (-((h + 1 : ℕ) : ℤ)) ((h + 1 : ℕ) : ℤ),
          (trin h (r - 0) : ℝ) * Real.cos ((r : ℝ) * θ)) +
        (∑ r ∈ Finset.Icc (-((h + 1 : ℕ) : ℤ)) ((h + 1 : ℕ) : ℤ),
          (trin h (r - (-1)) : ℝ) * Real.cos ((r : ℝ) * θ)) := by
      simp_rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro r _
      dsimp only [trin]; simp only [sub_zero, sub_neg_eq_add]; push_cast; ring
    rw [hsplit, sum_trin_shift h 1 (by norm_num), sum_trin_shift h 0 (by norm_num),
        sum_trin_shift h (-1) (by norm_num)]
    simp_rw [← Finset.sum_add_distrib]
    have hcomb : (∑ s ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
        ((trin h s : ℝ) * Real.cos (((s + 1 : ℤ) : ℝ) * θ) +
         (trin h s : ℝ) * Real.cos (((s + 0 : ℤ) : ℝ) * θ) +
         (trin h s : ℝ) * Real.cos (((s + (-1) : ℤ) : ℝ) * θ))) =
        (1 + 2 * Real.cos θ) * ∑ s ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
          (trin h s : ℝ) * Real.cos ((s : ℝ) * θ) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
      push_cast
      have h1 : ((s : ℝ) + 1) * θ = (s : ℝ) * θ + θ := by ring
      have h2 : ((s : ℝ) + -1) * θ = (s : ℝ) * θ - θ := by ring
      rw [h1, h2, add_zero, Real.cos_add, Real.cos_sub]; ring
    rw [hcomb, ih, pow_succ']

private lemma cos_mod3_sum (r : ℤ) (θ : ℝ) :
    Real.cos ((r : ℝ) * θ) + Real.cos ((r : ℝ) * (θ + 2 * Real.pi / 3)) +
      Real.cos ((r : ℝ) * (θ + 4 * Real.pi / 3)) =
    if r % 3 = 0 then 3 * Real.cos ((r : ℝ) * θ) else 0 := by
  have hdiv : 3 * (r / 3) + r % 3 = r := by omega
  set q := r / 3
  set rem := r % 3
  have hrem : rem = 0 ∨ rem = 1 ∨ rem = 2 := by omega
  have hr_eq : (r : ℝ) = 3 * (q : ℝ) + (rem : ℝ) := by exact_mod_cast hdiv.symm
  have h2pi : (r : ℝ) * (θ + 2 * Real.pi / 3) =
      ((r : ℝ) * θ + (rem : ℝ) * (2 * Real.pi / 3)) + (q : ℤ) * (2 * Real.pi) := by
    rw [hr_eq]; ring
  have h4pi : (r : ℝ) * (θ + 4 * Real.pi / 3) =
      ((r : ℝ) * θ + (rem : ℝ) * (4 * Real.pi / 3)) + (2 * q : ℤ) * (2 * Real.pi) := by
    rw [hr_eq]; push_cast; ring
  rw [h2pi, h4pi, Real.cos_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  have hcos2 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin2 : Real.sin (2 * Real.pi / 3) = √3 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hcos4 : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
    have : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [this, Real.cos_add_pi, Real.cos_pi_div_three]
  have hsin4 : Real.sin (4 * Real.pi / 3) = -(√3 / 2) := by
    have : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [this, Real.sin_add_pi, Real.sin_pi_div_three]
  rcases hrem with h0 | h1 | h2
  · have hr0 : r % 3 = 0 := h0
    rw [if_pos hr0, h0]; simp; ring
  · have hr1 : r % 3 ≠ 0 := by omega
    rw [if_neg hr1, h1]; simp only [Int.cast_one, one_mul]
    rw [Real.cos_add, Real.cos_add, hcos2, hsin2, hcos4, hsin4]; ring
  · have hr2 : r % 3 ≠ 0 := by omega
    rw [if_neg hr2, h2]; simp only [Int.cast_ofNat]
    have ha : (2 : ℝ) * (2 * Real.pi / 3) = 4 * Real.pi / 3 := by ring
    have hb : (2 : ℝ) * (4 * Real.pi / 3) = 2 * Real.pi / 3 + (1 : ℤ) * (2 * Real.pi) := by push_cast; ring
    rw [ha, hb, ← add_assoc, Real.cos_add_int_mul_two_pi, Real.cos_add, Real.cos_add, hcos2, hsin2, hcos4, hsin4]
    ring

private noncomputable def F_n (n : ℕ) (θ : ℝ) : ℝ :=
  (1 / 6) * (((1 + 2 * Real.cos θ) ^ (3 * n) - (-1 + 2 * Real.cos θ) ^ (3 * n)) +
    ((1 + 2 * Real.cos (θ + 2 * Real.pi / 3)) ^ (3 * n) -
      (-1 + 2 * Real.cos (θ + 2 * Real.pi / 3)) ^ (3 * n)) +
    ((1 + 2 * Real.cos (θ + 4 * Real.pi / 3)) ^ (3 * n) -
      (-1 + 2 * Real.cos (θ + 4 * Real.pi / 3)) ^ (3 * n)))

private lemma S3_eq_sum (n : ℕ) (θ : ℝ) :
    (1 / 3) * ((1 + 2 * Real.cos θ) ^ (3 * n) +
      (1 + 2 * Real.cos (θ + 2 * Real.pi / 3)) ^ (3 * n) +
      (1 + 2 * Real.cos (θ + 4 * Real.pi / 3)) ^ (3 * n)) =
    ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      (trin (3 * n) (3 * k) : ℝ) * Real.cos (3 * (k : ℝ) * θ) := by
  rw [← trin_fourier (3 * n) θ, ← trin_fourier (3 * n) (θ + 2 * Real.pi / 3),
      ← trin_fourier (3 * n) (θ + 4 * Real.pi / 3)]
  simp_rw [← Finset.sum_add_distrib]
  have hfac : (∑ r ∈ Finset.Icc (-((3 * n : ℕ) : ℤ)) ((3 * n : ℕ) : ℤ),
      ((trin (3 * n) r : ℝ) * Real.cos ((r : ℝ) * θ) +
       (trin (3 * n) r : ℝ) * Real.cos ((r : ℝ) * (θ + 2 * Real.pi / 3)) +
       (trin (3 * n) r : ℝ) * Real.cos ((r : ℝ) * (θ + 4 * Real.pi / 3)))) =
      ∑ r ∈ Finset.Icc (-((3 * n : ℕ) : ℤ)) ((3 * n : ℕ) : ℤ),
        if r % 3 = 0 then 3 * ((trin (3 * n) r : ℝ) * Real.cos ((r : ℝ) * θ)) else 0 := by
    apply Finset.sum_congr rfl; intro r _
    have hmul : (trin (3 * n) r : ℝ) * Real.cos ((r : ℝ) * θ) +
        (trin (3 * n) r : ℝ) * Real.cos ((r : ℝ) * (θ + 2 * Real.pi / 3)) +
        (trin (3 * n) r : ℝ) * Real.cos ((r : ℝ) * (θ + 4 * Real.pi / 3)) =
        (trin (3 * n) r : ℝ) * (Real.cos ((r : ℝ) * θ) +
          Real.cos ((r : ℝ) * (θ + 2 * Real.pi / 3)) +
          Real.cos ((r : ℝ) * (θ + 4 * Real.pi / 3))) := by ring
    rw [hmul, cos_mod3_sum]
    split_ifs <;> ring
  rw [hfac, Finset.mul_sum]
  have hfilt : (∑ r ∈ Finset.Icc (-((3 * n : ℕ) : ℤ)) ((3 * n : ℕ) : ℤ),
      (1 / 3 : ℝ) * (if r % 3 = 0 then 3 * ((trin (3 * n) r : ℝ) * Real.cos ((r : ℝ) * θ)) else 0)) =
      ∑ r ∈ (Finset.Icc (-((3 * n : ℕ) : ℤ)) ((3 * n : ℕ) : ℤ)).filter (fun r => r % 3 = 0),
        (trin (3 * n) r : ℝ) * Real.cos ((r : ℝ) * θ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro r _
    split_ifs <;> ring
  rw [hfilt]
  symm
  apply Finset.sum_nbij' (fun k => 3 * k) (fun r => r / 3)
  · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_filter, Finset.mem_Icc]; push_cast; omega
  · intro r hr; rw [Finset.mem_filter, Finset.mem_Icc] at hr; rw [Finset.mem_Icc]; omega
  · intro k _; omega
  · intro r hr; rw [Finset.mem_filter] at hr; omega
  · intro k _; push_cast; rfl

private lemma F_n_eq_sum (n : ℕ) (θ : ℝ) :
    F_n n θ = ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      if (k - (n : ℤ)) % 2 ≠ 0 then
        (trin (3 * n) (3 * k) : ℝ) * Real.cos (3 * (k : ℝ) * θ)
      else 0 := by
  have hS0 := S3_eq_sum n θ
  have hS1 := S3_eq_sum n (θ + Real.pi)
  have hcos_pi : ∀ α : ℝ, (1 + 2 * Real.cos (α + Real.pi)) ^ (3 * n) =
      (-1 : ℝ) ^ n * (-1 + 2 * Real.cos α) ^ (3 * n) := by
    intro α
    rw [Real.cos_add_pi]
    have heq : 1 + 2 * -Real.cos α = (-1 : ℝ) * (-1 + 2 * Real.cos α) := by ring
    rw [heq, mul_pow, pow_mul]
    have hm1 : (-1 : ℝ) ^ 3 = -1 := by norm_num
    rw [hm1]
  have hF_split : F_n n θ = (1 / 2) * (
      (1 / 3) * ((1 + 2 * Real.cos θ) ^ (3 * n) +
        (1 + 2 * Real.cos (θ + 2 * Real.pi / 3)) ^ (3 * n) +
        (1 + 2 * Real.cos (θ + 4 * Real.pi / 3)) ^ (3 * n)) -
      (-1 : ℝ) ^ n * ((1 / 3) * ((1 + 2 * Real.cos (θ + Real.pi)) ^ (3 * n) +
        (1 + 2 * Real.cos (θ + Real.pi + 2 * Real.pi / 3)) ^ (3 * n) +
        (1 + 2 * Real.cos (θ + Real.pi + 4 * Real.pi / 3)) ^ (3 * n)))) := by
    have ha1 : θ + Real.pi + 2 * Real.pi / 3 = (θ + 2 * Real.pi / 3) + Real.pi := by ring
    have ha2 : θ + Real.pi + 4 * Real.pi / 3 = (θ + 4 * Real.pi / 3) + Real.pi := by ring
    rw [ha1, ha2, hcos_pi θ, hcos_pi (θ + 2 * Real.pi / 3), hcos_pi (θ + 4 * Real.pi / 3)]
    have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← mul_pow]; norm_num
    dsimp only [F_n]
    linear_combination (1 / 6) * (((-1 + 2 * Real.cos θ) ^ (3 * n) +
      (-1 + 2 * Real.cos (θ + 2 * Real.pi / 3)) ^ (3 * n) +
      (-1 + 2 * Real.cos (θ + 4 * Real.pi / 3)) ^ (3 * n)) * hsq)
  rw [hF_split, hS0, hS1, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  have harg : 3 * (k : ℝ) * (θ + Real.pi) = 3 * (k : ℝ) * θ + (3 * k : ℤ) * Real.pi := by
    push_cast; ring
  rw [harg, Real.cos_add_int_mul_pi]
  have hsign : (-1 : ℝ) ^ n * ((-1 : ℝ) ^ (3 * k)) =
      if (k - (n : ℤ)) % 2 ≠ 0 then -1 else 1 := by
    have hpow : (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n : ℤ) := by rw [zpow_natCast]
    rw [hpow, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    have hpar : ((n : ℤ) + 3 * k) % 2 = 0 ∨ ((n : ℤ) + 3 * k) % 2 = 1 := by omega
    rcases hpar with hev | hodd
    · have hcond : ¬((k - (n : ℤ)) % 2 ≠ 0) := by omega
      rw [if_neg hcond]
      obtain ⟨m, hm⟩ : ∃ m : ℤ, (n : ℤ) + 3 * k = 2 * m := ⟨((n : ℤ) + 3 * k) / 2, by omega⟩
      rw [hm, zpow_mul]; norm_num
    · have hcond : (k - (n : ℤ)) % 2 ≠ 0 := by omega
      rw [if_pos hcond]
      obtain ⟨m, hm⟩ : ∃ m : ℤ, (n : ℤ) + 3 * k = 2 * m + 1 := ⟨((n : ℤ) + 3 * k) / 2, by omega⟩
      rw [hm, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul]; norm_num
  have hre : (1 / 2 : ℝ) * ((trin (3 * n) (3 * k) : ℝ) * Real.cos (3 * (k : ℝ) * θ) -
      (-1 : ℝ) ^ n * ((trin (3 * n) (3 * k) : ℝ) * ((-1 : ℝ) ^ (3 * k) * Real.cos (3 * (k : ℝ) * θ)))) =
      ((1 - (-1 : ℝ) ^ n * (-1 : ℝ) ^ (3 * k)) / 2) *
        ((trin (3 * n) (3 * k) : ℝ) * Real.cos (3 * (k : ℝ) * θ)) := by ring
  rw [hre, hsign]
  split_ifs <;> ring

private lemma integral_cos_six_mul (d : ℤ) :
    ∫ θ in (-(Real.pi / 6))..(Real.pi / 6), Real.cos (6 * (d : ℝ) * θ) =
      if d = 0 then Real.pi / 3 else 0 := by
  by_cases hd : d = 0
  · subst hd; simp; ring
  · rw [if_neg hd]
    have hdR : (6 * (d : ℝ)) ≠ 0 := mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hd)
    have hderiv : ∀ θ ∈ Set.uIcc (-(Real.pi / 6)) (Real.pi / 6),
        HasDerivAt (fun x => Real.sin (6 * (d : ℝ) * x) / (6 * (d : ℝ)))
          (Real.cos (6 * (d : ℝ) * θ)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun x => 6 * (d : ℝ) * x) (6 * (d : ℝ)) θ := by
        simpa using (hasDerivAt_id θ).const_mul (6 * (d : ℝ))
      have h2 := (Real.hasDerivAt_sin (6 * (d : ℝ) * θ)).comp θ h1
      have h3 := h2.div_const (6 * (d : ℝ))
      simpa [mul_div_cancel_right₀ _ hdR] using h3
    have hint : IntervalIntegrable (fun θ => Real.cos (6 * (d : ℝ) * θ))
        MeasureTheory.volume (-(Real.pi / 6)) (Real.pi / 6) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hp : 6 * (d : ℝ) * (Real.pi / 6) = (d : ℤ) * Real.pi := by ring
    have hm : 6 * (d : ℝ) * (-(Real.pi / 6)) = (-d : ℤ) * Real.pi := by push_cast; ring
    rw [hp, hm, Real.sin_int_mul_pi d, Real.sin_int_mul_pi (-d)]; ring

private lemma intervalIntegrable_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have h1 : IntervalIntegrable (f i) MeasureTheory.volume a b := hf i (Finset.mem_insert_self i s)
    have h2 : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) MeasureTheory.volume a b :=
      intervalIntegrable_finset_sum s fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [intervalIntegral.integral_add h1 h2, ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma Kshift_integral (n : ℕ) (u : ℤ) :
    (Kshift n u : ℝ) =
      (3 / Real.pi) * ∫ θ in (-(Real.pi / 6))..(Real.pi / 6),
        (F_n n θ) ^ 2 * Real.cos (6 * (u : ℝ) * θ) := by
  let a : ℤ → ℝ := fun k => if (k - (n : ℤ)) % 2 ≠ 0 then (trin (3 * n) (3 * k) : ℝ) else 0
  have hF : ∀ θ : ℝ, F_n n θ = ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), a k * Real.cos (3 * (k : ℝ) * θ) := by
    intro θ; rw [F_n_eq_sum]; apply Finset.sum_congr rfl; intro k _
    dsimp only [a]; split_ifs <;> ring
  have hexp : ∀ θ : ℝ, (F_n n θ) ^ 2 * Real.cos (6 * (u : ℝ) * θ) =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (a k * a j) * (Real.cos (3 * (k : ℝ) * θ) * Real.cos (3 * (j : ℝ) * θ) *
          Real.cos (6 * (u : ℝ) * θ)) := by
    intro θ
    rw [hF θ, sq, Finset.sum_mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _; ring
  simp_rw [hexp]
  have hint_inner : ∀ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      IntervalIntegrable (fun θ => ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (a k * a j) * (Real.cos (3 * (k : ℝ) * θ) * Real.cos (3 * (j : ℝ) * θ) *
          Real.cos (6 * (u : ℝ) * θ)))
        MeasureTheory.volume (-(Real.pi / 6)) (Real.pi / 6) := by
    intro k _
    have hc : Continuous (fun θ => ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (a k * a j) * (Real.cos (3 * (k : ℝ) * θ) * Real.cos (3 * (j : ℝ) * θ) *
          Real.cos (6 * (u : ℝ) * θ))) := by fun_prop
    exact hc.intervalIntegrable _ _
  rw [intervalIntegral_finset_sum _ hint_inner]
  have hterm : ∀ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      (∫ θ in (-(Real.pi / 6))..(Real.pi / 6),
        ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          (a k * a j) * (Real.cos (3 * (k : ℝ) * θ) * Real.cos (3 * (j : ℝ) * θ) *
            Real.cos (6 * (u : ℝ) * θ))) =
      ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (a k * a j) * (Real.pi / 12) *
          ((if k - j = 2 * u then (1 : ℝ) else 0) + (if k - j = -(2 * u) then 1 else 0) +
           (if k + j = 2 * u then 1 else 0) + (if k + j = -(2 * u) then 1 else 0)) := by
    intro k _
    rw [intervalIntegral_finset_sum]
    · apply Finset.sum_congr rfl; intro j _
      rw [intervalIntegral.integral_const_mul]
      by_cases hpar : (k - (n : ℤ)) % 2 ≠ 0 ∧ (j - (n : ℤ)) % 2 ≠ 0
      · have hkj_sub : k - j = 2 * ((k - j) / 2) := by omega
        have hkj_add : k + j = 2 * ((k + j) / 2) := by omega
        set d1 : ℤ := (k - j) / 2 - u
        set d2 : ℤ := (k - j) / 2 + u
        set d3 : ℤ := (k + j) / 2 - u
        set d4 : ℤ := (k + j) / 2 + u
        have htrig : ∀ θ : ℝ, Real.cos (3 * (k : ℝ) * θ) * Real.cos (3 * (j : ℝ) * θ) *
            Real.cos (6 * (u : ℝ) * θ) =
            (1 / 4 : ℝ) * (Real.cos (6 * (d1 : ℝ) * θ) + Real.cos (6 * (d2 : ℝ) * θ) +
              Real.cos (6 * (d3 : ℝ) * θ) + Real.cos (6 * (d4 : ℝ) * θ)) := by
          intro θ
          have e1 : 6 * (d1 : ℝ) * θ = (3 * (k : ℝ) * θ - 3 * (j : ℝ) * θ) - 6 * (u : ℝ) * θ := by
            have : ((k - j : ℤ) : ℝ) = 2 * (((k - j) / 2 : ℤ) : ℝ) := by exact_mod_cast hkj_sub
            have h1 : 6 * (d1 : ℝ) = 3 * (k : ℝ) - 3 * (j : ℝ) - 6 * (u : ℝ) := by
              dsimp only [d1]; push_cast at this ⊢; linarith
            rw [h1]; ring
          have e2 : 6 * (d2 : ℝ) * θ = (3 * (k : ℝ) * θ - 3 * (j : ℝ) * θ) + 6 * (u : ℝ) * θ := by
            have : ((k - j : ℤ) : ℝ) = 2 * (((k - j) / 2 : ℤ) : ℝ) := by exact_mod_cast hkj_sub
            have h1 : 6 * (d2 : ℝ) = 3 * (k : ℝ) - 3 * (j : ℝ) + 6 * (u : ℝ) := by
              dsimp only [d2]; push_cast at this ⊢; linarith
            rw [h1]; ring
          have e3 : 6 * (d3 : ℝ) * θ = (3 * (k : ℝ) * θ + 3 * (j : ℝ) * θ) - 6 * (u : ℝ) * θ := by
            have : ((k + j : ℤ) : ℝ) = 2 * (((k + j) / 2 : ℤ) : ℝ) := by exact_mod_cast hkj_add
            have h1 : 6 * (d3 : ℝ) = 3 * (k : ℝ) + 3 * (j : ℝ) - 6 * (u : ℝ) := by
              dsimp only [d3]; push_cast at this ⊢; linarith
            rw [h1]; ring
          have e4 : 6 * (d4 : ℝ) * θ = (3 * (k : ℝ) * θ + 3 * (j : ℝ) * θ) + 6 * (u : ℝ) * θ := by
            have : ((k + j : ℤ) : ℝ) = 2 * (((k + j) / 2 : ℤ) : ℝ) := by exact_mod_cast hkj_add
            have h1 : 6 * (d4 : ℝ) = 3 * (k : ℝ) + 3 * (j : ℝ) + 6 * (u : ℝ) := by
              dsimp only [d4]; push_cast at this ⊢; linarith
            rw [h1]; ring
          rw [e1, e2, e3, e4, Real.cos_sub, Real.cos_add, Real.cos_sub, Real.cos_add,
              Real.cos_sub, Real.cos_add]; ring
        simp_rw [htrig]
        rw [intervalIntegral.integral_const_mul]
        have hi : ∀ d : ℤ, IntervalIntegrable (fun θ => Real.cos (6 * (d : ℝ) * θ))
            MeasureTheory.volume (-(Real.pi / 6)) (Real.pi / 6) := fun d =>
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
        rw [intervalIntegral.integral_add ((hi d1 |>.add (hi d2)).add (hi d3)) (hi d4),
            intervalIntegral.integral_add ((hi d1).add (hi d2)) (hi d3),
            intervalIntegral.integral_add (hi d1) (hi d2),
            integral_cos_six_mul d1, integral_cos_six_mul d2,
            integral_cos_six_mul d3, integral_cos_six_mul d4]
        have h1 : (d1 = 0) ↔ (k - j = 2 * u) := by dsimp only [d1]; omega
        have h2 : (d2 = 0) ↔ (k - j = -(2 * u)) := by dsimp only [d2]; omega
        have h3 : (d3 = 0) ↔ (k + j = 2 * u) := by dsimp only [d3]; omega
        have h4 : (d4 = 0) ↔ (k + j = -(2 * u)) := by dsimp only [d4]; omega
        simp only [h1, h2, h3, h4]
        split_ifs <;> ring
      · have hzero : a k * a j = 0 := by
          dsimp only [a]; by_cases hk : (k - (n : ℤ)) % 2 ≠ 0
          · have hj : ¬((j - (n : ℤ)) % 2 ≠ 0) := fun h => hpar ⟨hk, h⟩
            rw [if_neg hj, mul_zero]
          · rw [if_neg hk, zero_mul]
        rw [hzero, zero_mul, zero_mul, zero_mul]
    · intro j _
      exact (continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)) |>.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  rw [Finset.sum_congr rfl hterm]
  have ha_eval : ∀ r : ℤ,
      (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        if j = k + 2 * r then a k * a j else 0) = (Kshift n r : ℝ) := by
    intro r
    dsimp only [Kshift]; push_cast
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.sum_ite_eq']
    by_cases hmem : k + 2 * r ∈ Finset.Icc (-(n : ℤ)) (n : ℤ)
    · rw [if_pos hmem]
      dsimp only [a]
      have hpar_eq : ((k + 2 * r - (n : ℤ)) % 2 ≠ 0) ↔ ((k - (n : ℤ)) % 2 ≠ 0) := by omega
      by_cases hp : (k - (n : ℤ)) % 2 ≠ 0
      · rw [if_pos hp, if_pos (hpar_eq.mpr hp), if_pos hp]
      · rw [if_neg hp, zero_mul, if_neg hp]
    · rw [if_neg hmem]
      rw [Finset.mem_Icc] at hmem
      have hgt : ((3 * n : ℕ) : ℤ) < |3 * (k + 2 * r)| := by
        rcases lt_or_ge (k + 2 * r) (-(n : ℤ)) with hlt | hge
        · rw [abs_of_neg (by omega)]; push_cast; omega
        · have hgt' : (n : ℤ) < k + 2 * r := by omega
          rw [abs_of_pos (by omega)]; push_cast; omega
      simp [trin_eq_zero_of_gt (3 * n) (3 * (k + 2 * r)) hgt]
  have ha_neg : ∀ k : ℤ, a (-k) = a k := by
    intro k; dsimp only [a]
    have hpar_iff : ((-k - (n : ℤ)) % 2 ≠ 0) ↔ ((k - (n : ℤ)) % 2 ≠ 0) := by omega
    by_cases hp : (k - (n : ℤ)) % 2 ≠ 0
    · rw [if_pos hp, if_pos (hpar_iff.mpr hp)]
      have h3 : 3 * (-k) = -(3 * k) := by ring
      rw [h3, trin_neg]
    · rw [if_neg hp, if_neg (mt hpar_iff.mp hp)]
  have hsum4 : (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      (a k * a j) * (Real.pi / 12) *
        ((if k - j = 2 * u then (1 : ℝ) else 0) + (if k - j = -(2 * u) then 1 else 0) +
         (if k + j = 2 * u then 1 else 0) + (if k + j = -(2 * u) then 1 else 0))) =
      (Real.pi / 12) * ((Kshift n (-u) : ℝ) + (Kshift n u : ℝ) +
        (Kshift n (-u) : ℝ) + (Kshift n u : ℝ)) := by
    have h1 : (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        if k - j = 2 * u then a k * a j else 0) = (Kshift n (-u) : ℝ) := by
      rw [← ha_eval (-u)]; apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro j _
      have : (k - j = 2 * u) ↔ (j = k + 2 * (-u)) := by omega
      simp only [this]
    have h2 : (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        if k - j = -(2 * u) then a k * a j else 0) = (Kshift n u : ℝ) := by
      rw [← ha_eval u]; apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro j _
      have : (k - j = -(2 * u)) ↔ (j = k + 2 * u) := by omega
      simp only [this]
    have h3 : (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        if k + j = 2 * u then a k * a j else 0) = (Kshift n (-u) : ℝ) := by
      rw [← ha_eval (-u)]; apply Finset.sum_congr rfl; intro k _
      symm; apply Finset.sum_bij (fun j _ => -j)
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro j1 _ j2 _ h; omega
      · intro j hj; rw [Finset.mem_Icc] at hj; exact ⟨-j, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro j _
        have : (j = k + 2 * (-u)) ↔ (k + -j = 2 * u) := by omega
        simp only [this, ha_neg]
    have h4 : (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        if k + j = -(2 * u) then a k * a j else 0) = (Kshift n u : ℝ) := by
      rw [← ha_eval u]; apply Finset.sum_congr rfl; intro k _
      symm; apply Finset.sum_bij (fun j _ => -j)
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro j1 _ j2 _ h; omega
      · intro j hj; rw [Finset.mem_Icc] at hj; exact ⟨-j, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro j _
        have : (j = k + 2 * u) ↔ (k + -j = -(2 * u)) := by omega
        simp only [this, ha_neg]
    calc (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          (a k * a j) * (Real.pi / 12) *
            ((if k - j = 2 * u then (1 : ℝ) else 0) + (if k - j = -(2 * u) then 1 else 0) +
             (if k + j = 2 * u then 1 else 0) + (if k + j = -(2 * u) then 1 else 0)))
        = (Real.pi / 12) *
            ((∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
                if k - j = 2 * u then a k * a j else 0) +
             (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
                if k - j = -(2 * u) then a k * a j else 0) +
             (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
                if k + j = 2 * u then a k * a j else 0) +
             (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
                if k + j = -(2 * u) then a k * a j else 0)) := by
          simp_rw [← Finset.sum_add_distrib]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro k _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _
          split_ifs <;> ring
      _ = (Real.pi / 12) * ((Kshift n (-u) : ℝ) + (Kshift n u : ℝ) +
            (Kshift n (-u) : ℝ) + (Kshift n u : ℝ)) := by rw [h1, h2, h3, h4]
  rw [hsum4, Kshift_neg]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi]; ring

private lemma one_sub_cos_le_half_sq (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have := Real.cos_two_mul (x / 2)
    have hsq := Real.sin_sq_add_cos_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at this
    linarith
  have hsin : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  have hsq_le : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    have h1 := mul_self_le_mul_self (abs_nonneg _) hsin
    rw [← sq, ← sq, sq_abs, sq_abs] at h1
    exact h1
  linarith

private lemma one_sub_cos_bounds (θ : ℝ) (hθ : |θ| ≤ Real.pi / 6) :
    θ ^ 2 / 2 - θ ^ 4 / 24 ≤ 1 - Real.cos θ ∧ 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  refine ⟨?_, one_sub_cos_le_half_sq θ⟩
  have hcos : 1 - Real.cos θ = 2 * Real.sin (|θ| / 2) ^ 2 := by
    have h1 : Real.cos θ = Real.cos |θ| := by
      rcases le_or_gt 0 θ with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, Real.cos_neg]
    have h2 := Real.cos_two_mul (|θ| / 2)
    have hsq := Real.sin_sq_add_cos_sq (|θ| / 2)
    rw [show 2 * (|θ| / 2) = |θ| by ring] at h2
    linarith
  rw [hcos]
  set y := |θ| / 2
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    dsimp only [y]; linarith
  have hsin_ge : y - y ^ 3 / 6 ≤ Real.sin y := by
    rcases eq_or_lt_of_le hy0 with h0 | hpos
    · rw [← h0]; simp
    · exact le_of_lt (Real.sin_gt_sub_cube hpos)
  have hy_sq1 : y ^ 2 ≤ 1 := by nlinarith
  have hy_cube : y ^ 3 ≤ y := by nlinarith
  have hnonneg : 0 ≤ y - y ^ 3 / 6 := by linarith
  have hsq : (y - y ^ 3 / 6) ^ 2 ≤ Real.sin y ^ 2 := by
    have h1 := mul_self_le_mul_self hnonneg hsin_ge
    rwa [← sq, ← sq] at h1
  have hy_sq : y ^ 2 = θ ^ 2 / 4 := by dsimp only [y]; rw [div_pow, sq_abs]; ring
  have hy_4 : y ^ 4 = θ ^ 4 / 16 := by
    have : y ^ 4 = (y ^ 2) ^ 2 := by ring
    rw [this, hy_sq]; ring
  have hy6 : 0 ≤ y ^ 6 := by positivity
  nlinarith

private lemma exp_neg_sub_sq_le_one_sub {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    Real.exp (-y - y ^ 2) ≤ 1 - y ∧ 1 - y ≤ Real.exp (-y) := by
  refine ⟨?_, by linarith [Real.add_one_le_exp (-y)]⟩
  set z := y + y ^ 2
  have hz0 : 0 ≤ z := by positivity
  have hsum := Real.sum_le_exp_of_nonneg hz0 3
  simp [Finset.sum_range_succ, Nat.factorial] at hsum
  have hpoly : 1 ≤ (1 - y) * (1 + z + z ^ 2 / 2) := by
    dsimp only [z]; nlinarith [sq_nonneg y]
  have hmul : 1 ≤ (1 - y) * Real.exp z :=
    le_trans hpoly (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have hneg : -y - y ^ 2 = -z := by dsimp only [z]; ring
  rw [hneg, Real.exp_neg]
  exact (inv_le_iff_one_le_mul₀ (Real.exp_pos z)).mpr (by linarith)

private lemma F_n_main_approx (n : ℕ) (θ : ℝ) (hθ : |θ| ≤ Real.pi / 6) :
    |(F_n n θ / ((3 : ℝ) ^ (3 * n) / 6)) ^ 2 - ((1 + 2 * Real.cos θ) / 3) ^ (6 * n)| ≤
      35 * (4 / 5 : ℝ) ^ n := by
  have hθ_le : -(Real.pi / 6) ≤ θ ∧ θ ≤ Real.pi / 6 := abs_le.mp hθ
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hcos_main : 0 ≤ Real.cos θ ∧ Real.cos θ ≤ 1 := by
    refine ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩, Real.cos_le_one θ⟩
  have hsqrt3 : √3 ≤ 7 / 4 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hcos_band : ∀ α : ℝ, Real.pi / 2 ≤ α → α ≤ 5 * Real.pi / 6 →
      -(7 / 8 : ℝ) ≤ Real.cos α ∧ Real.cos α ≤ 0 := by
    intro α h1 h2
    refine ⟨?_, ?_⟩
    · have hle : Real.cos (5 * Real.pi / 6) ≤ Real.cos α :=
        Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h2
      have h56 : Real.cos (5 * Real.pi / 6) = -(√3 / 2) := by
        rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub, Real.cos_pi_div_six]
      linarith
    · have hle : Real.cos α ≤ Real.cos (Real.pi / 2) :=
        Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h1
      rwa [Real.cos_pi_div_two] at hle
  have hcos1 := hcos_band (θ + 2 * Real.pi / 3) (by linarith) (by linarith)
  have hcos2 : -(7 / 8 : ℝ) ≤ Real.cos (θ + 4 * Real.pi / 3) ∧ Real.cos (θ + 4 * Real.pi / 3) ≤ 0 := by
    have heq : Real.cos (θ + 4 * Real.pi / 3) = Real.cos (2 * Real.pi / 3 - θ) := by
      have h1 : θ + 4 * Real.pi / 3 = (-(2 * Real.pi / 3 - θ)) + (1 : ℤ) * (2 * Real.pi) := by
        push_cast; ring
      rw [h1, Real.cos_add_int_mul_two_pi, Real.cos_neg]
    rw [heq]; exact hcos_band (2 * Real.pi / 3 - θ) (by linarith) (by linarith)
  have hbd_term : ∀ x : ℝ, |x| ≤ 11 / 4 → |(x / 3) ^ (3 * n)| ≤ (4 / 5 : ℝ) ^ n := by
    intro x hx
    rw [abs_pow, pow_mul]
    have h1 : |x / 3| ≤ 11 / 12 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
    have h2 : |x / 3| ^ 3 ≤ (11 / 12 : ℝ) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h1 3
    have h3 : (11 / 12 : ℝ) ^ 3 ≤ 4 / 5 := by norm_num
    exact pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) 3) (le_trans h2 h3) n
  have hdiv3 : ∀ x : ℝ, x ^ (3 * n) / (3 : ℝ) ^ (3 * n) = (x / 3) ^ (3 * n) := fun x =>
    (div_pow x 3 (3 * n)).symm
  set A := F_n n θ / ((3 : ℝ) ^ (3 * n) / 6)
  set B := ((1 + 2 * Real.cos θ) / 3) ^ (3 * n)
  have hA_eq : A - B =
      -((-1 + 2 * Real.cos θ) / 3) ^ (3 * n) +
      ((1 + 2 * Real.cos (θ + 2 * Real.pi / 3)) / 3) ^ (3 * n) -
      ((-1 + 2 * Real.cos (θ + 2 * Real.pi / 3)) / 3) ^ (3 * n) +
      ((1 + 2 * Real.cos (θ + 4 * Real.pi / 3)) / 3) ^ (3 * n) -
      ((-1 + 2 * Real.cos (θ + 4 * Real.pi / 3)) / 3) ^ (3 * n) := by
    dsimp only [A, B, F_n]
    have h3pos : (3 : ℝ) ^ (3 * n) ≠ 0 := pow_ne_zero _ (by norm_num)
    simp only [← hdiv3]
    field_simp; ring
  have hAB : |A - B| ≤ 5 * (4 / 5 : ℝ) ^ n := by
    rw [hA_eq]
    have t1 : |((-1 + 2 * Real.cos θ) / 3) ^ (3 * n)| ≤ (4 / 5 : ℝ) ^ n :=
      hbd_term _ (abs_le.mpr ⟨by linarith, by linarith⟩)
    have t2 : |((1 + 2 * Real.cos (θ + 2 * Real.pi / 3)) / 3) ^ (3 * n)| ≤ (4 / 5 : ℝ) ^ n :=
      hbd_term _ (abs_le.mpr ⟨by linarith, by linarith⟩)
    have t3 : |((-1 + 2 * Real.cos (θ + 2 * Real.pi / 3)) / 3) ^ (3 * n)| ≤ (4 / 5 : ℝ) ^ n :=
      hbd_term _ (abs_le.mpr ⟨by linarith, by linarith⟩)
    have t4 : |((1 + 2 * Real.cos (θ + 4 * Real.pi / 3)) / 3) ^ (3 * n)| ≤ (4 / 5 : ℝ) ^ n :=
      hbd_term _ (abs_le.mpr ⟨by linarith, by linarith⟩)
    have t5 : |((-1 + 2 * Real.cos (θ + 4 * Real.pi / 3)) / 3) ^ (3 * n)| ≤ (4 / 5 : ℝ) ^ n :=
      hbd_term _ (abs_le.mpr ⟨by linarith, by linarith⟩)
    have ha1 := abs_sub (-((-1 + 2 * Real.cos θ) / 3) ^ (3 * n) +
      ((1 + 2 * Real.cos (θ + 2 * Real.pi / 3)) / 3) ^ (3 * n) -
      ((-1 + 2 * Real.cos (θ + 2 * Real.pi / 3)) / 3) ^ (3 * n) +
      ((1 + 2 * Real.cos (θ + 4 * Real.pi / 3)) / 3) ^ (3 * n))
      (((-1 + 2 * Real.cos (θ + 4 * Real.pi / 3)) / 3) ^ (3 * n))
    have ha2 := abs_add_le (-((-1 + 2 * Real.cos θ) / 3) ^ (3 * n) +
      ((1 + 2 * Real.cos (θ + 2 * Real.pi / 3)) / 3) ^ (3 * n) -
      ((-1 + 2 * Real.cos (θ + 2 * Real.pi / 3)) / 3) ^ (3 * n))
      (((1 + 2 * Real.cos (θ + 4 * Real.pi / 3)) / 3) ^ (3 * n))
    have ha3 := abs_sub (-((-1 + 2 * Real.cos θ) / 3) ^ (3 * n) +
      ((1 + 2 * Real.cos (θ + 2 * Real.pi / 3)) / 3) ^ (3 * n))
      (((-1 + 2 * Real.cos (θ + 2 * Real.pi / 3)) / 3) ^ (3 * n))
    have ha4 := abs_add_le (-((-1 + 2 * Real.cos θ) / 3) ^ (3 * n))
      (((1 + 2 * Real.cos (θ + 2 * Real.pi / 3)) / 3) ^ (3 * n))
    rw [abs_neg] at ha4
    linarith
  have hB_le : |B| ≤ 1 := by
    dsimp only [B]; rw [abs_pow]
    have : |(1 + 2 * Real.cos θ) / 3| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact pow_le_one₀ (abs_nonneg _) this
  have hpow45 : (4 / 5 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hApB : |A + B| ≤ 7 := by
    have : A + B = (A - B) + 2 * B := by ring
    rw [this]
    have := abs_add_le (A - B) (2 * B)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
    linarith
  have hB2 : B ^ 2 = ((1 + 2 * Real.cos θ) / 3) ^ (6 * n) := by
    dsimp only [B]; rw [← pow_mul, show 3 * n * 2 = 6 * n by omega]
  rw [← hB2, show A ^ 2 - B ^ 2 = (A - B) * (A + B) by ring, abs_mul]
  calc |A - B| * |A + B| ≤ (5 * (4 / 5 : ℝ) ^ n) * 7 :=
        mul_le_mul hAB hApB (abs_nonneg _) (by positivity)
    _ = 35 * (4 / 5 : ℝ) ^ n := by ring

private lemma g_pow_gaussian_approx (n : ℕ) (θ : ℝ) (hθ : |θ| ≤ Real.pi / 6) :
    |((1 + 2 * Real.cos θ) / 3) ^ (6 * n) - Real.exp (-2 * (n : ℝ) * θ ^ 2)| ≤
      (n : ℝ) * θ ^ 4 * Real.exp (-(3 / 2) * (n : ℝ) * θ ^ 2) := by
  have hcos := one_sub_cos_bounds θ hθ
  have hθ1 : |θ| ≤ 1 := le_trans hθ (by linarith [Real.pi_lt_d2])
  have hθsq1 : θ ^ 2 ≤ 1 := by
    have h1 := mul_self_le_mul_self (abs_nonneg θ) hθ1
    rw [← sq, sq_abs] at h1; linarith
  have hθ4_le : θ ^ 4 ≤ θ ^ 2 := by nlinarith [sq_nonneg θ]
  set y := (2 / 3 : ℝ) * (1 - Real.cos θ)
  have hy0 : 0 ≤ y := by dsimp only [y]; linarith [Real.cos_le_one θ]
  have hy_ub : y ≤ θ ^ 2 / 3 := by dsimp only [y]; linarith
  have hy_lb : θ ^ 2 / 3 - θ ^ 4 / 36 ≤ y := by dsimp only [y]; linarith
  have hy1 : y ≤ 1 / 2 := by linarith
  have hgy : (1 + 2 * Real.cos θ) / 3 = 1 - y := by dsimp only [y]; ring
  have hexp := exp_neg_sub_sq_le_one_sub hy0 hy1
  have hy_sq : y ^ 2 ≤ θ ^ 4 / 9 := by
    have := mul_self_le_mul_self hy0 hy_ub
    nlinarith
  have hg_lo : Real.exp (-(θ ^ 2 / 3) - θ ^ 4 / 9) ≤ (1 + 2 * Real.cos θ) / 3 := by
    rw [hgy]; exact le_trans (Real.exp_le_exp.mpr (by linarith)) hexp.1
  have hg_hi : (1 + 2 * Real.cos θ) / 3 ≤ Real.exp (-(θ ^ 2 / 3) + θ ^ 4 / 36) := by
    rw [hgy]; exact le_trans hexp.2 (Real.exp_le_exp.mpr (by linarith))
  have hg_nn : 0 ≤ (1 + 2 * Real.cos θ) / 3 := by rw [hgy]; linarith
  have hpow_lo : Real.exp (-2 * (n : ℝ) * θ ^ 2 - (2 / 3) * (n : ℝ) * θ ^ 4) ≤
      ((1 + 2 * Real.cos θ) / 3) ^ (6 * n) := by
    have h1 := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hg_lo (6 * n)
    rw [← Real.exp_nat_mul] at h1
    have heq : ((6 * n : ℕ) : ℝ) * (-(θ ^ 2 / 3) - θ ^ 4 / 9) =
        -2 * (n : ℝ) * θ ^ 2 - (2 / 3) * (n : ℝ) * θ ^ 4 := by push_cast; ring
    rwa [heq] at h1
  have hpow_hi : ((1 + 2 * Real.cos θ) / 3) ^ (6 * n) ≤
      Real.exp (-2 * (n : ℝ) * θ ^ 2 + (1 / 6) * (n : ℝ) * θ ^ 4) := by
    have h1 := pow_le_pow_left₀ hg_nn hg_hi (6 * n)
    rw [← Real.exp_nat_mul] at h1
    have heq : ((6 * n : ℕ) : ℝ) * (-(θ ^ 2 / 3) + θ ^ 4 / 36) =
        -2 * (n : ℝ) * θ ^ 2 + (1 / 6) * (n : ℝ) * θ ^ 4 := by push_cast; ring
    rwa [heq] at h1
  rw [abs_le]
  constructor
  ·
    have h1 : Real.exp (-2 * (n : ℝ) * θ ^ 2) - ((1 + 2 * Real.cos θ) / 3) ^ (6 * n) ≤
        Real.exp (-2 * (n : ℝ) * θ ^ 2) * (1 - Real.exp (-((2 / 3) * (n : ℝ) * θ ^ 4))) := by
      have hmul : Real.exp (-2 * (n : ℝ) * θ ^ 2) * Real.exp (-((2 / 3) * (n : ℝ) * θ ^ 4)) =
          Real.exp (-2 * (n : ℝ) * θ ^ 2 - (2 / 3) * (n : ℝ) * θ ^ 4) := by
        rw [← Real.exp_add, sub_eq_add_neg]
      linarith
    have h2 : 1 - Real.exp (-((2 / 3) * (n : ℝ) * θ ^ 4)) ≤ (2 / 3) * (n : ℝ) * θ ^ 4 := by
      linarith [Real.add_one_le_exp (-((2 / 3) * (n : ℝ) * θ ^ 4))]
    have h3 : Real.exp (-2 * (n : ℝ) * θ ^ 2) ≤ Real.exp (-(3 / 2) * (n : ℝ) * θ ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg θ])
    have h4 : (2 / 3) * (n : ℝ) * θ ^ 4 ≤ (n : ℝ) * θ ^ 4 := by
      have : (0 : ℝ) ≤ (n : ℝ) * θ ^ 4 := by positivity
      linarith
    have h5 : Real.exp (-2 * (n : ℝ) * θ ^ 2) * (1 - Real.exp (-((2 / 3) * (n : ℝ) * θ ^ 4))) ≤
        (n : ℝ) * θ ^ 4 * Real.exp (-(3 / 2) * (n : ℝ) * θ ^ 2) := by
      calc Real.exp (-2 * (n : ℝ) * θ ^ 2) * (1 - Real.exp (-((2 / 3) * (n : ℝ) * θ ^ 4)))
          ≤ Real.exp (-2 * (n : ℝ) * θ ^ 2) * ((2 / 3) * (n : ℝ) * θ ^ 4) :=
            mul_le_mul_of_nonneg_left h2 (le_of_lt (Real.exp_pos _))
        _ ≤ Real.exp (-(3 / 2) * (n : ℝ) * θ ^ 2) * ((n : ℝ) * θ ^ 4) :=
            mul_le_mul h3 h4 (by positivity) (le_of_lt (Real.exp_pos _))
        _ = (n : ℝ) * θ ^ 4 * Real.exp (-(3 / 2) * (n : ℝ) * θ ^ 2) := by ring
    linarith
  ·
    have h1 : ((1 + 2 * Real.cos θ) / 3) ^ (6 * n) - Real.exp (-2 * (n : ℝ) * θ ^ 2) ≤
        Real.exp (-2 * (n : ℝ) * θ ^ 2 + (1 / 6) * (n : ℝ) * θ ^ 4) *
          (1 - Real.exp (-((1 / 6) * (n : ℝ) * θ ^ 4))) := by
      have hmul : Real.exp (-2 * (n : ℝ) * θ ^ 2 + (1 / 6) * (n : ℝ) * θ ^ 4) *
          Real.exp (-((1 / 6) * (n : ℝ) * θ ^ 4)) = Real.exp (-2 * (n : ℝ) * θ ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    have h2 : 1 - Real.exp (-((1 / 6) * (n : ℝ) * θ ^ 4)) ≤ (1 / 6) * (n : ℝ) * θ ^ 4 := by
      linarith [Real.add_one_le_exp (-((1 / 6) * (n : ℝ) * θ ^ 4))]
    have h3 : Real.exp (-2 * (n : ℝ) * θ ^ 2 + (1 / 6) * (n : ℝ) * θ ^ 4) ≤
        Real.exp (-(3 / 2) * (n : ℝ) * θ ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h4 : (1 / 6) * (n : ℝ) * θ ^ 4 ≤ (n : ℝ) * θ ^ 4 := by
      have : (0 : ℝ) ≤ (n : ℝ) * θ ^ 4 := by positivity
      linarith
    calc ((1 + 2 * Real.cos θ) / 3) ^ (6 * n) - Real.exp (-2 * (n : ℝ) * θ ^ 2)
        ≤ Real.exp (-2 * (n : ℝ) * θ ^ 2 + (1 / 6) * (n : ℝ) * θ ^ 4) *
            ((1 / 6) * (n : ℝ) * θ ^ 4) :=
          le_trans h1 (mul_le_mul_of_nonneg_left h2 (le_of_lt (Real.exp_pos _)))
      _ ≤ Real.exp (-(3 / 2) * (n : ℝ) * θ ^ 2) * ((n : ℝ) * θ ^ 4) :=
          mul_le_mul h3 h4 (by positivity) (le_of_lt (Real.exp_pos _))
      _ = (n : ℝ) * θ ^ 4 * Real.exp (-(3 / 2) * (n : ℝ) * θ ^ 2) := by ring

private lemma gaussian_cos_integral {n : ℕ} (hn : 0 < n) (u : ℤ) :
    ∫ θ : ℝ, Real.exp (-2 * (n : ℝ) * θ ^ 2) * Real.cos (6 * (u : ℝ) * θ) =
      √(Real.pi / (2 * (n : ℝ))) * Real.exp (-9 * (u : ℝ) ^ 2 / (2 * (n : ℝ))) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hb : (0 : ℝ) < ((2 * (n : ℝ) : ℝ) : ℂ).re := by simp; linarith
  have hfg := fourierIntegral_gaussian hb ((6 * (u : ℝ) : ℝ) : ℂ)
  have hre := congrArg Complex.re hfg
  have hint_c : MeasureTheory.Integrable (fun x : ℝ =>
      Complex.exp (Complex.I * ((6 * (u : ℝ) : ℝ) : ℂ) * (x : ℂ)) *
        Complex.exp (-((2 * (n : ℝ) : ℝ) : ℂ) * (x : ℂ) ^ 2)) := by
    have hgauss := integrable_exp_neg_mul_sq (by linarith : (0 : ℝ) < 2 * (n : ℝ))
    refine hgauss.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.pow 2)))).aestronglyMeasurable
    · rw [norm_mul]
      have hn1 : ‖Complex.exp (Complex.I * ((6 * (u : ℝ) : ℝ) : ℂ) * (x : ℂ))‖ = 1 := by
        rw [show Complex.I * ((6 * (u : ℝ) : ℝ) : ℂ) * (x : ℂ) = (((6 * (u : ℝ) * x : ℝ) : ℂ) * Complex.I) by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      have hn2 : ‖Complex.exp (-((2 * (n : ℝ) : ℝ) : ℂ) * (x : ℂ) ^ 2)‖ =
          Real.exp (-(2 * (n : ℝ)) * x ^ 2) := by
        rw [show -((2 * (n : ℝ) : ℝ) : ℂ) * (x : ℂ) ^ 2 = ((-(2 * (n : ℝ)) * x ^ 2 : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_exp_ofReal]
      rw [hn1, hn2, one_mul]
  have hre_int := Complex.reCLM.integral_comp_comm hint_c
  change (∫ x : ℝ, (Complex.exp (Complex.I * ((6 * (u : ℝ) : ℝ) : ℂ) * (x : ℂ)) *
      Complex.exp (-((2 * (n : ℝ) : ℝ) : ℂ) * (x : ℂ) ^ 2)).re) =
    (∫ x : ℝ, Complex.exp (Complex.I * ((6 * (u : ℝ) : ℝ) : ℂ) * (x : ℂ)) *
      Complex.exp (-((2 * (n : ℝ) : ℝ) : ℂ) * (x : ℂ) ^ 2)).re at hre_int
  rw [← hre_int] at hre
  have hlhs : (fun x : ℝ => (Complex.exp (Complex.I * ((6 * (u : ℝ) : ℝ) : ℂ) * (x : ℂ)) *
      Complex.exp (-((2 * (n : ℝ) : ℝ) : ℂ) * (x : ℂ) ^ 2)).re) =
      (fun x : ℝ => Real.exp (-2 * (n : ℝ) * x ^ 2) * Real.cos (6 * (u : ℝ) * x)) := by
    funext x
    have h1 : Complex.I * ((6 * (u : ℝ) : ℝ) : ℂ) * (x : ℂ) = (((6 * (u : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    have h2 : -((2 * (n : ℝ) : ℝ) : ℂ) * (x : ℂ) ^ 2 = ((-2 * (n : ℝ) * x ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [h1, h2, ← Complex.ofReal_exp, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
        Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [hlhs] at hre
  have hrhs : (((Real.pi : ℂ) / ((2 * (n : ℝ) : ℝ) : ℂ)) ^ (1 / 2 : ℂ) *
      Complex.exp (-(((6 * (u : ℝ) : ℝ) : ℂ)) ^ 2 / (4 * ((2 * (n : ℝ) : ℝ) : ℂ)))).re =
      √(Real.pi / (2 * (n : ℝ))) * Real.exp (-9 * (u : ℝ) ^ 2 / (2 * (n : ℝ))) := by
    have hpos : (0 : ℝ) ≤ Real.pi / (2 * (n : ℝ)) := by positivity
    have hc1 : ((Real.pi : ℂ) / ((2 * (n : ℝ) : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
        ((√(Real.pi / (2 * (n : ℝ))) : ℝ) : ℂ) := by
      have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [hhalf, ← Complex.ofReal_div, ← Complex.ofReal_cpow hpos, Real.sqrt_eq_rpow]
    have hc2 : Complex.exp (-(((6 * (u : ℝ) : ℝ) : ℂ)) ^ 2 / (4 * ((2 * (n : ℝ) : ℝ) : ℂ))) =
        ((Real.exp (-9 * (u : ℝ) ^ 2 / (2 * (n : ℝ))) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1
      have hne : (n : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hn
      push_cast; field_simp; ring
    rw [hc1, hc2, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hrhs] at hre
  exact hre

private lemma exp_tail_le_pow {n : ℕ} {θ : ℝ} (hθ : Real.pi / 6 ≤ |θ|) :
    Real.exp (-2 * (n : ℝ) * θ ^ 2) ≤ (4 / 5 : ℝ) ^ n * Real.exp (-(n : ℝ) * θ ^ 2) := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsq : (1 / 4 : ℝ) ≤ θ ^ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ |θ| := by linarith
    have h2 := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1 / 2) h1
    rw [← sq, ← sq, sq_abs] at h2; linarith
  have hexp14 : Real.exp (-(1 / 4 : ℝ)) ≤ 4 / 5 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    rw [Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by linarith)
  have hpow : Real.exp (-(n : ℝ) / 4) ≤ (4 / 5 : ℝ) ^ n := by
    have h1 := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hexp14 n
    rw [← Real.exp_nat_mul] at h1
    have heq : (n : ℝ) * -(1 / 4 : ℝ) = -(n : ℝ) / 4 := by ring
    rwa [heq] at h1
  have hle : Real.exp (-(n : ℝ) * θ ^ 2) ≤ Real.exp (-(n : ℝ) / 4) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hsplit : Real.exp (-2 * (n : ℝ) * θ ^ 2) =
      Real.exp (-(n : ℝ) * θ ^ 2) * Real.exp (-(n : ℝ) * θ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right (le_trans hle hpow) (le_of_lt (Real.exp_pos _))

private lemma moment4_le {n : ℕ} (hn : 0 < n) (θ : ℝ) :
    (n : ℝ) * θ ^ 4 * Real.exp (-(3 / 2) * (n : ℝ) * θ ^ 2) ≤
      (8 / (n : ℝ)) * Real.exp (-(n : ℝ) * θ ^ 2) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set t := (1 / 2 : ℝ) * (n : ℝ) * θ ^ 2
  have ht : 0 ≤ t := by positivity
  have hsum := Real.sum_le_exp_of_nonneg ht 3
  simp [Finset.sum_range_succ, Nat.factorial] at hsum
  have ht2 : t ^ 2 / 2 ≤ Real.exp t := by linarith
  have hmul : (n : ℝ) * θ ^ 4 ≤ (8 / (n : ℝ)) * Real.exp t := by
    have h1 : (n : ℝ) * θ ^ 4 = (8 / (n : ℝ)) * (t ^ 2 / 2) := by
      dsimp only [t]; field_simp; ring
    rw [h1]; exact mul_le_mul_of_nonneg_left ht2 (by positivity)
  have hcomb : Real.exp t * Real.exp (-(3 / 2) * (n : ℝ) * θ ^ 2) =
      Real.exp (-(n : ℝ) * θ ^ 2) := by
    rw [← Real.exp_add]; dsimp only [t]; congr 1; ring
  calc (n : ℝ) * θ ^ 4 * Real.exp (-(3 / 2) * (n : ℝ) * θ ^ 2)
      ≤ ((8 / (n : ℝ)) * Real.exp t) * Real.exp (-(3 / 2) * (n : ℝ) * θ ^ 2) :=
        mul_le_mul_of_nonneg_right hmul (le_of_lt (Real.exp_pos _))
    _ = (8 / (n : ℝ)) * (Real.exp t * Real.exp (-(3 / 2) * (n : ℝ) * θ ^ 2)) := by ring
    _ = (8 / (n : ℝ)) * Real.exp (-(n : ℝ) * θ ^ 2) := by rw [hcomb]

private lemma moment6_le {n : ℕ} (hn : 0 < n) (θ : ℝ) :
    (n : ℝ) * θ ^ 6 * Real.exp (-(3 / 2) * (n : ℝ) * θ ^ 2) ≤
      (48 / (n : ℝ) ^ 2) * Real.exp (-(n : ℝ) * θ ^ 2) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set t := (1 / 2 : ℝ) * (n : ℝ) * θ ^ 2
  have ht : 0 ≤ t := by positivity
  have hsum := Real.sum_le_exp_of_nonneg ht 4
  simp [Finset.sum_range_succ, Nat.factorial] at hsum
  have ht3 : t ^ 3 / 6 ≤ Real.exp t := by nlinarith [sq_nonneg t]
  have hmul : (n : ℝ) * θ ^ 6 ≤ (48 / (n : ℝ) ^ 2) * Real.exp t := by
    have h1 : (n : ℝ) * θ ^ 6 = (48 / (n : ℝ) ^ 2) * (t ^ 3 / 6) := by
      dsimp only [t]; field_simp; ring
    rw [h1]; exact mul_le_mul_of_nonneg_left ht3 (by positivity)
  have hcomb : Real.exp t * Real.exp (-(3 / 2) * (n : ℝ) * θ ^ 2) =
      Real.exp (-(n : ℝ) * θ ^ 2) := by
    rw [← Real.exp_add]; dsimp only [t]; congr 1; ring
  calc (n : ℝ) * θ ^ 6 * Real.exp (-(3 / 2) * (n : ℝ) * θ ^ 2)
      ≤ ((48 / (n : ℝ) ^ 2) * Real.exp t) * Real.exp (-(3 / 2) * (n : ℝ) * θ ^ 2) :=
        mul_le_mul_of_nonneg_right hmul (le_of_lt (Real.exp_pos _))
    _ = (48 / (n : ℝ) ^ 2) * (Real.exp t * Real.exp (-(3 / 2) * (n : ℝ) * θ ^ 2)) := by ring
    _ = (48 / (n : ℝ) ^ 2) * Real.exp (-(n : ℝ) * θ ^ 2) := by rw [hcomb]

private lemma interval_abs_le_full_integral {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : Continuous f) (hg : MeasureTheory.Integrable g)
    (hgnn : ∀ x, 0 ≤ g x) (hfg : ∀ x ∈ Set.Icc a b, |f x| ≤ g x) :
    |∫ x in a..b, f x| ≤ ∫ x : ℝ, g x := by
  calc |∫ x in a..b, f x|
      ≤ ∫ x in a..b, |f x| := intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ x in a..b, g x := by
        apply intervalIntegral.integral_mono_on hab (hf.abs.intervalIntegrable _ _)
          (hg.integrableOn.intervalIntegrable)
        exact hfg
    _ = ∫ x in Set.Ioc a b, g x := intervalIntegral.integral_of_le hab
    _ ≤ ∫ x : ℝ, g x :=
        MeasureTheory.setIntegral_le_integral hg (Filter.Eventually.of_forall hgnn)

private lemma nat_mul_pow_four_fifths_le (n : ℕ) :
    (n : ℝ) * (4 / 5 : ℝ) ^ n ≤ 8 * (9 / 10 : ℝ) ^ n := by
  have h1 : 1 + (n : ℝ) / 8 ≤ (9 / 8 : ℝ) ^ n := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast; nlinarith
  have h2 : (n : ℝ) / 8 ≤ (9 / 8 : ℝ) ^ n := by linarith
  have hmul : (n : ℝ) * (4 / 5 : ℝ) ^ n ≤ 8 * ((9 / 8 : ℝ) ^ n * (4 / 5 : ℝ) ^ n) := by
    have : (0 : ℝ) ≤ (4 / 5 : ℝ) ^ n := by positivity
    nlinarith
  rw [← mul_pow] at hmul
  simpa [show (9 / 8 : ℝ) * (4 / 5 : ℝ) = 9 / 10 by norm_num] using hmul

private lemma Kshift_tail_bound {n : ℕ} (hn : 0 < n) (w : ℝ → ℝ)
    (hw : Continuous w) (hwnn : ∀ θ, 0 ≤ w θ) (hw2 : ∀ θ, w θ ≤ 2) :
    0 ≤ (∫ θ : ℝ, Real.exp (-2 * (n : ℝ) * θ ^ 2) * w θ) -
          (∫ θ in (-(Real.pi / 6))..(Real.pi / 6), Real.exp (-2 * (n : ℝ) * θ ^ 2) * w θ) ∧
    (∫ θ : ℝ, Real.exp (-2 * (n : ℝ) * θ ^ 2) * w θ) -
        (∫ θ in (-(Real.pi / 6))..(Real.pi / 6), Real.exp (-2 * (n : ℝ) * θ ^ 2) * w θ) ≤
      2 * (4 / 5 : ℝ) ^ n * √(Real.pi / (n : ℝ)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hab : -(Real.pi / 6) ≤ Real.pi / 6 := by linarith [Real.pi_pos]
  have hgauss_n : MeasureTheory.Integrable (fun θ : ℝ => Real.exp (-(n : ℝ) * θ ^ 2)) := by
    simpa [neg_mul] using integrable_exp_neg_mul_sq hnR
  have hgauss_n_val : ∫ θ : ℝ, Real.exp (-(n : ℝ) * θ ^ 2) = √(Real.pi / (n : ℝ)) := by
    simpa [neg_mul] using integral_gaussian (n : ℝ)
  have hgauss_2n : MeasureTheory.Integrable (fun θ : ℝ => Real.exp (-2 * (n : ℝ) * θ ^ 2)) := by
    simpa [show ∀ θ : ℝ, -2 * (n : ℝ) * θ ^ 2 = -(2 * (n : ℝ)) * θ ^ 2 by intro θ; ring] using
      integrable_exp_neg_mul_sq (by linarith : (0 : ℝ) < 2 * (n : ℝ))
  have hI : MeasureTheory.Integrable (fun θ : ℝ => Real.exp (-2 * (n : ℝ) * θ ^ 2) * w θ) := by
    refine (hgauss_2n.const_mul 2).mono' ?_ (Filter.Eventually.of_forall fun θ => ?_)
    · exact (Continuous.aestronglyMeasurable (by fun_prop))
    · rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (hwnn θ))]
      nlinarith [Real.exp_pos (-2 * (n : ℝ) * θ ^ 2), hw2 θ]
  rw [intervalIntegral.integral_of_le hab]
  have hsplit := MeasureTheory.integral_add_compl (measurableSet_Ioc (a := -(Real.pi / 6)) (b := Real.pi / 6)) hI
  have hsub : (∫ θ : ℝ, Real.exp (-2 * (n : ℝ) * θ ^ 2) * w θ) -
      (∫ θ in Set.Ioc (-(Real.pi / 6)) (Real.pi / 6), Real.exp (-2 * (n : ℝ) * θ ^ 2) * w θ) =
      ∫ θ in (Set.Ioc (-(Real.pi / 6)) (Real.pi / 6))ᶜ, Real.exp (-2 * (n : ℝ) * θ ^ 2) * w θ := by
    linarith
  rw [hsub]
  refine ⟨MeasureTheory.setIntegral_nonneg (measurableSet_Ioc.compl) fun θ _ =>
      mul_nonneg (le_of_lt (Real.exp_pos _)) (hwnn θ), ?_⟩
  have hdom : MeasureTheory.Integrable (fun θ : ℝ => 2 * (4 / 5 : ℝ) ^ n * Real.exp (-(n : ℝ) * θ ^ 2)) :=
    hgauss_n.const_mul _
  calc ∫ θ in (Set.Ioc (-(Real.pi / 6)) (Real.pi / 6))ᶜ, Real.exp (-2 * (n : ℝ) * θ ^ 2) * w θ
      ≤ ∫ θ in (Set.Ioc (-(Real.pi / 6)) (Real.pi / 6))ᶜ,
          2 * (4 / 5 : ℝ) ^ n * Real.exp (-(n : ℝ) * θ ^ 2) := by
        apply MeasureTheory.setIntegral_mono_on hI.integrableOn hdom.integrableOn
          (measurableSet_Ioc.compl)
        intro θ hθ
        have habs : Real.pi / 6 ≤ |θ| := by
          rw [Set.mem_compl_iff, Set.mem_Ioc] at hθ
          rcases le_or_gt θ (-(Real.pi / 6)) with h1 | h1
          · rw [abs_of_neg (by linarith [Real.pi_pos])]; linarith
          · have h2 : Real.pi / 6 < θ := by
              by_contra hle; exact hθ ⟨h1, le_of_not_gt hle⟩
            rw [abs_of_pos (by linarith [Real.pi_pos])]; linarith
        have he := exp_tail_le_pow (n := n) habs
        have hwle := hw2 θ
        have hwnnθ := hwnn θ
        have hexp_nn : 0 ≤ Real.exp (-2 * (n : ℝ) * θ ^ 2) := le_of_lt (Real.exp_pos _)
        have hpow_nn : 0 ≤ (4 / 5 : ℝ) ^ n * Real.exp (-(n : ℝ) * θ ^ 2) := by positivity
        nlinarith
    _ ≤ ∫ θ : ℝ, 2 * (4 / 5 : ℝ) ^ n * Real.exp (-(n : ℝ) * θ ^ 2) :=
        MeasureTheory.setIntegral_le_integral hdom (Filter.Eventually.of_forall fun θ => by positivity)
    _ = 2 * (4 / 5 : ℝ) ^ n * √(Real.pi / (n : ℝ)) := by
        rw [MeasureTheory.integral_const_mul, hgauss_n_val]

private lemma Kshift_G0_helpers {n : ℕ} (hn : 0 < n) :
    √(Real.pi / (n : ℝ)) / √(Real.pi / (2 * (n : ℝ))) ≤ 2 ∧
    1 / ((3 / Real.pi) * √(Real.pi / (2 * (n : ℝ)))) ≤ 2 * (n : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpi : 0 < Real.pi := Real.pi_pos
  have hG0pos : 0 < (3 / Real.pi) * √(Real.pi / (2 * (n : ℝ))) := by positivity
  constructor
  · rw [div_le_iff₀ (by positivity)]
    have hsq : (√(Real.pi / (n : ℝ))) ^ 2 ≤ (2 * √(Real.pi / (2 * (n : ℝ)))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have : (0 : ℝ) < Real.pi / (n : ℝ) := by positivity
      field_simp; linarith
    nlinarith [Real.sqrt_nonneg (Real.pi / (n : ℝ)), Real.sqrt_nonneg (Real.pi / (2 * (n : ℝ)))]
  · rw [div_le_iff₀ hG0pos]
    have hpi_le : Real.pi < 4 := by linarith [Real.pi_lt_d2]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : 1 ≤ (2 * (n : ℝ)) ^ 2 * ((3 / Real.pi) ^ 2 * (Real.pi / (2 * (n : ℝ)))) := by
      have : (2 * (n : ℝ)) ^ 2 * ((3 / Real.pi) ^ 2 * (Real.pi / (2 * (n : ℝ)))) =
          18 * (n : ℝ) / Real.pi := by field_simp; ring
      rw [this, le_div_iff₀ hpi]; linarith
    have hsq : 1 ^ 2 ≤ (2 * (n : ℝ) * ((3 / Real.pi) * √(Real.pi / (2 * (n : ℝ))))) ^ 2 := by
      rw [mul_pow, mul_pow (3 / Real.pi), Real.sq_sqrt (by positivity)]; linarith
    have hprod_pos : 0 < 2 * (n : ℝ) * ((3 / Real.pi) * √(Real.pi / (2 * (n : ℝ)))) := by positivity
    nlinarith

private lemma Kshift_scaled_integral (n : ℕ) (v : ℤ) :
    (Kshift n v : ℝ) / ((3 : ℝ) ^ (6 * n) / 36) =
      (3 / Real.pi) * ∫ θ in (-(Real.pi / 6))..(Real.pi / 6),
        (F_n n θ / ((3 : ℝ) ^ (3 * n) / 6)) ^ 2 * Real.cos (6 * (v : ℝ) * θ) := by
  rw [Kshift_integral n v]
  have hCeq : ((3 : ℝ) ^ (3 * n) / 6) ^ 2 = (3 : ℝ) ^ (6 * n) / 36 := by
    rw [div_pow, ← pow_mul, show 3 * n * 2 = 6 * n by omega]; norm_num
  rw [← hCeq, mul_div_assoc, ← intervalIntegral.integral_div]
  congr 1; apply intervalIntegral.integral_congr; intro θ _
  rw [div_pow]; ring

private lemma Kshift_D_bd (n : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc (-(Real.pi / 6)) (Real.pi / 6)) :
    |(F_n n θ / ((3 : ℝ) ^ (3 * n) / 6)) ^ 2 - Real.exp (-2 * (n : ℝ) * θ ^ 2)| ≤
      35 * (4 / 5 : ℝ) ^ n + (n : ℝ) * θ ^ 4 * Real.exp (-(3 / 2) * (n : ℝ) * θ ^ 2) := by
  have habs : |θ| ≤ Real.pi / 6 := abs_le.mpr hθ
  have h1 := F_n_main_approx n θ habs
  have h2 := g_pow_gaussian_approx n θ habs
  have htri := abs_add_le ((F_n n θ / ((3 : ℝ) ^ (3 * n) / 6)) ^ 2 - ((1 + 2 * Real.cos θ) / 3) ^ (6 * n))
    (((1 + 2 * Real.cos θ) / 3) ^ (6 * n) - Real.exp (-2 * (n : ℝ) * θ ^ 2))
  have heq : (F_n n θ / ((3 : ℝ) ^ (3 * n) / 6)) ^ 2 - Real.exp (-2 * (n : ℝ) * θ ^ 2) =
      ((F_n n θ / ((3 : ℝ) ^ (3 * n) / 6)) ^ 2 - ((1 + 2 * Real.cos θ) / 3) ^ (6 * n)) +
      (((1 + 2 * Real.cos θ) / 3) ^ (6 * n) - Real.exp (-2 * (n : ℝ) * θ ^ 2)) := by ring
  rw [heq]; linarith

private lemma Kshift_A0_err (n : ℕ) (hn : 100 ≤ n) :
    let A0 := (Kshift n 0 : ℝ) / ((3 : ℝ) ^ (6 * n) / 36)
    let G0 := (3 / Real.pi) * √(Real.pi / (2 * (n : ℝ)))
    |A0 / G0 - 1| ≤ 16 / (n : ℝ) + 72 * (n : ℝ) * (4 / 5 : ℝ) ^ n := by
  dsimp only
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  have hn100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpi : 0 < Real.pi := Real.pi_pos
  have hab : -(Real.pi / 6) ≤ Real.pi / 6 := by linarith
  set A0 : ℝ := (Kshift n 0 : ℝ) / ((3 : ℝ) ^ (6 * n) / 36)
  set G0 : ℝ := (3 / Real.pi) * √(Real.pi / (2 * (n : ℝ)))
  have hG0pos : 0 < G0 := by positivity
  let fFn : ℝ → ℝ := fun θ => (F_n n θ / ((3 : ℝ) ^ (3 * n) / 6)) ^ 2
  have hfFn_cont : Continuous fFn := by dsimp only [fFn, F_n]; fun_prop
  have hexp_cont : Continuous (fun θ : ℝ => Real.exp (-2 * (n : ℝ) * θ ^ 2)) := by fun_prop
  have hgauss_n : MeasureTheory.Integrable (fun θ : ℝ => Real.exp (-(n : ℝ) * θ ^ 2)) := by
    simpa [neg_mul] using integrable_exp_neg_mul_sq hnR
  have hgauss_n_val : ∫ θ : ℝ, Real.exp (-(n : ℝ) * θ ^ 2) = √(Real.pi / (n : ℝ)) := by
    simpa [neg_mul] using integral_gaussian (n : ℝ)
  have hgauss_2n_val : ∫ θ : ℝ, Real.exp (-2 * (n : ℝ) * θ ^ 2) = √(Real.pi / (2 * (n : ℝ))) := by
    simpa [show ∀ θ : ℝ, -2 * (n : ℝ) * θ ^ 2 = -(2 * (n : ℝ)) * θ ^ 2 by intro θ; ring] using
      integral_gaussian (2 * (n : ℝ))
  have hA0_eq : A0 = (3 / Real.pi) * ∫ θ in (-(Real.pi / 6))..(Real.pi / 6), fFn θ := by
    simpa [fFn] using Kshift_scaled_integral n 0
  have hsub_int : (∫ θ in (-(Real.pi / 6))..(Real.pi / 6), (fFn θ - Real.exp (-2 * (n : ℝ) * θ ^ 2))) =
      (∫ θ in (-(Real.pi / 6))..(Real.pi / 6), fFn θ) -
      (∫ θ in (-(Real.pi / 6))..(Real.pi / 6), Real.exp (-2 * (n : ℝ) * θ ^ 2)) :=
    intervalIntegral.integral_sub (hfFn_cont.intervalIntegrable _ _) (hexp_cont.intervalIntegrable _ _)
  have hdiff : A0 - G0 = (3 / Real.pi) * (
      (∫ θ in (-(Real.pi / 6))..(Real.pi / 6), (fFn θ - Real.exp (-2 * (n : ℝ) * θ ^ 2))) -
      ((∫ θ : ℝ, Real.exp (-2 * (n : ℝ) * θ ^ 2) * (1 : ℝ)) -
        ∫ θ in (-(Real.pi / 6))..(Real.pi / 6), Real.exp (-2 * (n : ℝ) * θ ^ 2) * (1 : ℝ))) := by
    rw [hA0_eq, hsub_int]; dsimp only [G0]; rw [← hgauss_2n_val]; simp only [mul_one]; ring
  have hI1 : |∫ θ in (-(Real.pi / 6))..(Real.pi / 6), (fFn θ - Real.exp (-2 * (n : ℝ) * θ ^ 2))| ≤
      (Real.pi / 3) * (35 * (4 / 5 : ℝ) ^ n) + (8 / (n : ℝ)) * √(Real.pi / (n : ℝ)) := by
    have hc1 : Continuous (fun θ : ℝ => |fFn θ - Real.exp (-2 * (n : ℝ) * θ ^ 2)|) := by
      exact (hfFn_cont.sub hexp_cont).abs
    have hc2 : Continuous (fun θ : ℝ => 35 * (4 / 5 : ℝ) ^ n + (8 / (n : ℝ)) * Real.exp (-(n : ℝ) * θ ^ 2)) := by
      fun_prop
    calc |∫ θ in (-(Real.pi / 6))..(Real.pi / 6), (fFn θ - Real.exp (-2 * (n : ℝ) * θ ^ 2))|
        ≤ ∫ θ in (-(Real.pi / 6))..(Real.pi / 6), |fFn θ - Real.exp (-2 * (n : ℝ) * θ ^ 2)| :=
          intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ θ in (-(Real.pi / 6))..(Real.pi / 6),
            (35 * (4 / 5 : ℝ) ^ n + (8 / (n : ℝ)) * Real.exp (-(n : ℝ) * θ ^ 2)) := by
          apply intervalIntegral.integral_mono_on hab (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)
          intro θ hθ; exact le_trans (Kshift_D_bd n hθ) (by linarith [moment4_le hn0 θ])
      _ = (∫ _θ in (-(Real.pi / 6))..(Real.pi / 6), 35 * (4 / 5 : ℝ) ^ n) +
          (∫ θ in (-(Real.pi / 6))..(Real.pi / 6), (8 / (n : ℝ)) * Real.exp (-(n : ℝ) * θ ^ 2)) :=
          intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _)
      _ ≤ (Real.pi / 3) * (35 * (4 / 5 : ℝ) ^ n) + (8 / (n : ℝ)) * √(Real.pi / (n : ℝ)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul,
              show Real.pi / 6 - -(Real.pi / 6) = Real.pi / 3 by ring,
              intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab]
          have hle := MeasureTheory.setIntegral_le_integral (s := Set.Ioc (-(Real.pi / 6)) (Real.pi / 6))
            hgauss_n (Filter.Eventually.of_forall fun θ => le_of_lt (Real.exp_pos _))
          rw [hgauss_n_val] at hle
          nlinarith [show (0 : ℝ) ≤ 8 / (n : ℝ) by positivity]
  have hI2 := Kshift_tail_bound hn0 (fun _ => 1) continuous_const (fun _ => by norm_num) (fun _ => by norm_num)
  have hAbs_diff : |A0 - G0| ≤
      35 * (4 / 5 : ℝ) ^ n + (3 / Real.pi) * (8 / (n : ℝ) + 2 * (4 / 5 : ℝ) ^ n) * √(Real.pi / (n : ℝ)) := by
    rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 / Real.pi)]
    have htri := abs_sub
      (∫ θ in (-(Real.pi / 6))..(Real.pi / 6), (fFn θ - Real.exp (-2 * (n : ℝ) * θ ^ 2)))
      ((∫ θ : ℝ, Real.exp (-2 * (n : ℝ) * θ ^ 2) * (1 : ℝ)) -
        ∫ θ in (-(Real.pi / 6))..(Real.pi / 6), Real.exp (-2 * (n : ℝ) * θ ^ 2) * (1 : ℝ))
    rw [abs_of_nonneg hI2.1] at htri
    have hcalc : (3 / Real.pi) * ((Real.pi / 3) * (35 * (4 / 5 : ℝ) ^ n) +
        (8 / (n : ℝ)) * √(Real.pi / (n : ℝ)) + 2 * (4 / 5 : ℝ) ^ n * √(Real.pi / (n : ℝ))) =
        35 * (4 / 5 : ℝ) ^ n + (3 / Real.pi) * (8 / (n : ℝ) + 2 * (4 / 5 : ℝ) ^ n) * √(Real.pi / (n : ℝ)) := by
      field_simp; ring
    calc (3 / Real.pi) * |_ - _|
        ≤ (3 / Real.pi) * ((Real.pi / 3) * (35 * (4 / 5 : ℝ) ^ n) +
            (8 / (n : ℝ)) * √(Real.pi / (n : ℝ)) + 2 * (4 / 5 : ℝ) ^ n * √(Real.pi / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith [hI2.2]) (by positivity)
      _ = _ := hcalc
  have hG0h := Kshift_G0_helpers hn0
  have hdiv_eq : |A0 / G0 - 1| = |A0 - G0| / G0 := by
    rw [show A0 / G0 - 1 = (A0 - G0) / G0 by field_simp, abs_div, abs_of_pos hG0pos]
  rw [hdiv_eq]
  have hstep1 : 35 * (4 / 5 : ℝ) ^ n / G0 ≤ 70 * (n : ℝ) * (4 / 5 : ℝ) ^ n := by
    rw [show 35 * (4 / 5 : ℝ) ^ n / G0 = 35 * (4 / 5 : ℝ) ^ n * (1 / G0) by ring]
    calc 35 * (4 / 5 : ℝ) ^ n * (1 / G0) ≤ 35 * (4 / 5 : ℝ) ^ n * (2 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hG0h.2 (by positivity)
      _ = 70 * (n : ℝ) * (4 / 5 : ℝ) ^ n := by ring
  have hstep2 : (3 / Real.pi) * (8 / (n : ℝ) + 2 * (4 / 5 : ℝ) ^ n) * √(Real.pi / (n : ℝ)) / G0 ≤
      16 / (n : ℝ) + 4 * (4 / 5 : ℝ) ^ n := by
    have hsimp : (3 / Real.pi) * (8 / (n : ℝ) + 2 * (4 / 5 : ℝ) ^ n) * √(Real.pi / (n : ℝ)) / G0 =
        (8 / (n : ℝ) + 2 * (4 / 5 : ℝ) ^ n) * (√(Real.pi / (n : ℝ)) / √(Real.pi / (2 * (n : ℝ)))) := by
      dsimp only [G0]; field_simp
    rw [hsimp]
    calc (8 / (n : ℝ) + 2 * (4 / 5 : ℝ) ^ n) * (√(Real.pi / (n : ℝ)) / √(Real.pi / (2 * (n : ℝ))))
        ≤ (8 / (n : ℝ) + 2 * (4 / 5 : ℝ) ^ n) * 2 :=
          mul_le_mul_of_nonneg_left hG0h.1 (by positivity)
      _ = 16 / (n : ℝ) + 4 * (4 / 5 : ℝ) ^ n := by ring
  have h4le : 4 * (4 / 5 : ℝ) ^ n ≤ 2 * (n : ℝ) * (4 / 5 : ℝ) ^ n := by
    have : (0 : ℝ) ≤ (4 / 5 : ℝ) ^ n := by positivity
    nlinarith
  have hdiv_le := div_le_div_of_nonneg_right hAbs_diff (le_of_lt hG0pos)
  rw [add_div] at hdiv_le
  linarith

private lemma Kshift_diff_err (n : ℕ) (hn : 100 ≤ n) (u : ℤ) :
    let A0 := (Kshift n 0 : ℝ) / ((3 : ℝ) ^ (6 * n) / 36)
    let Au := (Kshift n u : ℝ) / ((3 : ℝ) ^ (6 * n) / 36)
    let G0 := (3 / Real.pi) * √(Real.pi / (2 * (n : ℝ)))
    |(A0 - Au) / G0 - (1 - Real.exp (-9 * (u : ℝ) ^ 2 / (2 * (n : ℝ))))| ≤
      1728 * (u : ℝ) ^ 2 / (n : ℝ) ^ 2 + 144 * (n : ℝ) * (4 / 5 : ℝ) ^ n := by
  dsimp only
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  have hn100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpi : 0 < Real.pi := Real.pi_pos
  have hab : -(Real.pi / 6) ≤ Real.pi / 6 := by linarith
  set A0 : ℝ := (Kshift n 0 : ℝ) / ((3 : ℝ) ^ (6 * n) / 36)
  set Au : ℝ := (Kshift n u : ℝ) / ((3 : ℝ) ^ (6 * n) / 36)
  set G0 : ℝ := (3 / Real.pi) * √(Real.pi / (2 * (n : ℝ)))
  set e : ℝ := Real.exp (-9 * (u : ℝ) ^ 2 / (2 * (n : ℝ)))
  have hG0pos : 0 < G0 := by positivity
  let fFn : ℝ → ℝ := fun θ => (F_n n θ / ((3 : ℝ) ^ (3 * n) / 6)) ^ 2
  have hfFn_cont : Continuous fFn := by dsimp only [fFn, F_n]; fun_prop
  let w : ℝ → ℝ := fun θ => 1 - Real.cos (6 * (u : ℝ) * θ)
  have hw_cont : Continuous w := by dsimp only [w]; fun_prop
  have hw_nn : ∀ θ, 0 ≤ w θ := fun θ => by dsimp only [w]; linarith [Real.cos_le_one (6 * (u : ℝ) * θ)]
  have hw_2 : ∀ θ, w θ ≤ 2 := fun θ => by dsimp only [w]; linarith [Real.neg_one_le_cos (6 * (u : ℝ) * θ)]
  have hw_sq : ∀ θ, w θ ≤ 18 * (u : ℝ) ^ 2 * θ ^ 2 := fun θ => by
    dsimp only [w]
    have := one_sub_cos_le_half_sq (6 * (u : ℝ) * θ)
    linarith [show (6 * (u : ℝ) * θ) ^ 2 / 2 = 18 * (u : ℝ) ^ 2 * θ ^ 2 by ring]
  have hgauss_n : MeasureTheory.Integrable (fun θ : ℝ => Real.exp (-(n : ℝ) * θ ^ 2)) := by
    simpa [neg_mul] using integrable_exp_neg_mul_sq hnR
  have hgauss_n_val : ∫ θ : ℝ, Real.exp (-(n : ℝ) * θ ^ 2) = √(Real.pi / (n : ℝ)) := by
    simpa [neg_mul] using integral_gaussian (n : ℝ)
  have hgauss_2n : MeasureTheory.Integrable (fun θ : ℝ => Real.exp (-2 * (n : ℝ) * θ ^ 2)) := by
    simpa [show ∀ θ : ℝ, -2 * (n : ℝ) * θ ^ 2 = -(2 * (n : ℝ)) * θ ^ 2 by intro θ; ring] using
      integrable_exp_neg_mul_sq (by linarith : (0 : ℝ) < 2 * (n : ℝ))
  have hgauss_2n_val : ∫ θ : ℝ, Real.exp (-2 * (n : ℝ) * θ ^ 2) = √(Real.pi / (2 * (n : ℝ))) := by
    simpa [show ∀ θ : ℝ, -2 * (n : ℝ) * θ ^ 2 = -(2 * (n : ℝ)) * θ ^ 2 by intro θ; ring] using
      integral_gaussian (2 * (n : ℝ))
  have hA_diff : A0 - Au = (3 / Real.pi) * ∫ θ in (-(Real.pi / 6))..(Real.pi / 6), fFn θ * w θ := by
    have h0 := Kshift_scaled_integral n 0
    have hu := Kshift_scaled_integral n u
    dsimp only [A0, Au]; rw [h0, hu, ← mul_sub, ← intervalIntegral.integral_sub]
    · congr 1; apply intervalIntegral.integral_congr; intro θ _
      dsimp only [fFn, w]; simp; ring
    · exact Continuous.intervalIntegrable (by dsimp only [F_n]; fun_prop) _ _
    · exact Continuous.intervalIntegrable (by dsimp only [F_n]; fun_prop) _ _
  have hG_diff : G0 * (1 - e) = (3 / Real.pi) * ∫ θ : ℝ, Real.exp (-2 * (n : ℝ) * θ ^ 2) * w θ := by
    have hGu := gaussian_cos_integral hn0 u
    have hIcos : MeasureTheory.Integrable (fun θ : ℝ => Real.exp (-2 * (n : ℝ) * θ ^ 2) * Real.cos (6 * (u : ℝ) * θ)) := by
      refine hgauss_2n.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun θ => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (le_of_lt (Real.exp_pos _)) (Real.abs_cos_le_one _)
    have hsub : (∫ θ : ℝ, Real.exp (-2 * (n : ℝ) * θ ^ 2) * w θ) =
        (∫ θ : ℝ, Real.exp (-2 * (n : ℝ) * θ ^ 2)) -
          (∫ θ : ℝ, Real.exp (-2 * (n : ℝ) * θ ^ 2) * Real.cos (6 * (u : ℝ) * θ)) := by
      rw [← MeasureTheory.integral_sub hgauss_2n hIcos]
      congr 1; funext θ; dsimp only [w]; ring
    rw [hsub, hgauss_2n_val, hGu]; dsimp only [G0, e]; ring
  have hsub_int : (∫ θ in (-(Real.pi / 6))..(Real.pi / 6), (fFn θ - Real.exp (-2 * (n : ℝ) * θ ^ 2)) * w θ) =
      (∫ θ in (-(Real.pi / 6))..(Real.pi / 6), fFn θ * w θ) -
      (∫ θ in (-(Real.pi / 6))..(Real.pi / 6), Real.exp (-2 * (n : ℝ) * θ ^ 2) * w θ) := by
    have hc1 : Continuous (fun θ : ℝ => fFn θ * w θ) := hfFn_cont.mul hw_cont
    have hc2 : Continuous (fun θ : ℝ => Real.exp (-2 * (n : ℝ) * θ ^ 2) * w θ) := by fun_prop
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr; intro θ _; ring
  have hdiff_eq : (A0 - Au) - G0 * (1 - e) = (3 / Real.pi) * (
      (∫ θ in (-(Real.pi / 6))..(Real.pi / 6), (fFn θ - Real.exp (-2 * (n : ℝ) * θ ^ 2)) * w θ) -
      ((∫ θ : ℝ, Real.exp (-2 * (n : ℝ) * θ ^ 2) * w θ) -
        ∫ θ in (-(Real.pi / 6))..(Real.pi / 6), Real.exp (-2 * (n : ℝ) * θ ^ 2) * w θ)) := by
    rw [hA_diff, hG_diff, hsub_int]; ring
  have hI1 : |∫ θ in (-(Real.pi / 6))..(Real.pi / 6), (fFn θ - Real.exp (-2 * (n : ℝ) * θ ^ 2)) * w θ| ≤
      (Real.pi / 3) * (70 * (4 / 5 : ℝ) ^ n) + (864 * (u : ℝ) ^ 2 / (n : ℝ) ^ 2) * √(Real.pi / (n : ℝ)) := by
    have hc1 : Continuous (fun θ : ℝ => |(fFn θ - Real.exp (-2 * (n : ℝ) * θ ^ 2)) * w θ|) := by
      have : Continuous (fun θ : ℝ => (fFn θ - Real.exp (-2 * (n : ℝ) * θ ^ 2)) * w θ) := by fun_prop
      exact this.abs
    have hc2 : Continuous (fun θ : ℝ => 70 * (4 / 5 : ℝ) ^ n + (864 * (u : ℝ) ^ 2 / (n : ℝ) ^ 2) * Real.exp (-(n : ℝ) * θ ^ 2)) := by
      fun_prop
    calc |∫ θ in (-(Real.pi / 6))..(Real.pi / 6), (fFn θ - Real.exp (-2 * (n : ℝ) * θ ^ 2)) * w θ|
        ≤ ∫ θ in (-(Real.pi / 6))..(Real.pi / 6), |(fFn θ - Real.exp (-2 * (n : ℝ) * θ ^ 2)) * w θ| :=
          intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ θ in (-(Real.pi / 6))..(Real.pi / 6),
            (70 * (4 / 5 : ℝ) ^ n + (864 * (u : ℝ) ^ 2 / (n : ℝ) ^ 2) * Real.exp (-(n : ℝ) * θ ^ 2)) := by
          apply intervalIntegral.integral_mono_on hab (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)
          intro θ hθ
          rw [abs_mul, abs_of_nonneg (hw_nn θ)]
          have hd := Kshift_D_bd n hθ
          have h1 := mul_le_mul_of_nonneg_right hd (hw_nn θ)
          have h2 : 35 * (4 / 5 : ℝ) ^ n * w θ ≤ 70 * (4 / 5 : ℝ) ^ n := by
            have := hw_2 θ; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5) n]
          have h3 : (n : ℝ) * θ ^ 4 * Real.exp (-(3 / 2) * (n : ℝ) * θ ^ 2) * w θ ≤
              (864 * (u : ℝ) ^ 2 / (n : ℝ) ^ 2) * Real.exp (-(n : ℝ) * θ ^ 2) := by
            have h6 := moment6_le hn0 θ
            have hsq := hw_sq θ
            have hnn : 0 ≤ (n : ℝ) * θ ^ 4 * Real.exp (-(3 / 2) * (n : ℝ) * θ ^ 2) := by positivity
            calc (n : ℝ) * θ ^ 4 * Real.exp (-(3 / 2) * (n : ℝ) * θ ^ 2) * w θ
                ≤ (n : ℝ) * θ ^ 4 * Real.exp (-(3 / 2) * (n : ℝ) * θ ^ 2) * (18 * (u : ℝ) ^ 2 * θ ^ 2) :=
                  mul_le_mul_of_nonneg_left hsq hnn
              _ = 18 * (u : ℝ) ^ 2 * ((n : ℝ) * θ ^ 6 * Real.exp (-(3 / 2) * (n : ℝ) * θ ^ 2)) := by ring
              _ ≤ 18 * (u : ℝ) ^ 2 * ((48 / (n : ℝ) ^ 2) * Real.exp (-(n : ℝ) * θ ^ 2)) :=
                  mul_le_mul_of_nonneg_left h6 (by positivity)
              _ = (864 * (u : ℝ) ^ 2 / (n : ℝ) ^ 2) * Real.exp (-(n : ℝ) * θ ^ 2) := by ring
          dsimp only [fFn]; linarith
      _ = (∫ _θ in (-(Real.pi / 6))..(Real.pi / 6), 70 * (4 / 5 : ℝ) ^ n) +
          (∫ θ in (-(Real.pi / 6))..(Real.pi / 6),
            (864 * (u : ℝ) ^ 2 / (n : ℝ) ^ 2) * Real.exp (-(n : ℝ) * θ ^ 2)) :=
          intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _)
      _ ≤ (Real.pi / 3) * (70 * (4 / 5 : ℝ) ^ n) +
            (864 * (u : ℝ) ^ 2 / (n : ℝ) ^ 2) * √(Real.pi / (n : ℝ)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul,
              show Real.pi / 6 - -(Real.pi / 6) = Real.pi / 3 by ring,
              intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab]
          have hle := MeasureTheory.setIntegral_le_integral (s := Set.Ioc (-(Real.pi / 6)) (Real.pi / 6))
            hgauss_n (Filter.Eventually.of_forall fun θ => le_of_lt (Real.exp_pos _))
          rw [hgauss_n_val] at hle
          nlinarith [show (0 : ℝ) ≤ 864 * (u : ℝ) ^ 2 / (n : ℝ) ^ 2 by positivity]
  have hI2 := Kshift_tail_bound hn0 w hw_cont hw_nn hw_2
  have hAbs_diff : |(A0 - Au) - G0 * (1 - e)| ≤
      70 * (4 / 5 : ℝ) ^ n + (3 / Real.pi) * (864 * (u : ℝ) ^ 2 / (n : ℝ) ^ 2 +
        2 * (4 / 5 : ℝ) ^ n) * √(Real.pi / (n : ℝ)) := by
    rw [hdiff_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 / Real.pi)]
    have htri := abs_sub
      (∫ θ in (-(Real.pi / 6))..(Real.pi / 6), (fFn θ - Real.exp (-2 * (n : ℝ) * θ ^ 2)) * w θ)
      ((∫ θ : ℝ, Real.exp (-2 * (n : ℝ) * θ ^ 2) * w θ) -
        ∫ θ in (-(Real.pi / 6))..(Real.pi / 6), Real.exp (-2 * (n : ℝ) * θ ^ 2) * w θ)
    rw [abs_of_nonneg hI2.1] at htri
    have hcalc : (3 / Real.pi) * ((Real.pi / 3) * (70 * (4 / 5 : ℝ) ^ n) +
        (864 * (u : ℝ) ^ 2 / (n : ℝ) ^ 2) * √(Real.pi / (n : ℝ)) +
        2 * (4 / 5 : ℝ) ^ n * √(Real.pi / (n : ℝ))) =
        70 * (4 / 5 : ℝ) ^ n + (3 / Real.pi) * (864 * (u : ℝ) ^ 2 / (n : ℝ) ^ 2 +
          2 * (4 / 5 : ℝ) ^ n) * √(Real.pi / (n : ℝ)) := by
      field_simp; ring
    calc (3 / Real.pi) * |_ - _|
        ≤ (3 / Real.pi) * ((Real.pi / 3) * (70 * (4 / 5 : ℝ) ^ n) +
            (864 * (u : ℝ) ^ 2 / (n : ℝ) ^ 2) * √(Real.pi / (n : ℝ)) +
            2 * (4 / 5 : ℝ) ^ n * √(Real.pi / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith [hI2.2]) (by positivity)
      _ = _ := hcalc
  have hG0h := Kshift_G0_helpers hn0
  have hdiv_eq : |(A0 - Au) / G0 - (1 - e)| = |(A0 - Au) - G0 * (1 - e)| / G0 := by
    rw [show (A0 - Au) / G0 - (1 - e) = ((A0 - Au) - G0 * (1 - e)) / G0 by field_simp,
        abs_div, abs_of_pos hG0pos]
  rw [hdiv_eq]
  have hstep1 : 70 * (4 / 5 : ℝ) ^ n / G0 ≤ 140 * (n : ℝ) * (4 / 5 : ℝ) ^ n := by
    rw [show 70 * (4 / 5 : ℝ) ^ n / G0 = 70 * (4 / 5 : ℝ) ^ n * (1 / G0) by ring]
    calc 70 * (4 / 5 : ℝ) ^ n * (1 / G0) ≤ 70 * (4 / 5 : ℝ) ^ n * (2 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hG0h.2 (by positivity)
      _ = 140 * (n : ℝ) * (4 / 5 : ℝ) ^ n := by ring
  have hstep2 : (3 / Real.pi) * (864 * (u : ℝ) ^ 2 / (n : ℝ) ^ 2 + 2 * (4 / 5 : ℝ) ^ n) *
      √(Real.pi / (n : ℝ)) / G0 ≤ 1728 * (u : ℝ) ^ 2 / (n : ℝ) ^ 2 + 4 * (4 / 5 : ℝ) ^ n := by
    have hsimp : (3 / Real.pi) * (864 * (u : ℝ) ^ 2 / (n : ℝ) ^ 2 + 2 * (4 / 5 : ℝ) ^ n) *
        √(Real.pi / (n : ℝ)) / G0 =
        (864 * (u : ℝ) ^ 2 / (n : ℝ) ^ 2 + 2 * (4 / 5 : ℝ) ^ n) *
          (√(Real.pi / (n : ℝ)) / √(Real.pi / (2 * (n : ℝ)))) := by
      dsimp only [G0]; field_simp
    rw [hsimp]
    calc (864 * (u : ℝ) ^ 2 / (n : ℝ) ^ 2 + 2 * (4 / 5 : ℝ) ^ n) *
          (√(Real.pi / (n : ℝ)) / √(Real.pi / (2 * (n : ℝ))))
        ≤ (864 * (u : ℝ) ^ 2 / (n : ℝ) ^ 2 + 2 * (4 / 5 : ℝ) ^ n) * 2 :=
          mul_le_mul_of_nonneg_left hG0h.1 (by positivity)
      _ = 1728 * (u : ℝ) ^ 2 / (n : ℝ) ^ 2 + 4 * (4 / 5 : ℝ) ^ n := by ring
  have h4le : 4 * (4 / 5 : ℝ) ^ n ≤ 4 * (n : ℝ) * (4 / 5 : ℝ) ^ n := by
    have : (0 : ℝ) ≤ (4 / 5 : ℝ) ^ n := by positivity
    nlinarith
  have hdiv_le := div_le_div_of_nonneg_right hAbs_diff (le_of_lt hG0pos)
  rw [add_div] at hdiv_le
  linarith

private lemma Kshift_ratio_bound (n : ℕ) (hn : 100 ≤ n) (u : ℤ) :
    |(Kshift n u : ℝ) / (Kshift n 0 : ℝ) - Real.exp (-9 * (u : ℝ) ^ 2 / (2 * (n : ℝ)))| ≤
      3600 * (u : ℝ) ^ 2 / (n : ℝ) ^ 2 + 3456 * (9 / 10 : ℝ) ^ n := by
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  have hn100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set A0 : ℝ := (Kshift n 0 : ℝ) / ((3 : ℝ) ^ (6 * n) / 36)
  set Au : ℝ := (Kshift n u : ℝ) / ((3 : ℝ) ^ (6 * n) / 36)
  set G0 : ℝ := (3 / Real.pi) * √(Real.pi / (2 * (n : ℝ)))
  set e : ℝ := Real.exp (-9 * (u : ℝ) ^ 2 / (2 * (n : ℝ)))
  set α := A0 / G0
  set β := (A0 - Au) / G0
  have hA0_err : |α - 1| ≤ 16 / (n : ℝ) + 72 * (n : ℝ) * (4 / 5 : ℝ) ^ n := Kshift_A0_err n hn
  have hdiff_err : |β - (1 - e)| ≤ 1728 * (u : ℝ) ^ 2 / (n : ℝ) ^ 2 + 144 * (n : ℝ) * (4 / 5 : ℝ) ^ n :=
    Kshift_diff_err n hn u
  have hpow90 : (9 / 10 : ℝ) ^ n ≤ (9 / 10 : ℝ) ^ 100 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have h100_bd : 72 * (n : ℝ) * (4 / 5 : ℝ) ^ n ≤ 1 / 4 := by
    have h1 := nat_mul_pow_four_fifths_le n
    have h2 : (9 / 10 : ℝ) ^ 100 ≤ 1 / 5000 := by
      have h10 : (9 / 10 : ℝ) ^ 10 ≤ 2 / 5 := by norm_num
      have h100 : ((9 / 10 : ℝ) ^ 10) ^ 10 ≤ (2 / 5 : ℝ) ^ 10 :=
        pow_le_pow_left₀ (by positivity) h10 10
      rw [← pow_mul] at h100
      have h100' : (9 / 10 : ℝ) ^ 100 ≤ (2 / 5 : ℝ) ^ 10 := by simpa using h100
      have : (2 / 5 : ℝ) ^ 10 ≤ 1 / 5000 := by norm_num
      linarith
    linarith
  have hα_ge : 1 / 2 ≤ α := by
    have h16 : 16 / (n : ℝ) ≤ 16 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn100
    have := (abs_le.mp hA0_err).1
    linarith
  have hα_pos : 0 < α := by linarith
  have hG0ne : G0 ≠ 0 := ne_of_gt (by positivity : 0 < G0)
  have hratio_eq : (Kshift n u : ℝ) / (Kshift n 0 : ℝ) - e =
      ((1 - e) * (α - 1) - (β - (1 - e))) / α := by
    have hA0ne : A0 ≠ 0 := by
      intro h0; have : α = 0 := by dsimp only [α]; rw [h0, zero_div]
      linarith
    have hCne : ((3 : ℝ) ^ (6 * n) / 36) ≠ 0 := by positivity
    have hK0ne : (Kshift n 0 : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast Kshift_zero_pos hn0)
    have hre : (Kshift n u : ℝ) / (Kshift n 0 : ℝ) = Au / A0 := by
      dsimp only [Au, A0]; field_simp [hCne, hK0ne]
    rw [hre]; dsimp only [α, β]; field_simp [hA0ne, hG0ne]; ring
  have he_nn : 0 ≤ 1 - e := by
    dsimp only [e]
    have hle : -9 * (u : ℝ) ^ 2 / (2 * (n : ℝ)) ≤ 0 := by
      rw [show -9 * (u : ℝ) ^ 2 / (2 * (n : ℝ)) = -(9 * (u : ℝ) ^ 2 / (2 * (n : ℝ))) by ring]
      have : (0 : ℝ) ≤ 9 * (u : ℝ) ^ 2 / (2 * (n : ℝ)) := by positivity
      linarith
    linarith [Real.exp_le_one_iff.mpr hle]
  have he_le1 : 1 - e ≤ 1 := by dsimp only [e]; linarith [Real.exp_pos (-9 * (u : ℝ) ^ 2 / (2 * (n : ℝ)))]
  have he_le_sq : 1 - e ≤ 9 * (u : ℝ) ^ 2 / (2 * (n : ℝ)) := by
    dsimp only [e]
    have := Real.add_one_le_exp (-9 * (u : ℝ) ^ 2 / (2 * (n : ℝ)))
    linarith [show -9 * (u : ℝ) ^ 2 / (2 * (n : ℝ)) = -(9 * (u : ℝ) ^ 2 / (2 * (n : ℝ))) by ring]
  have hprod_bd : |(1 - e) * (α - 1)| ≤
      72 * (u : ℝ) ^ 2 / (n : ℝ) ^ 2 + 72 * (n : ℝ) * (4 / 5 : ℝ) ^ n := by
    rw [abs_mul, abs_of_nonneg he_nn]
    calc (1 - e) * |α - 1|
        ≤ (1 - e) * (16 / (n : ℝ) + 72 * (n : ℝ) * (4 / 5 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left hA0_err he_nn
      _ = (1 - e) * (16 / (n : ℝ)) + (1 - e) * (72 * (n : ℝ) * (4 / 5 : ℝ) ^ n) := by ring
      _ ≤ (9 * (u : ℝ) ^ 2 / (2 * (n : ℝ))) * (16 / (n : ℝ)) +
            1 * (72 * (n : ℝ) * (4 / 5 : ℝ) ^ n) := by
          exact add_le_add (mul_le_mul_of_nonneg_right he_le_sq (by positivity))
            (mul_le_mul_of_nonneg_right he_le1 (by positivity))
      _ = 72 * (u : ℝ) ^ 2 / (n : ℝ) ^ 2 + 72 * (n : ℝ) * (4 / 5 : ℝ) ^ n := by ring
  rw [hratio_eq, abs_div, abs_of_pos hα_pos]
  have hnum : |(1 - e) * (α - 1) - (β - (1 - e))| ≤
      1800 * (u : ℝ) ^ 2 / (n : ℝ) ^ 2 + 216 * (n : ℝ) * (4 / 5 : ℝ) ^ n := by
    have := abs_sub ((1 - e) * (α - 1)) (β - (1 - e))
    have hsum_eq : (72 * (u : ℝ) ^ 2 / (n : ℝ) ^ 2 + 72 * (n : ℝ) * (4 / 5 : ℝ) ^ n) +
        (1728 * (u : ℝ) ^ 2 / (n : ℝ) ^ 2 + 144 * (n : ℝ) * (4 / 5 : ℝ) ^ n) =
        1800 * (u : ℝ) ^ 2 / (n : ℝ) ^ 2 + 216 * (n : ℝ) * (4 / 5 : ℝ) ^ n := by ring
    linarith
  have hdiv2 : |(1 - e) * (α - 1) - (β - (1 - e))| / α ≤
      2 * (1800 * (u : ℝ) ^ 2 / (n : ℝ) ^ 2 + 216 * (n : ℝ) * (4 / 5 : ℝ) ^ n) := by
    rw [div_le_iff₀ hα_pos]
    have hnn : 0 ≤ 1800 * (u : ℝ) ^ 2 / (n : ℝ) ^ 2 + 216 * (n : ℝ) * (4 / 5 : ℝ) ^ n := by positivity
    nlinarith
  have hpow_conv := nat_mul_pow_four_fifths_le n
  have hmul_eq : 2 * (1800 * (u : ℝ) ^ 2 / (n : ℝ) ^ 2 + 216 * (n : ℝ) * (4 / 5 : ℝ) ^ n) =
      3600 * (u : ℝ) ^ 2 / (n : ℝ) ^ 2 + 432 * ((n : ℝ) * (4 / 5 : ℝ) ^ n) := by ring
  linarith

private lemma pow_ten_ninths_ge (n : ℕ) :
    1 + (n : ℝ) / 9 + (n : ℝ) * ((n : ℝ) - 1) / 162 ≤ (10 / 9 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rcases k with _ | k
    · norm_num
    · rw [pow_succ]; push_cast at ih ⊢
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith

private lemma Kshift_ratio_le_exp :
    ∃ N0 : ℕ, ∀ n ≥ N0, ∀ u : ℕ, u ≤ Nat.sqrt n →
      (Kshift n u : ℝ) / (Kshift n 0 : ℝ) ≤ Real.exp (-((u : ℝ) ^ 2) / (2 * (n : ℝ))) := by
  refine ⟨10000000, fun n hn u hu => ?_⟩
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  have hn100k : (10000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rcases eq_or_ne u 0 with rfl | hu0
  · simp [ne_of_gt (show (0 : ℝ) < (Kshift n 0 : ℝ) by exact_mod_cast Kshift_zero_pos hn0)]
  · have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hu0
    have husq : (u : ℝ) ^ 2 ≤ (n : ℝ) := by
      have h1 : u * u ≤ n := le_trans (Nat.mul_le_mul hu hu) (Nat.sqrt_le n)
      exact_mod_cast (by rwa [sq])
    set t : ℝ := (u : ℝ) ^ 2 / (n : ℝ)
    have ht_lo : 1 / (n : ℝ) ≤ t := by
      dsimp only [t]; apply div_le_div_of_nonneg_right _ (le_of_lt hnR); nlinarith
    have ht_hi : t ≤ 1 := by dsimp only [t]; rw [div_le_one hnR]; exact husq
    have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_lo
    have hbd := Kshift_ratio_bound n (by omega) (u : ℤ)
    have hrb := (abs_le.mp hbd).2
    simp only [Int.cast_natCast] at hrb
    have h1 : (Kshift n u : ℝ) / (Kshift n 0 : ℝ) ≤
        Real.exp (-9 * t / 2) + 3600 * t / (n : ℝ) + 3456 * (9 / 10 : ℝ) ^ n := by
      have he1 : -9 * (u : ℝ) ^ 2 / (2 * (n : ℝ)) = -9 * t / 2 := by dsimp only [t]; ring
      have he2 : 3600 * (u : ℝ) ^ 2 / (n : ℝ) ^ 2 = 3600 * t / (n : ℝ) := by dsimp only [t]; ring
      rw [he1, he2] at hrb; linarith
    have hexp_half : 1 / 2 ≤ Real.exp (-(t / 2)) := by
      linarith [Real.add_one_le_exp (-(t / 2))]
    have hgap1 : t / 4 ≤ 1 - Real.exp (-4 * t) := by
      rcases le_or_gt t (1 / 8) with hle | hgt
      · have hx0 : 0 ≤ 4 * t := by linarith
        have hsum := Real.sum_le_exp_of_nonneg hx0 3
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        have hpoly : 1 ≤ (1 - 2 * t) * (1 + 4 * t + (4 * t) ^ 2 / 2) := by nlinarith
        have hmul : 1 ≤ (1 - 2 * t) * Real.exp (4 * t) :=
          le_trans hpoly (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
        have hle_exp : Real.exp (-4 * t) ≤ 1 - 2 * t := by
          rw [show -4 * t = -(4 * t) by ring, Real.exp_neg]
          exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by linarith)
        linarith
      · have hle_exp : Real.exp (-4 * t) ≤ Real.exp (-(1 / 2 : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
        have hhalf : Real.exp (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
          have := Real.add_one_le_exp (1 / 2 : ℝ)
          rw [Real.exp_neg]
          exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by linarith)
        linarith
    have hgap : t / 8 ≤ Real.exp (-(t / 2)) - Real.exp (-9 * t / 2) := by
      have hfac : Real.exp (-(t / 2)) - Real.exp (-9 * t / 2) =
          Real.exp (-(t / 2)) * (1 - Real.exp (-4 * t)) := by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
      rw [hfac]
      calc t / 8 = (1 / 2) * (t / 4) := by ring
        _ ≤ Real.exp (-(t / 2)) * (1 - Real.exp (-4 * t)) :=
          mul_le_mul hexp_half hgap1 (by positivity) (le_of_lt (Real.exp_pos _))
    have herr1 : 3600 * t / (n : ℝ) ≤ t / 16 := by
      rw [div_le_iff₀ hnR]; nlinarith
    have herr2 : 3456 * (9 / 10 : ℝ) ^ n ≤ t / 16 := by
      have hbinom := pow_ten_ninths_ge n
      have hquad : (n : ℝ) * ((n : ℝ) - 1) / 162 ≤ (10 / 9 : ℝ) ^ n := by linarith
      have hmul : (n : ℝ) * (9 / 10 : ℝ) ^ n ≤ 162 / ((n : ℝ) - 1) := by
        have hpos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
        rw [le_div_iff₀ hpos]
        have h109 : (10 / 9 : ℝ) ^ n * (9 / 10 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 9 / 10) n]
      have hsmall : 3456 * (n : ℝ) * (9 / 10 : ℝ) ^ n ≤ 1 / 16 := by
        have h1 : 162 / ((n : ℝ) - 1) ≤ 162 / 9999999 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
        have h2 : 3456 * (n : ℝ) * (9 / 10 : ℝ) ^ n = 3456 * ((n : ℝ) * (9 / 10 : ℝ) ^ n) := by ring
        linarith
      have h3 : 3456 * (9 / 10 : ℝ) ^ n ≤ 1 / (16 * (n : ℝ)) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 16 * (n : ℝ))]
        have : 3456 * (9 / 10 : ℝ) ^ n * (16 * (n : ℝ)) = 16 * (3456 * (n : ℝ) * (9 / 10 : ℝ) ^ n) := by ring
        linarith
      have h4 : 1 / (16 * (n : ℝ)) ≤ t / 16 := by
        have : 1 / (16 * (n : ℝ)) = (1 / (n : ℝ)) / 16 := by ring
        rw [this]; linarith
      linarith
    have heq : -((u : ℝ) ^ 2) / (2 * (n : ℝ)) = -(t / 2) := by dsimp only [t]; ring
    rw [heq]; linarith

def cycConv {p : ℕ} (f g : Fin p → ℝ) (r : Fin p) : ℝ :=
  ∑ s : Fin p, f s * g ⟨(r.val + p - s.val) % p, Nat.mod_lt _ (Fin.pos r)⟩

private def cycDelta (p : ℕ) (r : Fin p) : ℝ :=
  if r.val = 0 then 1 else 0

private lemma cycConv_delta_left {p : ℕ} (f : Fin p → ℝ) :
    cycConv (cycDelta p) f = f := by
  funext r
  have hp : 0 < p := Fin.pos r
  dsimp only [cycConv, cycDelta]
  have h0 : ∀ s : Fin p, (if s.val = 0 then (1 : ℝ) else 0) *
      f ⟨(r.val + p - s.val) % p, Nat.mod_lt _ hp⟩ =
      if s = ⟨0, hp⟩ then f r else 0 := by
    intro s
    by_cases hs : s.val = 0
    · have hseq : s = ⟨0, hp⟩ := Fin.ext hs
      rw [if_pos hs, if_pos hseq, one_mul]
      congr 1; apply Fin.ext; dsimp only; rw [hs, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
    · have hsne : s ≠ ⟨0, hp⟩ := fun h => hs (congrArg Fin.val h)
      rw [if_neg hs, if_neg hsne, zero_mul]
  simp_rw [h0]; simp

private lemma cycConv_comm {p : ℕ} (f g : Fin p → ℝ) :
    cycConv f g = cycConv g f := by
  funext r
  have hp : 0 < p := Fin.pos r
  dsimp only [cycConv]
  let rev : Fin p → Fin p := fun s => ⟨(r.val + p - s.val) % p, Nat.mod_lt _ hp⟩
  have hrev_inv : ∀ s : Fin p, rev (rev s) = s := by
    intro s; apply Fin.ext; dsimp only [rev]
    have hs := s.isLt; have hr := r.isLt
    by_cases hle : s.val ≤ r.val
    · have h1 : (r.val + p - s.val) % p = r.val - s.val := by
        rw [show r.val + p - s.val = (r.val - s.val) + p by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
      rw [h1, show r.val + p - (r.val - s.val) = s.val + p by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hs]
    · have h1 : (r.val + p - s.val) % p = r.val + p - s.val := Nat.mod_eq_of_lt (by omega)
      rw [h1, show r.val + p - (r.val + p - s.val) = s.val by omega, Nat.mod_eq_of_lt hs]
  apply Finset.sum_nbij' rev rev
  · intro _ _; exact Finset.mem_univ _
  · intro _ _; exact Finset.mem_univ _
  · intro s _; exact hrev_inv s
  · intro s _; exact hrev_inv s
  · intro s _; dsimp only [rev]
    have hback : (⟨(r.val + p - (r.val + p - s.val) % p) % p, Nat.mod_lt _ hp⟩ : Fin p) = s := hrev_inv s
    rw [hback, mul_comm]

private lemma cycConv_assoc {p : ℕ} (f g h : Fin p → ℝ) :
    cycConv (cycConv f g) h = cycConv f (cycConv g h) := by
  funext r
  have hp : 0 < p := Fin.pos r
  dsimp only [cycConv]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  let fwd : Fin p → Fin p := fun s => ⟨(s.val + p - a.val) % p, Nat.mod_lt _ hp⟩
  let bwd : Fin p → Fin p := fun b => ⟨(a.val + b.val) % p, Nat.mod_lt _ hp⟩
  have hfb : ∀ s : Fin p, bwd (fwd s) = s := by
    intro s; apply Fin.ext; dsimp only [fwd, bwd]
    have hs := s.isLt; have ha := a.isLt
    by_cases hle : a.val ≤ s.val
    · have h1 : (s.val + p - a.val) % p = s.val - a.val := by
        rw [show s.val + p - a.val = (s.val - a.val) + p by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : s.val - a.val < p)]
      rw [h1, show a.val + (s.val - a.val) = s.val by omega, Nat.mod_eq_of_lt hs]
    · rw [Nat.mod_eq_of_lt (by omega : s.val + p - a.val < p),
          show a.val + (s.val + p - a.val) = s.val + p by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hs]
  have hbf : ∀ b : Fin p, fwd (bwd b) = b := by
    intro b; apply Fin.ext; dsimp only [fwd, bwd]
    have hb := b.isLt; have ha := a.isLt
    by_cases hlt : a.val + b.val < p
    · rw [Nat.mod_eq_of_lt hlt, show a.val + b.val + p - a.val = b.val + p by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hb]
    · have h1 : (a.val + b.val) % p = a.val + b.val - p := by
        conv_lhs => rw [show a.val + b.val = (a.val + b.val - p) + p by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : a.val + b.val - p < p)]
      rw [h1, show a.val + b.val - p + p - a.val = b.val by omega, Nat.mod_eq_of_lt hb]
  apply Finset.sum_nbij' fwd bwd
  · intro _ _; exact Finset.mem_univ _
  · intro _ _; exact Finset.mem_univ _
  · intro s _; exact hfb s
  · intro b _; exact hbf b
  · intro s _
    have hidx : (r.val + p - s.val) % p = ((r.val + p - a.val) % p + p - (s.val + p - a.val) % p) % p := by
      have hr := r.isLt; have hs := s.isLt; have ha := a.isLt
      have h1 : (r.val + p - a.val) % p = if a.val ≤ r.val then r.val - a.val else r.val + p - a.val := by
        split_ifs with h
        · rw [show r.val + p - a.val = (r.val - a.val) + p by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : r.val - a.val < p)]
        · exact Nat.mod_eq_of_lt (by omega)
      have h2 : (s.val + p - a.val) % p = if a.val ≤ s.val then s.val - a.val else s.val + p - a.val := by
        split_ifs with h
        · rw [show s.val + p - a.val = (s.val - a.val) + p by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : s.val - a.val < p)]
        · exact Nat.mod_eq_of_lt (by omega)
      rw [h1, h2]
      split_ifs with h1' h2'
      · by_cases hsr : s.val ≤ r.val
        · rw [show r.val + p - s.val = (r.val - s.val) + p by omega,
              show r.val - a.val + p - (s.val - a.val) = (r.val - s.val) + p by omega]
        · rw [show r.val - a.val + p - (s.val - a.val) = r.val + p - s.val by omega]
      · rw [show r.val - a.val + p - (s.val + p - a.val) = r.val - s.val by omega,
            show r.val + p - s.val = (r.val - s.val) + p by omega, Nat.add_mod_right]
      · rw [show r.val + p - a.val + p - (s.val - a.val) = (r.val + p - s.val) + p by omega,
            Nat.add_mod_right]
      · rw [show r.val + p - a.val + p - (s.val + p - a.val) = r.val + p - s.val by omega]
    have hfin : (⟨(r.val + p - s.val) % p, Nat.mod_lt _ hp⟩ : Fin p) =
        ⟨((r.val + p - a.val) % p + p - (fwd s).val) % p, Nat.mod_lt _ hp⟩ :=
      Fin.ext hidx
    rw [hfin, mul_assoc]

private lemma cycConv_sub_left {p : ℕ} (f1 f2 g : Fin p → ℝ) :
    cycConv (f1 - f2) g = cycConv f1 g - cycConv f2 g := by
  funext r; dsimp only [cycConv, Pi.sub_apply]
  rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro s _; ring

private lemma cycConv_smul_left {p : ℕ} (c : ℝ) (f g : Fin p → ℝ) :
    cycConv (fun r => c * f r) g = fun r => c * cycConv f g r := by
  funext r; dsimp only [cycConv]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; ring

private lemma norm_cycConv_le {p : ℕ} (f x : Fin p → ℝ) :
    ‖cycConv f x‖ ≤ (∑ r : Fin p, |f r|) * ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (norm_nonneg x))]
  intro r
  rw [Real.norm_eq_abs]; dsimp only [cycConv]
  calc |∑ s : Fin p, f s * x ⟨(r.val + p - s.val) % p, Nat.mod_lt _ (Fin.pos r)⟩|
      ≤ ∑ s : Fin p, |f s * x ⟨(r.val + p - s.val) % p, Nat.mod_lt _ (Fin.pos r)⟩| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s : Fin p, |f s| * ‖x‖ := by
        apply Finset.sum_le_sum; intro s _
        rw [abs_mul]
        have hx : |x ⟨(r.val + p - s.val) % p, Nat.mod_lt _ (Fin.pos r)⟩| ≤ ‖x‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm x ⟨(r.val + p - s.val) % p, Nat.mod_lt _ (Fin.pos r)⟩
        exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    _ = (∑ s : Fin p, |f s|) * ‖x‖ := (Finset.sum_mul _ _ _).symm

private def AltSign {n : ℕ} (f : Fin (2 * n) → ℝ) : Prop :=
  ∀ r : Fin (2 * n), 0 ≤ (-1 : ℝ) ^ r.val * f r

private lemma neg_one_pow_sub_mod {n : ℕ} (r s : Fin (2 * n)) :
    (-1 : ℝ) ^ r.val = (-1 : ℝ) ^ s.val * (-1 : ℝ) ^ ((r.val + 2 * n - s.val) % (2 * n)) := by
  have hs := s.isLt
  have hmod2 : ((r.val + 2 * n - s.val) % (2 * n)) % 2 = (r.val + 2 * n - s.val) % 2 :=
    Nat.mod_mod_of_dvd _ ⟨n, rfl⟩
  have hpar : (r.val + s.val) % 2 = ((r.val + 2 * n - s.val) % (2 * n)) % 2 := by omega
  have hpow : ∀ k : ℕ, (-1 : ℝ) ^ k = if k % 2 = 0 then 1 else -1 := fun k => by
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [hm, if_pos (by omega)]; rw [← two_mul, pow_mul]; norm_num
    · rw [hm, if_neg (by omega), pow_add, pow_mul]; norm_num
  rw [hpow, hpow, hpow]
  have hr2 : r.val % 2 = 0 ∨ r.val % 2 = 1 := by omega
  have hs2 : s.val % 2 = 0 ∨ s.val % 2 = 1 := by omega
  rcases hr2 with h1 | h1 <;> rcases hs2 with h2 | h2
  · have h3 : ((r.val + 2 * n - s.val) % (2 * n)) % 2 = 0 := by omega
    simp [h1, h2, h3]
  · have h3 : ((r.val + 2 * n - s.val) % (2 * n)) % 2 = 1 := by omega
    simp [h1, h2, h3]
  · have h3 : ((r.val + 2 * n - s.val) % (2 * n)) % 2 = 1 := by omega
    simp [h1, h2, h3]
  · have h3 : ((r.val + 2 * n - s.val) % (2 * n)) % 2 = 0 := by omega
    simp [h1, h2, h3]

private lemma AltSign_cycConv {n : ℕ} {f g : Fin (2 * n) → ℝ}
    (hf : AltSign f) (hg : AltSign g) : AltSign (cycConv f g) := by
  intro r; dsimp only [cycConv]; rw [Finset.mul_sum]
  apply Finset.sum_nonneg; intro s _
  have hsgn := neg_one_pow_sub_mod r s
  have hre : (-1 : ℝ) ^ r.val * (f s * g ⟨(r.val + 2 * n - s.val) % (2 * n), Nat.mod_lt _ (Fin.pos r)⟩) =
      ((-1 : ℝ) ^ s.val * f s) *
        ((-1 : ℝ) ^ ((r.val + 2 * n - s.val) % (2 * n)) *
          g ⟨(r.val + 2 * n - s.val) % (2 * n), Nat.mod_lt _ (Fin.pos r)⟩) := by
    rw [hsgn]; ring
  rw [hre]
  exact mul_nonneg (hf s) (hg ⟨(r.val + 2 * n - s.val) % (2 * n), Nat.mod_lt _ (Fin.pos r)⟩)

private lemma AltSign_smul {n : ℕ} {c : ℝ} {f : Fin (2 * n) → ℝ}
    (hc : 0 ≤ c) (hf : AltSign f) : AltSign (fun r => c * f r) := fun r => by
  have : (-1 : ℝ) ^ r.val * (c * f r) = c * ((-1 : ℝ) ^ r.val * f r) := by ring
  rw [this]; exact mul_nonneg hc (hf r)

private lemma AltSign_sum_abs {n : ℕ} {f : Fin (2 * n) → ℝ} (hf : AltSign f) :
    ∑ r : Fin (2 * n), |f r| = ∑ r : Fin (2 * n), (-1 : ℝ) ^ r.val * f r := by
  apply Finset.sum_congr rfl; intro r _
  have h1 : |f r| = |(-1 : ℝ) ^ r.val * f r| := by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [h1, abs_of_nonneg (hf r)]

private lemma sum_alt_cycConv {n : ℕ} (f g : Fin (2 * n) → ℝ) :
    ∑ r : Fin (2 * n), (-1 : ℝ) ^ r.val * cycConv f g r =
      (∑ r : Fin (2 * n), (-1 : ℝ) ^ r.val * f r) * (∑ s : Fin (2 * n), (-1 : ℝ) ^ s.val * g s) := by
  dsimp only [cycConv]
  conv_lhs => arg 2; ext r; rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro s _
  rw [Finset.mul_sum]
  by_cases hn : n = 0
  · subst hn; simp
  · have hp : 0 < 2 * n := by omega
    let fwd : Fin (2 * n) → Fin (2 * n) := fun r => ⟨(r.val + 2 * n - s.val) % (2 * n), Nat.mod_lt _ hp⟩
    let bwd : Fin (2 * n) → Fin (2 * n) := fun t => ⟨(s.val + t.val) % (2 * n), Nat.mod_lt _ hp⟩
    apply Finset.sum_nbij' fwd bwd
    · intro _ _; exact Finset.mem_univ _
    · intro _ _; exact Finset.mem_univ _
    · intro r _; apply Fin.ext; dsimp only [fwd, bwd]
      have hr := r.isLt; have hs := s.isLt
      by_cases hle : s.val ≤ r.val
      · rw [show r.val + 2 * n - s.val = (r.val - s.val) + 2 * n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : r.val - s.val < 2 * n),
            show s.val + (r.val - s.val) = r.val by omega, Nat.mod_eq_of_lt hr]
      · rw [Nat.mod_eq_of_lt (by omega : r.val + 2 * n - s.val < 2 * n),
            show s.val + (r.val + 2 * n - s.val) = r.val + 2 * n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    · intro t _; apply Fin.ext; dsimp only [fwd, bwd]
      have ht := t.isLt; have hs := s.isLt
      by_cases hlt : s.val + t.val < 2 * n
      · rw [Nat.mod_eq_of_lt hlt, show s.val + t.val + 2 * n - s.val = t.val + 2 * n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt ht]
      · have hmod : (s.val + t.val) % (2 * n) = s.val + t.val - 2 * n := by
          conv_lhs => rw [show s.val + t.val = (s.val + t.val - 2 * n) + 2 * n by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : s.val + t.val - 2 * n < 2 * n)]
        rw [hmod, show s.val + t.val - 2 * n + 2 * n - s.val = t.val by omega, Nat.mod_eq_of_lt ht]
    · intro r _
      have hsgn := neg_one_pow_sub_mod r s
      dsimp only [fwd]; rw [hsgn]; ring

private lemma l1_transfer_bound {n : ℕ} (hn : 0 < n) (g_real g h : Fin (2 * n) → ℝ)
    (hinv : cycConv h g = cycDelta (2 * n)) (halt : AltSign h)
    (hpar : 0 < ∑ r : Fin (2 * n), (-1 : ℝ) ^ r.val * g r)
    (x : Fin (2 * n) → ℝ) (hx : ‖x‖ = 1) :
    (∑ r : Fin (2 * n), (-1 : ℝ) ^ r.val * g_real r) - ‖cycConv g_real x‖ ≤
      2 * ∑ r : Fin (2 * n), |g_real r - g r| := by
  have hp : 0 < 2 * n := by omega
  have hprod1 : (∑ r : Fin (2 * n), (-1 : ℝ) ^ r.val * h r) *
      (∑ r : Fin (2 * n), (-1 : ℝ) ^ r.val * g r) = 1 := by
    rw [← sum_alt_cycConv, hinv]
    dsimp only [cycDelta]
    have h0 : ∀ r : Fin (2 * n), (-1 : ℝ) ^ r.val * (if r.val = 0 then (1 : ℝ) else 0) =
        if r = ⟨0, hp⟩ then 1 else 0 := by
      intro r; by_cases hr : r.val = 0
      · have heq : r = ⟨0, hp⟩ := Fin.ext hr
        rw [if_pos hr, if_pos heq, hr]; norm_num
      · have hne : r ≠ ⟨0, hp⟩ := fun he => hr (congrArg Fin.val he)
        rw [if_neg hr, if_neg hne, mul_zero]
    simp_rw [h0]; simp
  have hnorm_h : ∑ r : Fin (2 * n), |h r| = (∑ r : Fin (2 * n), (-1 : ℝ) ^ r.val * g r)⁻¹ := by
    rw [AltSign_sum_abs halt]
    exact eq_inv_of_mul_eq_one_left hprod1
  have hlow_g : (∑ r : Fin (2 * n), (-1 : ℝ) ^ r.val * g r) ≤ ‖cycConv g x‖ := by
    have h1 : (1 : ℝ) ≤ (∑ r : Fin (2 * n), |h r|) * ‖cycConv g x‖ := by
      calc (1 : ℝ) = ‖x‖ := hx.symm
        _ = ‖cycConv (cycDelta (2 * n)) x‖ := by rw [cycConv_delta_left]
        _ = ‖cycConv (cycConv h g) x‖ := by rw [hinv]
        _ = ‖cycConv h (cycConv g x)‖ := by rw [cycConv_assoc]
        _ ≤ (∑ r : Fin (2 * n), |h r|) * ‖cycConv g x‖ := norm_cycConv_le h (cycConv g x)
    rw [hnorm_h] at h1
    have := mul_le_mul_of_nonneg_left h1 (le_of_lt hpar)
    rw [mul_one, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hpar), one_mul] at this
    exact this
  have hdiff_norm : ‖cycConv g x‖ - ‖cycConv g_real x‖ ≤ ∑ r : Fin (2 * n), |g_real r - g r| := by
    have h1 : ‖cycConv g x - cycConv g_real x‖ ≤ ∑ r : Fin (2 * n), |g_real r - g r| := by
      rw [← cycConv_sub_left]
      calc ‖cycConv (g - g_real) x‖ ≤ (∑ r : Fin (2 * n), |(g - g_real) r|) * ‖x‖ := norm_cycConv_le _ _
        _ = ∑ r : Fin (2 * n), |g_real r - g r| := by
            rw [hx, mul_one]; apply Finset.sum_congr rfl; intro r _; exact abs_sub_comm _ _
    linarith [norm_sub_norm_le (cycConv g x) (cycConv g_real x)]
  have hdiff_par : (∑ r : Fin (2 * n), (-1 : ℝ) ^ r.val * g_real r) -
      (∑ r : Fin (2 * n), (-1 : ℝ) ^ r.val * g r) ≤ ∑ r : Fin (2 * n), |g_real r - g r| := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum; intro r _
    have : (-1 : ℝ) ^ r.val * g_real r - (-1 : ℝ) ^ r.val * g r = (-1 : ℝ) ^ r.val * (g_real r - g r) := by ring
    rw [this]
    calc (-1 : ℝ) ^ r.val * (g_real r - g r) ≤ |(-1 : ℝ) ^ r.val * (g_real r - g r)| := le_abs_self _
      _ = |g_real r - g r| := by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  linarith

private def shiftPlus {n : ℕ} (a : ℝ) (r : Fin (2 * n)) : ℝ :=
  (if r.val = 0 then 1 else 0) + a * (if r.val = 1 then 1 else 0)

private def shiftMinus {n : ℕ} (a : ℝ) (r : Fin (2 * n)) : ℝ :=
  (if r.val = 0 then 1 else 0) + a * (if r.val = 2 * n - 1 then 1 else 0)

private noncomputable def invPlus {n : ℕ} (a : ℝ) (r : Fin (2 * n)) : ℝ :=
  (-1 : ℝ) ^ r.val * a ^ r.val / (1 - a ^ (2 * n))

private noncomputable def invMinus {n : ℕ} (a : ℝ) (r : Fin (2 * n)) : ℝ :=
  (-1 : ℝ) ^ r.val * a ^ ((2 * n - r.val) % (2 * n)) / (1 - a ^ (2 * n))

private lemma cycConv_shiftPlus_eval {n : ℕ} (hn : 0 < n) (a : ℝ) (f : Fin (2 * n) → ℝ) (r : Fin (2 * n)) :
    cycConv (shiftPlus a) f r =
      f r + a * f ⟨(r.val + 2 * n - 1) % (2 * n), Nat.mod_lt _ (by omega)⟩ := by
  have hp : 0 < 2 * n := by omega
  have h1lt : 1 < 2 * n := by omega
  dsimp only [cycConv, shiftPlus]
  have hsplit : ∀ s : Fin (2 * n),
      ((if s.val = 0 then (1 : ℝ) else 0) + a * (if s.val = 1 then 1 else 0)) *
        f ⟨(r.val + 2 * n - s.val) % (2 * n), Nat.mod_lt _ hp⟩ =
      (if s = ⟨0, hp⟩ then f r else 0) +
      (if s = ⟨1, h1lt⟩ then a * f ⟨(r.val + 2 * n - 1) % (2 * n), Nat.mod_lt _ hp⟩ else 0) := by
    intro s
    have h0 : (s.val = 0) ↔ (s = ⟨0, hp⟩) := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    have h1 : (s.val = 1) ↔ (s = ⟨1, h1lt⟩) := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    by_cases hs0 : s.val = 0
    · have hs1 : s.val ≠ 1 := by omega
      rw [if_pos hs0, if_neg hs1, if_pos (h0.mp hs0), if_neg (mt h1.mpr hs1)]
      have hfin : (⟨(r.val + 2 * n - s.val) % (2 * n), Nat.mod_lt _ hp⟩ : Fin (2 * n)) = r := by
        apply Fin.ext; dsimp only; rw [hs0, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
      rw [hfin]; ring
    · by_cases hs1 : s.val = 1
      · rw [if_neg hs0, if_pos hs1, if_neg (mt h0.mpr hs0), if_pos (h1.mp hs1)]
        have hfin : (⟨(r.val + 2 * n - s.val) % (2 * n), Nat.mod_lt _ hp⟩ : Fin (2 * n)) =
            ⟨(r.val + 2 * n - 1) % (2 * n), Nat.mod_lt _ hp⟩ := by
          apply Fin.ext; dsimp only; rw [hs1]
        rw [hfin]; ring
      · rw [if_neg hs0, if_neg hs1, if_neg (mt h0.mpr hs0), if_neg (mt h1.mpr hs1)]
        ring
  simp_rw [hsplit]; rw [Finset.sum_add_distrib]; simp

private lemma cycConv_shiftMinus_eval {n : ℕ} (hn : 0 < n) (a : ℝ) (f : Fin (2 * n) → ℝ) (r : Fin (2 * n)) :
    cycConv (shiftMinus a) f r =
      f r + a * f ⟨(r.val + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩ := by
  have hp : 0 < 2 * n := by omega
  have hmlt : 2 * n - 1 < 2 * n := by omega
  dsimp only [cycConv, shiftMinus]
  have hsplit : ∀ s : Fin (2 * n),
      ((if s.val = 0 then (1 : ℝ) else 0) + a * (if s.val = 2 * n - 1 then 1 else 0)) *
        f ⟨(r.val + 2 * n - s.val) % (2 * n), Nat.mod_lt _ hp⟩ =
      (if s = ⟨0, hp⟩ then f r else 0) +
      (if s = ⟨2 * n - 1, hmlt⟩ then a * f ⟨(r.val + 1) % (2 * n), Nat.mod_lt _ hp⟩ else 0) := by
    intro s
    have h0 : (s.val = 0) ↔ (s = ⟨0, hp⟩) := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    have hm : (s.val = 2 * n - 1) ↔ (s = ⟨2 * n - 1, hmlt⟩) := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    by_cases hs0 : s.val = 0
    · have hsm : s.val ≠ 2 * n - 1 := by omega
      rw [if_pos hs0, if_neg hsm, if_pos (h0.mp hs0), if_neg (mt hm.mpr hsm)]
      have hfin : (⟨(r.val + 2 * n - s.val) % (2 * n), Nat.mod_lt _ hp⟩ : Fin (2 * n)) = r := by
        apply Fin.ext; dsimp only; rw [hs0, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
      rw [hfin]; ring
    · by_cases hsm : s.val = 2 * n - 1
      · rw [if_neg hs0, if_pos hsm, if_neg (mt h0.mpr hs0), if_pos (hm.mp hsm)]
        have hfin : (⟨(r.val + 2 * n - s.val) % (2 * n), Nat.mod_lt _ hp⟩ : Fin (2 * n)) =
            ⟨(r.val + 1) % (2 * n), Nat.mod_lt _ hp⟩ := by
          apply Fin.ext; dsimp only; rw [hsm, show r.val + 2 * n - (2 * n - 1) = r.val + 1 by omega]
        rw [hfin]; ring
      · rw [if_neg hs0, if_neg hsm, if_neg (mt h0.mpr hs0), if_neg (mt hm.mpr hsm)]
        ring
  simp_rw [hsplit]; rw [Finset.sum_add_distrib]; simp

private lemma cycConv_invPlus_shiftPlus {n : ℕ} (hn : 0 < n) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    cycConv (invPlus a) (shiftPlus a) = cycDelta (2 * n) := by
  rw [cycConv_comm]; funext r
  rw [cycConv_shiftPlus_eval hn]
  have hden : 1 - a ^ (2 * n) ≠ 0 := by
    have : a ^ (2 * n) < 1 := pow_lt_one₀ (le_of_lt ha0) ha1 (by omega)
    linarith
  dsimp only [invPlus, cycDelta]
  by_cases hr0 : r.val = 0
  · rw [if_pos hr0, hr0]
    have hmod : (0 + 2 * n - 1) % (2 * n) = 2 * n - 1 := by
      rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have hodd : (-1 : ℝ) ^ (2 * n - 1) = -1 := by
      rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega, pow_add, pow_mul]; norm_num
    have hapow : a * a ^ (2 * n - 1) = a ^ (2 * n) := by
      rw [← pow_succ', show 2 * n - 1 + 1 = 2 * n by omega]
    rw [pow_zero, pow_zero, hodd]
    field_simp [hden]; linarith
  · rw [if_neg hr0]
    have hmod : (r.val + 2 * n - 1) % (2 * n) = r.val - 1 := by
      rw [show r.val + 2 * n - 1 = (r.val - 1) + 2 * n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by have := r.isLt; omega)]
    rw [hmod]
    have h1 : (-1 : ℝ) ^ r.val = -((-1 : ℝ) ^ (r.val - 1)) := by
      conv_lhs => rw [show r.val = (r.val - 1) + 1 by omega]
      rw [pow_succ]; ring
    have h2 : a ^ r.val = a * a ^ (r.val - 1) := by
      conv_lhs => rw [show r.val = (r.val - 1) + 1 by omega]
      rw [pow_succ']
    rw [h1, h2]; ring

private lemma cycConv_invMinus_shiftMinus {n : ℕ} (hn : 0 < n) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    cycConv (invMinus a) (shiftMinus a) = cycDelta (2 * n) := by
  rw [cycConv_comm]; funext r
  rw [cycConv_shiftMinus_eval hn]
  have hden : 1 - a ^ (2 * n) ≠ 0 := by
    have : a ^ (2 * n) < 1 := pow_lt_one₀ (le_of_lt ha0) ha1 (by omega)
    linarith
  dsimp only [invMinus, cycDelta]
  by_cases hr0 : r.val = 0
  · rw [if_pos hr0, hr0]
    have h0 : (2 * n - 0) % (2 * n) = 0 := by simp
    have h1 : (0 + 1) % (2 * n) = 1 := Nat.mod_eq_of_lt (by omega)
    have h2 : (2 * n - 1) % (2 * n) = 2 * n - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h0, h1, h2, pow_zero, pow_zero, pow_one]
    have hapow : a * a ^ (2 * n - 1) = a ^ (2 * n) := by
      rw [← pow_succ', show 2 * n - 1 + 1 = 2 * n by omega]
    field_simp [hden]; linarith
  · rw [if_neg hr0]
    have hrlt := r.isLt
    by_cases hrlast : r.val = 2 * n - 1
    · rw [hrlast]
      have h1 : (2 * n - (2 * n - 1)) % (2 * n) = 1 := by
        rw [show 2 * n - (2 * n - 1) = 1 by omega, Nat.mod_eq_of_lt (by omega)]
      have h2 : (2 * n - 1 + 1) % (2 * n) = 0 := by
        rw [show 2 * n - 1 + 1 = 2 * n by omega, Nat.mod_self]
      have hodd : (-1 : ℝ) ^ (2 * n - 1) = -1 := by
        rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega, pow_add, pow_mul]; norm_num
      rw [h1, h2, hodd]; simp; ring
    · have h1 : (2 * n - r.val) % (2 * n) = 2 * n - r.val := Nat.mod_eq_of_lt (by omega)
      have h2 : (r.val + 1) % (2 * n) = r.val + 1 := Nat.mod_eq_of_lt (by omega)
      have h3 : (2 * n - (r.val + 1)) % (2 * n) = 2 * n - r.val - 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1, h2, h3]
      have ha_eq : a ^ (2 * n - r.val) = a * a ^ (2 * n - r.val - 1) := by
        conv_lhs => rw [show 2 * n - r.val = (2 * n - r.val - 1) + 1 by omega]
        rw [pow_succ']
      rw [ha_eq, pow_succ]; ring

private lemma altSign_invPlus {n : ℕ} (hn : 0 < n) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    AltSign (invPlus (n := n) a) := fun r => by
  dsimp only [invPlus]
  have hsq : (-1 : ℝ) ^ r.val * (-1 : ℝ) ^ r.val = 1 := by rw [← mul_pow]; norm_num
  have hden : 0 < 1 - a ^ (2 * n) := by
    have : a ^ (2 * n) < 1 := pow_lt_one₀ (le_of_lt ha0) ha1 (by omega)
    linarith
  have heq : (-1 : ℝ) ^ r.val * ((-1 : ℝ) ^ r.val * a ^ r.val / (1 - a ^ (2 * n))) =
      a ^ r.val / (1 - a ^ (2 * n)) := by
    rw [← mul_div_assoc, ← mul_assoc, hsq, one_mul]
  rw [heq]; positivity

private lemma altSign_invMinus {n : ℕ} (hn : 0 < n) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    AltSign (invMinus (n := n) a) := fun r => by
  dsimp only [invMinus]
  have hsq : (-1 : ℝ) ^ r.val * (-1 : ℝ) ^ r.val = 1 := by rw [← mul_pow]; norm_num
  have hden : 0 < 1 - a ^ (2 * n) := by
    have : a ^ (2 * n) < 1 := pow_lt_one₀ (le_of_lt ha0) ha1 (by omega)
    linarith
  have heq : (-1 : ℝ) ^ r.val * ((-1 : ℝ) ^ r.val * a ^ ((2 * n - r.val) % (2 * n)) / (1 - a ^ (2 * n))) =
      a ^ ((2 * n - r.val) % (2 * n)) / (1 - a ^ (2 * n)) := by
    rw [← mul_div_assoc, ← mul_assoc, hsq, one_mul]
  rw [heq]; positivity

private lemma sum_alt_shiftPlus {n : ℕ} (hn : 0 < n) (a : ℝ) :
    ∑ r : Fin (2 * n), (-1 : ℝ) ^ r.val * shiftPlus a r = 1 - a := by
  have hp : 0 < 2 * n := by omega
  have h1lt : 1 < 2 * n := by omega
  dsimp only [shiftPlus]
  have hsplit : ∀ r : Fin (2 * n),
      (-1 : ℝ) ^ r.val * ((if r.val = 0 then (1 : ℝ) else 0) + a * (if r.val = 1 then 1 else 0)) =
      (if r = ⟨0, hp⟩ then (1 : ℝ) else 0) + (if r = ⟨1, h1lt⟩ then -a else 0) := by
    intro r
    have h0 : (r.val = 0) ↔ (r = ⟨0, hp⟩) := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    have h1 : (r.val = 1) ↔ (r = ⟨1, h1lt⟩) := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    by_cases hr0 : r.val = 0
    · have hr1 : r.val ≠ 1 := by omega
      rw [if_pos hr0, if_neg hr1, if_pos (h0.mp hr0), if_neg (mt h1.mpr hr1), hr0]
      norm_num
    · by_cases hr1 : r.val = 1
      · rw [if_neg hr0, if_pos hr1, if_neg (mt h0.mpr hr0), if_pos (h1.mp hr1), hr1]
        ring
      · rw [if_neg hr0, if_neg hr1, if_neg (mt h0.mpr hr0), if_neg (mt h1.mpr hr1)]
        ring
  simp_rw [hsplit]; rw [Finset.sum_add_distrib]; simp; ring

private lemma sum_alt_shiftMinus {n : ℕ} (hn : 0 < n) (a : ℝ) :
    ∑ r : Fin (2 * n), (-1 : ℝ) ^ r.val * shiftMinus a r = 1 - a := by
  have hp : 0 < 2 * n := by omega
  have hmlt : 2 * n - 1 < 2 * n := by omega
  have hodd : (-1 : ℝ) ^ (2 * n - 1) = -1 := by
    rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega, pow_add, pow_mul]; norm_num
  dsimp only [shiftMinus]
  have hsplit : ∀ r : Fin (2 * n),
      (-1 : ℝ) ^ r.val * ((if r.val = 0 then (1 : ℝ) else 0) + a * (if r.val = 2 * n - 1 then 1 else 0)) =
      (if r = ⟨0, hp⟩ then (1 : ℝ) else 0) + (if r = ⟨2 * n - 1, hmlt⟩ then -a else 0) := by
    intro r
    have h0 : (r.val = 0) ↔ (r = ⟨0, hp⟩) := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    have hm : (r.val = 2 * n - 1) ↔ (r = ⟨2 * n - 1, hmlt⟩) := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    by_cases hr0 : r.val = 0
    · have hrm : r.val ≠ 2 * n - 1 := by omega
      rw [if_pos hr0, if_neg hrm, if_pos (h0.mp hr0), if_neg (mt hm.mpr hrm), hr0]
      norm_num
    · by_cases hrm : r.val = 2 * n - 1
      · rw [if_neg hr0, if_pos hrm, if_neg (mt h0.mpr hr0), if_pos (hm.mp hrm), hrm, hodd]
        ring
      · rw [if_neg hr0, if_neg hrm, if_neg (mt h0.mpr hr0), if_neg (mt hm.mpr hrm)]
        ring
  simp_rw [hsplit]; rw [Finset.sum_add_distrib]; simp; ring

private def qProd (n : ℕ) (q : ℝ) : ℕ → (Fin (2 * n) → ℝ)
  | 0 => cycDelta (2 * n)
  | N + 1 => cycConv (shiftMinus (q ^ (2 * N + 1))) (cycConv (shiftPlus (q ^ (2 * N + 1))) (qProd n q N))

private noncomputable def qInv (n : ℕ) (q : ℝ) : ℕ → (Fin (2 * n) → ℝ)
  | 0 => cycDelta (2 * n)
  | N + 1 => cycConv (invPlus (q ^ (2 * N + 1))) (cycConv (invMinus (q ^ (2 * N + 1))) (qInv n q N))

private lemma qInv_mul_qProd {n : ℕ} (hn : 0 < n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ N : ℕ, cycConv (qInv n q N) (qProd n q N) = cycDelta (2 * n) := by
  intro N; induction N with
  | zero => exact cycConv_delta_left _
  | succ N ih =>
    dsimp only [qInv, qProd]
    set a := q ^ (2 * N + 1)
    have ha0 : 0 < a := pow_pos hq0 _
    have ha1 : a < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by omega)
    have h1 : cycConv (qInv n q N) (cycConv (shiftMinus a) (cycConv (shiftPlus a) (qProd n q N))) =
        cycConv (shiftMinus a) (cycConv (shiftPlus a) (cycDelta (2 * n))) := by
      rw [cycConv_comm (qInv n q N), cycConv_assoc]; congr 1
      rw [cycConv_comm _ (qInv n q N), cycConv_comm (qInv n q N), cycConv_assoc]; congr 1
      rw [cycConv_comm, ih]
    rw [cycConv_assoc, cycConv_assoc, h1, cycConv_comm (shiftPlus a), cycConv_delta_left,
        ← cycConv_assoc (invMinus a), cycConv_invMinus_shiftMinus hn ha0 ha1,
        cycConv_delta_left, cycConv_invPlus_shiftPlus hn ha0 ha1]

private lemma altSign_qInv {n : ℕ} (hn : 0 < n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ N : ℕ, AltSign (qInv n q N) := by
  intro N; induction N with
  | zero =>
    intro r; dsimp only [qInv, cycDelta]
    by_cases hr : r.val = 0
    · rw [if_pos hr, hr]; norm_num
    · rw [if_neg hr, mul_zero]
  | succ N ih =>
    dsimp only [qInv]
    have ha0 : 0 < q ^ (2 * N + 1) := pow_pos hq0 _
    have ha1 : q ^ (2 * N + 1) < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by omega)
    exact AltSign_cycConv (altSign_invPlus hn ha0 ha1) (AltSign_cycConv (altSign_invMinus hn ha0 ha1) ih)

private lemma sum_alt_qProd_pos {n : ℕ} (hn : 0 < n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ N : ℕ, 0 < ∑ r : Fin (2 * n), (-1 : ℝ) ^ r.val * qProd n q N r := by
  intro N; induction N with
  | zero =>
    have hp : 0 < 2 * n := by omega
    dsimp only [qProd, cycDelta]
    have h0 : ∀ r : Fin (2 * n), (-1 : ℝ) ^ r.val * (if r.val = 0 then (1 : ℝ) else 0) =
        if r = ⟨0, hp⟩ then 1 else 0 := by
      intro r; by_cases hr : r.val = 0
      · rw [if_pos hr, if_pos (Fin.ext hr), hr]; norm_num
      · rw [if_neg hr, if_neg (fun h => hr (congrArg Fin.val h)), mul_zero]
    simp_rw [h0]; simp
  | succ N ih =>
    dsimp only [qProd]
    rw [sum_alt_cycConv, sum_alt_cycConv, sum_alt_shiftMinus hn, sum_alt_shiftPlus hn]
    have ha1 : q ^ (2 * N + 1) < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by omega)
    exact mul_pos (by linarith) (mul_pos (by linarith) ih)

private def qBinom (r : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | M + 1, j + 1 => qBinom r M (j + 1) + r ^ (M - j) * qBinom r M j

private lemma qBinom_eq_zero_of_gt (r : ℝ) : ∀ M j : ℕ, M < j → qBinom r M j = 0 := by
  intro M; induction M with
  | zero =>
    intro j hj; cases j with
    | zero => omega
    | succ j => rfl
  | succ M ih =>
    intro j hj; cases j with
    | zero => omega
    | succ j =>
      dsimp only [qBinom]
      rw [ih (j + 1) (by omega), ih j (by omega)]; ring

private lemma qBinom_self (r : ℝ) : ∀ M : ℕ, qBinom r M M = 1 := by
  intro M; induction M with
  | zero => rfl
  | succ M ih =>
    dsimp only [qBinom]
    rw [qBinom_eq_zero_of_gt r M (M + 1) (by omega), Nat.sub_self, pow_zero, ih]; ring

private lemma qBinom_eq_prod {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∀ M j : ℕ, j ≤ M →
      qBinom r M j = (∏ i ∈ Finset.range j, (1 - r ^ (M - i))) /
        (∏ i ∈ Finset.range j, (1 - r ^ (i + 1))) := by
  have hden_pos : ∀ j : ℕ, 0 < ∏ i ∈ Finset.range j, (1 - r ^ (i + 1)) := fun j =>
    Finset.prod_pos fun i _ => by
      have : r ^ (i + 1) < 1 := pow_lt_one₀ hr0 hr1 (Nat.succ_ne_zero i)
      linarith
  intro M; induction M with
  | zero =>
    intro j hj; have : j = 0 := by omega
    subst this; simp [qBinom]
  | succ M ih =>
    intro j hj; cases j with
    | zero => simp [qBinom]
    | succ j =>
      by_cases hjm : j = M
      · subst hjm
        rw [qBinom_self]
        have heq : (∏ i ∈ Finset.range (j + 1), (1 - r ^ (j + 1 - i))) =
            ∏ i ∈ Finset.range (j + 1), (1 - r ^ (i + 1)) := by
          apply Finset.prod_nbij' (fun i => j - i) (fun i => j - i)
          · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
          · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
          · intro i hi; rw [Finset.mem_range] at hi; omega
          · intro i hi; rw [Finset.mem_range] at hi; omega
          · intro i hi; rw [Finset.mem_range] at hi; congr 2; omega
        rw [heq, div_self (ne_of_gt (hden_pos (j + 1)))]
      · have hlt : j + 1 ≤ M := by omega
        dsimp only [qBinom]
        rw [ih (j + 1) hlt, ih j (by omega)]
        rw [Finset.prod_range_succ (fun i => 1 - r ^ (M - i)) j,
            Finset.prod_range_succ (fun i => 1 - r ^ (i + 1)) j]
        have hnum_shift : (∏ i ∈ Finset.range (j + 1), (1 - r ^ (M + 1 - i))) =
            (1 - r ^ (M + 1)) * ∏ i ∈ Finset.range j, (1 - r ^ (M - i)) := by
          rw [Finset.prod_range_succ']
          simp only [Nat.sub_zero, mul_comm (1 - r ^ (M + 1))]
          congr 1; apply Finset.prod_congr rfl; intro i _; congr 2; omega
        rw [hnum_shift]
        have hd1 : (∏ i ∈ Finset.range j, (1 - r ^ (i + 1))) ≠ 0 := ne_of_gt (hden_pos j)
        have hd2 : 1 - r ^ (j + 1) ≠ 0 := by
          have : r ^ (j + 1) < 1 := pow_lt_one₀ hr0 hr1 (Nat.succ_ne_zero j)
          linarith
        have hr_add : r ^ (M - j) * r ^ (j + 1) = r ^ (M + 1) := by
          rw [← pow_add]; congr 1; omega
        field_simp [hd1, hd2]
        linear_combination (-(∏ i ∈ Finset.range j, (1 - r ^ (M - i)))) * hr_add

private lemma qBinom_pascal2 {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M j : ℕ) :
    qBinom r (M + 1) (j + 1) = r ^ (j + 1) * qBinom r M (j + 1) + qBinom r M j := by
  by_cases hgt : M < j
  · rw [qBinom_eq_zero_of_gt r (M + 1) (j + 1) (by omega),
        qBinom_eq_zero_of_gt r M (j + 1) (by omega),
        qBinom_eq_zero_of_gt r M j hgt]; ring
  · by_cases heq : j = M
    · subst heq
      rw [qBinom_self, qBinom_eq_zero_of_gt r j (j + 1) (by omega), qBinom_self]; ring
    · have hlt : j + 1 ≤ M := by omega
      rw [qBinom_eq_prod hr0 hr1 (M + 1) (j + 1) (by omega),
          qBinom_eq_prod hr0 hr1 M (j + 1) hlt,
          qBinom_eq_prod hr0 hr1 M j (by omega)]
      have hden_pos : ∀ k : ℕ, 0 < ∏ i ∈ Finset.range k, (1 - r ^ (i + 1)) := fun k =>
        Finset.prod_pos fun i _ => by
          have : r ^ (i + 1) < 1 := pow_lt_one₀ hr0 hr1 (Nat.succ_ne_zero i)
          linarith
      rw [Finset.prod_range_succ (fun i => 1 - r ^ (M - i)) j,
          Finset.prod_range_succ (fun i => 1 - r ^ (i + 1)) j]
      have hnum_shift : (∏ i ∈ Finset.range (j + 1), (1 - r ^ (M + 1 - i))) =
          (1 - r ^ (M + 1)) * ∏ i ∈ Finset.range j, (1 - r ^ (M - i)) := by
        rw [Finset.prod_range_succ']
        simp only [Nat.sub_zero, mul_comm (1 - r ^ (M + 1))]
        congr 1; apply Finset.prod_congr rfl; intro i _; congr 2; omega
      rw [hnum_shift]
      have hd1 : (∏ i ∈ Finset.range j, (1 - r ^ (i + 1))) ≠ 0 := ne_of_gt (hden_pos j)
      have hd2 : 1 - r ^ (j + 1) ≠ 0 := by
        have : r ^ (j + 1) < 1 := pow_lt_one₀ hr0 hr1 (Nat.succ_ne_zero j)
        linarith
      have hr_add : r ^ (j + 1) * r ^ (M - j) = r ^ (M + 1) := by
        rw [← pow_add]; congr 1; omega
      field_simp [hd1, hd2]
      linear_combination (∏ i ∈ Finset.range j, (1 - r ^ (M - i))) * hr_add

private lemma qBinom_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {M j : ℕ} (hj : j ≤ M) :
    0 < qBinom r M j := by
  rw [qBinom_eq_prod hr0 hr1 M j hj]
  apply div_pos
  · exact Finset.prod_pos fun i hi => by
      rw [Finset.mem_range] at hi
      have : r ^ (M - i) < 1 := pow_lt_one₀ hr0 hr1 (by omega)
      linarith
  · exact Finset.prod_pos fun i _ => by
      have : r ^ (i + 1) < 1 := pow_lt_one₀ hr0 hr1 (Nat.succ_ne_zero i)
      linarith

private lemma qBinom_symm {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N u : ℕ) (hu : u ≤ N) :
    qBinom r (2 * N) (N - u) = qBinom r (2 * N) (N + u) := by
  rw [qBinom_eq_prod hr0 hr1 (2 * N) (N - u) (by omega),
      qBinom_eq_prod hr0 hr1 (2 * N) (N + u) (by omega)]
  have hden_pos : ∀ k : ℕ, 0 < ∏ i ∈ Finset.range k, (1 - r ^ (i + 1)) := fun k =>
    Finset.prod_pos fun i _ => by
      have : r ^ (i + 1) < 1 := pow_lt_one₀ hr0 hr1 (Nat.succ_ne_zero i)
      linarith
  rw [div_eq_div_iff (ne_of_gt (hden_pos (N - u))) (ne_of_gt (hden_pos (N + u)))]
  have hsplit_num : (∏ i ∈ Finset.range (N + u), (1 - r ^ (2 * N - i))) =
      (∏ i ∈ Finset.range (N - u), (1 - r ^ (2 * N - i))) *
        ∏ k ∈ Finset.range (2 * u), (1 - r ^ (2 * N - (N - u + k))) := by
    have : N + u = (N - u) + 2 * u := by omega
    rw [this, Finset.prod_range_add]
  have hsplit_den : (∏ i ∈ Finset.range (N + u), (1 - r ^ (i + 1))) =
      (∏ i ∈ Finset.range (N - u), (1 - r ^ (i + 1))) *
        ∏ k ∈ Finset.range (2 * u), (1 - r ^ (N - u + k + 1)) := by
    have : N + u = (N - u) + 2 * u := by omega
    rw [this, Finset.prod_range_add]
  have hmid : (∏ k ∈ Finset.range (2 * u), (1 - r ^ (2 * N - (N - u + k)))) =
      ∏ k ∈ Finset.range (2 * u), (1 - r ^ (N - u + k + 1)) := by
    apply Finset.prod_nbij' (fun k => 2 * u - 1 - k) (fun k => 2 * u - 1 - k)
    · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
    · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
    · intro k hk; rw [Finset.mem_range] at hk; omega
    · intro k hk; rw [Finset.mem_range] at hk; omega
    · intro k hk; rw [Finset.mem_range] at hk; congr 2; omega
  rw [hsplit_num, hsplit_den, hmid]; ring

private lemma prod_le_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfga := hfg a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfgs : ∀ i ∈ s, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    have hps_nn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hfs
    exact mul_le_mul hfga (ih hfs hfgs) hps_nn (le_trans hfa hfga)

private lemma qBinom_ratio_bounds {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N u : ℕ) (hu : u ≤ N) :
    (1 - r ^ (N - u + 1)) ^ u ≤ qBinom r (2 * N) (N + u) / qBinom r (2 * N) N ∧
      qBinom r (2 * N) (N + u) / qBinom r (2 * N) N ≤ 1 := by
  rw [qBinom_eq_prod hr0 hr1 (2 * N) (N + u) (by omega),
      qBinom_eq_prod hr0 hr1 (2 * N) N (by omega)]
  have hsplit_num : (∏ i ∈ Finset.range (N + u), (1 - r ^ (2 * N - i))) =
      (∏ i ∈ Finset.range N, (1 - r ^ (2 * N - i))) *
        ∏ k ∈ Finset.range u, (1 - r ^ (N - k)) := by
    rw [Finset.prod_range_add]; congr 1
    apply Finset.prod_congr rfl; intro k hk; rw [Finset.mem_range] at hk; congr 2; omega
  have hsplit_den : (∏ i ∈ Finset.range (N + u), (1 - r ^ (i + 1))) =
      (∏ i ∈ Finset.range N, (1 - r ^ (i + 1))) *
        ∏ k ∈ Finset.range u, (1 - r ^ (N + k + 1)) := by
    rw [Finset.prod_range_add]
  have hn_pos : 0 < ∏ i ∈ Finset.range N, (1 - r ^ (2 * N - i)) :=
    Finset.prod_pos fun i hi => by
      rw [Finset.mem_range] at hi
      have : r ^ (2 * N - i) < 1 := pow_lt_one₀ hr0 hr1 (by omega)
      linarith
  have hd_pos : 0 < ∏ i ∈ Finset.range N, (1 - r ^ (i + 1)) :=
    Finset.prod_pos fun i _ => by
      have : r ^ (i + 1) < 1 := pow_lt_one₀ hr0 hr1 (Nat.succ_ne_zero i)
      linarith
  have hratio : ((∏ i ∈ Finset.range (N + u), (1 - r ^ (2 * N - i))) /
        (∏ i ∈ Finset.range (N + u), (1 - r ^ (i + 1)))) /
      ((∏ i ∈ Finset.range N, (1 - r ^ (2 * N - i))) /
        (∏ i ∈ Finset.range N, (1 - r ^ (i + 1)))) =
      ∏ k ∈ Finset.range u, ((1 - r ^ (N - k)) / (1 - r ^ (N + k + 1))) := by
    rw [hsplit_num, hsplit_den, Finset.prod_div_distrib]
    have hdu : (∏ k ∈ Finset.range u, (1 - r ^ (N + k + 1))) ≠ 0 :=
      ne_of_gt (Finset.prod_pos fun k _ => by
        have : r ^ (N + k + 1) < 1 := pow_lt_one₀ hr0 hr1 (by omega)
        linarith)
    field_simp [ne_of_gt hn_pos, ne_of_gt hd_pos, hdu]
  rw [hratio]
  constructor
  · have hconst : (1 - r ^ (N - u + 1)) ^ u = ∏ _k ∈ Finset.range u, (1 - r ^ (N - u + 1)) := by
      simp
    rw [hconst]
    apply prod_le_prod_real
    · intro k _
      have : r ^ (N - u + 1) ≤ 1 := pow_le_one₀ hr0 (le_of_lt hr1)
      linarith
    · intro k hk; rw [Finset.mem_range] at hk
      have hden_pos : 0 < 1 - r ^ (N + k + 1) := by
        have : r ^ (N + k + 1) < 1 := pow_lt_one₀ hr0 hr1 (by omega)
        linarith
      have hden_le1 : 1 - r ^ (N + k + 1) ≤ 1 := by linarith [pow_nonneg hr0 (N + k + 1)]
      have hrpow : r ^ (N - k) ≤ r ^ (N - u + 1) :=
        pow_le_pow_of_le_one hr0 (le_of_lt hr1) (by omega)
      have hnum_ge : 1 - r ^ (N - u + 1) ≤ 1 - r ^ (N - k) := by linarith
      have hnn : 0 ≤ 1 - r ^ (N - u + 1) := by linarith [pow_le_one₀ hr0 (le_of_lt hr1) (n := N - u + 1)]
      exact le_trans hnum_ge (le_div_iff₀ hden_pos |>.mpr (by nlinarith))
  · calc ∏ k ∈ Finset.range u, ((1 - r ^ (N - k)) / (1 - r ^ (N + k + 1)))
        ≤ ∏ _k ∈ Finset.range u, (1 : ℝ) := by
          apply prod_le_prod_real
          · intro k hk; rw [Finset.mem_range] at hk
            have h1 : r ^ (N - k) ≤ 1 := pow_le_one₀ hr0 (le_of_lt hr1)
            have h2 : r ^ (N + k + 1) < 1 := pow_lt_one₀ hr0 hr1 (by omega)
            exact div_nonneg (by linarith) (by linarith)
          · intro k hk; rw [Finset.mem_range] at hk
            have h2 : 0 < 1 - r ^ (N + k + 1) := by
              have : r ^ (N + k + 1) < 1 := pow_lt_one₀ hr0 hr1 (by omega)
              linarith
            rw [div_le_one h2]
            have : r ^ (N + k + 1) ≤ r ^ (N - k) :=
              pow_le_pow_of_le_one hr0 (le_of_lt hr1) (by omega)
            linarith
      _ = 1 := by simp

private lemma qProd_eval {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ N : ℕ, N < n → ∀ r : Fin (2 * n),
      let u : ℤ := if r.val ≤ n then (r.val : ℤ) else (r.val : ℤ) - (2 * n : ℤ)
      qProd n q N r =
        if u.natAbs ≤ N then qBinom (q ^ 2) (2 * N) (N + u.natAbs) * q ^ (u.natAbs ^ 2) else 0 := by
  have hr0 : 0 ≤ q ^ 2 := sq_nonneg q
  have hr1 : q ^ 2 < 1 := by nlinarith
  have hzpow : ∀ (a b : ℕ), q ^ a * q ^ b = q ^ (a + b) := fun a b => (pow_add q a b).symm

  have hmain : ∀ N : ℕ, N < n → ∀ r : Fin (2 * n),
      let u : ℤ := if r.val ≤ n then (r.val : ℤ) else (r.val : ℤ) - (2 * n : ℤ)
      qProd n q N r =
        if |u| ≤ (N : ℤ) then qBinom (q ^ 2) (2 * N) ((N : ℤ) + u).toNat * q ^ (u.natAbs ^ 2) else 0 := by
    intro N; induction N with
    | zero =>
      intro h0 r; dsimp only [qProd, cycDelta]
      have hru := r.isLt
      by_cases hr : r.val = 0
      · simp [hr, qBinom]
      · have hne : ¬ (|(if r.val ≤ n then (r.val : ℤ) else (r.val : ℤ) - (2 * n : ℤ))| ≤ (0 : ℤ)) := by
          split_ifs with hle
          · rw [abs_of_nonneg (by omega)]; omega
          · rw [abs_of_neg (by omega)]; omega
        rw [if_neg hr]; simp only [Nat.cast_zero]; rw [if_neg hne]
    | succ N ih =>
      intro hNn r
      have hn0 : 0 < n := by omega
      have hNlt : N < n := by omega

      have hd_eval : ∀ s : Fin (2 * n),
          let v : ℤ := if s.val ≤ n then (s.val : ℤ) else (s.val : ℤ) - (2 * n : ℤ)
          cycConv (shiftPlus (q ^ (2 * N + 1))) (qProd n q N) s =
            if -(N : ℤ) ≤ v ∧ v ≤ (N : ℤ) + 1 then
              qBinom (q ^ 2) (2 * N + 1) ((N : ℤ) + v).toNat * q ^ (v.natAbs ^ 2)
            else 0 := by
        intro s
        rw [cycConv_shiftPlus_eval hn0]
        set s' : Fin (2 * n) := ⟨(s.val + 2 * n - 1) % (2 * n), Nat.mod_lt _ (by omega)⟩
        rw [ih hNlt s, ih hNlt s']
        set v : ℤ := if s.val ≤ n then (s.val : ℤ) else (s.val : ℤ) - (2 * n : ℤ)
        set v' : ℤ := if s'.val ≤ n then (s'.val : ℤ) else (s'.val : ℤ) - (2 * n : ℤ)
        have hvv' : (|v| ≤ (N : ℤ) ∨ |v'| ≤ (N : ℤ)) → v' = v - 1 := by
          intro hor
          have hs := s.isLt
          by_cases hs0 : s.val = 0
          · have hs'_val : s'.val = 2 * n - 1 := by
              dsimp only [s']; rw [hs0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
            dsimp only [v, v']; rw [hs0, hs'_val]
            split_ifs <;> omega
          · have hs'_val : s'.val = s.val - 1 := by
              dsimp only [s']
              rw [show s.val + 2 * n - 1 = (s.val - 1) + 2 * n by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega : s.val - 1 < 2 * n)]
            dsimp only [v, v'] at hor ⊢
            rw [hs'_val] at hor ⊢
            simp only [abs_le] at hor
            split_ifs at hor ⊢ <;> omega
        dsimp only
        by_cases hrange : -(N : ℤ) ≤ v ∧ v ≤ (N : ℤ) + 1
        · rw [if_pos hrange]
          have hv'_eq : v' = v - 1 := by
            have h1 : |v| ≤ (N : ℤ) ∨ |v'| ≤ (N : ℤ) := by
              by_cases hvle : v ≤ (N : ℤ)
              · left; rw [abs_le]; omega
              · right
                have hv_eq : v = (N : ℤ) + 1 := by omega
                have hs_eq : s.val = N + 1 := by
                  dsimp only [v] at hv_eq; split_ifs at hv_eq <;> omega
                have hs'_eq : s'.val = N := by
                  dsimp only [s']; rw [hs_eq]
                  rw [show N + 1 + 2 * n - 1 = N + 2 * n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                dsimp only [v']; rw [hs'_eq, if_pos (by omega), abs_of_nonneg (by omega)]
            exact hvv' h1
          have hexp : 2 * N + 1 + (v - 1).natAbs ^ 2 = v.natAbs ^ 2 + 2 * (N + 1 - v).toNat := by
            zify; rw [sq_abs, sq_abs, Int.toNat_of_nonneg (by omega)]; ring
          by_cases hbot : v = -(N : ℤ)
          · have hv_in : |v| ≤ (N : ℤ) := by rw [hbot, abs_neg, abs_of_nonneg (by omega)]
            have hv'_out : ¬ (|v'| ≤ (N : ℤ)) := by rw [hv'_eq, hbot, abs_of_neg (by omega)]; omega
            rw [if_pos hv_in, if_neg hv'_out, mul_zero, add_zero]
            have h0 : ((N : ℤ) + v).toNat = 0 := by rw [hbot]; omega
            rw [h0]; simp [qBinom]
          · by_cases htop : v = (N : ℤ) + 1
            · have hv_out : ¬ (|v| ≤ (N : ℤ)) := by rw [htop, abs_of_nonneg (by omega)]; omega
              have hv'_in : |v'| ≤ (N : ℤ) := by rw [hv'_eq, htop]; rw [show (N : ℤ) + 1 - 1 = (N : ℤ) by ring, abs_of_nonneg (by omega)]
              rw [if_neg hv_out, if_pos hv'_in, zero_add, hv'_eq]
              have h1 : ((N : ℤ) + v).toNat = 2 * N + 1 := by rw [htop]; omega
              have h2 : ((N : ℤ) + (v - 1)).toNat = 2 * N := by rw [htop]; omega
              have h3 : (N + 1 - v).toNat = 0 := by rw [htop]; omega
              rw [h1, h2, qBinom_self, qBinom_self, one_mul, one_mul, ← pow_add, hexp, h3, mul_zero, add_zero]
            · have hv_in : |v| ≤ (N : ℤ) := by rw [abs_le]; omega
              have hv'_in : |v'| ≤ (N : ℤ) := by rw [hv'_eq, abs_le]; omega
              rw [if_pos hv_in, if_pos hv'_in, hv'_eq]
              set j := ((N : ℤ) + (v - 1)).toNat
              have hj1 : ((N : ℤ) + v).toNat = j + 1 := by dsimp only [j]; omega
              have hsub : 2 * N - j = ((N : ℤ) + 1 - v).toNat := by dsimp only [j]; omega
              rw [hj1]; dsimp only [qBinom]
              rw [hsub, ← pow_mul, add_mul]
              congr 1
              rw [show q ^ (2 * N + 1) * (qBinom (q ^ 2) (2 * N) j * q ^ (v - 1).natAbs ^ 2) =
                  qBinom (q ^ 2) (2 * N) j * (q ^ (2 * N + 1) * q ^ (v - 1).natAbs ^ 2) by ring,
                  ← pow_add, hexp, pow_add]; ring
        · rw [if_neg hrange]
          have hv_out : ¬ (|v| ≤ (N : ℤ)) := by intro h; rw [abs_le] at h; exact hrange ⟨h.1, by omega⟩
          have hv'_out : ¬ (|v'| ≤ (N : ℤ)) := by
            intro h
            have heq := hvv' (Or.inr h)
            rw [heq, abs_le] at h; exact hrange ⟨by omega, by omega⟩
          rw [if_neg hv_out, if_neg hv'_out, mul_zero, add_zero]

      dsimp only [qProd]
      rw [cycConv_shiftMinus_eval hn0]
      set r' : Fin (2 * n) := ⟨(r.val + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩
      rw [hd_eval r, hd_eval r']
      set u : ℤ := if r.val ≤ n then (r.val : ℤ) else (r.val : ℤ) - (2 * n : ℤ)
      set u' : ℤ := if r'.val ≤ n then (r'.val : ℤ) else (r'.val : ℤ) - (2 * n : ℤ)
      have huu' : (( -(N : ℤ) ≤ u ∧ u ≤ (N : ℤ) + 1 ) ∨ ( -(N : ℤ) ≤ u' ∧ u' ≤ (N : ℤ) + 1 )) → u' = u + 1 := by
        intro hor
        have hr := r.isLt
        by_cases hlast : r.val + 1 = 2 * n
        · have hr'_val : r'.val = 0 := by dsimp only [r']; rw [hlast, Nat.mod_self]
          dsimp only [u, u']; rw [hr'_val]; split_ifs <;> omega
        · have hr'_val : r'.val = r.val + 1 := by dsimp only [r']; exact Nat.mod_eq_of_lt (by omega)
          dsimp only [u, u'] at hor ⊢; rw [hr'_val] at hor ⊢; split_ifs at hor ⊢ <;> omega
      by_cases hrange : |u| ≤ ((N + 1 : ℕ) : ℤ)
      · rw [if_pos hrange]
        have hu'_eq : u' = u + 1 := by
          have h1 : (-(N : ℤ) ≤ u ∧ u ≤ (N : ℤ) + 1) ∨ (-(N : ℤ) ≤ u' ∧ u' ≤ (N : ℤ) + 1) := by
            rw [abs_le] at hrange
            by_cases hge : -(N : ℤ) ≤ u
            · left; push_cast at hrange; omega
            · right
              have hu_eq : u = -((N : ℤ) + 1) := by push_cast at hrange; omega
              have hr_eq : r.val = 2 * n - (N + 1) := by
                dsimp only [u] at hu_eq; split_ifs at hu_eq <;> omega
              by_cases hN0 : N = 0
              · subst hN0
                have hr'_eq : r'.val = 0 := by
                  dsimp only [r']; rw [hr_eq, show 2 * n - (0 + 1) + 1 = 2 * n by omega, Nat.mod_self]
                dsimp only [u']; rw [hr'_eq]; split_ifs <;> omega
              · have hr'_eq : r'.val = 2 * n - N := by
                  dsimp only [r']; rw [hr_eq]
                  rw [show 2 * n - (N + 1) + 1 = 2 * n - N by omega, Nat.mod_eq_of_lt (by omega)]
                dsimp only [u']; rw [hr'_eq]
                split_ifs <;> omega
          exact huu' h1
        have hexp : 2 * N + 1 + (u + 1).natAbs ^ 2 = u.natAbs ^ 2 + 2 * ((N : ℤ) + u + 1).toNat := by
          zify; rw [sq_abs, sq_abs, Int.toNat_of_nonneg (by rw [abs_le] at hrange; push_cast at hrange; omega)]; ring
        rw [abs_le] at hrange; push_cast at hrange
        by_cases hbot : u = -(N : ℤ) - 1
        · have hu_out : ¬ (-(N : ℤ) ≤ u ∧ u ≤ (N : ℤ) + 1) := by omega
          have hu'_in : -(N : ℤ) ≤ u' ∧ u' ≤ (N : ℤ) + 1 := by rw [hu'_eq]; omega
          rw [if_neg hu_out, if_pos hu'_in, zero_add, hu'_eq]
          have h1 : (((N + 1 : ℕ) : ℤ) + u).toNat = 0 := by push_cast; omega
          have h2 : ((N : ℤ) + (u + 1)).toNat = 0 := by omega
          have h3 : ((N : ℤ) + u + 1).toNat = 0 := by omega
          rw [h1, h2]; simp only [qBinom, one_mul]
          rw [← pow_add, hexp, h3, mul_zero, add_zero]
        · have hu_in : -(N : ℤ) ≤ u ∧ u ≤ (N : ℤ) + 1 := by omega
          by_cases htop : u = (N : ℤ) + 1
          · have hu'_out : ¬ (-(N : ℤ) ≤ u' ∧ u' ≤ (N : ℤ) + 1) := by rw [hu'_eq]; omega
            rw [if_pos hu_in, if_neg hu'_out, mul_zero, add_zero]
            have h1 : (((N + 1 : ℕ) : ℤ) + u).toNat = 2 * (N + 1) := by push_cast; omega
            have h2 : ((N : ℤ) + u).toNat = 2 * N + 1 := by omega
            rw [h1, h2, qBinom_self, qBinom_self]
          · have hu'_in : -(N : ℤ) ≤ u' ∧ u' ≤ (N : ℤ) + 1 := by rw [hu'_eq]; omega
            rw [if_pos hu_in, if_pos hu'_in, hu'_eq]
            set j := ((N : ℤ) + u).toNat
            have hj1 : (((N + 1 : ℕ) : ℤ) + u).toNat = j + 1 := by dsimp only [j]; push_cast; omega
            have hj2 : ((N : ℤ) + (u + 1)).toNat = j + 1 := by dsimp only [j]; omega
            have hj3 : ((N : ℤ) + u + 1).toNat = j + 1 := by dsimp only [j]; omega
            rw [hj1, hj2, show 2 * (N + 1) = (2 * N + 1) + 1 by omega,
                qBinom_pascal2 hr0 hr1 (2 * N + 1) j, ← pow_mul, add_mul]
            rw [add_comm (q ^ (2 * (j + 1)) * qBinom (q ^ 2) (2 * N + 1) (j + 1) * q ^ u.natAbs ^ 2)]
            congr 1
            rw [show q ^ (2 * N + 1) * (qBinom (q ^ 2) (2 * N + 1) (j + 1) * q ^ (u + 1).natAbs ^ 2) =
                qBinom (q ^ 2) (2 * N + 1) (j + 1) * (q ^ (2 * N + 1) * q ^ (u + 1).natAbs ^ 2) by ring,
                ← pow_add, hexp, hj3, pow_add]; ring
      · rw [if_neg hrange]
        have hu_out : ¬ (-(N : ℤ) ≤ u ∧ u ≤ (N : ℤ) + 1) := by
          intro h; apply hrange; rw [abs_le]; push_cast; omega
        have hu'_out : ¬ (-(N : ℤ) ≤ u' ∧ u' ≤ (N : ℤ) + 1) := by
          intro h; have heq := huu' (Or.inr h)
          apply hrange; rw [abs_le]; push_cast; omega
        rw [if_neg hu_out, if_neg hu'_out, mul_zero, add_zero]
  intro N hN r
  have h := hmain N hN r
  dsimp only at h ⊢
  set u : ℤ := if r.val ≤ n then (r.val : ℤ) else (r.val : ℤ) - (2 * n : ℤ)
  have hiff : (|u| ≤ (N : ℤ)) ↔ (u.natAbs ≤ N) := by rw [abs_le]; omega
  by_cases hu : u.natAbs ≤ N
  · rw [if_pos (hiff.mpr hu)] at h
    rw [if_pos hu, h]
    congr 1
    rcases le_or_gt 0 u with hnn | hneg
    · have : ((N : ℤ) + u).toNat = N + u.natAbs := by omega
      rw [this]
    · have : ((N : ℤ) + u).toNat = N - u.natAbs := by omega
      rw [this, qBinom_symm hr0 hr1 N u.natAbs hu]
  · rw [if_neg (mt hiff.mp hu)] at h
    rw [if_neg hu, h]

private noncomputable def qKern (n : ℕ) (q : ℝ) (N : ℕ) (r : Fin (2 * n)) : ℝ :=
  qProd n q N r / ∑ s : Fin (2 * n), qProd n q N s

private noncomputable def gGauss (q : ℝ) (n : ℕ) (r : Fin (2 * n)) : ℝ :=
  let u := if r.val ≤ n then r.val else 2 * n - r.val
  q ^ (u ^ 2) / ∑ s : Fin (2 * n), q ^ ((if s.val ≤ n then s.val else 2 * n - s.val) ^ 2)

private lemma one_sub_pow_ge_one_sub_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ k : ℕ, 1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
  intro k; induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]; push_cast
    have hnn : 0 ≤ 1 - x := by linarith
    have hmul : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih hnn
    have hkx : 0 ≤ (k : ℝ) * x ^ 2 := by positivity
    nlinarith

private lemma qKern_l1_transfer {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N < n →
      (∑ r : Fin (2 * n), |qKern n q N r - gGauss q n r| < ε) ∧
      (∀ (g_real x : Fin (2 * n) → ℝ), ‖x‖ = 1 →
        (∑ r : Fin (2 * n), (-1 : ℝ) ^ r.val * g_real r) - ‖cycConv g_real x‖ ≤
          2 * ∑ r : Fin (2 * n), |g_real r - qKern n q N r|) := by
  have hr0 : 0 ≤ q ^ 2 := sq_nonneg q
  have hr1 : q ^ 2 < 1 := by nlinarith

  have htend_q : Filter.Tendsto (fun k : ℕ => q ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hq0) hq1
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 4 * q ^ (K ^ 2) / (1 - q) < ε / 2 := by
    have hpos : 0 < (ε / 2) * (1 - q) / 4 := by
      have : 0 < 1 - q := by linarith
      positivity
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend_q) _ hpos
    refine ⟨K, ?_⟩
    have hK_le : q ^ (K ^ 2) ≤ q ^ K := by
      by_cases hK0 : K = 0
      · subst hK0; simp
      · exact pow_le_pow_of_le_one (le_of_lt hq0) (le_of_lt hq1) (by nlinarith)
    have h1 : q ^ K < (ε / 2) * (1 - q) / 4 := by
      have := hK K le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_pos (pow_pos hq0 K)] at this
      exact this
    rw [div_lt_iff₀ (by linarith : 0 < 1 - q)]; linarith

  obtain ⟨M, hM⟩ : ∃ M : ℕ, 2 * ((2 * K + 1 : ℕ) : ℝ) * (K : ℝ) * (q ^ 2) ^ (M + 1) < ε / 2 := by
    by_cases hK0 : K = 0
    · refine ⟨0, ?_⟩; subst hK0; simp; linarith
    · have hcoeff : 0 < 2 * ((2 * K + 1 : ℕ) : ℝ) * (K : ℝ) := by positivity
      have hpos : 0 < (ε / 2) / (2 * ((2 * K + 1 : ℕ) : ℝ) * (K : ℝ)) := div_pos (by linarith) hcoeff
      have htend_r : Filter.Tendsto (fun m : ℕ => (q ^ 2) ^ m) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
      obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp htend_r) _ hpos
      refine ⟨M, ?_⟩
      have h1 : (q ^ 2) ^ (M + 1) < (ε / 2) / (2 * ((2 * K + 1 : ℕ) : ℝ) * (K : ℝ)) := by
        have := hM (M + 1) (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_pos (pow_pos (sq_pos_of_pos hq0) _)] at this
        exact this
      rwa [lt_div_iff₀' hcoeff] at h1
  refine ⟨K + M, fun n hn => ?_⟩
  set N := K + M
  have hn0 : 0 < n := by omega
  have hqB_pos : 0 < qBinom (q ^ 2) (2 * N) N := qBinom_pos hr0 hr1 (by omega)
  let uNat : Fin (2 * n) → ℕ := fun r => if r.val ≤ n then r.val else 2 * n - r.val
  have huNat_abs : ∀ r : Fin (2 * n),
      (if r.val ≤ n then (r.val : ℤ) else (r.val : ℤ) - (2 * n : ℤ)).natAbs = uNat r := by
    intro r; dsimp only [uNat]; split_ifs with hle
    · exact Int.natAbs_natCast r.val
    · have := r.isLt; omega
  let aN : Fin (2 * n) → ℝ := fun r => qProd n q N r / qBinom (q ^ 2) (2 * N) N
  let b : Fin (2 * n) → ℝ := fun r => q ^ ((uNat r) ^ 2)
  have haN_eval : ∀ r : Fin (2 * n),
      aN r = if uNat r ≤ N then (qBinom (q ^ 2) (2 * N) (N + uNat r) / qBinom (q ^ 2) (2 * N) N) * b r else 0 := by
    intro r; dsimp only [aN, b]
    rw [qProd_eval hq0 hq1 N hn r, huNat_abs r]
    split_ifs <;> ring
  have haN_nn : ∀ r : Fin (2 * n), 0 ≤ aN r := fun r => by
    rw [haN_eval r]; split_ifs with hle
    · exact mul_nonneg (div_nonneg (le_of_lt (qBinom_pos hr0 hr1 (by omega))) (le_of_lt hqB_pos)) (by positivity)
    · exact le_refl 0
  have haN_le_b : ∀ r : Fin (2 * n), aN r ≤ b r := fun r => by
    rw [haN_eval r]; split_ifs with hle
    · have h1 := (qBinom_ratio_bounds hr0 hr1 N (uNat r) hle).2
      have hb0 : 0 ≤ b r := by dsimp only [b]; positivity
      nlinarith
    · dsimp only [b]; positivity
  have haN_zero : aN ⟨0, by omega⟩ = 1 := by
    rw [haN_eval ⟨0, by omega⟩]
    have hu0 : uNat ⟨0, by omega⟩ = 0 := by dsimp only [uNat]; simp
    rw [hu0, if_pos (Nat.zero_le N), add_zero, div_self (ne_of_gt hqB_pos)]
    dsimp only [b]; rw [hu0]; simp
  set Sa : ℝ := ∑ r : Fin (2 * n), aN r
  set Sb : ℝ := ∑ r : Fin (2 * n), b r
  have hSa_ge1 : 1 ≤ Sa := by
    have := Finset.single_le_sum (fun r _ => haN_nn r) (Finset.mem_univ (⟨0, by omega⟩ : Fin (2 * n)))
    linarith [haN_zero]
  have hSa_le_Sb : Sa ≤ Sb := Finset.sum_le_sum fun r _ => haN_le_b r
  have hSb_pos : 0 < Sb := by linarith
  have hSa_pos : 0 < Sa := by linarith
  have hqKern_eq : ∀ r : Fin (2 * n), qKern n q N r = aN r / Sa := by
    intro r; dsimp only [qKern, Sa, aN]
    rw [← Finset.sum_div, div_div_div_cancel_right₀ (ne_of_gt hqB_pos)]
  have hgGauss_eq : ∀ r : Fin (2 * n), gGauss q n r = b r / Sb := fun _ => rfl
  constructor
  ·
    have hl1_le : ∑ r : Fin (2 * n), |qKern n q N r - gGauss q n r| ≤ 2 * (Sb - Sa) := by
      have hterm : ∀ r : Fin (2 * n), |qKern n q N r - gGauss q n r| ≤
          aN r * (1 / Sa - 1 / Sb) + (b r - aN r) / Sb := by
        intro r; rw [hqKern_eq r, hgGauss_eq r]
        have htri := abs_add_le (aN r / Sa - aN r / Sb) (aN r / Sb - b r / Sb)
        have heq1 : aN r / Sa - aN r / Sb = aN r * (1 / Sa - 1 / Sb) := by ring
        have hnn1 : 0 ≤ aN r * (1 / Sa - 1 / Sb) := by
          apply mul_nonneg (haN_nn r)
          rw [sub_nonneg]; exact div_le_div_of_nonneg_left (by norm_num) hSa_pos hSa_le_Sb
        have heq2 : aN r / Sb - b r / Sb = -((b r - aN r) / Sb) := by ring
        have hnn2 : 0 ≤ (b r - aN r) / Sb := div_nonneg (by linarith [haN_le_b r]) (le_of_lt hSb_pos)
        rw [heq1, abs_of_nonneg hnn1, heq2, abs_neg, abs_of_nonneg hnn2] at htri
        rw [show aN r / Sa - b r / Sb = (aN r / Sa - aN r / Sb) + (aN r / Sb - b r / Sb) by ring,
            heq1, heq2]
        exact htri
      calc ∑ r : Fin (2 * n), |qKern n q N r - gGauss q n r|
          ≤ ∑ r : Fin (2 * n), (aN r * (1 / Sa - 1 / Sb) + (b r - aN r) / Sb) :=
            Finset.sum_le_sum fun r _ => hterm r
        _ = Sa * (1 / Sa - 1 / Sb) + (Sb - Sa) / Sb := by
            have h1 : ∑ r : Fin (2 * n), aN r * (1 / Sa - 1 / Sb) = Sa * (1 / Sa - 1 / Sb) :=
              (Finset.sum_mul Finset.univ aN (1 / Sa - 1 / Sb)).symm
            have h2 : ∑ r : Fin (2 * n), (b r - aN r) / Sb = (Sb - Sa) / Sb := by
              rw [← Finset.sum_div, Finset.sum_sub_distrib]
            rw [Finset.sum_add_distrib, h1, h2]
        _ = 2 * ((Sb - Sa) / Sb) := by field_simp [ne_of_gt hSa_pos, ne_of_gt hSb_pos]; ring
        _ ≤ 2 * (Sb - Sa) := by
            have : (Sb - Sa) / Sb ≤ Sb - Sa :=
              div_le_self (by linarith) (by linarith)
            linarith
    have hSb_sub_Sa : Sb - Sa = ∑ r : Fin (2 * n), (b r - aN r) :=
      (Finset.sum_sub_distrib b aN).symm

    have hsplit : ∑ r : Fin (2 * n), (b r - aN r) =
        (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K), (b r - aN r)) +
        (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r), (b r - aN r)) := by
      have := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun r : Fin (2 * n) => uNat r ≤ K) (f := fun r => b r - aN r)).symm
      rw [this]; congr 2; ext r; simp

    have hcore : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K), (b r - aN r) ≤
        ((2 * K + 1 : ℕ) : ℝ) * ((K : ℝ) * (q ^ 2) ^ (M + 1)) := by
      have hterm : ∀ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K),
          b r - aN r ≤ (K : ℝ) * (q ^ 2) ^ (M + 1) := by
        intro r hr; rw [Finset.mem_filter] at hr
        have huK : uNat r ≤ K := hr.2
        have huN : uNat r ≤ N := by omega
        rw [haN_eval r, if_pos huN]
        have hlo := (qBinom_ratio_bounds hr0 hr1 N (uNat r) huN).1
        have hpow_le : (q ^ 2) ^ (N - uNat r + 1) ≤ (q ^ 2) ^ (M + 1) :=
          pow_le_pow_of_le_one hr0 (le_of_lt hr1) (by omega)
        have hbern := one_sub_pow_ge_one_sub_mul (pow_nonneg hr0 (N - uNat r + 1))
          (pow_le_one₀ hr0 (le_of_lt hr1)) (uNat r)
        have h1sub : 1 - qBinom (q ^ 2) (2 * N) (N + uNat r) / qBinom (q ^ 2) (2 * N) N ≤
            (K : ℝ) * (q ^ 2) ^ (M + 1) := by
          have huKR : (uNat r : ℝ) ≤ (K : ℝ) := by exact_mod_cast huK
          calc 1 - qBinom (q ^ 2) (2 * N) (N + uNat r) / qBinom (q ^ 2) (2 * N) N
              ≤ 1 - (1 - (q ^ 2) ^ (N - uNat r + 1)) ^ uNat r := by linarith
            _ ≤ (uNat r : ℝ) * (q ^ 2) ^ (N - uNat r + 1) := by linarith
            _ ≤ (K : ℝ) * (q ^ 2) ^ (M + 1) :=
                mul_le_mul huKR hpow_le (by positivity) (Nat.cast_nonneg K)
        have hble1 : b r ≤ 1 := pow_le_one₀ (le_of_lt hq0) (le_of_lt hq1)
        have hbnn : 0 ≤ b r := by dsimp only [b]; positivity
        have hdiff_eq : b r - qBinom (q ^ 2) (2 * N) (N + uNat r) / qBinom (q ^ 2) (2 * N) N * b r =
            (1 - qBinom (q ^ 2) (2 * N) (N + uNat r) / qBinom (q ^ 2) (2 * N) N) * b r := by ring
        rw [hdiff_eq]
        calc (1 - qBinom (q ^ 2) (2 * N) (N + uNat r) / qBinom (q ^ 2) (2 * N) N) * b r
            ≤ (K : ℝ) * (q ^ 2) ^ (M + 1) * 1 :=
              mul_le_mul h1sub hble1 hbnn (by positivity)
          _ = (K : ℝ) * (q ^ 2) ^ (M + 1) := mul_one _
      have hcard : (Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K)).card ≤ 2 * K + 1 := by
        have hsub : Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K) ⊆
            (Finset.range (K + 1)).image (fun u => (⟨u % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n))) ∪
            (Finset.range K).image (fun u => (⟨(2 * n - (u + 1)) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n))) := by
          intro r hr; rw [Finset.mem_filter] at hr
          have huK := hr.2; dsimp only [uNat] at huK
          rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
          split_ifs at huK with hle
          · left; refine ⟨r.val, Finset.mem_range.mpr (by omega), Fin.ext (Nat.mod_eq_of_lt r.isLt)⟩
          · right; refine ⟨2 * n - r.val - 1, Finset.mem_range.mpr (by omega), ?_⟩
            apply Fin.ext; dsimp only
            have := r.isLt
            rw [show 2 * n - (2 * n - r.val - 1 + 1) = r.val by omega, Nat.mod_eq_of_lt this]
        calc (Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K)).card
            ≤ ((Finset.range (K + 1)).image _ ∪ (Finset.range K).image _).card := Finset.card_le_card hsub
          _ ≤ ((Finset.range (K + 1)).image _).card + ((Finset.range K).image _).card := Finset.card_union_le _ _
          _ ≤ (Finset.range (K + 1)).card + (Finset.range K).card :=
              Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ = 2 * K + 1 := by simp; omega
      calc ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K), (b r - aN r)
          ≤ ∑ _r ∈ Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K), ((K : ℝ) * (q ^ 2) ^ (M + 1)) :=
            Finset.sum_le_sum hterm
        _ = ((Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K)).card : ℝ) * ((K : ℝ) * (q ^ 2) ^ (M + 1)) := by
            simp
        _ ≤ ((2 * K + 1 : ℕ) : ℝ) * ((K : ℝ) * (q ^ 2) ^ (M + 1)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

    have htail : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r), (b r - aN r) ≤
        2 * q ^ (K ^ 2) / (1 - q) := by
      have h1 : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r), (b r - aN r) ≤
          ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r), b r :=
        Finset.sum_le_sum fun r _ => by linarith [haN_nn r]
      have h2 : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r), b r ≤
          2 * ∑ u ∈ Finset.Icc (K + 1) n, q ^ (u ^ 2) := by
        have hsub : Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r) ⊆
            (Finset.Icc (K + 1) n).image (fun u => (⟨u % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n))) ∪
            (Finset.Icc (K + 1) n).image (fun u => (⟨(2 * n - u) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n))) := by
          intro r hr; rw [Finset.mem_filter] at hr
          have huK := hr.2; dsimp only [uNat] at huK
          rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
          split_ifs at huK with hle
          · left; refine ⟨r.val, Finset.mem_Icc.mpr ⟨by omega, hle⟩, Fin.ext (Nat.mod_eq_of_lt r.isLt)⟩
          · right; refine ⟨2 * n - r.val, Finset.mem_Icc.mpr ⟨by omega, by have := r.isLt; omega⟩, ?_⟩
            apply Fin.ext; dsimp only
            have := r.isLt
            rw [show 2 * n - (2 * n - r.val) = r.val by omega, Nat.mod_eq_of_lt this]
        have hnn : ∀ r : Fin (2 * n), 0 ≤ b r := fun r => by dsimp only [b]; positivity
        have hle_u := Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => hnn r
        have hunion : (∑ r ∈ (Finset.Icc (K + 1) n).image (fun u => (⟨u % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n))) ∪
              (Finset.Icc (K + 1) n).image (fun u => (⟨(2 * n - u) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n))), b r) ≤
            (∑ r ∈ (Finset.Icc (K + 1) n).image (fun u => (⟨u % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n))), b r) +
            (∑ r ∈ (Finset.Icc (K + 1) n).image (fun u => (⟨(2 * n - u) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n))), b r) := by
          have hui := Finset.sum_union_inter (f := b)
            (s₁ := (Finset.Icc (K + 1) n).image (fun u => (⟨u % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n))))
            (s₂ := (Finset.Icc (K + 1) n).image (fun u => (⟨(2 * n - u) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n))))
          have hinter_nn : 0 ≤ ∑ r ∈
              ((Finset.Icc (K + 1) n).image (fun u => (⟨u % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n))) ∩
               (Finset.Icc (K + 1) n).image (fun u => (⟨(2 * n - u) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n)))), b r :=
            Finset.sum_nonneg fun r _ => hnn r
          linarith
        have him1 : (∑ r ∈ (Finset.Icc (K + 1) n).image (fun u => (⟨u % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n))), b r) ≤
            ∑ u ∈ Finset.Icc (K + 1) n, q ^ (u ^ 2) := by
          calc _ ≤ ∑ u ∈ Finset.Icc (K + 1) n, b ⟨u % (2 * n), Nat.mod_lt _ (by omega)⟩ :=
                Finset.sum_image_le_of_nonneg fun u _ => hnn _
            _ = ∑ u ∈ Finset.Icc (K + 1) n, q ^ (u ^ 2) := by
                apply Finset.sum_congr rfl; intro u hu; rw [Finset.mem_Icc] at hu
                simp only [b, uNat, Nat.mod_eq_of_lt (by omega : u < 2 * n), hu.2, ↓reduceIte]
        have him2 : (∑ r ∈ (Finset.Icc (K + 1) n).image (fun u => (⟨(2 * n - u) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n))), b r) ≤
            ∑ u ∈ Finset.Icc (K + 1) n, q ^ (u ^ 2) := by
          calc _ ≤ ∑ u ∈ Finset.Icc (K + 1) n, b ⟨(2 * n - u) % (2 * n), Nat.mod_lt _ (by omega)⟩ :=
                Finset.sum_image_le_of_nonneg fun u _ => hnn _
            _ = ∑ u ∈ Finset.Icc (K + 1) n, q ^ (u ^ 2) := by
                apply Finset.sum_congr rfl; intro u hu; rw [Finset.mem_Icc] at hu
                simp only [b, uNat, Nat.mod_eq_of_lt (by omega : 2 * n - u < 2 * n)]
                split_ifs with hle <;> (congr 2; omega)
        linarith
      have hgeom : ∑ u ∈ Finset.Icc (K + 1) n, q ^ (u ^ 2) ≤ q ^ (K ^ 2) / (1 - q) := by
        have hstep : ∀ u ∈ Finset.Icc (K + 1) n, q ^ (u ^ 2) ≤ q ^ (K ^ 2) * q ^ (u - K - 1) := by
          intro u hu; rw [Finset.mem_Icc] at hu
          rw [← pow_add]
          apply pow_le_pow_of_le_one (le_of_lt hq0) (le_of_lt hq1)
          have hsub : u - K - 1 + K + 1 = u := by omega
          nlinarith
        calc ∑ u ∈ Finset.Icc (K + 1) n, q ^ (u ^ 2)
            ≤ ∑ u ∈ Finset.Icc (K + 1) n, q ^ (K ^ 2) * q ^ (u - K - 1) := Finset.sum_le_sum hstep
          _ = q ^ (K ^ 2) * ∑ j ∈ Finset.range (n - K), q ^ j := by
              rw [← Finset.mul_sum]; congr 1
              apply Finset.sum_nbij' (fun u => u - K - 1) (fun j => K + 1 + j)
              · intro u hu; rw [Finset.mem_Icc] at hu; rw [Finset.mem_range]; omega
              · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
              · intro u hu; rw [Finset.mem_Icc] at hu; omega
              · intro j _; omega
              · intro u _; rfl
          _ ≤ q ^ (K ^ 2) * (1 / (1 - q)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              rw [geom_sum_eq (ne_of_lt hq1)]
              have h1q : 0 < 1 - q := by linarith
              have hq1' : q - 1 ≠ 0 := by linarith
              rw [show (q ^ (n - K) - 1) / (q - 1) = (1 - q ^ (n - K)) / (1 - q) by field_simp [ne_of_gt h1q, hq1']; ring]
              apply div_le_div_of_nonneg_right _ (le_of_lt h1q)
              linarith [pow_nonneg (le_of_lt hq0) (n - K)]
          _ = q ^ (K ^ 2) / (1 - q) := by ring
      have hmul2 : 2 * (q ^ (K ^ 2) / (1 - q)) = 2 * q ^ (K ^ 2) / (1 - q) := by ring
      linarith
    have hc2 : 2 * (((2 * K + 1 : ℕ) : ℝ) * ((K : ℝ) * (q ^ 2) ^ (M + 1))) =
        2 * ((2 * K + 1 : ℕ) : ℝ) * (K : ℝ) * (q ^ 2) ^ (M + 1) := by ring
    have ht2 : 2 * (2 * q ^ (K ^ 2) / (1 - q)) = 4 * q ^ (K ^ 2) / (1 - q) := by ring
    linarith
  ·
    intro g_real x hx
    have hSprod_pos : 0 < ∑ s : Fin (2 * n), qProd n q N s := by
      have : ∑ s : Fin (2 * n), qProd n q N s = qBinom (q ^ 2) (2 * N) N * Sa := by
        dsimp only [Sa, aN]; rw [← Finset.sum_div]; field_simp [ne_of_gt hqB_pos]
      rw [this]; exact mul_pos hqB_pos hSa_pos
    let hKern : Fin (2 * n) → ℝ := fun r => (∑ s : Fin (2 * n), qProd n q N s) * qInv n q N r
    have hinv_k : cycConv hKern (qKern n q N) = cycDelta (2 * n) := by
      have hq_eq : qKern n q N = fun r => (∑ s : Fin (2 * n), qProd n q N s)⁻¹ * qProd n q N r := by
        funext r; dsimp only [qKern]; rw [div_eq_inv_mul]
      dsimp only [hKern]
      rw [hq_eq, cycConv_smul_left, cycConv_comm, cycConv_smul_left, cycConv_comm]
      funext r
      have h1 : (∑ s : Fin (2 * n), qProd n q N s) * ((∑ s : Fin (2 * n), qProd n q N s)⁻¹ *
          cycConv (qInv n q N) (qProd n q N) r) = cycConv (qInv n q N) (qProd n q N) r := by
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hSprod_pos), one_mul]
      rw [h1, qInv_mul_qProd hn0 hq0 hq1 N]
    have halt_k : AltSign hKern := AltSign_smul (le_of_lt hSprod_pos) (altSign_qInv hn0 hq0 hq1 N)
    have hpar_k : 0 < ∑ r : Fin (2 * n), (-1 : ℝ) ^ r.val * qKern n q N r := by
      dsimp only [qKern]
      have : (∑ r : Fin (2 * n), (-1 : ℝ) ^ r.val * (qProd n q N r / ∑ s : Fin (2 * n), qProd n q N s)) =
          (∑ r : Fin (2 * n), (-1 : ℝ) ^ r.val * qProd n q N r) / ∑ s : Fin (2 * n), qProd n q N s := by
        rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro r _; ring
      rw [this]; exact div_pos (sum_alt_qProd_pos hn0 hq0 hq1 N) hSprod_pos
    exact l1_transfer_bound hn0 g_real (qKern n q N) hKern hinv_k halt_k hpar_k x hx

private lemma KshiftMod_eq_Kshift_uNat {n : ℕ} (r : Fin (2 * n)) :
    KshiftMod n r = Kshift n ((if r.val ≤ n then r.val else 2 * n - r.val : ℕ) : ℤ) := by
  dsimp only [KshiftMod]
  split_ifs with hle
  · rfl
  · have : (r.val : ℤ) - (2 * n : ℤ) = -((2 * n - r.val : ℕ) : ℤ) := by omega
    rw [this, Kshift_neg]

private lemma gKern_even {n m : ℕ} (hn : 0 < n) (r : Fin (2 * n)) :
    gKern n m ⟨(2 * n - r.val) % (2 * n), Nat.mod_lt _ (by omega)⟩ = gKern n m r := by
  dsimp only [gKern]; congr 2; congr 1
  rw [KshiftMod_eq_Kshift_uNat, KshiftMod_eq_Kshift_uNat]
  congr 1; congr 1
  have hr := r.isLt
  by_cases hr0 : r.val = 0
  · simp [hr0]
  · simp only [Nat.mod_eq_of_lt (by omega : 2 * n - r.val < 2 * n)]
    split_ifs <;> omega

private lemma norm_comp_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ) :
    ‖fun a => f (e a)‖ = ‖f‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg f)]
    intro a; exact norm_le_pi_norm f (e a)
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg (fun a => f (e a)))]
    intro b
    have h := norm_le_pi_norm (fun a => f (e a)) (e.symm b)
    simpa using h

private lemma sum_neg_one_pow_fin_even (n : ℕ) :
    ∑ t : Fin (2 * n), (-1 : ℝ) ^ t.val = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (-1 : ℝ) ^ k)]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    rw [pow_succ]; ring

private lemma norm_neg_one_pow_fin {n : ℕ} (hn : 0 < n) :
    ‖fun t : Fin (2 * n) => (-1 : ℝ) ^ t.val‖ = 1 := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro t; rw [Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow]
  · have h := norm_le_pi_norm (fun t : Fin (2 * n) => (-1 : ℝ) ^ t.val) ⟨0, by omega⟩
    simpa using h

private lemma norm_cycConv_ge_two_peak_sub_one {n m : ℕ} (hn : 0 < n)
    (x : Fin (2 * n) → ℝ) (hx : ‖x‖ = 1) :
    2 * gKern n m ⟨0, by omega⟩ - 1 ≤ ‖cycConv (gKern n m) x‖ := by
  have hne : (Finset.univ : Finset (Fin (2 * n))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨j0, _, hj0_max⟩ := Finset.exists_max_image Finset.univ (fun j : Fin (2 * n) => |x j|) hne
  have hj0_eq : |x j0| = 1 := by
    apply le_antisymm
    · have h := norm_le_pi_norm x j0; rw [Real.norm_eq_abs, hx] at h; exact h
    · rw [← hx, pi_norm_le_iff_of_nonneg (abs_nonneg _)]
      intro j; rw [Real.norm_eq_abs]; exact hj0_max j (Finset.mem_univ j)
  have hle_norm : |cycConv (gKern n m) x j0| ≤ ‖cycConv (gKern n m) x‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (cycConv (gKern n m) x) j0
  let z0 : Fin (2 * n) := ⟨0, by omega⟩
  have hsplit : cycConv (gKern n m) x j0 =
      gKern n m z0 * x j0 +
        ∑ s ∈ Finset.univ.erase z0,
          gKern n m s * x ⟨(j0.val + 2 * n - s.val) % (2 * n), Nat.mod_lt _ (by omega)⟩ := by
    dsimp only [cycConv]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
    congr 3; apply Fin.ext; dsimp only [z0]
    rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt j0.isLt]
  have hrest_bd : |∑ s ∈ Finset.univ.erase z0,
        gKern n m s * x ⟨(j0.val + 2 * n - s.val) % (2 * n), Nat.mod_lt _ (by omega)⟩| ≤
      1 - gKern n m z0 := by
    calc |∑ s ∈ Finset.univ.erase z0,
            gKern n m s * x ⟨(j0.val + 2 * n - s.val) % (2 * n), Nat.mod_lt _ (by omega)⟩|
        ≤ ∑ s ∈ Finset.univ.erase z0,
            |gKern n m s * x ⟨(j0.val + 2 * n - s.val) % (2 * n), Nat.mod_lt _ (by omega)⟩| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s ∈ Finset.univ.erase z0, gKern n m s := by
          apply Finset.sum_le_sum; intro s _
          rw [abs_mul, abs_of_nonneg (gKern_nonneg n m s)]
          have hxj : |x ⟨(j0.val + 2 * n - s.val) % (2 * n), Nat.mod_lt _ (by omega)⟩| ≤ 1 := by
            have := norm_le_pi_norm x ⟨(j0.val + 2 * n - s.val) % (2 * n), Nat.mod_lt _ (by omega)⟩
            rw [Real.norm_eq_abs, hx] at this; exact this
          nlinarith [gKern_nonneg n m s]
      _ = 1 - gKern n m z0 := by
          have h1 := gKern_sum_one (m := m) hn
          have h2 := Finset.add_sum_erase Finset.univ (fun s => gKern n m s) (Finset.mem_univ z0)
          linarith
  have hmain_abs : |gKern n m z0 * x j0| = gKern n m z0 := by
    rw [abs_mul, abs_of_nonneg (gKern_nonneg n m z0), hj0_eq, mul_one]
  have htri : |gKern n m z0 * x j0| -
      |∑ s ∈ Finset.univ.erase z0,
        gKern n m s * x ⟨(j0.val + 2 * n - s.val) % (2 * n), Nat.mod_lt _ (by omega)⟩| ≤
      |cycConv (gKern n m) x j0| := by
    rw [hsplit]
    have := abs_add_le (gKern n m z0 * x j0 +
      ∑ s ∈ Finset.univ.erase z0,
        gKern n m s * x ⟨(j0.val + 2 * n - s.val) % (2 * n), Nat.mod_lt _ (by omega)⟩)
      (-(∑ s ∈ Finset.univ.erase z0,
        gKern n m s * x ⟨(j0.val + 2 * n - s.val) % (2 * n), Nat.mod_lt _ (by omega)⟩))
    rw [add_neg_cancel_right, abs_neg] at this
    linarith
  linarith

private lemma normalized_l1_le {n : ℕ} (hn : 0 < n) (a b : Fin (2 * n) → ℝ)
    (ha_nn : ∀ r, 0 ≤ a r) (hb_nn : ∀ r, 0 ≤ b r)
    (ha0 : a ⟨0, by omega⟩ = 1) (hb0 : b ⟨0, by omega⟩ = 1) :
    ∑ r : Fin (2 * n), |a r / (∑ s : Fin (2 * n), a s) - b r / (∑ s : Fin (2 * n), b s)| ≤
      2 * ∑ r : Fin (2 * n), |a r - b r| := by
  set Sa : ℝ := ∑ s : Fin (2 * n), a s
  set Sb : ℝ := ∑ s : Fin (2 * n), b s
  have hSa1 : 1 ≤ Sa := by
    have := Finset.single_le_sum (f := a) (fun r _ => ha_nn r) (Finset.mem_univ (⟨0, by omega⟩ : Fin (2 * n)))
    linarith
  have hSb1 : 1 ≤ Sb := by
    have := Finset.single_le_sum (f := b) (fun r _ => hb_nn r) (Finset.mem_univ (⟨0, by omega⟩ : Fin (2 * n)))
    linarith
  have hSa_pos : 0 < Sa := by linarith
  have hSb_pos : 0 < Sb := by linarith
  have hterm : ∀ r : Fin (2 * n),
      |a r / Sa - b r / Sb| ≤ a r * |Sb - Sa| / (Sa * Sb) + |a r - b r| / Sb := by
    intro r
    have hsplit : a r / Sa - b r / Sb = a r * (Sb - Sa) / (Sa * Sb) + (a r - b r) / Sb := by
      field_simp [ne_of_gt hSa_pos, ne_of_gt hSb_pos]; ring
    rw [hsplit]
    calc |a r * (Sb - Sa) / (Sa * Sb) + (a r - b r) / Sb|
        ≤ |a r * (Sb - Sa) / (Sa * Sb)| + |(a r - b r) / Sb| := abs_add_le _ _
      _ = a r * |Sb - Sa| / (Sa * Sb) + |a r - b r| / Sb := by
          rw [abs_div, abs_mul, abs_of_nonneg (ha_nn r), abs_of_pos (mul_pos hSa_pos hSb_pos),
              abs_div, abs_of_pos hSb_pos]
  have hdiff_le : |Sb - Sa| ≤ ∑ r : Fin (2 * n), |a r - b r| := by
    have heq : Sb - Sa = -(∑ r : Fin (2 * n), (a r - b r)) := by
      dsimp only [Sa, Sb]; rw [Finset.sum_sub_distrib]; ring
    rw [heq, abs_neg]
    exact Finset.abs_sum_le_sum_abs _ _
  calc ∑ r : Fin (2 * n), |a r / Sa - b r / Sb|
      ≤ ∑ r : Fin (2 * n), (a r * |Sb - Sa| / (Sa * Sb) + |a r - b r| / Sb) :=
        Finset.sum_le_sum fun r _ => hterm r
    _ = (∑ r : Fin (2 * n), a r) * (|Sb - Sa| / (Sa * Sb)) +
          (∑ r : Fin (2 * n), |a r - b r|) / Sb := by
        have h1 : ∑ r : Fin (2 * n), a r * |Sb - Sa| / (Sa * Sb) =
            (∑ r : Fin (2 * n), a r) * (|Sb - Sa| / (Sa * Sb)) := by
          rw [Finset.sum_mul Finset.univ a (|Sb - Sa| / (Sa * Sb))]
          apply Finset.sum_congr rfl; intro r _; ring
        have h2 : ∑ r : Fin (2 * n), |a r - b r| / Sb = (∑ r : Fin (2 * n), |a r - b r|) / Sb :=
          (Finset.sum_div Finset.univ (fun r => |a r - b r|) Sb).symm
        rw [Finset.sum_add_distrib, h1, h2]
    _ = |Sb - Sa| / Sb + (∑ r : Fin (2 * n), |a r - b r|) / Sb := by
        congr 1; change Sa * (|Sb - Sa| / (Sa * Sb)) = |Sb - Sa| / Sb
        field_simp [ne_of_gt hSa_pos, ne_of_gt hSb_pos]
    _ ≤ (∑ r : Fin (2 * n), |a r - b r|) / Sb + (∑ r : Fin (2 * n), |a r - b r|) / Sb := by
        have := div_le_div_of_nonneg_right hdiff_le (le_of_lt hSb_pos)
        linarith
    _ = 2 * ((∑ r : Fin (2 * n), |a r - b r|) / Sb) := by ring
    _ ≤ 2 * ∑ r : Fin (2 * n), |a r - b r| := by
        have hnn : 0 ≤ ∑ r : Fin (2 * n), |a r - b r| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        have := div_le_self hnn hSb1
        linarith

private lemma pow_sub_pow_abs_le {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∀ m : ℕ, |x ^ m - y ^ m| ≤ (m : ℝ) * |x - y| := by
  intro m; induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    have hsplit : x ^ k * x - y ^ k * y = x ^ k * (x - y) + (x ^ k - y ^ k) * y := by ring
    rw [hsplit]
    have h1 : |x ^ k * (x - y)| ≤ |x - y| := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hx0 k)]
      have hxk : x ^ k ≤ 1 := pow_le_one₀ hx0 hx1
      nlinarith [abs_nonneg (x - y)]
    have h2 : |(x ^ k - y ^ k) * y| ≤ (k : ℝ) * |x - y| := by
      rw [abs_mul, abs_of_nonneg hy0]
      nlinarith [abs_nonneg (x ^ k - y ^ k)]
    have htri := abs_add_le (x ^ k * (x - y)) ((x ^ k - y ^ k) * y)
    push_cast; linarith

private lemma exp_sub_exp_abs_le {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    |Real.exp a - Real.exp b| ≤ |a - b| := by
  rcases le_total a b with hab | hba
  · have hle : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), neg_sub, neg_sub]
    have hfac : Real.exp b - Real.exp a = Real.exp b * (1 - Real.exp (a - b)) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    have hb1 : Real.exp b ≤ 1 := Real.exp_le_one_iff.mpr hb
    have h1e : 1 - Real.exp (a - b) ≤ b - a := by linarith [Real.add_one_le_exp (a - b)]
    have h1e_nn : 0 ≤ 1 - Real.exp (a - b) := by
      linarith [Real.exp_le_one_iff.mpr (show a - b ≤ 0 by linarith)]
    rw [hfac]; nlinarith [Real.exp_pos b]
  · have hle : Real.exp b ≤ Real.exp a := Real.exp_le_exp.mpr hba
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    have hfac : Real.exp a - Real.exp b = Real.exp a * (1 - Real.exp (b - a)) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    have ha1 : Real.exp a ≤ 1 := Real.exp_le_one_iff.mpr ha
    have h1e : 1 - Real.exp (b - a) ≤ a - b := by linarith [Real.add_one_le_exp (b - a)]
    have h1e_nn : 0 ≤ 1 - Real.exp (b - a) := by
      linarith [Real.exp_le_one_iff.mpr (show b - a ≤ 0 by linarith)]
    rw [hfac]; nlinarith [Real.exp_pos a]

private lemma gKern_eq_ratio_div {n m : ℕ} (hn : 0 < n) (r : Fin (2 * n)) :
    gKern n m r = ((KshiftMod n r : ℝ) / (Kshift n 0 : ℝ)) ^ m /
      ∑ s : Fin (2 * n), ((KshiftMod n s : ℝ) / (Kshift n 0 : ℝ)) ^ m := by
  have hK0 : (0 : ℝ) < (Kshift n 0 : ℝ) := by exact_mod_cast Kshift_zero_pos hn
  have hK0m : ((Kshift n 0 : ℝ) ^ m) ≠ 0 := ne_of_gt (pow_pos hK0 m)
  dsimp only [gKern]
  simp_rw [div_pow]
  rw [← Finset.sum_div, div_div_div_cancel_right₀ hK0m]

private lemma gKern_peak_tendsto_zero {ns ms : ℕ → ℕ}
    (hn_pos : ∀ j, 0 < ns j)
    (hn_inf : Filter.Tendsto (fun j => (ns j : ℝ)) Filter.atTop Filter.atTop)
    (hratio : Filter.Tendsto (fun j => (ms j : ℝ) / (ns j : ℝ)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun j => gKern (ns j) (ms j) ⟨0, by have := hn_pos j; omega⟩)
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK_gt⟩ := exists_nat_gt (2 / ε)
  have hK1 : 1 ≤ K := by
    by_contra h0
    have hK0 : K = 0 := by omega
    subst hK0; simp at hK_gt; linarith [div_pos (by norm_num : (0 : ℝ) < 2) hε]
  have hK_eps : 2 / (K : ℝ) < ε := by
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    rw [div_lt_iff₀ hKpos]
    have := (div_lt_iff₀ hε).mp hK_gt
    linarith
  have hCpos : (0 : ℝ) < 6 * (K : ℝ) ^ 2 + 1 := by positivity
  obtain ⟨J1, hJ1⟩ := Filter.tendsto_atTop_atTop.mp hn_inf (max 10000000 (max (K : ℝ) (12 * (K : ℝ) ^ 2 + 2)))
  obtain ⟨J2, hJ2⟩ := (Metric.tendsto_atTop.mp hratio) (1 / (2 * (6 * (K : ℝ) ^ 2 + 1))) (by positivity)
  refine ⟨max J1 J2, fun j hj => ?_⟩
  set n := ns j
  set m := ms j
  have hn0 : 0 < n := hn_pos j
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  have hn_big : max 10000000 (max (K : ℝ) (12 * (K : ℝ) ^ 2 + 2)) ≤ (n : ℝ) := hJ1 j (le_trans (le_max_left _ _) hj)
  have hn10M : 10000000 ≤ n := by exact_mod_cast le_trans (le_max_left _ _) hn_big
  have hKn : K ≤ n := by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_big
  have hC_le_n : 12 * (K : ℝ) ^ 2 + 2 ≤ (n : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_big
  have hmn : (m : ℝ) / (n : ℝ) < 1 / (2 * (6 * (K : ℝ) ^ 2 + 1)) := by
    have h := hJ2 j (le_trans (le_max_right _ _) hj)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h; exact h
  have hterm_ge : ∀ u : ℕ, u < K →
      (1 / 2 : ℝ) ≤ ((Kshift n u : ℝ) / (Kshift n 0 : ℝ)) ^ m := by
    intro u hu
    have huR : (u : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_of_lt hu
    have hbd := Kshift_ratio_bound n (by omega) (u : ℤ)
    have hlo := (abs_le.mp hbd).1
    simp only [Int.cast_natCast] at hlo
    have hexp : 1 - 9 * (u : ℝ) ^ 2 / (2 * (n : ℝ)) ≤ Real.exp (-9 * (u : ℝ) ^ 2 / (2 * (n : ℝ))) := by
      have := Real.add_one_le_exp (-9 * (u : ℝ) ^ 2 / (2 * (n : ℝ)))
      linarith [show -9 * (u : ℝ) ^ 2 / (2 * (n : ℝ)) = -(9 * (u : ℝ) ^ 2 / (2 * (n : ℝ))) by ring]
    have herr1 : 3600 * (u : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 / (n : ℝ) := by
      have hn3600 : (3600 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3600 ≤ n)
      have husq : (u : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := by nlinarith
      have h1 : 3600 * (u : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 * (n : ℝ) := by nlinarith
      rw [div_le_div_iff₀ (by positivity) hnR]
      have h2 : (K : ℝ) ^ 2 * (n : ℝ) ^ 2 = ((K : ℝ) ^ 2 * (n : ℝ)) * (n : ℝ) := by ring
      nlinarith
    have herr2 : 3456 * (9 / 10 : ℝ) ^ n ≤ 1 / (n : ℝ) := by
      have hbinom := pow_ten_ninths_ge n
      have hquad : (n : ℝ) * ((n : ℝ) - 1) / 162 ≤ (10 / 9 : ℝ) ^ n := by
        have : (0 : ℝ) ≤ (n : ℝ) / 9 := by positivity
        linarith
      have h109 : (10 / 9 : ℝ) ^ n * (9 / 10 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
      have hpos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
        linarith
      have hmul : (n : ℝ) * (9 / 10 : ℝ) ^ n ≤ 162 / ((n : ℝ) - 1) := by
        rw [le_div_iff₀ hpos]
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 9 / 10) n]
      have h1 : 162 / ((n : ℝ) - 1) ≤ 162 / 9999999 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by
          have : (10000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10M
          linarith)
      rw [le_div_iff₀ hnR]
      have h2 : 3456 * (9 / 10 : ℝ) ^ n * (n : ℝ) = 3456 * ((n : ℝ) * (9 / 10 : ℝ) ^ n) := by ring
      linarith
    have husq_le : 9 * (u : ℝ) ^ 2 / (2 * (n : ℝ)) ≤ 5 * (K : ℝ) ^ 2 / (n : ℝ) := by
      have husq : (u : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := by nlinarith
      rw [div_le_div_iff₀ (by positivity) hnR]; nlinarith
    set δ : ℝ := (6 * (K : ℝ) ^ 2 + 1) / (n : ℝ)
    have hδ0 : 0 ≤ δ := by positivity
    have hδ1 : δ ≤ 1 := by dsimp only [δ]; rw [div_le_one hnR]; linarith
    have h1_sub : 1 - δ ≤ (Kshift n u : ℝ) / (Kshift n 0 : ℝ) := by
      have hsum_eq : 5 * (K : ℝ) ^ 2 / (n : ℝ) + (K : ℝ) ^ 2 / (n : ℝ) + 1 / (n : ℝ) = δ := by
        dsimp only [δ]; ring
      linarith
    have hbern := one_sub_pow_ge_one_sub_mul hδ0 hδ1 m
    have hpow_le : (1 - δ) ^ m ≤ ((Kshift n u : ℝ) / (Kshift n 0 : ℝ)) ^ m :=
      pow_le_pow_left₀ (by linarith) h1_sub m
    have hmδ : (m : ℝ) * δ ≤ 1 / 2 := by
      have : (m : ℝ) * δ = (6 * (K : ℝ) ^ 2 + 1) * ((m : ℝ) / (n : ℝ)) := by dsimp only [δ]; ring
      rw [this]
      have h1 := mul_lt_mul_of_pos_left hmn hCpos
      have h2 : (6 * (K : ℝ) ^ 2 + 1) * (1 / (2 * (6 * (K : ℝ) ^ 2 + 1))) = 1 / 2 := by
        field_simp [ne_of_gt hCpos]
      linarith
    linarith
  have hS_ge : (K : ℝ) / 2 ≤ ∑ r : Fin (2 * n), ((KshiftMod n r : ℝ) / (Kshift n 0 : ℝ)) ^ m := by
    let f : ℕ → Fin (2 * n) := fun u => ⟨u % (2 * n), Nat.mod_lt _ (by omega)⟩
    have hinj : Set.InjOn f (Finset.range K : Set ℕ) := by
      intro u1 hu1 u2 hu2 heq
      rw [Finset.mem_coe, Finset.mem_range] at hu1 hu2
      have hval := congrArg Fin.val heq
      dsimp only [f] at hval
      rw [Nat.mod_eq_of_lt (by omega : u1 < 2 * n), Nat.mod_eq_of_lt (by omega : u2 < 2 * n)] at hval
      exact hval
    calc (K : ℝ) / 2 = ∑ _u ∈ Finset.range K, (1 / 2 : ℝ) := by simp; ring
      _ ≤ ∑ u ∈ Finset.range K, ((Kshift n u : ℝ) / (Kshift n 0 : ℝ)) ^ m :=
          Finset.sum_le_sum fun u hu => hterm_ge u (Finset.mem_range.mp hu)
      _ = ∑ u ∈ Finset.range K, ((KshiftMod n (f u) : ℝ) / (Kshift n 0 : ℝ)) ^ m := by
          apply Finset.sum_congr rfl; intro u hu; rw [Finset.mem_range] at hu
          rw [KshiftMod_eq_Kshift_uNat]
          dsimp only [f]
          simp only [Nat.mod_eq_of_lt (by omega : u < 2 * n), show u ≤ n by omega, ↓reduceIte]
      _ = ∑ r ∈ (Finset.range K).image f, ((KshiftMod n r : ℝ) / (Kshift n 0 : ℝ)) ^ m :=
          (Finset.sum_image (f := fun r => ((KshiftMod n r : ℝ) / (Kshift n 0 : ℝ)) ^ m) hinj).symm
      _ ≤ ∑ r : Fin (2 * n), ((KshiftMod n r : ℝ) / (Kshift n 0 : ℝ)) ^ m :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (gKern_nonneg n m _)]
  rw [gKern_eq_ratio_div hn0]
  have hK0ne : (Kshift n 0 : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast Kshift_zero_pos hn0)
  have hnum1 : ((KshiftMod n ⟨0, by omega⟩ : ℝ) / (Kshift n 0 : ℝ)) ^ m = 1 := by
    have : KshiftMod n ⟨0, by omega⟩ = Kshift n 0 := by simp [KshiftMod]
    rw [this, div_self hK0ne, one_pow]
  rw [hnum1]
  have hKpos : (0 : ℝ) < (K : ℝ) / 2 := by
    have : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    linarith
  have hdiv : 1 / (∑ s : Fin (2 * n), ((KshiftMod n s : ℝ) / (Kshift n 0 : ℝ)) ^ m) ≤ 1 / ((K : ℝ) / 2) :=
    div_le_div_of_nonneg_left (by norm_num) hKpos hS_ge
  have : 1 / ((K : ℝ) / 2) = 2 / (K : ℝ) := by ring
  linarith

private lemma geom_tail_sum_le {n : ℕ} (hn : 0 < n) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (K : ℕ) (hKn : K ≤ n) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) =>
        K < (if r.val ≤ n then r.val else 2 * n - r.val)),
        ρ ^ ((if r.val ≤ n then r.val else 2 * n - r.val) ^ 2) ≤
      2 * ρ ^ ((K + 1) ^ 2) / (1 - ρ) := by
  let uNat : Fin (2 * n) → ℕ := fun r => if r.val ≤ n then r.val else 2 * n - r.val
  let b : Fin (2 * n) → ℝ := fun r => ρ ^ (uNat r ^ 2)
  change ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r), b r ≤ _
  have hsub : Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r) ⊆
      (Finset.Icc (K + 1) n).image (fun u => (⟨u % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n))) ∪
      (Finset.Icc (K + 1) n).image (fun u => (⟨(2 * n - u) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n))) := by
    intro r hr; rw [Finset.mem_filter] at hr
    have huK := hr.2; dsimp only [uNat] at huK
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    split_ifs at huK with hle
    · left; refine ⟨r.val, Finset.mem_Icc.mpr ⟨by omega, hle⟩, Fin.ext (Nat.mod_eq_of_lt r.isLt)⟩
    · right; refine ⟨2 * n - r.val, Finset.mem_Icc.mpr ⟨by omega, by have := r.isLt; omega⟩, ?_⟩
      apply Fin.ext; dsimp only
      have := r.isLt
      rw [show 2 * n - (2 * n - r.val) = r.val by omega, Nat.mod_eq_of_lt this]
  have hnn : ∀ r : Fin (2 * n), 0 ≤ b r := fun r => by dsimp only [b]; positivity
  have hle_u := Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => hnn r
  have hui := Finset.sum_union_inter (f := b)
    (s₁ := (Finset.Icc (K + 1) n).image (fun u => (⟨u % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n))))
    (s₂ := (Finset.Icc (K + 1) n).image (fun u => (⟨(2 * n - u) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n))))
  have hinter_nn : 0 ≤ ∑ r ∈
      ((Finset.Icc (K + 1) n).image (fun u => (⟨u % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n))) ∩
       (Finset.Icc (K + 1) n).image (fun u => (⟨(2 * n - u) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n)))), b r :=
    Finset.sum_nonneg fun r _ => hnn r
  have him1 : (∑ r ∈ (Finset.Icc (K + 1) n).image (fun u => (⟨u % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n))), b r) ≤
      ∑ u ∈ Finset.Icc (K + 1) n, ρ ^ (u ^ 2) := by
    calc _ ≤ ∑ u ∈ Finset.Icc (K + 1) n, b ⟨u % (2 * n), Nat.mod_lt _ (by omega)⟩ :=
          Finset.sum_image_le_of_nonneg fun u _ => hnn _
      _ = ∑ u ∈ Finset.Icc (K + 1) n, ρ ^ (u ^ 2) := by
          apply Finset.sum_congr rfl; intro u hu; rw [Finset.mem_Icc] at hu
          simp only [b, uNat, Nat.mod_eq_of_lt (by omega : u < 2 * n), hu.2, ↓reduceIte]
  have him2 : (∑ r ∈ (Finset.Icc (K + 1) n).image (fun u => (⟨(2 * n - u) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n))), b r) ≤
      ∑ u ∈ Finset.Icc (K + 1) n, ρ ^ (u ^ 2) := by
    calc _ ≤ ∑ u ∈ Finset.Icc (K + 1) n, b ⟨(2 * n - u) % (2 * n), Nat.mod_lt _ (by omega)⟩ :=
          Finset.sum_image_le_of_nonneg fun u _ => hnn _
      _ = ∑ u ∈ Finset.Icc (K + 1) n, ρ ^ (u ^ 2) := by
          apply Finset.sum_congr rfl; intro u hu; rw [Finset.mem_Icc] at hu
          simp only [b, uNat, Nat.mod_eq_of_lt (by omega : 2 * n - u < 2 * n)]
          split_ifs with hle <;> (congr 2; omega)
  have hgeom : ∑ u ∈ Finset.Icc (K + 1) n, ρ ^ (u ^ 2) ≤ ρ ^ ((K + 1) ^ 2) / (1 - ρ) := by
    have hstep : ∀ u ∈ Finset.Icc (K + 1) n, ρ ^ (u ^ 2) ≤ ρ ^ ((K + 1) ^ 2) * ρ ^ (u - (K + 1)) := by
      intro u hu; rw [Finset.mem_Icc] at hu
      rw [← pow_add]
      apply pow_le_pow_of_le_one (le_of_lt hρ0) (le_of_lt hρ1)
      have hsub : u - (K + 1) + (K + 1) = u := by omega
      nlinarith
    calc ∑ u ∈ Finset.Icc (K + 1) n, ρ ^ (u ^ 2)
        ≤ ∑ u ∈ Finset.Icc (K + 1) n, ρ ^ ((K + 1) ^ 2) * ρ ^ (u - (K + 1)) := Finset.sum_le_sum hstep
      _ = ρ ^ ((K + 1) ^ 2) * ∑ j ∈ Finset.range (n - K), ρ ^ j := by
          rw [← Finset.mul_sum]; congr 1
          apply Finset.sum_nbij' (fun u => u - (K + 1)) (fun j => K + 1 + j)
          · intro u hu; rw [Finset.mem_Icc] at hu; rw [Finset.mem_range]; omega
          · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
          · intro u hu; rw [Finset.mem_Icc] at hu; omega
          · intro j _; omega
          · intro u _; rfl
      _ ≤ ρ ^ ((K + 1) ^ 2) * (1 / (1 - ρ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [geom_sum_eq (ne_of_lt hρ1)]
          have h1ρ : 0 < 1 - ρ := by linarith
          have hρ1' : ρ - 1 ≠ 0 := by linarith
          rw [show (ρ ^ (n - K) - 1) / (ρ - 1) = (1 - ρ ^ (n - K)) / (1 - ρ) by
            field_simp [ne_of_gt h1ρ, hρ1']; ring]
          apply div_le_div_of_nonneg_right _ (le_of_lt h1ρ)
          linarith [pow_nonneg (le_of_lt hρ0) (n - K)]
      _ = ρ ^ ((K + 1) ^ 2) / (1 - ρ) := by ring
  have hmul2 : 2 * (ρ ^ ((K + 1) ^ 2) / (1 - ρ)) = 2 * ρ ^ ((K + 1) ^ 2) / (1 - ρ) := by ring
  linarith

private lemma tail_far_exp_le {n m : ℕ} (hn : 4 ≤ n)
    (hKexp : ∀ u : ℕ, u ≤ Nat.sqrt n →
      (Kshift n u : ℝ) / (Kshift n 0 : ℝ) ≤ Real.exp (-((u : ℝ) ^ 2) / (2 * (n : ℝ))))
    {u : ℕ} (hu : Nat.sqrt n < u) :
    ((Kshift n u : ℝ) / (Kshift n 0 : ℝ)) ^ m ≤ Real.exp (-(m : ℝ) / 8) := by
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  have hK0 : (0 : ℝ) < (Kshift n 0 : ℝ) := by exact_mod_cast Kshift_zero_pos hn0
  have hsq_pos : 1 ≤ Nat.sqrt n := by
    have : 1 * 1 ≤ n := by omega
    exact Nat.le_sqrt.mpr this
  have hsq_ge : (n : ℝ) ≤ 4 * (Nat.sqrt n : ℝ) ^ 2 := by
    have h1 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have h2 : (Nat.sqrt n + 1) ≤ 2 * Nat.sqrt n := by omega
    have h3 : n ≤ (2 * Nat.sqrt n) * (2 * Nat.sqrt n) := le_trans (le_of_lt h1) (Nat.mul_le_mul h2 h2)
    have h4 : (n : ℝ) ≤ ((2 * Nat.sqrt n) * (2 * Nat.sqrt n) : ℕ) := by exact_mod_cast h3
    push_cast at h4; nlinarith
  have hanti : (Kshift n u : ℝ) / (Kshift n 0 : ℝ) ≤
      (Kshift n (Nat.sqrt n) : ℝ) / (Kshift n 0 : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Kshift_antitone_le n (le_of_lt hu)) (le_of_lt hK0)
  have h1 := le_trans hanti (hKexp (Nat.sqrt n) le_rfl)
  have h2 : Real.exp (-((Nat.sqrt n : ℝ) ^ 2) / (2 * (n : ℝ))) ≤ Real.exp (-(1 / 8 : ℝ)) := by
    apply Real.exp_le_exp.mpr
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
    linarith
  have h3 := le_trans h1 h2
  calc ((Kshift n u : ℝ) / (Kshift n 0 : ℝ)) ^ m
      ≤ (Real.exp (-(1 / 8 : ℝ))) ^ m := pow_le_pow_left₀ (by positivity) h3 m
    _ = Real.exp (-(m : ℝ) / 8) := by rw [← Real.exp_nat_mul]; congr 1; ring

private lemma n_mul_exp_neg_le {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 0 < n) :
    2 * (n : ℝ) * Real.exp (-α * (n : ℝ)) ≤ 4 / (α ^ 2 * (n : ℝ)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hx : 0 ≤ α * (n : ℝ) := by positivity
  have hsum := Real.sum_le_exp_of_nonneg hx 3
  simp [Finset.sum_range_succ, Nat.factorial] at hsum
  have hsq : (α * (n : ℝ)) ^ 2 / 2 ≤ Real.exp (α * (n : ℝ)) := by nlinarith
  rw [show -α * (n : ℝ) = -(α * (n : ℝ)) by ring, Real.exp_neg, ← div_eq_mul_inv]
  rw [div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  have : 2 * (n : ℝ) * (α ^ 2 * (n : ℝ)) = 4 * ((α * (n : ℝ)) ^ 2 / 2) := by ring
  linarith

private lemma gKern_peak_tendsto_one {ns ms : ℕ → ℕ}
    (hn_pos : ∀ j, 0 < ns j)
    (hn_inf : Filter.Tendsto (fun j => (ns j : ℝ)) Filter.atTop Filter.atTop)
    (hratio : Filter.Tendsto (fun j => (ms j : ℝ) / (ns j : ℝ)) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun j => 1 - gKern (ns j) (ms j) ⟨0, by have := hn_pos j; omega⟩)
      Filter.atTop (nhds 0) := by
  obtain ⟨N0, hN0⟩ := Kshift_ratio_le_exp
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨J1, hJ1⟩ := Filter.tendsto_atTop_atTop.mp hn_inf (max (max N0 4 : ℝ) (4 / ε + 1))
  obtain ⟨J2, hJ2⟩ := Filter.tendsto_atTop_atTop.mp hratio (max 16 (2 * Real.log (8 / ε + 2)))
  refine ⟨max J1 J2, fun j hj => ?_⟩
  set n := ns j
  set m := ms j
  have hn0 : 0 < n := hn_pos j
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  have hn_big := hJ1 j (le_trans (le_max_left _ _) hj)
  have hnN0 : N0 ≤ n := by
    have h1 : (N0 : ℝ) ≤ (n : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_big
    exact_mod_cast h1
  have hn4 : 4 ≤ n := by
    have h1 : (4 : ℝ) ≤ (n : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_big
    exact_mod_cast h1
  have hn_eps : 4 / ε + 1 ≤ (n : ℝ) := le_trans (le_max_right _ _) hn_big
  have hmn_big := hJ2 j (le_trans (le_max_right _ _) hj)
  have hmn16 : 16 ≤ (m : ℝ) / (n : ℝ) := le_trans (le_max_left _ _) hmn_big
  have hmn_log : 2 * Real.log (8 / ε + 2) ≤ (m : ℝ) / (n : ℝ) := le_trans (le_max_right _ _) hmn_big
  let uNat : Fin (2 * n) → ℕ := fun r => if r.val ≤ n then r.val else 2 * n - r.val
  let a : Fin (2 * n) → ℝ := fun r => ((KshiftMod n r : ℝ) / (Kshift n 0 : ℝ)) ^ m
  have ha0 : a ⟨0, by omega⟩ = 1 := by
    dsimp only [a]
    have hK0ne : (Kshift n 0 : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast Kshift_zero_pos hn0)
    have : KshiftMod n ⟨0, by omega⟩ = Kshift n 0 := by simp [KshiftMod]
    rw [this, div_self hK0ne, one_pow]
  have ha_nn : ∀ r, 0 ≤ a r := fun r => by dsimp only [a]; positivity
  set S : ℝ := ∑ r : Fin (2 * n), a r
  have hS1 : 1 ≤ S := by
    have := Finset.single_le_sum (f := a) (fun r _ => ha_nn r) (Finset.mem_univ (⟨0, by omega⟩ : Fin (2 * n)))
    linarith
  have hg_eq : gKern n m ⟨0, by omega⟩ = 1 / S := by
    rw [gKern_eq_ratio_div hn0]
    change a ⟨0, by omega⟩ / S = 1 / S
    rw [ha0]
  have h1_sub_nn : 0 ≤ 1 - gKern n m ⟨0, by omega⟩ := by
    rw [hg_eq, sub_nonneg]; exact div_le_one_of_le₀ hS1 (by linarith)
  have h1_sub_le : 1 - gKern n m ⟨0, by omega⟩ ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => 0 < uNat r), a r := by
    rw [hg_eq]
    have hle1 : 1 - 1 / S ≤ S - 1 := by
      have : 1 - 1 / S = (S - 1) / S := by field_simp [ne_of_gt (by linarith : 0 < S)]
      rw [this]; exact div_le_self (by linarith) hS1
    have hS_sub : S - 1 = ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => 0 < uNat r), a r := by
      have h0 : Finset.univ.filter (fun r : Fin (2 * n) => 0 < uNat r) = Finset.univ.erase ⟨0, by omega⟩ := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, uNat]
        constructor
        · intro h heq; subst heq; simp at h
        · intro hne; have hr := r.isLt
          have hr0 : r.val ≠ 0 := fun h => hne (Fin.ext h)
          split_ifs <;> omega
      rw [h0]
      have hadd := Finset.add_sum_erase Finset.univ a (Finset.mem_univ (⟨0, by omega⟩ : Fin (2 * n)))
      linarith
    linarith

  have hsplit : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => 0 < uNat r), a r =
      (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => 0 < uNat r ∧ uNat r ≤ Nat.sqrt n), a r) +
      (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => Nat.sqrt n < uNat r), a r) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ.filter (fun r : Fin (2 * n) => 0 < uNat r))
      (p := fun r : Fin (2 * n) => uNat r ≤ Nat.sqrt n) (f := a)).symm
    rw [h1]; congr 1
    · congr 1; ext r; simp
    · congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]; omega

  set ρ : ℝ := Real.exp (-((m : ℝ) / (2 * (n : ℝ))))
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ_le : ρ ≤ 1 / (8 / ε + 2) := by
    dsimp only [ρ]
    have hpos : 0 < 8 / ε + 2 := by positivity
    rw [show -((m : ℝ) / (2 * (n : ℝ))) = -(((m : ℝ) / (n : ℝ)) / 2) by ring]
    have h1 : Real.log (8 / ε + 2) ≤ ((m : ℝ) / (n : ℝ)) / 2 := by linarith
    calc Real.exp (-(((m : ℝ) / (n : ℝ)) / 2))
        ≤ Real.exp (-Real.log (8 / ε + 2)) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / (8 / ε + 2) := by rw [Real.exp_neg, Real.exp_log hpos, one_div]
  have hρ1 : ρ < 1 := by
    have hpos : 0 < 8 / ε + 2 := by positivity
    have h1 : 1 / (8 / ε + 2) < 1 / 2 := by
      rw [div_lt_div_iff₀ hpos (by norm_num)]; linarith [div_pos (by norm_num : (0 : ℝ) < 8) hε]
    linarith
  have hnear : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => 0 < uNat r ∧ uNat r ≤ Nat.sqrt n), a r ≤ ε / 2 := by
    have hterm : ∀ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => 0 < uNat r ∧ uNat r ≤ Nat.sqrt n),
        a r ≤ ρ ^ (uNat r ^ 2) := by
      intro r hr; rw [Finset.mem_filter] at hr
      dsimp only [a]; rw [KshiftMod_eq_Kshift_uNat]
      have h1 := hN0 n hnN0 (uNat r) hr.2.2
      calc ((Kshift n (uNat r) : ℝ) / (Kshift n 0 : ℝ)) ^ m
          ≤ (Real.exp (-((uNat r : ℝ) ^ 2) / (2 * (n : ℝ)))) ^ m := pow_le_pow_left₀ (by positivity) h1 m
        _ = Real.exp (-((m : ℝ) / (2 * (n : ℝ))) * ((uNat r ^ 2 : ℕ) : ℝ)) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        _ = ρ ^ (uNat r ^ 2) := by dsimp only [ρ]; rw [← Real.exp_nat_mul, mul_comm]
    calc ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => 0 < uNat r ∧ uNat r ≤ Nat.sqrt n), a r
        ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => 0 < uNat r ∧ uNat r ≤ Nat.sqrt n), ρ ^ (uNat r ^ 2) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => 0 < uNat r), ρ ^ (uNat r ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => by simp_all) fun _ _ _ => by positivity
      _ ≤ 2 * ρ ^ ((0 + 1) ^ 2) / (1 - ρ) := geom_tail_sum_le hn0 hρ0 hρ1 0 (by omega)
      _ ≤ ε / 2 := by
          have h1ρ : 1 / 2 ≤ 1 - ρ := by
            have hpos : 0 < 8 / ε + 2 := by positivity
            have : 1 / (8 / ε + 2) ≤ 1 / 2 := by rw [div_le_div_iff₀ hpos (by norm_num)]; linarith [div_pos (by norm_num : (0 : ℝ) < 8) hε]
            linarith
          have hpow1 : ρ ^ ((0 + 1) ^ 2) = ρ := by simp
          rw [hpow1]
          have hdiv : 2 * ρ / (1 - ρ) ≤ 4 * ρ := by
            rw [div_le_iff₀ (by linarith)]; nlinarith
          have h4ρ : 4 * ρ ≤ ε / 2 := by
            have hpos : 0 < 8 / ε + 2 := by positivity
            have h1 : 4 * (1 / (8 / ε + 2)) ≤ ε / 2 := by
              rw [mul_one_div, div_le_iff₀ hpos]
              have : (ε / 2) * (8 / ε + 2) = 4 + ε := by field_simp [ne_of_gt hε]; ring
              linarith
            linarith
          linarith

  have hfar : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => Nat.sqrt n < uNat r), a r < ε / 2 := by
    have hterm : ∀ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => Nat.sqrt n < uNat r),
        a r ≤ Real.exp (-2 * (n : ℝ)) := by
      intro r hr; rw [Finset.mem_filter] at hr
      dsimp only [a]; rw [KshiftMod_eq_Kshift_uNat]
      have h1 := tail_far_exp_le (m := m) hn4 (hN0 n hnN0) hr.2
      have h2 : Real.exp (-(m : ℝ) / 8) ≤ Real.exp (-2 * (n : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have : 16 * (n : ℝ) ≤ (m : ℝ) := (le_div_iff₀ hnR).mp hmn16
        linarith
      exact le_trans h1 h2
    have hcard : ((Finset.univ.filter (fun r : Fin (2 * n) => Nat.sqrt n < uNat r)).card : ℝ) ≤ 2 * (n : ℝ) := by
      have : (Finset.univ.filter (fun r : Fin (2 * n) => Nat.sqrt n < uNat r)).card ≤ 2 * n := by
        calc _ ≤ (Finset.univ : Finset (Fin (2 * n))).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = 2 * n := by simp
      exact_mod_cast this
    calc ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => Nat.sqrt n < uNat r), a r
        ≤ ∑ _r ∈ Finset.univ.filter (fun r : Fin (2 * n) => Nat.sqrt n < uNat r), Real.exp (-2 * (n : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.univ.filter (fun r : Fin (2 * n) => Nat.sqrt n < uNat r)).card : ℝ) * Real.exp (-2 * (n : ℝ)) := by
          simp
      _ ≤ 2 * (n : ℝ) * Real.exp (-2 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (le_of_lt (Real.exp_pos _))
      _ ≤ 4 / ((2 : ℝ) ^ 2 * (n : ℝ)) := n_mul_exp_neg_le (by norm_num : (0 : ℝ) < 2) hn0
      _ = 1 / (n : ℝ) := by ring
      _ < ε / 2 := by
          rw [div_lt_iff₀ hnR]
          have : (ε / 2) * (4 / ε + 1) = 2 + ε / 2 := by field_simp [ne_of_gt hε]; ring
          nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h1_sub_nn]
  linarith

private lemma gKern_l1_core_term {n m K u : ℕ} {c ε : ℝ}
    (hc : 0 < c) (hε : 0 < ε) (hn100 : 100 ≤ n) (huK : u ≤ K)
    (hmn_le : (m : ℝ) / (n : ℝ) ≤ c + 1)
    (hmn_diff : |(m : ℝ) / (n : ℝ) - c| < ε / (8 * (2 * (K : ℝ) + 1) * (9 * (K : ℝ) ^ 2 / 2 + 1)))
    (hn_core : 8 * (2 * (K : ℝ) + 1) * (c + 1) * (3600 * (K : ℝ) ^ 2 + 3456 * 162 + 1) / ε + 2 ≤ (n : ℝ)) :
    |((Kshift n u : ℝ) / (Kshift n 0 : ℝ)) ^ m - (Real.exp (-9 * c / 2)) ^ (u ^ 2)| <
      ε / (4 * (2 * (K : ℝ) + 1)) := by
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  have hn100R : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  set M_core : ℝ := 2 * (K : ℝ) + 1
  have hMpos : 0 < M_core := by positivity
  have huKR : (u : ℝ) ≤ (K : ℝ) := by exact_mod_cast huK
  have husq : (u : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := by nlinarith
  set xr : ℝ := (Kshift n u : ℝ) / (Kshift n 0 : ℝ)
  set yr : ℝ := Real.exp (-9 * (u : ℝ) ^ 2 / (2 * (n : ℝ)))
  have hb_eq : (Real.exp (-9 * c / 2)) ^ (u ^ 2) = Real.exp (-9 * (u : ℝ) ^ 2 * c / 2) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hy_pow : yr ^ m = Real.exp (-9 * (u : ℝ) ^ 2 * ((m : ℝ) / (n : ℝ)) / 2) := by
    dsimp only [yr]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hxr0 : 0 ≤ xr := by dsimp only [xr]; positivity
  have hxr1 : xr ≤ 1 := by
    dsimp only [xr]
    rw [div_le_one (by exact_mod_cast Kshift_zero_pos hn0 : (0 : ℝ) < (Kshift n 0 : ℝ))]
    exact_mod_cast Kshift_antitone_le n (Nat.zero_le u)
  have hyr0 : 0 ≤ yr := le_of_lt (Real.exp_pos _)
  have hyr1 : yr ≤ 1 := Real.exp_le_one_iff.mpr (by
    rw [show -9 * (u : ℝ) ^ 2 / (2 * (n : ℝ)) = -(9 * (u : ℝ) ^ 2 / (2 * (n : ℝ))) by ring]
    have : (0 : ℝ) ≤ 9 * (u : ℝ) ^ 2 / (2 * (n : ℝ)) := by positivity
    linarith)
  have h1 : |xr ^ m - yr ^ m| < ε / (8 * M_core) := by
    have hpow := pow_sub_pow_abs_le hxr0 hxr1 hyr0 hyr1 m
    have hbd := Kshift_ratio_bound n hn100 (u : ℤ)
    simp only [Int.cast_natCast] at hbd
    have hbinom := pow_ten_ninths_ge n
    have hquad : (n : ℝ) * ((n : ℝ) - 1) / 162 ≤ (10 / 9 : ℝ) ^ n := by
      have hnn : (0 : ℝ) ≤ (n : ℝ) / 9 := by positivity
      linarith
    have h109 : (10 / 9 : ℝ) ^ n * (9 / 10 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    have h910 : (n : ℝ) * (9 / 10 : ℝ) ^ n ≤ 162 / ((n : ℝ) - 1) := by
      rw [le_div_iff₀ hn1_pos]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 9 / 10) n]
    have hmul_eq : (m : ℝ) * (3600 * (u : ℝ) ^ 2 / (n : ℝ) ^ 2 + 3456 * (9 / 10 : ℝ) ^ n) =
        ((m : ℝ) / (n : ℝ)) * (3600 * (u : ℝ) ^ 2 / (n : ℝ) + 3456 * ((n : ℝ) * (9 / 10 : ℝ) ^ n)) := by
      field_simp [ne_of_gt hnR]
    have hinner : 3600 * (u : ℝ) ^ 2 / (n : ℝ) + 3456 * ((n : ℝ) * (9 / 10 : ℝ) ^ n) ≤
        (3600 * (K : ℝ) ^ 2 + 3456 * 162) / ((n : ℝ) - 1) := by
      have h1a : 3600 * (u : ℝ) ^ 2 / (n : ℝ) ≤ 3600 * (K : ℝ) ^ 2 / (n : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hnR)
      have h1b : 3600 * (K : ℝ) ^ 2 / (n : ℝ) ≤ 3600 * (K : ℝ) ^ 2 / ((n : ℝ) - 1) :=
        div_le_div_of_nonneg_left (by positivity) hn1_pos (by linarith)
      have h2' : 3456 * ((n : ℝ) * (9 / 10 : ℝ) ^ n) ≤ 3456 * 162 / ((n : ℝ) - 1) := by
        have := mul_le_mul_of_nonneg_left h910 (by norm_num : (0 : ℝ) ≤ 3456)
        linarith [show 3456 * (162 / ((n : ℝ) - 1)) = 3456 * 162 / ((n : ℝ) - 1) by ring]
      rw [add_div]; linarith
    have hprod : ((m : ℝ) / (n : ℝ)) * ((3600 * (K : ℝ) ^ 2 + 3456 * 162) / ((n : ℝ) - 1)) < ε / (8 * M_core) := by
      have hle_c1 : ((m : ℝ) / (n : ℝ)) * ((3600 * (K : ℝ) ^ 2 + 3456 * 162) / ((n : ℝ) - 1)) ≤
          (c + 1) * (3600 * (K : ℝ) ^ 2 + 3456 * 162) / ((n : ℝ) - 1) := by
        have := mul_le_mul_of_nonneg_right hmn_le (by positivity : 0 ≤ (3600 * (K : ℝ) ^ 2 + 3456 * 162) / ((n : ℝ) - 1))
        linarith [show (c + 1) * ((3600 * (K : ℝ) ^ 2 + 3456 * 162) / ((n : ℝ) - 1)) =
          (c + 1) * (3600 * (K : ℝ) ^ 2 + 3456 * 162) / ((n : ℝ) - 1) by ring]
      have hlt_eps : (c + 1) * (3600 * (K : ℝ) ^ 2 + 3456 * 162) / ((n : ℝ) - 1) < ε / (8 * M_core) := by
        rw [div_lt_div_iff₀ hn1_pos (by positivity)]
        have h1' : 8 * M_core * (c + 1) * (3600 * (K : ℝ) ^ 2 + 3456 * 162 + 1) / ε < (n : ℝ) - 1 := by
          dsimp only [M_core]; linarith
        have h2' := (div_lt_iff₀ hε).mp h1'
        have h3' : (c + 1) * (3600 * (K : ℝ) ^ 2 + 3456 * 162) * (8 * M_core) <
            8 * M_core * (c + 1) * (3600 * (K : ℝ) ^ 2 + 3456 * 162 + 1) := by
          have : 0 < 8 * M_core * (c + 1) := by positivity
          linarith [show (c + 1) * (3600 * (K : ℝ) ^ 2 + 3456 * 162) * (8 * M_core) =
            8 * M_core * (c + 1) * (3600 * (K : ℝ) ^ 2 + 3456 * 162) by ring,
            show 8 * M_core * (c + 1) * (3600 * (K : ℝ) ^ 2 + 3456 * 162 + 1) =
            8 * M_core * (c + 1) * (3600 * (K : ℝ) ^ 2 + 3456 * 162) + 8 * M_core * (c + 1) by ring]
        linarith
      linarith
    calc |xr ^ m - yr ^ m|
        ≤ (m : ℝ) * |xr - yr| := hpow
      _ ≤ (m : ℝ) * (3600 * (u : ℝ) ^ 2 / (n : ℝ) ^ 2 + 3456 * (9 / 10 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left hbd (Nat.cast_nonneg m)
      _ = ((m : ℝ) / (n : ℝ)) * (3600 * (u : ℝ) ^ 2 / (n : ℝ) + 3456 * ((n : ℝ) * (9 / 10 : ℝ) ^ n)) := hmul_eq
      _ ≤ ((m : ℝ) / (n : ℝ)) * ((3600 * (K : ℝ) ^ 2 + 3456 * 162) / ((n : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ < ε / (8 * M_core) := hprod
  have h2 : |yr ^ m - (Real.exp (-9 * c / 2)) ^ (u ^ 2)| < ε / (8 * M_core) := by
    rw [hy_pow, hb_eq]
    have hle := exp_sub_exp_abs_le
      (show -9 * (u : ℝ) ^ 2 * ((m : ℝ) / (n : ℝ)) / 2 ≤ 0 by
        rw [show -9 * (u : ℝ) ^ 2 * ((m : ℝ) / (n : ℝ)) / 2 = -(9 * (u : ℝ) ^ 2 * ((m : ℝ) / (n : ℝ)) / 2) by ring]
        linarith [show (0 : ℝ) ≤ 9 * (u : ℝ) ^ 2 * ((m : ℝ) / (n : ℝ)) / 2 by positivity])
      (show -9 * (u : ℝ) ^ 2 * c / 2 ≤ 0 by
        rw [show -9 * (u : ℝ) ^ 2 * c / 2 = -(9 * (u : ℝ) ^ 2 * c / 2) by ring]
        linarith [show (0 : ℝ) ≤ 9 * (u : ℝ) ^ 2 * c / 2 by positivity])
    have hdiff_eq : -9 * (u : ℝ) ^ 2 * ((m : ℝ) / (n : ℝ)) / 2 - -9 * (u : ℝ) ^ 2 * c / 2 =
        -(9 * (u : ℝ) ^ 2 / 2) * ((m : ℝ) / (n : ℝ) - c) := by ring
    rw [hdiff_eq, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 9 * (u : ℝ) ^ 2 / 2)] at hle
    have hcoeff : 9 * (u : ℝ) ^ 2 / 2 ≤ 9 * (K : ℝ) ^ 2 / 2 + 1 := by linarith
    have h1' : (9 * (u : ℝ) ^ 2 / 2) * |(m : ℝ) / (n : ℝ) - c| ≤
        (9 * (K : ℝ) ^ 2 / 2 + 1) * |(m : ℝ) / (n : ℝ) - c| :=
      mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
    have h2' : (9 * (K : ℝ) ^ 2 / 2 + 1) * |(m : ℝ) / (n : ℝ) - c| <
        (9 * (K : ℝ) ^ 2 / 2 + 1) * (ε / (8 * M_core * (9 * (K : ℝ) ^ 2 / 2 + 1))) :=
      mul_lt_mul_of_pos_left hmn_diff (by positivity)
    have hcancel : (9 * (K : ℝ) ^ 2 / 2 + 1) * (ε / (8 * M_core * (9 * (K : ℝ) ^ 2 / 2 + 1))) =
        ε / (8 * M_core) := by
      have hpos : (9 * (K : ℝ) ^ 2 / 2 + 1) ≠ 0 := by positivity
      field_simp [hpos, ne_of_gt hMpos]
    linarith
  have htri := abs_sub_le (xr ^ m) (yr ^ m) ((Real.exp (-9 * c / 2)) ^ (u ^ 2))
  have : ε / (8 * M_core) + ε / (8 * M_core) = ε / (4 * M_core) := by ring
  linarith

private lemma gKern_l1_gGauss_tendsto_zero {ns ms : ℕ → ℕ} {c : ℝ}
    (hc : 0 < c) (hn_pos : ∀ j, 0 < ns j)
    (hn_inf : Filter.Tendsto (fun j => (ns j : ℝ)) Filter.atTop Filter.atTop)
    (hratio : Filter.Tendsto (fun j => (ms j : ℝ) / (ns j : ℝ)) Filter.atTop (nhds c)) :
    Filter.Tendsto
      (fun j => ∑ r : Fin (2 * ns j), |gKern (ns j) (ms j) r - gGauss (Real.exp (-9 * c / 2)) (ns j) r|)
      Filter.atTop (nhds 0) := by
  obtain ⟨N0, hN0⟩ := Kshift_ratio_le_exp
  set q : ℝ := Real.exp (-9 * c / 2)
  set ρ : ℝ := Real.exp (-c / 4)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hq_le_ρ : q ≤ ρ := Real.exp_le_exp.mpr (by linarith)
  rw [Metric.tendsto_atTop]
  intro ε hε

  have htend_ρ : Filter.Tendsto (fun k : ℕ => ρ ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hρ0) hρ1
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 2 * ρ ^ ((K + 1) ^ 2) / (1 - ρ) < ε / 12 := by
    have hpos : 0 < (ε / 12) * (1 - ρ) / 2 := by
      have : 0 < 1 - ρ := by linarith
      positivity
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend_ρ) _ hpos
    refine ⟨K, ?_⟩
    have hle : ρ ^ ((K + 1) ^ 2) ≤ ρ ^ K :=
      pow_le_pow_of_le_one (le_of_lt hρ0) (le_of_lt hρ1) (by nlinarith)
    have h1 : ρ ^ K < (ε / 12) * (1 - ρ) / 2 := by
      have := hK K le_rfl; rw [Real.dist_eq, sub_zero, abs_of_pos (pow_pos hρ0 K)] at this; exact this
    have h1ρ : 0 < 1 - ρ := by linarith
    rw [div_lt_iff₀ h1ρ]; linarith

  set M_core : ℝ := (2 * (K : ℝ) + 1)
  have hMpos : 0 < M_core := by positivity
  set δ_c : ℝ := min (min (c / 2) 1) (ε / (8 * M_core * (9 * (K : ℝ) ^ 2 / 2 + 1)))
  have hδc_pos : 0 < δ_c := lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
  set N_far : ℝ := 48 / ((c / 16) ^ 2 * ε) + 1
  set N_core : ℝ := 8 * M_core * (c + 1) * (3600 * (K : ℝ) ^ 2 + 3456 * 162 + 1) / ε + 2
  obtain ⟨J1, hJ1⟩ := Filter.tendsto_atTop_atTop.mp hn_inf (max (max (max N0 100 : ℝ) (K : ℝ)) (max N_far N_core))
  obtain ⟨J2, hJ2⟩ := (Metric.tendsto_atTop.mp hratio) δ_c hδc_pos
  refine ⟨max J1 J2, fun j hj => ?_⟩
  set n := ns j
  set m := ms j
  have hn0 : 0 < n := hn_pos j
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  have hn_big := hJ1 j (le_trans (le_max_left _ _) hj)
  have hnN0 : N0 ≤ n := by
    have : (N0 : ℝ) ≤ (n : ℝ) := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hn_big
    exact_mod_cast this
  have hn100 : 100 ≤ n := by
    have : (100 : ℝ) ≤ (n : ℝ) := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hn_big
    exact_mod_cast this
  have hKn : K ≤ n := by
    have : (K : ℝ) ≤ (n : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_big
    exact_mod_cast this
  have hn_far : N_far ≤ (n : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_big
  have hn_core : N_core ≤ (n : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_big
  have hmn_dist : |(m : ℝ) / (n : ℝ) - c| < δ_c := by
    have := hJ2 j (le_trans (le_max_right _ _) hj); rwa [Real.dist_eq] at this
  have hmn_ge : c / 2 ≤ (m : ℝ) / (n : ℝ) := by
    have h1 := (abs_lt.mp hmn_dist).1
    have h2 : δ_c ≤ c / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  have hmn_le : (m : ℝ) / (n : ℝ) ≤ c + 1 := by
    have h1 := (abs_lt.mp hmn_dist).2
    have h2 : δ_c ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith
  have hmn_diff : |(m : ℝ) / (n : ℝ) - c| < ε / (8 * (2 * (K : ℝ) + 1) * (9 * (K : ℝ) ^ 2 / 2 + 1)) :=
    lt_of_lt_of_le hmn_dist (min_le_right _ _)
  let uNat : Fin (2 * n) → ℕ := fun r => if r.val ≤ n then r.val else 2 * n - r.val
  let a : Fin (2 * n) → ℝ := fun r => ((KshiftMod n r : ℝ) / (Kshift n 0 : ℝ)) ^ m
  let b : Fin (2 * n) → ℝ := fun r => q ^ (uNat r ^ 2)
  have ha_nn : ∀ r, 0 ≤ a r := fun r => by dsimp only [a]; positivity
  have hb_nn : ∀ r, 0 ≤ b r := fun r => by dsimp only [b]; positivity
  have ha0 : a ⟨0, by omega⟩ = 1 := by
    dsimp only [a]
    have hK0ne : (Kshift n 0 : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast Kshift_zero_pos hn0)
    have : KshiftMod n ⟨0, by omega⟩ = Kshift n 0 := by simp [KshiftMod]
    rw [this, div_self hK0ne, one_pow]
  have hb0 : b ⟨0, by omega⟩ = 1 := by simp [b, uNat]
  have hl1_2 : ∑ r : Fin (2 * n), |gKern n m r - gGauss q n r| ≤ 2 * ∑ r : Fin (2 * n), |a r - b r| := by
    have h1 : ∀ r : Fin (2 * n), gKern n m r = a r / ∑ s : Fin (2 * n), a s := fun r => gKern_eq_ratio_div hn0 r
    have h2 : ∀ r : Fin (2 * n), gGauss q n r = b r / ∑ s : Fin (2 * n), b s := fun r => rfl
    simp_rw [h1, h2]
    exact normalized_l1_le hn0 a b ha_nn hb_nn ha0 hb0

  have hsplit : ∑ r : Fin (2 * n), |a r - b r| =
      (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K), |a r - b r|) +
      (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r), |a r - b r|) := by
    have := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun r : Fin (2 * n) => uNat r ≤ K) (f := fun r => |a r - b r|)).symm
    rw [this]; congr 2; ext r; simp

  have hcore : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K), |a r - b r| < ε / 4 := by
    have hterm : ∀ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K),
        |a r - b r| < ε / (4 * M_core) := by
      intro r hr; rw [Finset.mem_filter] at hr
      dsimp only [a, b, q]
      rw [KshiftMod_eq_Kshift_uNat]
      exact gKern_l1_core_term hc hε hn100 hr.2 hmn_le hmn_diff hn_core
    have hcard : ((Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K)).card : ℝ) ≤ M_core := by
      have hsub : Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K) ⊆
          (Finset.range (K + 1)).image (fun u => (⟨u % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n))) ∪
          (Finset.range K).image (fun u => (⟨(2 * n - (u + 1)) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n))) := by
        intro r hr; rw [Finset.mem_filter] at hr
        have huK := hr.2; dsimp only [uNat] at huK
        rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
        split_ifs at huK with hle
        · left; refine ⟨r.val, Finset.mem_range.mpr (by omega), Fin.ext (Nat.mod_eq_of_lt r.isLt)⟩
        · right; refine ⟨2 * n - r.val - 1, Finset.mem_range.mpr (by omega), ?_⟩
          apply Fin.ext; dsimp only; have := r.isLt
          rw [show 2 * n - (2 * n - r.val - 1 + 1) = r.val by omega, Nat.mod_eq_of_lt this]
      have hcardN : (Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K)).card ≤ 2 * K + 1 := by
        calc _ ≤ ((Finset.range (K + 1)).image _ ∪ (Finset.range K).image _).card := Finset.card_le_card hsub
          _ ≤ ((Finset.range (K + 1)).image _).card + ((Finset.range K).image _).card := Finset.card_union_le _ _
          _ ≤ (Finset.range (K + 1)).card + (Finset.range K).card :=
              Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ = 2 * K + 1 := by simp; omega
      have hcast : ((Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K)).card : ℝ) ≤ ((2 * K + 1 : ℕ) : ℝ) := by
        exact_mod_cast hcardN
      push_cast at hcast; exact hcast
    have hne_core : (Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K)).Nonempty :=
      ⟨⟨0, by omega⟩, by simp [uNat]⟩
    calc ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K), |a r - b r|
        < ∑ _r ∈ Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K), (ε / (4 * M_core)) :=
          Finset.sum_lt_sum_of_nonempty hne_core hterm
      _ = ((Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K)).card : ℝ) * (ε / (4 * M_core)) := by simp
      _ ≤ M_core * (ε / (4 * M_core)) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ε / 4 := by field_simp [ne_of_gt hMpos]

  have htail : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r), |a r - b r| < ε / 4 := by
    have h1 : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r), |a r - b r| ≤
        (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r), a r) +
        (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r), b r) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro r _
      have := abs_sub (a r) (b r)
      rw [abs_of_nonneg (ha_nn r), abs_of_nonneg (hb_nn r)] at this
      exact this
    have hb_tail : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r), b r < ε / 12 := by
      have hle_ρ : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r), b r ≤
          ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r), ρ ^ (uNat r ^ 2) :=
        Finset.sum_le_sum fun r _ => pow_le_pow_left₀ (le_of_lt hq0) hq_le_ρ _
      exact lt_of_le_of_lt (le_trans hle_ρ (geom_tail_sum_le hn0 hρ0 hρ1 K hKn)) hK
    have ha_split : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r), a r =
        (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r ∧ uNat r ≤ Nat.sqrt n), a r) +
        (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r ∧ Nat.sqrt n < uNat r), a r) := by
      have := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r))
        (p := fun r : Fin (2 * n) => uNat r ≤ Nat.sqrt n) (f := a)).symm
      rw [this]; congr 1
      · congr 1; ext r; simp
      · congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    have ha_near : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r ∧ uNat r ≤ Nat.sqrt n), a r < ε / 12 := by
      have hterm : ∀ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r ∧ uNat r ≤ Nat.sqrt n),
          a r ≤ ρ ^ (uNat r ^ 2) := by
        intro r hr; rw [Finset.mem_filter] at hr
        dsimp only [a]; rw [KshiftMod_eq_Kshift_uNat]
        have h1 := hN0 n hnN0 (uNat r) hr.2.2
        calc ((Kshift n (uNat r) : ℝ) / (Kshift n 0 : ℝ)) ^ m
            ≤ (Real.exp (-((uNat r : ℝ) ^ 2) / (2 * (n : ℝ)))) ^ m := pow_le_pow_left₀ (by positivity) h1 m
          _ = Real.exp (-((m : ℝ) / (n : ℝ)) * ((uNat r : ℝ) ^ 2) / 2) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (-(c / 2) * ((uNat r : ℝ) ^ 2) / 2) := by
              apply Real.exp_le_exp.mpr
              have husq : (0 : ℝ) ≤ (uNat r : ℝ) ^ 2 := by positivity
              nlinarith
          _ = ρ ^ (uNat r ^ 2) := by
              dsimp only [ρ]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hle_sum : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r ∧ uNat r ≤ Nat.sqrt n), a r ≤
          ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r), ρ ^ (uNat r ^ 2) :=
        le_trans (Finset.sum_le_sum hterm)
          (Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => by simp_all) fun _ _ _ => by positivity)
      exact lt_of_le_of_lt (le_trans hle_sum (geom_tail_sum_le hn0 hρ0 hρ1 K hKn)) hK
    have ha_far : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r ∧ Nat.sqrt n < uNat r), a r < ε / 12 := by
      have hterm : ∀ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r ∧ Nat.sqrt n < uNat r),
          a r ≤ Real.exp (-(c / 16) * (n : ℝ)) := by
        intro r hr; rw [Finset.mem_filter] at hr
        dsimp only [a]; rw [KshiftMod_eq_Kshift_uNat]
        have h1 := tail_far_exp_le (m := m) (by omega : 4 ≤ n) (hN0 n hnN0) hr.2.2
        have h2 : Real.exp (-(m : ℝ) / 8) ≤ Real.exp (-(c / 16) * (n : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have : (c / 2) * (n : ℝ) ≤ (m : ℝ) := (le_div_iff₀ hnR).mp hmn_ge
          linarith
        exact le_trans h1 h2
      have hcard : ((Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r ∧ Nat.sqrt n < uNat r)).card : ℝ) ≤ 2 * (n : ℝ) := by
        have : (Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r ∧ Nat.sqrt n < uNat r)).card ≤ 2 * n :=
          le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
        exact_mod_cast this
      calc ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r ∧ Nat.sqrt n < uNat r), a r
          ≤ ∑ _r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r ∧ Nat.sqrt n < uNat r),
              Real.exp (-(c / 16) * (n : ℝ)) := Finset.sum_le_sum hterm
        _ = ((Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r ∧ Nat.sqrt n < uNat r)).card : ℝ) *
              Real.exp (-(c / 16) * (n : ℝ)) := by simp
        _ ≤ 2 * (n : ℝ) * Real.exp (-(c / 16) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard (le_of_lt (Real.exp_pos _))
        _ ≤ 4 / ((c / 16) ^ 2 * (n : ℝ)) := n_mul_exp_neg_le (by positivity : 0 < c / 16) hn0
        _ < ε / 12 := by
            rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
            have h1' : 48 / ((c / 16) ^ 2 * ε) < (n : ℝ) := by dsimp only [N_far] at hn_far; linarith
            have h2' := (div_lt_iff₀ (by positivity : 0 < (c / 16) ^ 2 * ε)).mp h1'
            linarith
    linarith
  have hsum_nn : 0 ≤ ∑ r : Fin (2 * n), |gKern n m r - gGauss q n r| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsum_nn]
  linarith

private lemma scores_gap_properties_core {n m : ℕ} (hn : 0 < n) (hm : 2 ≤ m)
    (mass : (Fin m → Fin (2 * n)) → Fin (2 * n) → ℕ)
    (hmass : ∀ (word : Fin m → Fin (2 * n)) (t : Fin (2 * n)),
      mass word t = 3 ^ (m + 1) * ∏ i : Fin m,
        KshiftMod n ⟨((t.val + 2 * n - (word i).val) + n) % (2 * n), Nat.mod_lt _ (by omega)⟩)
    (z0 : Fin (2 * n)) (hz0 : z0.val = 0) :
    let scale : ℝ := ∑ t : Fin (2 * n), (mass (fun _ => z0) t : ℝ)
    let reading := fun (x : Fin (2 * n) → ℝ) (w : Fin m → Fin (2 * n)) =>
      (∑ t : Fin (2 * n), x t * (mass w t : ℝ)) / scale
    let admissible := fun (x : Fin (2 * n) → ℝ) => (∑ t : Fin (2 * n), x t) = 0 ∧ ‖x‖ = 1
    let gain := fun (score : (Fin (2 * n) → ℝ) → ℝ) =>
      sInf {v : ℝ | ∃ x, admissible x ∧ v = score x}
    let repeated := gain (fun x => ‖fun j : Fin (2 * n) => reading x (fun _ => j)‖)
    let allWords := gain (fun x => ‖fun w : Fin m → Fin (2 * n) => reading x w‖)
    let parity := ‖fun w : Fin m → Fin (2 * n) => reading (fun t => (-1 : ℝ) ^ t.val) w‖
    0 ≤ parity - allWords ∧
    parity - allWords ≤ parity - repeated ∧
    parity - repeated ≤ gKern n m ⟨0, by omega⟩ ∧
    parity - repeated ≤ 1 - gKern n m ⟨0, by omega⟩ ∧
    (∀ B : ℝ, (∀ x : Fin (2 * n) → ℝ, ‖x‖ = 1 →
      (∑ r : Fin (2 * n), (-1 : ℝ) ^ r.val * gKern n m r) - ‖cycConv (gKern n m) x‖ ≤ B) →
      parity - repeated ≤ B) := by
  dsimp only
  set scale : ℝ := ∑ t : Fin (2 * n), (mass (fun _ => z0) t : ℝ)
  set reading := fun (x : Fin (2 * n) → ℝ) (w : Fin m → Fin (2 * n)) =>
    (∑ t : Fin (2 * n), x t * (mass w t : ℝ)) / scale
  set admissible := fun (x : Fin (2 * n) → ℝ) => (∑ t : Fin (2 * n), x t) = 0 ∧ ‖x‖ = 1
  set gain := fun (score : (Fin (2 * n) → ℝ) → ℝ) =>
    sInf {v : ℝ | ∃ x, admissible x ∧ v = score x}
  set repeated := gain (fun x => ‖fun j : Fin (2 * n) => reading x (fun _ => j)‖)
  set allWords := gain (fun x => ‖fun w : Fin m → Fin (2 * n) => reading x w‖)
  set parity := ‖fun w : Fin m → Fin (2 * n) => reading (fun t => (-1 : ℝ) ^ t.val) w‖

  let eShift : Fin (2 * n) ≃ Fin (2 * n) :=
    { toFun := fun r => ⟨(r.val + n) % (2 * n), Nat.mod_lt _ (by omega)⟩
      invFun := fun r => ⟨(r.val + n) % (2 * n), Nat.mod_lt _ (by omega)⟩
      left_inv := fun r => by
        apply Fin.ext; dsimp only
        have hr := r.isLt
        by_cases h : r.val + n < 2 * n
        · rw [Nat.mod_eq_of_lt h, show r.val + n + n = r.val + 2 * n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hr]
        · have h1 : (r.val + n) % (2 * n) = r.val + n - 2 * n := by
            conv_lhs => rw [show r.val + n = (r.val + n - 2 * n) + 2 * n by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : r.val + n - 2 * n < 2 * n)]
          rw [h1, show r.val + n - 2 * n + n = r.val by omega, Nat.mod_eq_of_lt hr]
      right_inv := fun r => by
        apply Fin.ext; dsimp only
        have hr := r.isLt
        by_cases h : r.val + n < 2 * n
        · rw [Nat.mod_eq_of_lt h, show r.val + n + n = r.val + 2 * n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hr]
        · have h1 : (r.val + n) % (2 * n) = r.val + n - 2 * n := by
            conv_lhs => rw [show r.val + n = (r.val + n - 2 * n) + 2 * n by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : r.val + n - 2 * n < 2 * n)]
          rw [h1, show r.val + n - 2 * n + n = r.val by omega, Nat.mod_eq_of_lt hr] }
  have heShift_val : ∀ r : Fin (2 * n), (eShift r).val = (r.val + n) % (2 * n) := fun _ => rfl
  have hshift_sub : ∀ (t w : Fin (2 * n)),
      (⟨((t.val + 2 * n - w.val) + n) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n)) =
      ⟨(t.val + 2 * n - (eShift w).val) % (2 * n), Nat.mod_lt _ (by omega)⟩ := by
    intro t w; apply Fin.ext; dsimp only; rw [heShift_val]
    have ht := t.isLt; have hw := w.isLt
    by_cases h : w.val + n < 2 * n
    · rw [Nat.mod_eq_of_lt h]
      rw [show t.val + 2 * n - w.val + n = (t.val + 2 * n - (w.val + n)) + 2 * n by omega,
          Nat.add_mod_right]
    · have h1 : (w.val + n) % (2 * n) = w.val + n - 2 * n := by
        conv_lhs => rw [show w.val + n = (w.val + n - 2 * n) + 2 * n by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : w.val + n - 2 * n < 2 * n)]
      rw [h1, show t.val + 2 * n - (w.val + n - 2 * n) = t.val + 2 * n - w.val + n by omega]

  set D : ℝ := ∑ r : Fin (2 * n), (KshiftMod n r : ℝ) ^ m
  have hD_pos : 0 < D := gKern_denom_pos hn
  have hscale_eq : scale = (3 : ℝ) ^ (m + 1) * D := by
    dsimp only [scale, D]
    have hterm : ∀ t : Fin (2 * n), (mass (fun _ => z0) t : ℝ) =
        (3 : ℝ) ^ (m + 1) * (KshiftMod n (eShift t) : ℝ) ^ m := by
      intro t; rw [hmass]; push_cast
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 3; congr 1; apply Fin.ext; dsimp only; rw [heShift_val]
      rw [hz0, Nat.sub_zero, show t.val + 2 * n + n = (t.val + n) + 2 * n by omega, Nat.add_mod_right]
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    exact Equiv.sum_comp eShift (fun r : Fin (2 * n) => (KshiftMod n r : ℝ) ^ m)
  have hscale_pos : 0 < scale := by rw [hscale_eq]; positivity

  have hread_rep : ∀ (x : Fin (2 * n) → ℝ) (j : Fin (2 * n)),
      reading x (fun _ => j) = cycConv (gKern n m) x (eShift j) := by
    intro x j
    dsimp only [reading]; rw [hscale_eq]
    have hnum : ∑ t : Fin (2 * n), x t * (mass (fun _ => j) t : ℝ) =
        (3 : ℝ) ^ (m + 1) * ∑ t : Fin (2 * n),
          x t * (KshiftMod n ⟨(t.val + 2 * n - (eShift j).val) % (2 * n), Nat.mod_lt _ (by omega)⟩ : ℝ) ^ m := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _
      rw [hmass]; push_cast
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hshift_sub t j]; ring
    rw [hnum, mul_div_mul_left _ _ (by positivity : (3 : ℝ) ^ (m + 1) ≠ 0)]
    rw [Finset.sum_div, cycConv_comm]; dsimp only [cycConv]
    apply Finset.sum_congr rfl; intro t _
    have hdiv : x t * (KshiftMod n ⟨(t.val + 2 * n - (eShift j).val) % (2 * n), Nat.mod_lt _ (by omega)⟩ : ℝ) ^ m / D =
        x t * gKern n m ⟨(t.val + 2 * n - (eShift j).val) % (2 * n), Nat.mod_lt _ (by omega)⟩ := by
      dsimp only [gKern, D]; ring
    rw [hdiv]; congr 1
    have heven := gKern_even (m := m) hn ⟨((eShift j).val + 2 * n - t.val) % (2 * n), Nat.mod_lt _ (by omega)⟩
    rw [← heven]; congr 1; apply Fin.ext; dsimp only
    have ht := t.isLt; have hj' := (eShift j).isLt
    by_cases hle : t.val ≤ (eShift j).val
    · have h1 : ((eShift j).val + 2 * n - t.val) % (2 * n) = (eShift j).val - t.val := by
        rw [show (eShift j).val + 2 * n - t.val = ((eShift j).val - t.val) + 2 * n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : (eShift j).val - t.val < 2 * n)]
      rw [h1]
      by_cases heq : t.val = (eShift j).val
      · rw [heq]; simp
      · rw [Nat.mod_eq_of_lt (by omega : 2 * n - ((eShift j).val - t.val) < 2 * n),
            Nat.mod_eq_of_lt (by omega : t.val + 2 * n - (eShift j).val < 2 * n)]; omega
    · have h1 : ((eShift j).val + 2 * n - t.val) % (2 * n) = (eShift j).val + 2 * n - t.val :=
        Nat.mod_eq_of_lt (by omega)
      rw [h1, show 2 * n - ((eShift j).val + 2 * n - t.val) = t.val - (eShift j).val by omega,
          Nat.mod_eq_of_lt (by omega : t.val - (eShift j).val < 2 * n),
          show t.val + 2 * n - (eShift j).val = (t.val - (eShift j).val) + 2 * n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : t.val - (eShift j).val < 2 * n)]
  have hnorm_rep : ∀ x : Fin (2 * n) → ℝ,
      ‖fun j : Fin (2 * n) => reading x (fun _ => j)‖ = ‖cycConv (gKern n m) x‖ := by
    intro x; simp_rw [hread_rep x]; exact norm_comp_equiv eShift (cycConv (gKern n m) x)

  have hparity_eq : parity = ∑ r : Fin (2 * n), (-1 : ℝ) ^ r.val * gKern n m r := by
    apply le_antisymm
    · dsimp only [parity]
      rw [pi_norm_le_iff_of_nonneg (gKern_parity_nonneg hn)]
      intro w
      rw [Real.norm_eq_abs]; dsimp only [reading]; rw [hscale_eq]
      have hnum : ∑ t : Fin (2 * n), (-1 : ℝ) ^ t.val * (mass w t : ℝ) =
          (3 : ℝ) ^ (m + 1) * ∑ t : Fin (2 * n), (-1 : ℝ) ^ t.val *
            ∏ i : Fin m, (KshiftMod n ⟨((t.val + 2 * n - (w i).val) + n) % (2 * n), Nat.mod_lt _ (by omega)⟩ : ℝ) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _
        rw [hmass]; push_cast; ring
      rw [hnum, mul_div_mul_left _ _ (by positivity : (3 : ℝ) ^ (m + 1) ≠ 0),
          abs_div, abs_of_pos hD_pos]
      have hle := parity_word_le_const hn w
      have hrhs : (∑ r : Fin (2 * n), (-1 : ℝ) ^ r.val * (KshiftMod n r : ℝ) ^ m) / D =
          ∑ r : Fin (2 * n), (-1 : ℝ) ^ r.val * gKern n m r := by
        dsimp only [gKern, D]; rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro r _; ring
      rw [← hrhs]
      exact div_le_div_of_nonneg_right hle (le_of_lt hD_pos)
    · let w0 : Fin m → Fin (2 * n) := fun _ => ⟨n, by omega⟩
      have hle := norm_le_pi_norm (fun w : Fin m → Fin (2 * n) => reading (fun t => (-1 : ℝ) ^ t.val) w) w0
      have heval : reading (fun t => (-1 : ℝ) ^ t.val) w0 = ∑ r : Fin (2 * n), (-1 : ℝ) ^ r.val * gKern n m r := by
        have hw0 : w0 = fun _ => ⟨n, by omega⟩ := rfl
        rw [hw0, hread_rep]
        have he0 : eShift ⟨n, by omega⟩ = ⟨0, by omega⟩ := by
          apply Fin.ext; dsimp only; rw [heShift_val]; dsimp only
          rw [show n + n = 2 * n by omega, Nat.mod_self]
        rw [he0]; dsimp only [cycConv]
        apply Finset.sum_congr rfl; intro r _
        have hpar : (-1 : ℝ) ^ ((0 + 2 * n - r.val) % (2 * n)) = (-1 : ℝ) ^ r.val := by
          have h1 := neg_one_pow_sub_mod (⟨0, by omega⟩ : Fin (2 * n)) r
          simp only [pow_zero] at h1
          have hsq : (-1 : ℝ) ^ r.val * (-1 : ℝ) ^ r.val = 1 := by
            rw [← mul_pow]; norm_num
          calc (-1 : ℝ) ^ ((0 + 2 * n - r.val) % (2 * n))
              = (-1 : ℝ) ^ r.val * ((-1 : ℝ) ^ r.val * (-1 : ℝ) ^ ((0 + 2 * n - r.val) % (2 * n))) := by
                rw [← mul_assoc, hsq, one_mul]
            _ = (-1 : ℝ) ^ r.val := by rw [← h1, mul_one]
        rw [hpar]; ring
      rw [Real.norm_eq_abs, heval, abs_of_nonneg (gKern_parity_nonneg hn)] at hle
      exact hle

  let x_par : Fin (2 * n) → ℝ := fun t => (-1 : ℝ) ^ t.val
  have hx_par_adm : admissible x_par := ⟨sum_neg_one_pow_fin_even n, norm_neg_one_pow_fin hn⟩
  have hrep_ne : {v : ℝ | ∃ x, admissible x ∧ v = ‖fun j : Fin (2 * n) => reading x (fun _ => j)‖}.Nonempty :=
    ⟨_, x_par, hx_par_adm, rfl⟩
  have hall_ne : {v : ℝ | ∃ x, admissible x ∧ v = ‖fun w : Fin m → Fin (2 * n) => reading x w‖}.Nonempty :=
    ⟨_, x_par, hx_par_adm, rfl⟩
  have hrep_bdd : BddBelow {v : ℝ | ∃ x, admissible x ∧ v = ‖fun j : Fin (2 * n) => reading x (fun _ => j)‖} :=
    ⟨0, fun _ ⟨_, _, hv⟩ => hv ▸ norm_nonneg _⟩
  have hall_bdd : BddBelow {v : ℝ | ∃ x, admissible x ∧ v = ‖fun w : Fin m → Fin (2 * n) => reading x w‖} :=
    ⟨0, fun _ ⟨_, _, hv⟩ => hv ▸ norm_nonneg _⟩
  have hrep_nn : 0 ≤ repeated := le_csInf hrep_ne fun _ ⟨_, _, hv⟩ => hv ▸ norm_nonneg _
  have hall_le_par : allWords ≤ parity :=
    csInf_le hall_bdd ⟨x_par, hx_par_adm, rfl⟩
  have hrep_le_all : repeated ≤ allWords := by
    apply le_csInf hall_ne
    rintro _ ⟨x, hx, rfl⟩
    have h1 : repeated ≤ ‖fun j : Fin (2 * n) => reading x (fun _ => j)‖ :=
      csInf_le hrep_bdd ⟨x, hx, rfl⟩
    have h2 : ‖fun j : Fin (2 * n) => reading x (fun _ => j)‖ ≤ ‖fun w : Fin m → Fin (2 * n) => reading x w‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro j; exact norm_le_pi_norm (fun w : Fin m → Fin (2 * n) => reading x w) (fun _ => j)
    linarith
  refine ⟨by linarith, by linarith, ?_, ?_, ?_⟩
  ·
    have hpk := gKern_parity_le_peak hn (by omega : 0 < m)
    linarith
  ·
    have hpk := gKern_parity_le_peak hn (by omega : 0 < m)
    have hrep_ge : 2 * gKern n m ⟨0, by omega⟩ - 1 ≤ repeated := by
      apply le_csInf hrep_ne
      rintro _ ⟨x, hx, rfl⟩
      rw [hnorm_rep x]
      exact norm_cycConv_ge_two_peak_sub_one hn x hx.2
    linarith
  ·
    intro B hB
    have hrep_ge : parity - B ≤ repeated := by
      apply le_csInf hrep_ne
      rintro _ ⟨x, hx, rfl⟩
      rw [hnorm_rep x, hparity_eq]
      linarith [hB x hx.2]
    linarith

lemma scores_gap_properties :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    ∀ {n m : ℕ} (hn : 0 < n) (hm : 2 ≤ m)
    (mass : (Fin m → Fin (2 * n)) → Fin (2 * n) → ℕ)
    (hmass : ∀ (word : Fin m → Fin (2 * n)) (t : Fin (2 * n)),
      mass word t = 3 ^ (m + 1) * ∏ i : Fin m,
        KshiftMod n ⟨((t.val + 2 * n - (word i).val) + n) % (2 * n), Nat.mod_lt _ (Nat.mul_pos Nat.two_pos hn)⟩)
    (z0 : Fin (2 * n)) (hz0 : z0.val = 0),
    let scale : ℝ := ∑ t : Fin (2 * n), (mass (fun _ => z0) t : ℝ)
    let reading := fun (x : Fin (2 * n) → ℝ) (w : Fin m → Fin (2 * n)) =>
      (∑ t : Fin (2 * n), x t * (mass w t : ℝ)) / scale
    let admissible := fun (x : Fin (2 * n) → ℝ) => (∑ t : Fin (2 * n), x t) = 0 ∧ ‖x‖ = 1
    let gain := fun (score : (Fin (2 * n) → ℝ) → ℝ) =>
      sInf {v : ℝ | ∃ x, admissible x ∧ v = score x}
    let repeated := gain (fun x => ‖fun j : Fin (2 * n) => reading x (fun _ => j)‖)
    let allWords := gain (fun x => ‖fun w : Fin m → Fin (2 * n) => reading x w‖)
    let parity := ‖fun w : Fin m → Fin (2 * n) => reading (fun t => (-1 : ℝ) ^ t.val) w‖
    0 ≤ parity - allWords ∧
    parity - allWords ≤ parity - repeated ∧
    parity - repeated ≤ gKern n m ⟨0, Nat.mul_pos Nat.two_pos hn⟩ ∧
    parity - repeated ≤ 1 - gKern n m ⟨0, Nat.mul_pos Nat.two_pos hn⟩ ∧
    (∀ B : ℝ, (∀ x : Fin (2 * n) → ℝ, ‖x‖ = 1 →
      (∑ r : Fin (2 * n), (-1 : ℝ) ^ r.val * gKern n m r) - ‖cycConv (gKern n m) x‖ ≤ B) →
      parity - repeated ≤ B) := by
  intro n m hn hm mass hmass z0 hz0
  have hcore := scores_gap_properties_core hn hm mass hmass z0 hz0
  have hft : @Pi.instFintype (Fin m) (fun _ => Fin (2 * n)) (fun a b => Classical.propDecidable (a = b)) _ _ =
      @Pi.instFintype (Fin m) (fun _ => Fin (2 * n)) inferInstance _ _ :=
    Subsingleton.elim _ _
  dsimp only at hcore ⊢
  rw [hft]
  exact hcore

lemma gridOk_card_eq :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    ∀ {n m : ℕ} (hn : 0 < n) [NeZero m]
    (word : Fin m → Fin (2 * n)) (t : Fin (2 * n)),
    (Finset.univ.filter (fun f => gridOk n m f word t)).card =
      3 ^ (m + 1) * ∏ i : Fin m,
        KshiftMod n ⟨((t.val + 2 * n - (word i).val) + n) % (2 * n), Nat.mod_lt _ (Nat.mul_pos Nat.two_pos hn)⟩ := by
  intro n m hn _ word t
  have hcore := mass_eq_factorized hn word t
  have hft : @Pi.instFintype (Fin 5) (fun _ => Fin (gridBot n m + 1) → Fin 3)
        (fun a b => Classical.propDecidable (a = b)) (Fin.fintype 5)
        (fun _ => @Pi.instFintype (Fin (gridBot n m + 1)) (fun _ => Fin 3)
          (fun a b => Classical.propDecidable (a = b)) _ _) =
      @Pi.instFintype (Fin 5) (fun _ => Fin (gridBot n m + 1) → Fin 3)
        inferInstance (Fin.fintype 5) (fun _ => inferInstance) :=
    Subsingleton.elim _ _
  rw [hft]
  exact hcore

lemma main_tendsto_of_bounds (extra : ℕ → ℕ) (scores : ℕ → ℝ × ℝ)
    (hprops : ∀ k : ℕ,
      0 ≤ (scores k).2 ∧
      (scores k).2 ≤ (scores k).1 ∧
      (scores k).1 ≤ gKern (k + 1) (extra (k + 1) + 2) ⟨0, by omega⟩ ∧
      (scores k).1 ≤ 1 - gKern (k + 1) (extra (k + 1) + 2) ⟨0, by omega⟩ ∧
      (∀ B : ℝ, (∀ x : Fin (2 * (k + 1)) → ℝ, ‖x‖ = 1 →
        (∑ r : Fin (2 * (k + 1)), (-1 : ℝ) ^ r.val * gKern (k + 1) (extra (k + 1) + 2) r) -
          ‖cycConv (gKern (k + 1) (extra (k + 1) + 2)) x‖ ≤ B) →
        (scores k).1 ≤ B)) :
    Filter.Tendsto (fun k => (scores k).1) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k => (scores k).2) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun k => (scores k).1) Filter.atTop (nhds 0) := by
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push_neg at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    have hfreq' : ∀ N : ℕ, ∃ k ≥ N, ε ≤ (scores k).1 := by
      intro N; obtain ⟨k, hkN, hkε⟩ := hfreq N
      have hnn : 0 ≤ (scores k).1 := le_trans (hprops k).1 (hprops k).2.1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hkε
      exact ⟨k, hkN, hkε⟩

    let step : ℕ → ℕ := fun N => Classical.choose (hfreq' N)
    have hstep_ge : ∀ N, N ≤ step N := fun N => (Classical.choose_spec (hfreq' N)).1
    have hstep_eps : ∀ N, ε ≤ (scores (step N)).1 := fun N => (Classical.choose_spec (hfreq' N)).2
    let φ : ℕ → ℕ := Nat.rec (step 0) (fun _ prev => step (prev + 1))
    have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun j =>
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hstep_ge (φ j + 1))
    have hφ_eps : ∀ j, ε ≤ (scores (φ j)).1 := fun j => by
      cases j with
      | zero => exact hstep_eps 0
      | succ j => exact hstep_eps (φ j + 1)

    let t_seq : ℕ → ℝ := fun j =>
      ((extra (φ j + 1) + 2 : ℕ) : ℝ) / (((φ j + 1 : ℕ) : ℝ) + ((extra (φ j + 1) + 2 : ℕ) : ℝ))
    have ht_mem : ∀ j, t_seq j ∈ Set.Icc (0 : ℝ) 1 := fun j => by
      dsimp only [t_seq]
      have hn : (0 : ℝ) < ((φ j + 1 : ℕ) : ℝ) := by positivity
      have hm : (0 : ℝ) < ((extra (φ j + 1) + 2 : ℕ) : ℝ) := by positivity
      exact ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩
    obtain ⟨L, hL_mem, ψ, hψ_strict, hψ_lim⟩ := isCompact_Icc.tendsto_subseq ht_mem
    let ns : ℕ → ℕ := fun j => φ (ψ j) + 1
    let ms : ℕ → ℕ := fun j => extra (φ (ψ j) + 1) + 2
    have hns_pos : ∀ j, 0 < ns j := fun j => by dsimp only [ns]; omega
    have hcomp_strict : StrictMono (φ ∘ ψ) := hφ_strict.comp hψ_strict
    have hns_inf : Filter.Tendsto (fun j => (ns j : ℝ)) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro B
      obtain ⟨J, hJ⟩ := exists_nat_gt B
      refine ⟨J, fun j hj => ?_⟩
      have h1 : j ≤ φ (ψ j) := hcomp_strict.id_le j
      have h2 : (J : ℝ) ≤ (ns j : ℝ) := by exact_mod_cast (by dsimp only [ns]; omega : J ≤ ns j)
      linarith
    have hratio_eq : ∀ j, (ms j : ℝ) / (ns j : ℝ) = t_seq (ψ j) / (1 - t_seq (ψ j)) := by
      intro j; dsimp only [t_seq, ns, ms]
      have hn : (0 : ℝ) < ((φ (ψ j) + 1 : ℕ) : ℝ) := by positivity
      have hm : (0 : ℝ) < ((extra (φ (ψ j) + 1) + 2 : ℕ) : ℝ) := by positivity
      have hsum : ((φ (ψ j) + 1 : ℕ) : ℝ) + ((extra (φ (ψ j) + 1) + 2 : ℕ) : ℝ) ≠ 0 := by linarith
      field_simp [ne_of_gt hn, hsum]; ring
    have hψ_lim' : Filter.Tendsto (fun j => t_seq (ψ j)) Filter.atTop (nhds L) := hψ_lim
    rcases eq_or_lt_of_le hL_mem.1 with hL0 | hL_pos
    ·
      subst hL0
      have hratio0 : Filter.Tendsto (fun j => (ms j : ℝ) / (ns j : ℝ)) Filter.atTop (nhds 0) := by
        simp_rw [hratio_eq]
        have h1 : Filter.Tendsto (fun j => 1 - t_seq (ψ j)) Filter.atTop (nhds (1 - 0)) :=
          tendsto_const_nhds.sub hψ_lim'
        have h2 : Filter.Tendsto (fun j => t_seq (ψ j) / (1 - t_seq (ψ j))) Filter.atTop (nhds (0 / (1 - 0))) :=
          hψ_lim'.div h1 (by norm_num)
        simpa using h2
      have hg0 := gKern_peak_tendsto_zero hns_pos hns_inf hratio0
      obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hg0) ε hε
      have hlt := hJ J le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (gKern_nonneg _ _ _)] at hlt
      have hge := hφ_eps (ψ J)
      have hle := (hprops (φ (ψ J))).2.2.1
      linarith
    · rcases eq_or_lt_of_le hL_mem.2 with hL1 | hL_lt1
      ·
        rw [hL1] at hψ_lim'
        have hratio_inf : Filter.Tendsto (fun j => (ms j : ℝ) / (ns j : ℝ)) Filter.atTop Filter.atTop := by
          rw [Filter.tendsto_atTop_atTop]
          intro M
          set δ : ℝ := 1 / (max M 1 + 2)
          have hδ_pos : 0 < δ := by positivity
          obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hψ_lim') δ hδ_pos
          refine ⟨J, fun j hj => ?_⟩
          rw [hratio_eq j]
          have hd := hJ j hj
          rw [Real.dist_eq] at hd
          have ht1 : t_seq (ψ j) < 1 := by
            dsimp only [t_seq]
            have hn : (0 : ℝ) < ((φ (ψ j) + 1 : ℕ) : ℝ) := by positivity
            have hm : (0 : ℝ) < ((extra (φ (ψ j) + 1) + 2 : ℕ) : ℝ) := by positivity
            rw [div_lt_one (by linarith)]; linarith
          have h1t_pos : 0 < 1 - t_seq (ψ j) := by linarith
          have h1t_lt : 1 - t_seq (ψ j) < δ := by
            have := (abs_lt.mp hd).1; linarith
          have hnum_ge : 1 - δ < t_seq (ψ j) := by linarith
          rw [le_div_iff₀ h1t_pos]
          have hM1 : M ≤ max M 1 := le_max_left M 1
          have h1M : (1 : ℝ) ≤ max M 1 := le_max_right M 1
          have hM_mul : M * (1 - t_seq (ψ j)) ≤ max M 1 * δ := by
            have h1 : M * (1 - t_seq (ψ j)) ≤ max M 1 * (1 - t_seq (ψ j)) :=
              mul_le_mul_of_nonneg_right hM1 (le_of_lt h1t_pos)
            have h2 : max M 1 * (1 - t_seq (ψ j)) ≤ max M 1 * δ :=
              mul_le_mul_of_nonneg_left (le_of_lt h1t_lt) (by linarith)
            linarith
          have hM1δ : max M 1 * δ ≤ 1 - δ := by
            dsimp only [δ]
            have hpos : 0 < max M 1 + 2 := by linarith
            rw [show max M 1 * (1 / (max M 1 + 2)) = max M 1 / (max M 1 + 2) by ring,
                show 1 - 1 / (max M 1 + 2) = (max M 1 + 1) / (max M 1 + 2) by field_simp [ne_of_gt hpos]; ring]
            exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hpos)
          linarith
        have hg1 := gKern_peak_tendsto_one hns_pos hns_inf hratio_inf
        obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hg1) ε hε
        have hlt := hJ J le_rfl
        have h1_sub_nn : 0 ≤ 1 - gKern (ns J) (ms J) ⟨0, by have := hns_pos J; omega⟩ := by
          have := gKern_sum_one (m := ms J) (hns_pos J)
          have hle1 := Finset.single_le_sum (f := fun r => gKern (ns J) (ms J) r)
            (fun r _ => gKern_nonneg _ _ r) (Finset.mem_univ (⟨0, by have := hns_pos J; omega⟩ : Fin (2 * ns J)))
          linarith
        rw [Real.dist_eq, sub_zero, abs_of_nonneg h1_sub_nn] at hlt
        have hge := hφ_eps (ψ J)
        have hle := (hprops (φ (ψ J))).2.2.2.1
        linarith
      ·
        set c : ℝ := L / (1 - L)
        have hc : 0 < c := div_pos hL_pos (by linarith)
        have hratio_c : Filter.Tendsto (fun j => (ms j : ℝ) / (ns j : ℝ)) Filter.atTop (nhds c) := by
          simp_rw [hratio_eq]
          have h1 : Filter.Tendsto (fun j => 1 - t_seq (ψ j)) Filter.atTop (nhds (1 - L)) :=
            tendsto_const_nhds.sub hψ_lim'
          exact hψ_lim'.div h1 (by linarith)
        set q : ℝ := Real.exp (-9 * c / 2)
        have hq0 : 0 < q := Real.exp_pos _
        have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        obtain ⟨N_q, hNq⟩ := qKern_l1_transfer hq0 hq1 (show 0 < ε / 8 by positivity)
        have hl1 := gKern_l1_gGauss_tendsto_zero hc hns_pos hns_inf hratio_c
        obtain ⟨J1, hJ1⟩ := Filter.tendsto_atTop_atTop.mp hns_inf ((N_q : ℝ) + 1)
        obtain ⟨J2, hJ2⟩ := (Metric.tendsto_atTop.mp hl1) (ε / 8) (by positivity)
        let J := max J1 J2
        have hNJ : N_q < ns J := by
          have : (N_q : ℝ) + 1 ≤ (ns J : ℝ) := hJ1 J (le_max_left _ _)
          have : (N_q : ℝ) < (ns J : ℝ) := by linarith
          exact_mod_cast this
        have hq_pair := hNq (ns J) hNJ
        have hl1_J : ∑ r : Fin (2 * ns J), |gKern (ns J) (ms J) r - gGauss q (ns J) r| < ε / 8 := by
          have h := hJ2 J (le_max_right _ _)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h
          exact h
        have htri_l1 : ∑ r : Fin (2 * ns J), |gKern (ns J) (ms J) r - qKern (ns J) q N_q r| < ε / 4 := by
          calc ∑ r : Fin (2 * ns J), |gKern (ns J) (ms J) r - qKern (ns J) q N_q r|
              ≤ ∑ r : Fin (2 * ns J), (|gKern (ns J) (ms J) r - gGauss q (ns J) r| +
                  |qKern (ns J) q N_q r - gGauss q (ns J) r|) := by
                apply Finset.sum_le_sum; intro r _
                have := abs_sub_le (gKern (ns J) (ms J) r) (gGauss q (ns J) r) (qKern (ns J) q N_q r)
                rw [abs_sub_comm (gGauss q (ns J) r) (qKern (ns J) q N_q r)] at this
                exact this
            _ = (∑ r : Fin (2 * ns J), |gKern (ns J) (ms J) r - gGauss q (ns J) r|) +
                (∑ r : Fin (2 * ns J), |qKern (ns J) q N_q r - gGauss q (ns J) r|) :=
                Finset.sum_add_distrib
            _ < ε / 8 + ε / 8 := by linarith [hq_pair.1]
            _ = ε / 4 := by ring
        have hbound := (hprops (φ (ψ J))).2.2.2.2
          (2 * ∑ r : Fin (2 * ns J), |gKern (ns J) (ms J) r - qKern (ns J) q N_q r|)
          (fun x hx => hq_pair.2 (gKern (ns J) (ms J)) x hx)
        have hge := hφ_eps (ψ J)
        linarith
  have h2 : Filter.Tendsto (fun k => (scores k).2) Filter.atTop (nhds 0) :=
    squeeze_zero (fun k => (hprops k).1) (fun k => (hprops k).2.1) h1
  exact ⟨h1, h2⟩

end PEqualNP.Outside.L_lib_2558

theorem PEqualNP.Outside.L_lib_2558 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ extra : Nat → Nat,
  let scores := fun (k : Nat) =>
    let n := k+1
    let m := extra n + 2
    let p := 2*n
    let h := 3*n
    let bottom := fun (i : Nat) => 1+i*(h+1)
    let mass := fun (word : Fin m → Fin p) (t : Fin p) =>
      let Y := bottom (m)
      let live := fun (x y : Nat) => ∀ i < m, ¬ (x=2 ∧ bottom i < y ∧ y < bottom i+h)
      let step := fun (a b : Fin 3) => if (a.val+1) % 3 = b.val then (1 : Int) else -1
      let ok := fun (f : Fin 5 → Fin (Y+1) → Fin 3) (name : Nat → Nat) (t : Nat) =>
        let c := fun (x y : Nat) => f (Fin.ofNat 5 x) (Fin.ofNat (Y+1) y)
        (∀ x ≤ 4, ∀ y ≤ Y,
          (¬ live x y → c x y = 0) ∧
          (live x y → (x < 4 → live (x+1) y → c x y ≠ c (x+1) y) ∧
            (y < Y → live x (y+1) → c x y ≠ c x (y+1)))) ∧
        (∀ x ≤ 4, x ≠ 2 →
          let b : Fin 3 := if x=0 ∨ x=4 then 1 else 0
          let u : Fin 3 := if x=0 ∨ x=4 then 0 else 1
          c x 0 = u ∧ c x Y = b ∧ ∀ i < m, c x (bottom i) = b ∧ c x (bottom i+h) = u) ∧
        (∀ i < m,
          let y := bottom i
          let rise :=
            (∑ x ∈ Finset.range 2, (step (c (1+x) y) (c (2+x) y) -
              step (c (1+x) (y+h)) (c (2+x) (y+h)))) +
            (∑ j ∈ Finset.range h, (step (c 3 (y+j)) (c 3 (y+j+1)) -
              step (c 1 (y+j)) (c 1 (y+j+1))))
          rise % (6*(p : Int)) = (6*((n : Int) - (name i : Int) + (t : Int))) % (6*(p : Int)))
      (Finset.univ.filter (fun f : Fin 5 → Fin (Y+1) → Fin 3 => ok f (fun i => (word (Fin.ofNat m i)).val) t.val)).card
    let scale : ℝ := ∑ t : Fin p, (mass (fun _ => Fin.ofNat p 0) t : ℝ)
    let reading := fun (x : Fin p → ℝ) (w : Fin m → Fin p) =>
      (∑ t : Fin p, x t * (mass w t : ℝ)) / scale
    let admissible := fun (x : Fin p → ℝ) => (∑ t : Fin p, x t) = 0 ∧ ‖x‖ = 1
    let gain := fun (score : (Fin p → ℝ) → ℝ) =>
      sInf {v : ℝ | ∃ x, admissible x ∧ v = score x}
    let repeated := gain (fun x => ‖fun j : Fin p => reading x (fun _ => j)‖)
    let allWords := gain (fun x => ‖fun w : Fin m → Fin p => reading x w‖)
    let parity := ‖fun w : Fin m → Fin p => reading (fun t => (-1 : ℝ)^t.val) w‖
    (parity - repeated, parity - allWords)
  Filter.Tendsto (fun k => (scores k).1) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k => (scores k).2) Filter.atTop (nhds 0)) := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  intro extra
  refine PEqualNP.Outside.L_lib_2558.main_tendsto_of_bounds extra _ (fun k => ?_)
  have hn : 0 < k + 1 := Nat.succ_pos k
  have hm : 2 ≤ extra (k + 1) + 2 := Nat.le_add_left 2 (extra (k + 1))
  refine PEqualNP.Outside.L_lib_2558.scores_gap_properties hn hm _ (fun word t => ?_)
    (Fin.ofNat (2 * (k + 1)) 0) (Nat.zero_mod _)
  rw [← PEqualNP.Outside.L_lib_2558.gridOk_card_eq hn word t]
  refine Finset.card_bij (fun f _ => f) ?_ ?_ ?_
  · intro f hf
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h := (Finset.mem_filter.mp hf).2
    dsimp only [PEqualNP.Outside.L_lib_2558.gridOk, PEqualNP.Outside.L_lib_2558.gridBot,
      PEqualNP.Outside.L_lib_2558.step3] at h ⊢
    convert h
  · intro _ _ _ _ h; exact h
  · intro f hf
    refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    have h := (Finset.mem_filter.mp hf).2
    dsimp only [PEqualNP.Outside.L_lib_2558.gridOk, PEqualNP.Outside.L_lib_2558.gridBot,
      PEqualNP.Outside.L_lib_2558.step3] at h ⊢
    convert h
