import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic
import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_2585
def step3 (a b : Fin 3) : ℤ :=
 if (a.val + 1) % 3 = b.val then 1 else -1
lemma step3_antisymm {a b : Fin 3} (hne : a ≠ b) : step3 a b + step3 b a = 0 := by
 fin_cases a <;> fin_cases b <;> simp_all [step3]
lemma step3_mod3 {a b : Fin 3} (hne : a ≠ b) :
   ((a.val : ℤ) + step3 a b) % 3 = (b.val : ℤ) := by
 fin_cases a <;> fin_cases b <;> simp_all [step3]
def trin : ℕ → ℤ → ℕ
 | 0, r => if r = 0 then 1 else 0
 | h + 1, r => trin h (r - 1) + trin h r + trin h (r + 1)
lemma trin_neg (h : ℕ) : ∀ r : ℤ, trin h (-r) = trin h r := by
 induction h with
 | zero => intro r; simp [trin]
 | succ h ih =>
   intro r
   dsimp only [trin]
   have h1 : -r - 1 = -(r + 1) := by omega
   have h2 : -r + 1 = -(r - 1) := by omega
   rw [h1, h2, ih (r + 1), ih r, ih (r - 1)]
   omega
lemma trin_eq_zero_of_gt (h : ℕ) : ∀ r : ℤ, (h : ℤ) < |r| → trin h r = 0 := by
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
lemma trin_antitone (h : ℕ) : ∀ r : ℤ, 0 ≤ r → trin h (r + 1) ≤ trin h r := by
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
lemma trin_antitone_le (h : ℕ) {r1 r2 : ℤ} (h1 : 0 ≤ r1) (hle : r1 ≤ r2) :
   trin h r2 ≤ trin h r1 := by
 obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ r2 - r1 by omega)
 have hr2 : r2 = r1 + k := by omega
 rw [hr2]; clear hk hr2 hle r2
 induction k with
 | zero => simp
 | succ k ih =>
   have : r1 + ((k + 1 : ℕ) : ℤ) = (r1 + k) + 1 := by push_cast; omega
   rw [this]; exact le_trans (trin_antitone h (r1 + k) (by omega)) ih
lemma trin_pos_of_le (h : ℕ) : ∀ r : ℤ, |r| ≤ h → 0 < trin h r := by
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
lemma trin_eq_card_walks (h : ℕ) : ∀ r : ℤ,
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
def walkStep (ab : Fin 3 × Fin 3) (u : Fin 3) : Fin 3 × Fin 3 :=
 if u = 0 then (ab.1 + 2, ab.2 + 2)
 else if u = 1 then (ab.2, ab.1)
 else (ab.1 + 1, ab.2 + 1)
def isLadder (h : ℕ) (L : Fin 2 → Fin (h + 1) → Fin 3) : Prop :=
 L 0 0 = 1 ∧ L 1 0 = 0 ∧
 L 0 ⟨h, Nat.lt_succ_self h⟩ = 0 ∧ L 1 ⟨h, Nat.lt_succ_self h⟩ = 1 ∧
 (∀ y : Fin (h + 1), L 0 y ≠ L 1 y) ∧
 (∀ y : Fin h, L 0 ⟨y.val, by omega⟩ ≠ L 0 ⟨y.val + 1, by omega⟩ ∧
   L 1 ⟨y.val, by omega⟩ ≠ L 1 ⟨y.val + 1, by omega⟩)
def ladderDisp (h : ℕ) (L : Fin 2 → Fin (h + 1) → Fin 3) : ℤ :=
 ∑ j ∈ Finset.range h, step3 (L 1 (Fin.ofNat (h + 1) j)) (L 1 (Fin.ofNat (h + 1) (j + 1)))
def walkState {h : ℕ} (v : Fin h → Fin 3) : (j : ℕ) → j ≤ h → Fin 3 × Fin 3
 | 0, _ => (1, 0)
 | j + 1, hj => walkStep (walkState v j (by omega)) (v ⟨j, by omega⟩)
lemma walkStep_props (a b u : Fin 3) (hne : a ≠ b) :
   let p := walkStep (a, b) u
   p.1 ≠ p.2 ∧ a ≠ p.1 ∧ b ≠ p.2 ∧
   2 * step3 b p.2 = 2 * ((u.val : ℤ) - 1) + (step3 p.1 p.2 - step3 a b) ∧
   step3 p.1 p.2 = (if ((u.val : ℤ) - 1 - 1) % 2 = 0 then step3 a b else -step3 a b) := by
 fin_cases a <;> fin_cases b <;> fin_cases u <;> simp_all [walkStep, step3]
lemma walkStep_unique (a b a' b' : Fin 3) (hne : a ≠ b) (hne' : a' ≠ b')
   (ha : a ≠ a') (hb : b ≠ b') :
   ∃! u : Fin 3, walkStep (a, b) u = (a', b') := by
 fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;> simp_all [walkStep, ExistsUnique] <;> decide
lemma walkState_invariants {h : ℕ} (v : Fin h → Fin 3) :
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
lemma ladder_count_eq_trin (h : ℕ) (k : ℤ) :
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
lemma ladderDisp_props (h : ℕ) {L : Fin 2 → Fin (h + 1) → Fin 3} (hL : isLadder h L) :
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
def Kshift (n : ℕ) (u : ℤ) : ℕ :=
 ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
   if (k - (n : ℤ)) % 2 ≠ 0 then trin (3 * n) (3 * k) * trin (3 * n) (3 * (k + 2 * u)) else 0
def KshiftMod (n : ℕ) (r : Fin (2 * n)) : ℕ :=
 Kshift n (if r.val ≤ n then (r.val : ℤ) else (r.val : ℤ) - (2 * n : ℤ))
lemma Kshift_neg (n : ℕ) (u : ℤ) : Kshift n (-u) = Kshift n u := by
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
lemma Kshift_zero_pos {n : ℕ} (hn : 0 < n) : 0 < Kshift n 0 := by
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
lemma block_pair_count {n : ℕ} (hn : 0 < n) (r : Fin (2 * n)) :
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
lemma gridBot_le {n m i : ℕ} (hi : i ≤ m) : gridBot n i ≤ gridBot n m := by
 dsimp only [gridBot]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) 1
lemma gridBot_add_le {n m i j : ℕ} (hi : i < m) (hj : j ≤ 3 * n) :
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
lemma fin_ofNat_mk {k x : ℕ} [NeZero k] (hx : x < k) :
   Fin.ofNat k x = ⟨x, hx⟩ := Fin.ext (Nat.mod_eq_of_lt hx)
lemma gridLive_ne2 (n m x y : ℕ) (hx : x ≠ 2) :
   ∀ i < m, ¬ (x = 2 ∧ gridBot n i < y ∧ y < gridBot n i + 3 * n) :=
 fun _ _ h' => hx h'.1
lemma gridLive_0 (n m : ℕ) :
   ∀ i < m, ¬ (2 = 2 ∧ gridBot n i < 0 ∧ 0 < gridBot n i + 3 * n) := by
 intro i _ ⟨_, h1, _⟩; dsimp only [gridBot] at h1; omega
lemma gridLive_bot (n m q : ℕ) :
   ∀ i < m, ¬ (2 = 2 ∧ gridBot n i < gridBot n q ∧ gridBot n q < gridBot n i + 3 * n) := by
 intro i _ ⟨_, h1, h2⟩; dsimp only [gridBot] at h1 h2
 rcases lt_or_ge i q with hlt | hge
 · have : (i + 1) * (3 * n + 1) ≤ q * (3 * n + 1) := Nat.mul_le_mul_right _ hlt
   linarith
 · have : q * (3 * n + 1) ≤ i * (3 * n + 1) := Nat.mul_le_mul_right _ hge
   linarith
lemma gridLive_top (n m q : ℕ) :
   ∀ i < m, ¬ (2 = 2 ∧ gridBot n i < gridBot n q + 3 * n ∧ gridBot n q + 3 * n < gridBot n i + 3 * n) := by
 intro i _ ⟨_, h1, h2⟩; dsimp only [gridBot] at h1 h2
 rcases lt_trichotomy i q with hlt | rfl | hgt
 · have : (i + 1) * (3 * n + 1) ≤ q * (3 * n + 1) := Nat.mul_le_mul_right _ hlt
   linarith
 · omega
 · have : (q + 1) * (3 * n + 1) ≤ i * (3 * n + 1) := Nat.mul_le_mul_right _ hgt
   linarith
def gridToMid (n m : ℕ) (f : Fin 5 → Fin (gridBot n m + 1) → Fin 3) :
   Fin (m + 1) → Fin 3 × Fin 3 := fun q =>
 if hq : q.val = 0 then
   (f 2 ⟨0, Nat.succ_pos _⟩, f 2 ⟨gridBot n 0, Nat.lt_succ_of_le (gridBot_le (Nat.zero_le m))⟩)
 else
   (f 2 ⟨gridBot n (q.val - 1) + 3 * n, Nat.lt_succ_of_le (gridBot_add_le (by omega) (le_refl _))⟩,
    f 2 ⟨gridBot n q.val, Nat.lt_succ_of_le (gridBot_le (Nat.le_of_lt_succ q.isLt))⟩)
def gridToBlk (n m : ℕ) (f : Fin 5 → Fin (gridBot n m + 1) → Fin 3) (i : Fin m) :
   (Fin 2 → Fin (3 * n + 1) → Fin 3) × (Fin 2 → Fin (3 * n + 1) → Fin 3) :=
 (fun x j => f (if x = 0 then 0 else 1)
     ⟨gridBot n i.val + j.val, Nat.lt_succ_of_le (gridBot_add_le i.isLt (Nat.le_of_lt_succ j.isLt))⟩,
  fun x j => f (if x = 0 then 4 else 3)
     ⟨gridBot n i.val + j.val, Nat.lt_succ_of_le (gridBot_add_le i.isLt (Nat.le_of_lt_succ j.isLt))⟩)
def gridOfMidBlk (n m : ℕ)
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
lemma gridOk_toMid {n m : ℕ} [NeZero m]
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
lemma gridOk_toBlk {n m : ℕ} [NeZero m]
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
lemma gridOk_inj {n m : ℕ} [NeZero m]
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
lemma gridOfMidBlk_eval_in (n m : ℕ)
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
lemma gridOfMidBlk_ok {n m : ℕ} (hn : 0 < n) [NeZero m]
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
lemma mass_eq_factorized {n m : ℕ} (hn : 0 < n) [NeZero m]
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
lemma indicator_autocorr_antitone (R1 R2 : ℕ) (u : ℕ) :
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
lemma indicator_half_autocorr_antitone (R1 R2 : ℕ) (u : ℕ) :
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
lemma Kshift_antitone (n : ℕ) (u : ℕ) : Kshift n (u + 1 : ℕ) ≤ Kshift n (u : ℕ) := by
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
lemma Kshift_antitone_le (n : ℕ) {u1 u2 : ℕ} (hle : u1 ≤ u2) : Kshift n u2 ≤ Kshift n u1 := by
 induction hle with
 | refl => exact le_refl _
 | step _ ih => exact le_trans (Kshift_antitone n _) ih
noncomputable def gKern (n m : ℕ) (r : Fin (2 * n)) : ℝ :=
 (KshiftMod n r : ℝ) ^ m / ∑ u : Fin (2 * n), (KshiftMod n u : ℝ) ^ m
lemma gKern_denom_pos {n m : ℕ} (hn : 0 < n) :
   0 < ∑ u : Fin (2 * n), (KshiftMod n u : ℝ) ^ m := by
 have h0 : 0 < (KshiftMod n ⟨0, by omega⟩ : ℝ) ^ m := by
   apply pow_pos; exact_mod_cast Kshift_zero_pos hn
 have hle := Finset.single_le_sum (f := fun u : Fin (2 * n) => (KshiftMod n u : ℝ) ^ m)
   (fun u _ => pow_nonneg (Nat.cast_nonneg _) m) (Finset.mem_univ ⟨0, by omega⟩)
 linarith
lemma gKern_nonneg (n m : ℕ) (r : Fin (2 * n)) : 0 ≤ gKern n m r :=
 div_nonneg (pow_nonneg (Nat.cast_nonneg _) m)
   (Finset.sum_nonneg (fun _ _ => pow_nonneg (Nat.cast_nonneg _) m))
lemma gKern_sum_one {n m : ℕ} (hn : 0 < n) : ∑ r : Fin (2 * n), gKern n m r = 1 := by
 dsimp only [gKern]; rw [← Finset.sum_div]; exact div_self (ne_of_gt (gKern_denom_pos hn))
lemma sum_trin_shift (h : ℕ) (c : ℤ) (hc : |c| ≤ 1) (f : ℤ → ℝ) :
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
lemma trin_fourier (h : ℕ) (θ : ℝ) :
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
lemma cos_mod3_sum (r : ℤ) (θ : ℝ) :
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
noncomputable def F_n (n : ℕ) (θ : ℝ) : ℝ :=
 (1 / 6) * (((1 + 2 * Real.cos θ) ^ (3 * n) - (-1 + 2 * Real.cos θ) ^ (3 * n)) +
   ((1 + 2 * Real.cos (θ + 2 * Real.pi / 3)) ^ (3 * n) -
     (-1 + 2 * Real.cos (θ + 2 * Real.pi / 3)) ^ (3 * n)) +
   ((1 + 2 * Real.cos (θ + 4 * Real.pi / 3)) ^ (3 * n) -
     (-1 + 2 * Real.cos (θ + 4 * Real.pi / 3)) ^ (3 * n)))
lemma S3_eq_sum (n : ℕ) (θ : ℝ) :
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
lemma F_n_eq_sum (n : ℕ) (θ : ℝ) :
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
lemma integral_cos_six_mul (d : ℤ) :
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
lemma intervalIntegrable_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
   {f : ι → ℝ → ℝ} {a b : ℝ}
   (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
   IntervalIntegrable (fun x => ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
 induction s using Finset.induction_on with
 | empty => simp [intervalIntegrable_const]
 | insert i s hi ih =>
   simp_rw [Finset.sum_insert hi]
   exact (hf i (Finset.mem_insert_self i s)).add
     (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
lemma intervalIntegral_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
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
lemma Kshift_integral (n : ℕ) (u : ℤ) :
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
lemma one_sub_cos_le_half_sq (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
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
lemma one_sub_cos_bounds (θ : ℝ) (hθ : |θ| ≤ Real.pi / 6) :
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
lemma exp_neg_sub_sq_le_one_sub {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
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
lemma F_n_main_approx (n : ℕ) (θ : ℝ) (hθ : |θ| ≤ Real.pi / 6) :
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
lemma g_pow_gaussian_approx (n : ℕ) (θ : ℝ) (hθ : |θ| ≤ Real.pi / 6) :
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
lemma gaussian_cos_integral {n : ℕ} (hn : 0 < n) (u : ℤ) :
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
lemma exp_tail_le_pow {n : ℕ} {θ : ℝ} (hθ : Real.pi / 6 ≤ |θ|) :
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
lemma moment4_le {n : ℕ} (hn : 0 < n) (θ : ℝ) :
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
lemma moment6_le {n : ℕ} (hn : 0 < n) (θ : ℝ) :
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
lemma nat_mul_pow_four_fifths_le (n : ℕ) :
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
lemma Kshift_tail_bound {n : ℕ} (hn : 0 < n) (w : ℝ → ℝ)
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
lemma Kshift_G0_helpers {n : ℕ} (hn : 0 < n) :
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
lemma Kshift_scaled_integral (n : ℕ) (v : ℤ) :
   (Kshift n v : ℝ) / ((3 : ℝ) ^ (6 * n) / 36) =
     (3 / Real.pi) * ∫ θ in (-(Real.pi / 6))..(Real.pi / 6),
       (F_n n θ / ((3 : ℝ) ^ (3 * n) / 6)) ^ 2 * Real.cos (6 * (v : ℝ) * θ) := by
 rw [Kshift_integral n v]
 have hCeq : ((3 : ℝ) ^ (3 * n) / 6) ^ 2 = (3 : ℝ) ^ (6 * n) / 36 := by
   rw [div_pow, ← pow_mul, show 3 * n * 2 = 6 * n by omega]; norm_num
 rw [← hCeq, mul_div_assoc, ← intervalIntegral.integral_div]
 congr 1; apply intervalIntegral.integral_congr; intro θ _
 rw [div_pow]; ring
lemma Kshift_D_bd (n : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc (-(Real.pi / 6)) (Real.pi / 6)) :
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
lemma Kshift_A0_err (n : ℕ) (hn : 100 ≤ n) :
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
lemma Kshift_diff_err (n : ℕ) (hn : 100 ≤ n) (u : ℤ) :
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
lemma Kshift_ratio_bound (n : ℕ) (hn : 100 ≤ n) (u : ℤ) :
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
lemma pow_ten_ninths_ge (n : ℕ) :
   1 + (n : ℝ) / 9 + (n : ℝ) * ((n : ℝ) - 1) / 162 ≤ (10 / 9 : ℝ) ^ n := by
 induction n with
 | zero => norm_num
 | succ k ih =>
   rcases k with _ | k
   · norm_num
   · rw [pow_succ]; push_cast at ih ⊢
     have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
     nlinarith
lemma Kshift_ratio_le_exp :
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
def cycDelta (p : ℕ) (r : Fin p) : ℝ :=
 if r.val = 0 then 1 else 0
lemma cycConv_delta_left {p : ℕ} (f : Fin p → ℝ) :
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
lemma cycConv_comm {p : ℕ} (f g : Fin p → ℝ) :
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
lemma cycConv_assoc {p : ℕ} (f g h : Fin p → ℝ) :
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
lemma cycConv_sub_left {p : ℕ} (f1 f2 g : Fin p → ℝ) :
   cycConv (f1 - f2) g = cycConv f1 g - cycConv f2 g := by
 funext r; dsimp only [cycConv, Pi.sub_apply]
 rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro s _; ring
lemma cycConv_smul_left {p : ℕ} (c : ℝ) (f g : Fin p → ℝ) :
   cycConv (fun r => c * f r) g = fun r => c * cycConv f g r := by
 funext r; dsimp only [cycConv]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; ring
lemma norm_cycConv_le {p : ℕ} (f x : Fin p → ℝ) :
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
def AltSign {n : ℕ} (f : Fin (2 * n) → ℝ) : Prop :=
 ∀ r : Fin (2 * n), 0 ≤ (-1 : ℝ) ^ r.val * f r
lemma neg_one_pow_sub_mod {n : ℕ} (r s : Fin (2 * n)) :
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
lemma AltSign_cycConv {n : ℕ} {f g : Fin (2 * n) → ℝ}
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
lemma AltSign_sum_abs {n : ℕ} {f : Fin (2 * n) → ℝ} (hf : AltSign f) :
   ∑ r : Fin (2 * n), |f r| = ∑ r : Fin (2 * n), (-1 : ℝ) ^ r.val * f r := by
 apply Finset.sum_congr rfl; intro r _
 have h1 : |f r| = |(-1 : ℝ) ^ r.val * f r| := by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
 rw [h1, abs_of_nonneg (hf r)]
lemma sum_alt_cycConv {n : ℕ} (f g : Fin (2 * n) → ℝ) :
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
def shiftPlus {n : ℕ} (a : ℝ) (r : Fin (2 * n)) : ℝ :=
 (if r.val = 0 then 1 else 0) + a * (if r.val = 1 then 1 else 0)
def shiftMinus {n : ℕ} (a : ℝ) (r : Fin (2 * n)) : ℝ :=
 (if r.val = 0 then 1 else 0) + a * (if r.val = 2 * n - 1 then 1 else 0)
noncomputable def invPlus {n : ℕ} (a : ℝ) (r : Fin (2 * n)) : ℝ :=
 (-1 : ℝ) ^ r.val * a ^ r.val / (1 - a ^ (2 * n))
noncomputable def invMinus {n : ℕ} (a : ℝ) (r : Fin (2 * n)) : ℝ :=
 (-1 : ℝ) ^ r.val * a ^ ((2 * n - r.val) % (2 * n)) / (1 - a ^ (2 * n))
lemma cycConv_shiftPlus_eval {n : ℕ} (hn : 0 < n) (a : ℝ) (f : Fin (2 * n) → ℝ) (r : Fin (2 * n)) :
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
lemma cycConv_shiftMinus_eval {n : ℕ} (hn : 0 < n) (a : ℝ) (f : Fin (2 * n) → ℝ) (r : Fin (2 * n)) :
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
lemma cycConv_invPlus_shiftPlus {n : ℕ} (hn : 0 < n) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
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
lemma cycConv_invMinus_shiftMinus {n : ℕ} (hn : 0 < n) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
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
lemma altSign_invPlus {n : ℕ} (hn : 0 < n) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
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
lemma altSign_invMinus {n : ℕ} (hn : 0 < n) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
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
lemma sum_alt_shiftPlus {n : ℕ} (hn : 0 < n) (a : ℝ) :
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
lemma sum_alt_shiftMinus {n : ℕ} (hn : 0 < n) (a : ℝ) :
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
def qProd (n : ℕ) (q : ℝ) : ℕ → (Fin (2 * n) → ℝ)
 | 0 => cycDelta (2 * n)
 | N + 1 => cycConv (shiftMinus (q ^ (2 * N + 1))) (cycConv (shiftPlus (q ^ (2 * N + 1))) (qProd n q N))
noncomputable def qInv (n : ℕ) (q : ℝ) : ℕ → (Fin (2 * n) → ℝ)
 | 0 => cycDelta (2 * n)
 | N + 1 => cycConv (invPlus (q ^ (2 * N + 1))) (cycConv (invMinus (q ^ (2 * N + 1))) (qInv n q N))
lemma qInv_mul_qProd {n : ℕ} (hn : 0 < n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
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
lemma altSign_qInv {n : ℕ} (hn : 0 < n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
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
lemma sum_alt_qProd_pos {n : ℕ} (hn : 0 < n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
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
def qBinom (r : ℝ) : ℕ → ℕ → ℝ
 | _, 0 => 1
 | 0, _ + 1 => 0
 | M + 1, j + 1 => qBinom r M (j + 1) + r ^ (M - j) * qBinom r M j
lemma qBinom_eq_zero_of_gt (r : ℝ) : ∀ M j : ℕ, M < j → qBinom r M j = 0 := by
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
lemma qBinom_self (r : ℝ) : ∀ M : ℕ, qBinom r M M = 1 := by
 intro M; induction M with
 | zero => rfl
 | succ M ih =>
   dsimp only [qBinom]
   rw [qBinom_eq_zero_of_gt r M (M + 1) (by omega), Nat.sub_self, pow_zero, ih]; ring
lemma qBinom_eq_prod {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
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
lemma qBinom_pascal2 {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M j : ℕ) :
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
lemma qBinom_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {M j : ℕ} (hj : j ≤ M) :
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
lemma qBinom_symm {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N u : ℕ) (hu : u ≤ N) :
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
lemma prod_le_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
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
lemma qBinom_ratio_bounds {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N u : ℕ) (hu : u ≤ N) :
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
lemma qProd_eval {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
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
noncomputable def qKern (n : ℕ) (q : ℝ) (N : ℕ) (r : Fin (2 * n)) : ℝ :=
 qProd n q N r / ∑ s : Fin (2 * n), qProd n q N s
noncomputable def gGauss (q : ℝ) (n : ℕ) (r : Fin (2 * n)) : ℝ :=
 let u := if r.val ≤ n then r.val else 2 * n - r.val
 q ^ (u ^ 2) / ∑ s : Fin (2 * n), q ^ ((if s.val ≤ n then s.val else 2 * n - s.val) ^ 2)
lemma one_sub_pow_ge_one_sub_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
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
lemma KshiftMod_eq_Kshift_uNat {n : ℕ} (r : Fin (2 * n)) :
   KshiftMod n r = Kshift n ((if r.val ≤ n then r.val else 2 * n - r.val : ℕ) : ℤ) := by
 dsimp only [KshiftMod]
 split_ifs with hle
 · rfl
 · have : (r.val : ℤ) - (2 * n : ℤ) = -((2 * n - r.val : ℕ) : ℤ) := by omega
   rw [this, Kshift_neg]
lemma gKern_even {n m : ℕ} (hn : 0 < n) (r : Fin (2 * n)) :
   gKern n m ⟨(2 * n - r.val) % (2 * n), Nat.mod_lt _ (by omega)⟩ = gKern n m r := by
 dsimp only [gKern]; congr 2; congr 1
 rw [KshiftMod_eq_Kshift_uNat, KshiftMod_eq_Kshift_uNat]
 congr 1; congr 1
 have hr := r.isLt
 by_cases hr0 : r.val = 0
 · simp [hr0]
 · simp only [Nat.mod_eq_of_lt (by omega : 2 * n - r.val < 2 * n)]
   split_ifs <;> omega
lemma normalized_l1_le {n : ℕ} (hn : 0 < n) (a b : Fin (2 * n) → ℝ)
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
lemma pow_sub_pow_abs_le {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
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
lemma exp_sub_exp_abs_le {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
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
lemma gKern_eq_ratio_div {n m : ℕ} (hn : 0 < n) (r : Fin (2 * n)) :
   gKern n m r = ((KshiftMod n r : ℝ) / (Kshift n 0 : ℝ)) ^ m /
     ∑ s : Fin (2 * n), ((KshiftMod n s : ℝ) / (Kshift n 0 : ℝ)) ^ m := by
 have hK0 : (0 : ℝ) < (Kshift n 0 : ℝ) := by exact_mod_cast Kshift_zero_pos hn
 have hK0m : ((Kshift n 0 : ℝ) ^ m) ≠ 0 := ne_of_gt (pow_pos hK0 m)
 dsimp only [gKern]
 simp_rw [div_pow]
 rw [← Finset.sum_div, div_div_div_cancel_right₀ hK0m]
lemma geom_tail_sum_le {n : ℕ} (hn : 0 < n) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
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
lemma tail_far_exp_le {n m : ℕ} (hn : 4 ≤ n)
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
lemma n_mul_exp_neg_le {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 0 < n) :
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
lemma gKern_l1_core_term {n m K u : ℕ} {c ε : ℝ}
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
def l1Norm {p : ℕ} (f : Fin p → ℝ) : ℝ :=
 ∑ r : Fin p, |f r|
lemma l1Norm_nonneg {p : ℕ} (f : Fin p → ℝ) : 0 ≤ l1Norm f :=
 Finset.sum_nonneg fun _ _ => abs_nonneg _
lemma abs_le_l1Norm {p : ℕ} (f : Fin p → ℝ) (r : Fin p) : |f r| ≤ l1Norm f :=
 Finset.single_le_sum (f := fun s => |f s|) (fun _ _ => abs_nonneg _) (Finset.mem_univ r)
lemma cycConv_sub_left' {p : ℕ} (f1 f2 g : Fin p → ℝ) (r : Fin p) :
   cycConv (fun s => f1 s - f2 s) g r = cycConv f1 g r - cycConv f2 g r :=
 congrFun (cycConv_sub_left f1 f2 g) r
lemma l1Norm_sub_comm {p : ℕ} (f g : Fin p → ℝ) :
   l1Norm (fun r => f r - g r) = l1Norm (fun r => g r - f r) := by
 dsimp only [l1Norm]; apply Finset.sum_congr rfl; intro r _; exact abs_sub_comm _ _
lemma l1Norm_add_le {p : ℕ} (f g : Fin p → ℝ) :
   l1Norm (fun r => f r + g r) ≤ l1Norm f + l1Norm g := by
 dsimp only [l1Norm]; rw [← Finset.sum_add_distrib]
 exact Finset.sum_le_sum fun r _ => abs_add_le (f r) (g r)
lemma l1Norm_sub_le {p : ℕ} (f g h : Fin p → ℝ) :
   l1Norm (fun r => f r - h r) ≤ l1Norm (fun r => f r - g r) + l1Norm (fun r => g r - h r) := by
 have heq : (fun r => f r - h r) = (fun r => (f r - g r) + (g r - h r)) := by ext r; ring
 rw [heq]; exact l1Norm_add_le _ _
lemma l1Norm_smul {p : ℕ} (c : ℝ) (f : Fin p → ℝ) :
   l1Norm (fun r => c * f r) = |c| * l1Norm f := by
 dsimp only [l1Norm]; rw [Finset.mul_sum]
 exact Finset.sum_congr rfl fun r _ => abs_mul c (f r)
lemma l1Norm_cycConv_le {p : ℕ} (hp : 0 < p) (f g : Fin p → ℝ) :
   l1Norm (cycConv f g) ≤ l1Norm f * l1Norm g := by
 dsimp only [l1Norm, cycConv]
 calc ∑ r : Fin p, |∑ s : Fin p, f s * g ⟨(r.val + p - s.val) % p, Nat.mod_lt _ hp⟩|
     ≤ ∑ r : Fin p, ∑ s : Fin p, |f s| * |g ⟨(r.val + p - s.val) % p, Nat.mod_lt _ hp⟩| := by
       apply Finset.sum_le_sum; intro r _
       calc |∑ s : Fin p, f s * g ⟨(r.val + p - s.val) % p, Nat.mod_lt _ hp⟩|
           ≤ ∑ s : Fin p, |f s * g ⟨(r.val + p - s.val) % p, Nat.mod_lt _ hp⟩| := Finset.abs_sum_le_sum_abs _ _
         _ = ∑ s : Fin p, |f s| * |g ⟨(r.val + p - s.val) % p, Nat.mod_lt _ hp⟩| :=
             Finset.sum_congr rfl fun s _ => abs_mul _ _
   _ = ∑ s : Fin p, |f s| * ∑ r : Fin p, |g ⟨(r.val + p - s.val) % p, Nat.mod_lt _ hp⟩| := by
       rw [Finset.sum_comm]
       exact Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
   _ = ∑ s : Fin p, |f s| * ∑ t : Fin p, |g t| := by
       apply Finset.sum_congr rfl; intro s _
       congr 1
       refine Fintype.sum_equiv
         { toFun := fun r => ⟨(r.val + p - s.val) % p, Nat.mod_lt _ hp⟩
           invFun := fun t => ⟨(t.val + s.val) % p, Nat.mod_lt _ hp⟩
           left_inv := fun r => by
             apply Fin.ext; dsimp only
             have hr := r.isLt; have hs := s.isLt
             by_cases h : s.val ≤ r.val
             · rw [show r.val + p - s.val = (r.val - s.val) + p by omega, Nat.add_mod_right,
                   Nat.mod_eq_of_lt (by omega : r.val - s.val < p), Nat.sub_add_cancel h, Nat.mod_eq_of_lt hr]
             · rw [Nat.mod_eq_of_lt (by omega : r.val + p - s.val < p),
                   show r.val + p - s.val + s.val = r.val + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
           right_inv := fun t => by
             apply Fin.ext; dsimp only
             have ht := t.isLt; have hs := s.isLt
             by_cases h : t.val + s.val < p
             · rw [Nat.mod_eq_of_lt h, show t.val + s.val + p - s.val = t.val + p by omega,
                   Nat.add_mod_right, Nat.mod_eq_of_lt ht]
             · rw [show t.val + s.val = (t.val + s.val - p) + p by omega, Nat.add_mod_right,
                   Nat.mod_eq_of_lt (by omega : t.val + s.val - p < p),
                   show t.val + s.val - p + p - s.val = t.val by omega, Nat.mod_eq_of_lt ht] }
         _ _ (fun _ => rfl)
   _ = (∑ s : Fin p, |f s|) * (∑ t : Fin p, |g t|) := (Finset.sum_mul _ _ _).symm
lemma sum_cycConv {p : ℕ} (hp : 0 < p) (f g : Fin p → ℝ) :
   ∑ r : Fin p, cycConv f g r = (∑ s : Fin p, f s) * (∑ t : Fin p, g t) := by
 dsimp only [cycConv]
 rw [Finset.sum_comm]
 have hinner : ∀ s : Fin p,
     ∑ r : Fin p, f s * g ⟨(r.val + p - s.val) % p, Nat.mod_lt _ hp⟩ = f s * ∑ t : Fin p, g t := by
   intro s; rw [← Finset.mul_sum]; congr 1
   refine Fintype.sum_equiv
     { toFun := fun r => ⟨(r.val + p - s.val) % p, Nat.mod_lt _ hp⟩
       invFun := fun t => ⟨(t.val + s.val) % p, Nat.mod_lt _ hp⟩
       left_inv := fun r => by
         apply Fin.ext; dsimp only
         have hr := r.isLt; have hs := s.isLt
         by_cases h : s.val ≤ r.val
         · rw [show r.val + p - s.val = (r.val - s.val) + p by omega, Nat.add_mod_right,
               Nat.mod_eq_of_lt (by omega : r.val - s.val < p), Nat.sub_add_cancel h, Nat.mod_eq_of_lt hr]
         · rw [Nat.mod_eq_of_lt (by omega : r.val + p - s.val < p),
               show r.val + p - s.val + s.val = r.val + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
       right_inv := fun t => by
         apply Fin.ext; dsimp only
         have ht := t.isLt; have hs := s.isLt
         by_cases h : t.val + s.val < p
         · rw [Nat.mod_eq_of_lt h, show t.val + s.val + p - s.val = t.val + p by omega,
               Nat.add_mod_right, Nat.mod_eq_of_lt ht]
         · rw [show t.val + s.val = (t.val + s.val - p) + p by omega, Nat.add_mod_right,
               Nat.mod_eq_of_lt (by omega : t.val + s.val - p < p),
               show t.val + s.val - p + p - s.val = t.val by omega, Nat.mod_eq_of_lt ht] }
     _ _ (fun _ => rfl)
 simp_rw [hinner]; rw [← Finset.sum_mul]
lemma sum_cycDelta {p : ℕ} (hp : 0 < p) : ∑ r : Fin p, cycDelta p r = 1 := by
 have h1 : ∀ r : Fin p, cycDelta p r = if r = ⟨0, hp⟩ then 1 else 0 := by
   intro r; dsimp only [cycDelta]
   by_cases hr : r.val = 0
   · rw [if_pos hr, if_pos (Fin.ext hr)]
   · rw [if_neg hr, if_neg (fun h => hr (congrArg Fin.val h))]
 simp_rw [h1]; simp
lemma sum_shiftPlus {n : ℕ} (hn : 0 < n) (a : ℝ) :
   ∑ r : Fin (2 * n), shiftPlus (n := n) a r = 1 + a := by
 have hp : 0 < 2 * n := by omega
 have h1lt : 1 < 2 * n := by omega
 have hsplit : ∀ r : Fin (2 * n), shiftPlus (n := n) a r =
     (if r = ⟨0, hp⟩ then (1 : ℝ) else 0) + (if r = ⟨1, h1lt⟩ then a else 0) := by
   intro r; dsimp only [shiftPlus]
   by_cases hr0 : r.val = 0
   · have hr1 : r.val ≠ 1 := by omega
     rw [if_pos hr0, if_neg hr1, if_pos (Fin.ext hr0), if_neg (fun h => hr1 (congrArg Fin.val h))]; ring
   · by_cases hr1 : r.val = 1
     · rw [if_neg hr0, if_pos hr1, if_neg (fun h => hr0 (congrArg Fin.val h)), if_pos (Fin.ext hr1)]; ring
     · rw [if_neg hr0, if_neg hr1, if_neg (fun h => hr0 (congrArg Fin.val h)),
           if_neg (fun h => hr1 (congrArg Fin.val h))]; ring
 simp_rw [hsplit]; rw [Finset.sum_add_distrib]; simp
lemma sum_shiftMinus {n : ℕ} (hn : 0 < n) (a : ℝ) :
   ∑ r : Fin (2 * n), shiftMinus (n := n) a r = 1 + a := by
 have hp : 0 < 2 * n := by omega
 have hmlt : 2 * n - 1 < 2 * n := by omega
 have hsplit : ∀ r : Fin (2 * n), shiftMinus (n := n) a r =
     (if r = ⟨0, hp⟩ then (1 : ℝ) else 0) + (if r = ⟨2 * n - 1, hmlt⟩ then a else 0) := by
   intro r; dsimp only [shiftMinus]
   by_cases hr0 : r.val = 0
   · have hrm : r.val ≠ 2 * n - 1 := by omega
     rw [if_pos hr0, if_neg hrm, if_pos (Fin.ext hr0), if_neg (fun h => hrm (congrArg Fin.val h))]; ring
   · by_cases hrm : r.val = 2 * n - 1
     · rw [if_neg hr0, if_pos hrm, if_neg (fun h => hr0 (congrArg Fin.val h)), if_pos (Fin.ext hrm)]; ring
     · rw [if_neg hr0, if_neg hrm, if_neg (fun h => hr0 (congrArg Fin.val h)),
           if_neg (fun h => hrm (congrArg Fin.val h))]; ring
 simp_rw [hsplit]; rw [Finset.sum_add_distrib]; simp
lemma sum_qProd_eq {n : ℕ} (hn : 0 < n) (q : ℝ) :
   ∀ N : ℕ, ∑ r : Fin (2 * n), qProd n q N r = ∏ k ∈ Finset.range N, (1 + q ^ (2 * k + 1)) ^ 2 := by
 intro N; induction N with
 | zero => simp [qProd, sum_cycDelta (by omega : 0 < 2 * n)]
 | succ N ih =>
   rw [Finset.prod_range_succ]
   dsimp only [qProd]
   rw [sum_cycConv (by omega), sum_cycConv (by omega), sum_shiftMinus hn, sum_shiftPlus hn, ih]
   ring
lemma sum_alt_qProd_eq {n : ℕ} (hn : 0 < n) (q : ℝ) :
   ∀ N : ℕ, ∑ r : Fin (2 * n), (-1 : ℝ) ^ r.val * qProd n q N r =
     ∏ k ∈ Finset.range N, (1 - q ^ (2 * k + 1)) ^ 2 := by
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
   rw [Finset.prod_range_succ]
   dsimp only [qProd]
   rw [sum_alt_cycConv, sum_alt_cycConv, sum_alt_shiftMinus hn, sum_alt_shiftPlus hn, ih]
   ring
lemma sum_qProd_pos {n : ℕ} (hn : 0 < n) {q : ℝ} (hq0 : 0 < q) (N : ℕ) :
   0 < ∑ r : Fin (2 * n), qProd n q N r := by
 rw [sum_qProd_eq hn q N]
 apply Finset.prod_pos
 intro k _
 have : 0 < q ^ (2 * k + 1) := pow_pos hq0 _
 positivity
noncomputable def Mq (q : ℝ) : ℝ :=
 Real.exp (4 * q / ((1 - q) * (1 - q ^ 2)))
lemma Mq_ge_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 1 ≤ Mq q := by
 dsimp only [Mq]
 have h1 : 0 < 1 - q := by linarith
 have h2 : 0 < 1 - q ^ 2 := by nlinarith
 exact Real.one_le_exp (by positivity)
noncomputable def qKernInv (n : ℕ) (q : ℝ) (N : ℕ) (r : Fin (2 * n)) : ℝ :=
 (∑ s : Fin (2 * n), qProd n q N s) * qInv n q N r
lemma qKernInv_mul_qKern {n : ℕ} (hn : 0 < n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ) :
   cycConv (qKernInv n q N) (qKern n q N) = cycDelta (2 * n) := by
 have hpos := sum_qProd_pos hn hq0 N
 ext r
 dsimp only [cycConv, qKernInv, qKern]
 have hsimp : ∀ s : Fin (2 * n),
     (∑ t : Fin (2 * n), qProd n q N t) * qInv n q N s *
       (qProd n q N ⟨(r.val + 2 * n - s.val) % (2 * n), Nat.mod_lt _ (by omega)⟩ /
         ∑ t : Fin (2 * n), qProd n q N t) =
     qInv n q N s * qProd n q N ⟨(r.val + 2 * n - s.val) % (2 * n), Nat.mod_lt _ (by omega)⟩ := by
   intro s; field_simp [ne_of_gt hpos]
 simp_rw [hsimp]
 exact congrFun (qInv_mul_qProd hn hq0 hq1 N) r
lemma qKernInv_sum_one {n : ℕ} (hn : 0 < n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ) :
   ∑ r : Fin (2 * n), qKernInv n q N r = 1 := by
 have h1 := sum_cycConv (by omega : 0 < 2 * n) (qKernInv n q N) (qKern n q N)
 rw [qKernInv_mul_qKern hn hq0 hq1 N, sum_cycDelta (by omega : 0 < 2 * n)] at h1
 have hqsum : ∑ r : Fin (2 * n), qKern n q N r = 1 := by
   dsimp only [qKern]; rw [← Finset.sum_div, div_self (ne_of_gt (sum_qProd_pos hn hq0 N))]
 rw [hqsum, mul_one] at h1
 exact h1.symm
lemma qInv_l1Norm_eq {n : ℕ} (hn : 0 < n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ) :
   l1Norm (qInv n q N) = 1 / ∑ r : Fin (2 * n), (-1 : ℝ) ^ r.val * qProd n q N r := by
 have halt : l1Norm (qInv n q N) = ∑ r : Fin (2 * n), (-1 : ℝ) ^ r.val * qInv n q N r :=
   AltSign_sum_abs (altSign_qInv hn hq0 hq1 N)
 have hprod : (∑ r : Fin (2 * n), (-1 : ℝ) ^ r.val * qInv n q N r) *
     (∑ r : Fin (2 * n), (-1 : ℝ) ^ r.val * qProd n q N r) = 1 := by
   rw [← sum_alt_cycConv, qInv_mul_qProd hn hq0 hq1 N]
   have hp : 0 < 2 * n := by omega
   dsimp only [cycDelta]
   have h0 : ∀ r : Fin (2 * n), (-1 : ℝ) ^ r.val * (if r.val = 0 then (1 : ℝ) else 0) =
       if r = ⟨0, hp⟩ then 1 else 0 := by
     intro r; by_cases hr : r.val = 0
     · rw [if_pos hr, if_pos (Fin.ext hr), hr]; norm_num
     · rw [if_neg hr, if_neg (fun h => hr (congrArg Fin.val h)), mul_zero]
   simp_rw [h0]; simp
 have hpos := sum_alt_qProd_pos hn hq0 hq1 N
 rw [halt, eq_div_iff (ne_of_gt hpos)]
 exact hprod
lemma qKernInv_l1Norm_le {n : ℕ} (hn : 0 < n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ) :
   l1Norm (qKernInv n q N) ≤ Mq q := by
 have hSpos := sum_qProd_pos hn hq0 N
 have hApos := sum_alt_qProd_pos hn hq0 hq1 N
 have hl1 : l1Norm (qKernInv n q N) =
     (∑ s : Fin (2 * n), qProd n q N s) / (∑ s : Fin (2 * n), (-1 : ℝ) ^ s.val * qProd n q N s) := by
   change l1Norm (fun r => (∑ s : Fin (2 * n), qProd n q N s) * qInv n q N r) = _
   rw [l1Norm_smul, abs_of_pos hSpos, qInv_l1Norm_eq hn hq0 hq1 N, mul_one_div]
 rw [hl1, sum_qProd_eq hn q N, sum_alt_qProd_eq hn q N, ← Finset.prod_div_distrib]
 have hterm : ∀ k ∈ Finset.range N,
     (1 + q ^ (2 * k + 1)) ^ 2 / (1 - q ^ (2 * k + 1)) ^ 2 ≤
     Real.exp (4 / (1 - q) * q ^ (2 * k + 1)) := by
   intro k _
   set x := q ^ (2 * k + 1)
   have hx0 : 0 < x := pow_pos hq0 _
   have hxq : x ≤ q := by
     have : q ^ (2 * k + 1) ≤ q ^ 1 := pow_le_pow_of_le_one (le_of_lt hq0) (le_of_lt hq1) (by omega)
     simpa using this
   have hx1 : x < 1 := lt_of_le_of_lt hxq hq1
   have h1q : 0 < 1 - q := by linarith
   have h1x : 0 < 1 - x := by linarith
   have hstep1 : (1 + x) / (1 - x) ≤ 1 + 2 / (1 - q) * x := by
     rw [div_le_iff₀ h1x]
     have : 2 * x / (1 - x) ≤ 2 * x / (1 - q) :=
       div_le_div_of_nonneg_left (by positivity) h1q (by linarith)
     have hmul : 2 * x ≤ (2 / (1 - q) * x) * (1 - x) := by
       have h2 : 1 - q ≤ 1 - x := by linarith
       have h3 : 2 * x * (1 - q) ≤ 2 * x * (1 - x) := mul_le_mul_of_nonneg_left h2 (by positivity)
       have h4 : (2 / (1 - q) * x) * (1 - x) = (2 * x * (1 - x)) / (1 - q) := by ring
       rw [h4, le_div_iff₀ h1q]; linarith
     linarith
   have hstep2 : 1 + 2 / (1 - q) * x ≤ Real.exp (2 / (1 - q) * x) := by
     linarith [Real.add_one_le_exp (2 / (1 - q) * x)]
   have hstep3 : (1 + x) / (1 - x) ≤ Real.exp (2 / (1 - q) * x) := le_trans hstep1 hstep2
   have hnn : 0 ≤ (1 + x) / (1 - x) := by positivity
   calc (1 + x) ^ 2 / (1 - x) ^ 2 = ((1 + x) / (1 - x)) ^ 2 := by rw [div_pow]
     _ ≤ (Real.exp (2 / (1 - q) * x)) ^ 2 := pow_le_pow_left₀ hnn hstep3 2
     _ = Real.exp (4 / (1 - q) * x) := by rw [← Real.exp_nat_mul]; congr 1; ring
 have hprod_le : ∏ k ∈ Finset.range N, (1 + q ^ (2 * k + 1)) ^ 2 / (1 - q ^ (2 * k + 1)) ^ 2 ≤
     ∏ k ∈ Finset.range N, Real.exp (4 / (1 - q) * q ^ (2 * k + 1)) := by
   exact prod_le_prod_real _ _ _ (fun k _ => by positivity) hterm
 have hsum_geom : ∑ k ∈ Finset.range N, q ^ (2 * k + 1) ≤ q / (1 - q ^ 2) := by
   have h1 : ∀ k : ℕ, q ^ (2 * k + 1) = q * (q ^ 2) ^ k := fun k => by
     rw [pow_succ, pow_mul]; ring
   simp_rw [h1, ← Finset.mul_sum]
   have hq2_lt : q ^ 2 < 1 := by nlinarith
   have hgeom : ∑ k ∈ Finset.range N, (q ^ 2) ^ k ≤ 1 / (1 - q ^ 2) := by
     rw [geom_sum_eq (ne_of_lt hq2_lt)]
     have hden : 0 < 1 - q ^ 2 := by linarith
     rw [show ((q ^ 2) ^ N - 1) / (q ^ 2 - 1) = (1 - (q ^ 2) ^ N) / (1 - q ^ 2) by
       have : q ^ 2 - 1 = -(1 - q ^ 2) := by ring
       rw [this, div_neg, ← neg_div]; congr 1; ring]
     exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (sq_nonneg q) N]) (le_of_lt hden)
   calc q * ∑ k ∈ Finset.range N, (q ^ 2) ^ k ≤ q * (1 / (1 - q ^ 2)) :=
         mul_le_mul_of_nonneg_left hgeom (le_of_lt hq0)
     _ = q / (1 - q ^ 2) := by ring
 calc ∏ k ∈ Finset.range N, (1 + q ^ (2 * k + 1)) ^ 2 / (1 - q ^ (2 * k + 1)) ^ 2
     ≤ ∏ k ∈ Finset.range N, Real.exp (4 / (1 - q) * q ^ (2 * k + 1)) := hprod_le
   _ = Real.exp (∑ k ∈ Finset.range N, (4 / (1 - q) * q ^ (2 * k + 1))) := (Real.exp_sum _ _).symm
   _ = Real.exp (4 / (1 - q) * ∑ k ∈ Finset.range N, q ^ (2 * k + 1)) := by rw [Finset.mul_sum]
   _ ≤ Real.exp (4 / (1 - q) * (q / (1 - q ^ 2))) := by
       apply Real.exp_le_exp.mpr
       have h1q : 0 < 1 - q := by linarith
       exact mul_le_mul_of_nonneg_left hsum_geom (by positivity)
   _ = Mq q := by
       dsimp only [Mq]; congr 1
       have h1 : 1 - q ≠ 0 := by linarith
       have h2 : 1 - q ^ 2 ≠ 0 := by nlinarith
       field_simp [h1, h2]
lemma qInv_l1Norm_le {n : ℕ} (hn : 0 < n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ) :
   l1Norm (qInv n q N) ≤ Mq q := by
 have h1 : 1 ≤ ∑ s : Fin (2 * n), qProd n q N s := by
   rw [sum_qProd_eq hn q N]
   have hconst : (1 : ℝ) = ∏ _k ∈ Finset.range N, (1 : ℝ) := by simp
   rw [hconst]
   exact prod_le_prod_real _ _ _ (fun _ _ => zero_le_one) fun k _ => by
     have : 0 ≤ q ^ (2 * k + 1) := by positivity
     nlinarith
 have h2 := qKernInv_l1Norm_le hn hq0 hq1 N
 change l1Norm (fun r => (∑ s : Fin (2 * n), qProd n q N s) * qInv n q N r) ≤ Mq q at h2
 rw [l1Norm_smul, abs_of_pos (sum_qProd_pos hn hq0 N)] at h2
 have hnn := l1Norm_nonneg (qInv n q N)
 nlinarith
def IsEvenFin {p : ℕ} (f : Fin p → ℝ) : Prop :=
 ∀ r : Fin p, f ⟨(p - r.val) % p, Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 r))⟩ = f r
lemma cycConv_even {p : ℕ} (hp : 0 < p) {f g : Fin p → ℝ}
   (hf : IsEvenFin f) (hg : IsEvenFin g) : IsEvenFin (cycConv f g) := by
 intro r
 dsimp only [cycConv]
 refine Fintype.sum_equiv
   { toFun := fun s => ⟨(p - s.val) % p, Nat.mod_lt _ hp⟩
     invFun := fun s => ⟨(p - s.val) % p, Nat.mod_lt _ hp⟩
     left_inv := fun s => by
       apply Fin.ext; dsimp only; have hs := s.isLt
       by_cases h0 : s.val = 0
       · simp [h0]
       · rw [Nat.mod_eq_of_lt (by omega : p - s.val < p), show p - (p - s.val) = s.val by omega, Nat.mod_eq_of_lt hs]
     right_inv := fun s => by
       apply Fin.ext; dsimp only; have hs := s.isLt
       by_cases h0 : s.val = 0
       · simp [h0]
       · rw [Nat.mod_eq_of_lt (by omega : p - s.val < p), show p - (p - s.val) = s.val by omega, Nat.mod_eq_of_lt hs] }
   _ _ ?_
 intro s
 dsimp only [Equiv.coe_fn_mk]
 rw [hf s]
 congr 1
 have harg : (⟨((p - r.val) % p + p - s.val) % p, Nat.mod_lt _ hp⟩ : Fin p) =
     ⟨(p - ((r.val + p - (p - s.val) % p) % p)) % p, Nat.mod_lt _ hp⟩ := by
   apply Fin.ext; dsimp only
   have hr := r.isLt; have hs := s.isLt
   have hmod_neg : ∀ x : ℕ, x < p → (p - x) % p = if x = 0 then 0 else p - x := fun x hx => by
     split_ifs with h0
     · simp [h0]
     · exact Nat.mod_eq_of_lt (by omega)
   have hsum_mod : (((p - r.val) % p + p - s.val) % p + ((r.val + p - (p - s.val) % p) % p)) % p = 0 := by
     rw [Nat.add_mod_mod, Nat.mod_add_mod]
     rw [hmod_neg r.val hr, hmod_neg s.val hs]
     split_ifs with h1 h2 h2
     · rw [h1, h2]; simp
     · rw [h1, show 0 + p - s.val + (0 + p - (p - s.val)) = p by omega, Nat.mod_self]
     · rw [h2, show p - r.val + p - 0 + (r.val + p - 0) = 3 * p by omega, Nat.mul_mod_left]
     · rw [show p - r.val + p - s.val + (r.val + p - (p - s.val)) = 2 * p by omega, Nat.mul_mod_left]
   set A := ((p - r.val) % p + p - s.val) % p
   set B := (r.val + p - (p - s.val) % p) % p
   have hA : A < p := Nat.mod_lt _ hp
   have hB : B < p := Nat.mod_lt _ hp
   by_cases hB0 : B = 0
   · rw [hB0, Nat.sub_zero, Nat.mod_self]
     rw [hB0, Nat.add_zero, Nat.mod_eq_of_lt hA] at hsum_mod
     exact hsum_mod
   · rw [Nat.mod_eq_of_lt (by omega : p - B < p)]
     have hAB : A + B = p := by
       have hlt : A + B < 2 * p := by omega
       by_cases hlt1 : A + B < p
       · rw [Nat.mod_eq_of_lt hlt1] at hsum_mod; omega
       · rw [show A + B = (A + B - p) + p by omega, Nat.add_mod_right,
             Nat.mod_eq_of_lt (by omega : A + B - p < p)] at hsum_mod; omega
     omega
 rw [harg]; exact hg ⟨(r.val + p - (p - s.val) % p) % p, Nat.mod_lt _ hp⟩
lemma invPlus_invMinus_even {n : ℕ} (hn : 0 < n) (a : ℝ) :
   IsEvenFin (cycConv (invPlus (n := n) a) (invMinus (n := n) a)) := by
 have hp : 0 < 2 * n := by omega
 have hinv_sym : ∀ u : Fin (2 * n),
     invMinus (n := n) a u = invPlus (n := n) a ⟨(2 * n - u.val) % (2 * n), Nat.mod_lt _ hp⟩ := by
   intro u; dsimp only [invMinus, invPlus]
   have hu := u.isLt
   by_cases h0 : u.val = 0
   · simp [h0]
   · rw [Nat.mod_eq_of_lt (by omega : 2 * n - u.val < 2 * n)]
     have hpar : (-1 : ℝ) ^ (2 * n - u.val) = (-1 : ℝ) ^ u.val := by
       have h1 : (-1 : ℝ) ^ (2 * n - u.val) * (-1 : ℝ) ^ u.val = 1 := by
         rw [← pow_add, Nat.sub_add_cancel (le_of_lt hu), pow_mul]; norm_num
       rcases neg_one_pow_eq_or ℝ u.val with h | h <;> rw [h] at h1 ⊢ <;> linarith
     rw [hpar]
 have hinv_sym2 : ∀ u : Fin (2 * n),
     invPlus (n := n) a u = invMinus (n := n) a ⟨(2 * n - u.val) % (2 * n), Nat.mod_lt _ hp⟩ := by
   intro u; rw [hinv_sym]; congr 1; apply Fin.ext; dsimp only; have hu := u.isLt
   by_cases h0 : u.val = 0
   · simp [h0]
   · rw [Nat.mod_eq_of_lt (by omega : 2 * n - u.val < 2 * n), show 2 * n - (2 * n - u.val) = u.val by omega,
         Nat.mod_eq_of_lt hu]
 intro r
 conv_lhs => rw [cycConv_comm (invPlus (n := n) a) (invMinus (n := n) a)]
 dsimp only [cycConv]
 refine Fintype.sum_equiv
   { toFun := fun s => ⟨(2 * n - s.val) % (2 * n), Nat.mod_lt _ hp⟩
     invFun := fun s => ⟨(2 * n - s.val) % (2 * n), Nat.mod_lt _ hp⟩
     left_inv := fun s => by
       apply Fin.ext; dsimp only; have hs := s.isLt
       by_cases h0 : s.val = 0
       · simp [h0]
       · rw [Nat.mod_eq_of_lt (by omega : 2 * n - s.val < 2 * n), show 2 * n - (2 * n - s.val) = s.val by omega,
             Nat.mod_eq_of_lt hs]
     right_inv := fun s => by
       apply Fin.ext; dsimp only; have hs := s.isLt
       by_cases h0 : s.val = 0
       · simp [h0]
       · rw [Nat.mod_eq_of_lt (by omega : 2 * n - s.val < 2 * n), show 2 * n - (2 * n - s.val) = s.val by omega,
             Nat.mod_eq_of_lt hs] }
   _ _ ?_
 intro s; dsimp only [Equiv.coe_fn_mk]
 rw [hinv_sym s]
 congr 1
 rw [hinv_sym2]
 congr 1
 apply Fin.ext; dsimp only
 have hr := r.isLt; have hs := s.isLt
 have hmod_neg : ∀ x : ℕ, x < 2 * n → (2 * n - x) % (2 * n) = if x = 0 then 0 else 2 * n - x := fun x hx => by
   split_ifs with h0
   · simp [h0]
   · exact Nat.mod_eq_of_lt (by omega)
 have hsum_mod : (((2 * n - r.val) % (2 * n) + 2 * n - s.val) % (2 * n) +
     ((r.val + 2 * n - (2 * n - s.val) % (2 * n)) % (2 * n))) % (2 * n) = 0 := by
   rw [Nat.add_mod_mod, Nat.mod_add_mod, hmod_neg r.val hr, hmod_neg s.val hs]
   split_ifs with h1 h2 h2
   · rw [h1, h2]; simp
   · rw [h1, show 0 + 2 * n - s.val + (0 + 2 * n - (2 * n - s.val)) = 2 * n by omega, Nat.mod_self]
   · rw [h2, show 2 * n - r.val + 2 * n - 0 + (r.val + 2 * n - 0) = 3 * (2 * n) by omega, Nat.mul_mod_left]
   · rw [show 2 * n - r.val + 2 * n - s.val + (r.val + 2 * n - (2 * n - s.val)) = 2 * (2 * n) by omega, Nat.mul_mod_left]
 set A := ((2 * n - r.val) % (2 * n) + 2 * n - s.val) % (2 * n)
 set B := (r.val + 2 * n - (2 * n - s.val) % (2 * n)) % (2 * n)
 have hA : A < 2 * n := Nat.mod_lt _ hp
 have hB : B < 2 * n := Nat.mod_lt _ hp
 by_cases hB0 : B = 0
 · rw [hB0, Nat.add_zero, Nat.mod_eq_of_lt hA] at hsum_mod
   rw [hB0, hsum_mod, Nat.sub_zero, Nat.mod_self]
 · have hAB : A + B = 2 * n := by
     have hlt : A + B < 2 * (2 * n) := by omega
     by_cases hlt1 : A + B < 2 * n
     · rw [Nat.mod_eq_of_lt hlt1] at hsum_mod; omega
     · rw [show A + B = (A + B - 2 * n) + 2 * n by omega, Nat.add_mod_right,
           Nat.mod_eq_of_lt (by omega : A + B - 2 * n < 2 * n)] at hsum_mod; omega
   rw [show 2 * n - A = B by omega, Nat.mod_eq_of_lt hB]
lemma qInv_even {n : ℕ} (hn : 0 < n) (q : ℝ) :
   ∀ N : ℕ, IsEvenFin (qInv n q N) := by
 intro N; induction N with
 | zero =>
   intro r; dsimp only [qInv, cycDelta]
   have hr := r.isLt
   by_cases h0 : r.val = 0
   · simp [h0]
   · have hne : (2 * n - r.val) % (2 * n) ≠ 0 := by
       rw [Nat.mod_eq_of_lt (by omega : 2 * n - r.val < 2 * n)]; omega
     rw [if_neg hne, if_neg h0]
 | succ N ih =>
   dsimp only [qInv]
   rw [← cycConv_assoc]
   exact cycConv_even (by omega) (invPlus_invMinus_even hn _) ih
lemma qKernInv_even {n : ℕ} (hn : 0 < n) (q : ℝ) (N : ℕ) :
   IsEvenFin (qKernInv n q N) := by
 intro r; dsimp only [qKernInv]; rw [qInv_even hn q N r]
lemma amgm_fin {m : ℕ} (hm : 0 < m) (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i) :
   ∏ i : Fin m, a i ≤ (∑ i : Fin m, a i ^ m) / (m : ℝ) := by
 have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
 by_cases hzero : ∃ i : Fin m, a i = 0
 · obtain ⟨i0, hi0⟩ := hzero
   have hprod0 : ∏ i : Fin m, a i = 0 := Finset.prod_eq_zero (Finset.mem_univ i0) hi0
   rw [hprod0]
   exact div_nonneg (Finset.sum_nonneg fun i _ => pow_nonneg (ha i) m) (le_of_lt hm_pos)
 · push_neg at hzero
   have hpos : ∀ i : Fin m, 0 < a i := fun i => lt_of_le_of_ne (ha i) (Ne.symm (hzero i))
   set M : ℝ := (∑ i : Fin m, a i ^ m) / (m : ℝ)
   have hMpos : 0 < M := by
     have : 0 < ∑ i : Fin m, a i ^ m :=
       Finset.sum_pos (fun i _ => pow_pos (hpos i) m) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
     exact div_pos this hm_pos
   have hprod_le : (∏ i : Fin m, a i) ^ m ≤ M ^ m := by
     have hdiv : (∏ i : Fin m, a i) ^ m / M ^ m ≤ 1 := by
       calc (∏ i : Fin m, a i) ^ m / M ^ m
           = ∏ i : Fin m, (a i ^ m / M) := by
             rw [← Finset.prod_pow, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
         _ ≤ ∏ i : Fin m, Real.exp (a i ^ m / M - 1) := by
             exact prod_le_prod_real _ _ _ (fun i _ => div_nonneg (pow_nonneg (ha i) m) (le_of_lt hMpos))
               (fun i _ => by linarith [Real.add_one_le_exp (a i ^ m / M - 1)])
         _ = Real.exp (∑ i : Fin m, (a i ^ m / M - 1)) := (Real.exp_sum _ _).symm
         _ = Real.exp 0 := by
             congr 1
             rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
                 Fintype.card_fin, nsmul_eq_mul, mul_one]
             dsimp only [M]
             field_simp [ne_of_gt hm_pos]
             have hSpos : ∑ i : Fin m, a i ^ m ≠ 0 :=
               ne_of_gt (Finset.sum_pos (fun i _ => pow_pos (hpos i) m) ⟨⟨0, hm⟩, Finset.mem_univ _⟩)
             field_simp [hSpos]; ring
         _ = 1 := Real.exp_zero
     exact (div_le_one (pow_pos hMpos m)).mp hdiv
   have hnn1 : 0 ≤ ∏ i : Fin m, a i := Finset.prod_nonneg fun i _ => ha i
   by_contra hgt
   push_neg at hgt
   have := pow_lt_pow_left₀ hgt (le_of_lt hMpos) (Nat.ne_of_gt hm)
   linarith
lemma unshiftedMass_sum_le_scale {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
   (w : Fin m → Fin (2 * n)) :
   ∑ t : Fin (2 * n), ∏ i : Fin m,
       (KshiftMod n ⟨(t.val + 2 * n - (w i).val) % (2 * n), Nat.mod_lt _ (by omega)⟩ : ℝ) ≤
     ∑ t : Fin (2 * n), (KshiftMod n t : ℝ) ^ m := by
 have hp : 0 < 2 * n := by omega
 have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
 calc ∑ t : Fin (2 * n), ∏ i : Fin m,
         (KshiftMod n ⟨(t.val + 2 * n - (w i).val) % (2 * n), Nat.mod_lt _ hp⟩ : ℝ)
     ≤ ∑ t : Fin (2 * n),
         (∑ i : Fin m, (KshiftMod n ⟨(t.val + 2 * n - (w i).val) % (2 * n), Nat.mod_lt _ hp⟩ : ℝ) ^ m) /
           (m : ℝ) :=
       Finset.sum_le_sum fun t _ => amgm_fin hm _ (fun _ => Nat.cast_nonneg _)
   _ = (∑ i : Fin m, ∑ t : Fin (2 * n),
         (KshiftMod n ⟨(t.val + 2 * n - (w i).val) % (2 * n), Nat.mod_lt _ hp⟩ : ℝ) ^ m) / (m : ℝ) := by
       rw [← Finset.sum_div, Finset.sum_comm]
   _ = (∑ _i : Fin m, ∑ t : Fin (2 * n), (KshiftMod n t : ℝ) ^ m) / (m : ℝ) := by
       congr 1; apply Finset.sum_congr rfl; intro i _
       let e : Fin (2 * n) ≃ Fin (2 * n) :=
         { toFun := fun t => ⟨(t.val + 2 * n - (w i).val) % (2 * n), Nat.mod_lt _ hp⟩
           invFun := fun s => ⟨(s.val + (w i).val) % (2 * n), Nat.mod_lt _ hp⟩
           left_inv := fun t => by
             apply Fin.ext; dsimp only; have ht := t.isLt; have hw := (w i).isLt
             by_cases h : (w i).val ≤ t.val
             · rw [show t.val + 2 * n - (w i).val = (t.val - (w i).val) + 2 * n by omega, Nat.add_mod_right,
                   Nat.mod_eq_of_lt (by omega : t.val - (w i).val < 2 * n), Nat.sub_add_cancel h, Nat.mod_eq_of_lt ht]
             · rw [Nat.mod_eq_of_lt (by omega : t.val + 2 * n - (w i).val < 2 * n),
                   show t.val + 2 * n - (w i).val + (w i).val = t.val + 2 * n by omega, Nat.add_mod_right,
                   Nat.mod_eq_of_lt ht]
           right_inv := fun s => by
             apply Fin.ext; dsimp only; have hs := s.isLt; have hw := (w i).isLt
             by_cases h : s.val + (w i).val < 2 * n
             · rw [Nat.mod_eq_of_lt h, show s.val + (w i).val + 2 * n - (w i).val = s.val + 2 * n by omega,
                   Nat.add_mod_right, Nat.mod_eq_of_lt hs]
             · rw [show s.val + (w i).val = (s.val + (w i).val - 2 * n) + 2 * n by omega, Nat.add_mod_right,
                   Nat.mod_eq_of_lt (by omega : s.val + (w i).val - 2 * n < 2 * n),
                   show s.val + (w i).val - 2 * n + 2 * n - (w i).val = s.val by omega, Nat.mod_eq_of_lt hs] }
       exact Fintype.sum_equiv e _ _ (fun _ => rfl)
   _ = ∑ t : Fin (2 * n), (KshiftMod n t : ℝ) ^ m := by
       rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
           mul_div_cancel_left₀ _ (ne_of_gt hm_pos)]
noncomputable def uMass {n m : ℕ} (hn : 0 < n) (w : Fin m → Fin (2 * n)) (t : Fin (2 * n)) : ℝ :=
 ∏ i : Fin m, (KshiftMod n ⟨((t.val + 2 * n - (w i).val) + n) % (2 * n), Nat.mod_lt _ (by omega)⟩ : ℝ)
noncomputable def uScale {n : ℕ} (hn : 0 < n) (m : ℕ) : ℝ :=
 ∑ t : Fin (2 * n), (KshiftMod n t : ℝ) ^ m
lemma uScale_pos {n : ℕ} (hn : 0 < n) (m : ℕ) : 0 < uScale hn m :=
 gKern_denom_pos hn
noncomputable def uReading {n m : ℕ} (hn : 0 < n) (x : Fin (2 * n) → ℝ)
   (w : Fin m → Fin (2 * n)) : ℝ :=
 (∑ t : Fin (2 * n), x t * uMass hn w t) / uScale hn m
lemma uMass_sum_le_uScale {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
   (w : Fin m → Fin (2 * n)) :
   ∑ t : Fin (2 * n), uMass hn w t ≤ uScale hn m := by
 have hp : 0 < 2 * n := by omega
 have hshift : ∑ t : Fin (2 * n), uMass hn w t =
     ∑ s : Fin (2 * n), ∏ i : Fin m,
       (KshiftMod n ⟨(s.val + 2 * n - (w i).val) % (2 * n), Nat.mod_lt _ hp⟩ : ℝ) := by
   dsimp only [uMass]
   refine Fintype.sum_equiv
     { toFun := fun t => ⟨(t.val + n) % (2 * n), Nat.mod_lt _ hp⟩
       invFun := fun s => ⟨(s.val + n) % (2 * n), Nat.mod_lt _ hp⟩
       left_inv := fun t => by
         apply Fin.ext; dsimp only; have ht := t.isLt
         by_cases h : t.val < n
         · rw [Nat.mod_eq_of_lt (by omega : t.val + n < 2 * n),
               show t.val + n + n = t.val + 2 * n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
         · rw [show t.val + n = (t.val - n) + 2 * n by omega, Nat.add_mod_right,
               Nat.mod_eq_of_lt (by omega : t.val - n < 2 * n), Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt ht]
       right_inv := fun s => by
         apply Fin.ext; dsimp only; have hs := s.isLt
         by_cases h : s.val < n
         · rw [Nat.mod_eq_of_lt (by omega : s.val + n < 2 * n),
               show s.val + n + n = s.val + 2 * n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hs]
         · rw [show s.val + n = (s.val - n) + 2 * n by omega, Nat.add_mod_right,
               Nat.mod_eq_of_lt (by omega : s.val - n < 2 * n), Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hs] }
     _ _ ?_
   intro t; apply Finset.prod_congr rfl; intro i _; congr 2; apply Fin.ext; dsimp only [Equiv.coe_fn_mk]
   have ht := t.isLt; have hw := (w i).isLt
   by_cases h : t.val < n
   · rw [Nat.mod_eq_of_lt (by omega : t.val + n < 2 * n)]
     congr 1; omega
   · rw [show t.val + n = (t.val - n) + 2 * n by omega, Nat.add_mod_right,
         Nat.mod_eq_of_lt (by omega : t.val - n < 2 * n),
         show t.val + 2 * n - (w i).val + n = (t.val - n + 2 * n - (w i).val) + 2 * n by omega,
         Nat.add_mod_right]
 rw [hshift]
 exact unshiftedMass_sum_le_scale hn hm w
def shiftByN {n : ℕ} (hn : 0 < n) (x : Fin (2 * n) → ℝ) : Fin (2 * n) → ℝ :=
 fun s => x ⟨(s.val + n) % (2 * n), Nat.mod_lt _ (by omega)⟩
lemma shiftByN_inv {n : ℕ} (hn : 0 < n) (x : Fin (2 * n) → ℝ) :
   shiftByN hn (shiftByN hn x) = x := by
 ext t; dsimp only [shiftByN]; congr 1; apply Fin.ext; dsimp only; have ht := t.isLt
 by_cases h : t.val < n
 · rw [Nat.mod_eq_of_lt (by omega : t.val + n < 2 * n),
       show t.val + n + n = t.val + 2 * n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
 · rw [show t.val + n = (t.val - n) + 2 * n by omega, Nat.add_mod_right,
       Nat.mod_eq_of_lt (by omega : t.val - n < 2 * n), Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt ht]
lemma sum_shiftByN {n : ℕ} (hn : 0 < n) (x : Fin (2 * n) → ℝ) :
   ∑ s : Fin (2 * n), shiftByN hn x s = ∑ t : Fin (2 * n), x t := by
 have hp : 0 < 2 * n := by omega
 refine Fintype.sum_equiv
   { toFun := fun s => ⟨(s.val + n) % (2 * n), Nat.mod_lt _ hp⟩
     invFun := fun t => ⟨(t.val + n) % (2 * n), Nat.mod_lt _ hp⟩
     left_inv := fun s => by
       apply Fin.ext; dsimp only; have hs := s.isLt
       by_cases h : s.val < n
       · rw [Nat.mod_eq_of_lt (by omega : s.val + n < 2 * n),
             show s.val + n + n = s.val + 2 * n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hs]
       · rw [show s.val + n = (s.val - n) + 2 * n by omega, Nat.add_mod_right,
             Nat.mod_eq_of_lt (by omega : s.val - n < 2 * n), Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hs]
     right_inv := fun t => by
       apply Fin.ext; dsimp only; have ht := t.isLt
       by_cases h : t.val < n
       · rw [Nat.mod_eq_of_lt (by omega : t.val + n < 2 * n),
             show t.val + n + n = t.val + 2 * n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
       · rw [show t.val + n = (t.val - n) + 2 * n by omega, Nat.add_mod_right,
             Nat.mod_eq_of_lt (by omega : t.val - n < 2 * n), Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt ht] }
   _ _ (fun _ => rfl)
lemma norm_shiftByN {n : ℕ} (hn : 0 < n) (x : Fin (2 * n) → ℝ) :
   ‖shiftByN hn x‖ = ‖x‖ := by
 have hp : 0 < 2 * n := by omega
 have hle : ∀ y : Fin (2 * n) → ℝ, ‖shiftByN hn y‖ ≤ ‖y‖ := fun y =>
   (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun s => norm_le_pi_norm y _
 exact le_antisymm (hle x) (by simpa only [shiftByN_inv hn x] using hle (shiftByN hn x))
lemma uReading_const_eq_cycConv {n m : ℕ} (hn : 0 < n) (x : Fin (2 * n) → ℝ)
   (j : Fin (2 * n)) :
   uReading hn x (fun _ : Fin m => j) = cycConv (gKern n m) (shiftByN hn x) j := by
 have hp : 0 < 2 * n := by omega
 rw [cycConv_comm (gKern n m) (shiftByN hn x)]
 dsimp only [uReading, uMass, uScale, cycConv]
 rw [Finset.sum_div]
 refine Fintype.sum_equiv
   { toFun := fun t => ⟨(t.val + n) % (2 * n), Nat.mod_lt _ hp⟩
     invFun := fun s => ⟨(s.val + n) % (2 * n), Nat.mod_lt _ hp⟩
     left_inv := fun t => by
       apply Fin.ext; dsimp only; have ht := t.isLt
       by_cases h : t.val < n
       · rw [Nat.mod_eq_of_lt (by omega : t.val + n < 2 * n),
             show t.val + n + n = t.val + 2 * n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
       · rw [show t.val + n = (t.val - n) + 2 * n by omega, Nat.add_mod_right,
             Nat.mod_eq_of_lt (by omega : t.val - n < 2 * n), Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt ht]
     right_inv := fun s => by
       apply Fin.ext; dsimp only; have hs := s.isLt
       by_cases h : s.val < n
       · rw [Nat.mod_eq_of_lt (by omega : s.val + n < 2 * n),
             show s.val + n + n = s.val + 2 * n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hs]
       · rw [show s.val + n = (s.val - n) + 2 * n by omega, Nat.add_mod_right,
             Nat.mod_eq_of_lt (by omega : s.val - n < 2 * n), Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hs] }
   _ _ ?_
 intro t
 dsimp only [shiftByN, Equiv.coe_fn_mk]
 have htx : x ⟨((t.val + n) % (2 * n) + n) % (2 * n), Nat.mod_lt _ hp⟩ = x t := by
   congr 1; apply Fin.ext; dsimp only; have ht := t.isLt
   by_cases h : t.val < n
   · rw [Nat.mod_eq_of_lt (by omega : t.val + n < 2 * n),
         show t.val + n + n = t.val + 2 * n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
   · rw [show t.val + n = (t.val - n) + 2 * n by omega, Nat.add_mod_right,
         Nat.mod_eq_of_lt (by omega : t.val - n < 2 * n), Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt ht]
 rw [htx]
 have hprod : (∏ _i : Fin m, (KshiftMod n ⟨((t.val + 2 * n - j.val) + n) % (2 * n), Nat.mod_lt _ hp⟩ : ℝ)) =
     (KshiftMod n ⟨((t.val + 2 * n - j.val) + n) % (2 * n), Nat.mod_lt _ hp⟩ : ℝ) ^ m := by
   rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
 change x t * (∏ _i : Fin m, (KshiftMod n ⟨((t.val + 2 * n - j.val) + n) % (2 * n), Nat.mod_lt _ hp⟩ : ℝ)) / _ = _
 rw [hprod]
 have hg_eq : (KshiftMod n ⟨((t.val + 2 * n - j.val) + n) % (2 * n), Nat.mod_lt _ hp⟩ : ℝ) ^ m /
       ∑ s : Fin (2 * n), (KshiftMod n s : ℝ) ^ m =
     gKern n m ⟨(j.val + 2 * n - (t.val + n) % (2 * n)) % (2 * n), Nat.mod_lt _ hp⟩ := by
   change gKern n m ⟨((t.val + 2 * n - j.val) + n) % (2 * n), Nat.mod_lt _ hp⟩ =
     gKern n m ⟨(j.val + 2 * n - (t.val + n) % (2 * n)) % (2 * n), Nat.mod_lt _ hp⟩
   rw [← gKern_even hn ⟨(j.val + 2 * n - (t.val + n) % (2 * n)) % (2 * n), Nat.mod_lt _ hp⟩]
   congr 1; apply Fin.ext; dsimp only
   have ht := t.isLt; have hj := j.isLt
   set S := (t.val + n) % (2 * n)
   have hS : S < 2 * n := Nat.mod_lt _ hp
   set A := (j.val + 2 * n - S) % (2 * n)
   have hA : A < 2 * n := Nat.mod_lt _ hp
   set B := (t.val + 2 * n - j.val + n) % (2 * n)
   have hB : B < 2 * n := Nat.mod_lt _ hp
   have hS_eq : S = if t.val < n then t.val + n else t.val - n := by
     dsimp only [S]; split_ifs with h
     · exact Nat.mod_eq_of_lt (by omega)
     · rw [show t.val + n = (t.val - n) + 2 * n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
   have hAB_mod : (A + B) % (2 * n) = 0 := by
     dsimp only [A, B]
     rw [Nat.mod_add_mod, Nat.add_mod_mod, hS_eq]
     split_ifs with h
     · rw [show j.val + 2 * n - (t.val + n) + (t.val + 2 * n - j.val + n) = 2 * (2 * n) by omega, Nat.mul_mod_left]
     · rw [show j.val + 2 * n - (t.val - n) + (t.val + 2 * n - j.val + n) = 3 * (2 * n) by omega, Nat.mul_mod_left]
   by_cases hA0 : A = 0
   · rw [hA0, Nat.sub_zero, Nat.mod_self]
     rw [hA0, zero_add, Nat.mod_eq_of_lt hB] at hAB_mod
     exact hAB_mod
   · rw [Nat.mod_eq_of_lt (by omega : 2 * n - A < 2 * n)]
     have hAB : A + B = 2 * n := by
       have hlt : A + B < 2 * (2 * n) := by omega
       by_cases hlt1 : A + B < 2 * n
       · rw [Nat.mod_eq_of_lt hlt1] at hAB_mod; omega
       · rw [show A + B = (A + B - 2 * n) + 2 * n by omega, Nat.add_mod_right,
             Nat.mod_eq_of_lt (by omega : A + B - 2 * n < 2 * n)] at hAB_mod; omega
     omega
 rw [mul_div_assoc, hg_eq]
def admissibleCore {n : ℕ} (x : Fin (2 * n) → ℝ) : Prop :=
 (∑ t : Fin (2 * n), x t) = 0 ∧ ‖x‖ = 1
def constantsCore (n m : ℕ) : Finset (Fin m → Fin (2 * n)) :=
 Finset.univ.image (fun j : Fin (2 * n) => fun _ : Fin m => j)
def mixedWord {n m : ℕ} (hn : 0 < n) (s : ℕ) (j : Fin (2 * n)) : Fin m → Fin (2 * n) :=
 fun i => if i.val < s then ⟨(j.val + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩ else j
def worksCore (extra budget : ℕ → ℕ) (mixed : Bool) (k : ℕ) (η : ℝ) : Prop :=
 let n := k + 1
 let hn : 0 < n := Nat.succ_pos k
 let m := extra n + 2
 let p := 2 * n
 let constants := constantsCore n m
 ∃ B : Finset (Fin m → Fin p), Disjoint B constants ∧ B.card ≤ budget n ∧
   (mixed = true → ∃ s : ℕ, 0 < s ∧ s < m ∧ ∀ w ∈ B, ∃ j : Fin p, w = mixedWord hn s j) ∧
   ∀ lost : Fin m → Fin p, ∀ x : Fin p → ℝ, admissibleCore x →
     η ≤ ‖fun w : Fin m → Fin p =>
       if w ∈ constants ∪ B ∧ w ≠ lost then uReading hn x w else 0‖
lemma worksCore_exists_word {extra budget : ℕ → ℕ} {mixed : Bool} {k : ℕ} {η : ℝ}
   (hη : 0 < η) {B : Finset (Fin (extra (k + 1) + 2) → Fin (2 * (k + 1)))}
   (hobs : ∀ lost : Fin (extra (k + 1) + 2) → Fin (2 * (k + 1)), ∀ x, admissibleCore x →
     η ≤ ‖fun w => if w ∈ constantsCore (k + 1) (extra (k + 1) + 2) ∪ B ∧ w ≠ lost then
         uReading (Nat.succ_pos k) x w else 0‖)
   (lost : Fin (extra (k + 1) + 2) → Fin (2 * (k + 1))) (x : Fin (2 * (k + 1)) → ℝ)
   (hx : admissibleCore x) :
   ∃ w ∈ constantsCore (k + 1) (extra (k + 1) + 2) ∪ B, w ≠ lost ∧
     η ≤ |uReading (Nat.succ_pos k) x w| := by
 have h1 := hobs lost x hx
 by_contra hno
 push_neg at hno
 set f : (Fin (extra (k + 1) + 2) → Fin (2 * (k + 1))) → ℝ :=
   fun w => if w ∈ constantsCore (k + 1) (extra (k + 1) + 2) ∪ B ∧ w ≠ lost then
     uReading (Nat.succ_pos k) x w else 0
 have hlt : ∀ w, ‖f w‖ < η := by
   intro w; dsimp only [f]
   split_ifs with h
   · exact hno w h.1 h.2
   · simpa using hη
 have hle : ‖f‖ < η := by
   rw [Pi.norm_def]
   have hsup : Finset.univ.sup (fun w => ‖f w‖₊) < Real.toNNReal η := by
     rw [Finset.sup_lt_iff (Real.toNNReal_pos.mpr hη)]
     intro w _
     exact Real.lt_toNNReal_iff_coe_lt.mpr (hlt w)
   have hcoe : ((Finset.univ.sup (fun w => ‖f w‖₊) : NNReal) : ℝ) < ((Real.toNNReal η : NNReal) : ℝ) :=
     NNReal.coe_lt_coe.mpr hsup
   rw [Real.coe_toNNReal η (le_of_lt hη)] at hcoe
   exact hcoe
 linarith
noncomputable def aSeq (q : ℝ) : ℕ → ℝ
 | 0 => 1
 | 1 => 1 / (1 + q)
 | r + 2 => -q * ((1 - q ^ (2 * r + 1)) / (1 - q ^ (2 * r + 4))) * aSeq q (r + 1)
noncomputable def bSeq (q : ℝ) : ℕ → ℝ
 | 0 => 1
 | j + 1 => -q * ((1 - q ^ (2 * j + 1)) / (1 - q ^ (2 * j + 2))) * bSeq q j
lemma aSeq_sign {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
   ∀ r : ℕ, 1 ≤ r → 0 < (-1 : ℝ) ^ (r - 1) * aSeq q r := by
 intro r hr
 cases r with
 | zero => omega
 | succ m =>
   induction m with
   | zero =>
     simp only [Nat.add_sub_cancel, pow_zero, one_mul, aSeq]
     positivity
   | succ m ih =>
     have hih := ih (by omega)
     have heq : (-1 : ℝ) ^ (m + 1 + 1 - 1) * aSeq q (m + 2) =
         q * ((1 - q ^ (2 * m + 1)) / (1 - q ^ (2 * m + 4))) * ((-1 : ℝ) ^ m * aSeq q (m + 1)) := by
       dsimp only [aSeq]
       have : m + 1 + 1 - 1 = m + 1 := by omega
       rw [this, pow_succ]; ring
     rw [heq]
     have hnum : 0 < 1 - q ^ (2 * m + 1) := by
       have : q ^ (2 * m + 1) < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by omega); linarith
     have hden : 0 < 1 - q ^ (2 * m + 4) := by
       have : q ^ (2 * m + 4) < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by omega); linarith
     have hih' : 0 < (-1 : ℝ) ^ m * aSeq q (m + 1) := by simpa using hih
     positivity
lemma aSeq_abs_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
   ∀ r : ℕ, 1 ≤ r → |aSeq q r| ≤ q ^ (r - 1) := by
 intro r hr
 cases r with
 | zero => omega
 | succ m =>
   induction m with
   | zero =>
     simp only [Nat.add_sub_cancel, pow_zero, aSeq]
     rw [abs_of_pos (by positivity)]
     exact (div_le_one (by linarith)).mpr (by linarith)
   | succ m ih =>
     have hih : |aSeq q (m + 1)| ≤ q ^ m := by simpa using ih (by omega)
     have hnum : 0 < 1 - q ^ (2 * m + 1) := by
       have : q ^ (2 * m + 1) < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by omega); linarith
     have hden : 0 < 1 - q ^ (2 * m + 4) := by
       have : q ^ (2 * m + 4) < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by omega); linarith
     have hfrac : (1 - q ^ (2 * m + 1)) / (1 - q ^ (2 * m + 4)) ≤ 1 := by
       rw [div_le_one hden]
       have : q ^ (2 * m + 4) ≤ q ^ (2 * m + 1) :=
         pow_le_pow_of_le_one (le_of_lt hq0) (le_of_lt hq1) (by omega)
       linarith
     dsimp only [aSeq]
     rw [abs_mul, abs_mul, abs_neg, abs_of_pos hq0, abs_of_pos (div_pos hnum hden)]
     have hsub : m + 1 + 1 - 1 = m + 1 := by omega
     rw [hsub, pow_succ]
     calc q * ((1 - q ^ (2 * m + 1)) / (1 - q ^ (2 * m + 4))) * |aSeq q (m + 1)|
         ≤ q * 1 * q ^ m := by
           apply mul_le_mul _ hih (abs_nonneg _) (by positivity)
           exact mul_le_mul_of_nonneg_left hfrac (le_of_lt hq0)
       _ = q ^ m * q := by ring
lemma aSeq_rec {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
   ∀ r : ℕ, 1 ≤ r →
     aSeq q r + q * aSeq q (r - 1) = q ^ (2 * r) * aSeq q r + q ^ (2 * r - 2) * aSeq q (r - 1) := by
 intro r hr
 match r with
 | 0 => omega
 | 1 =>
   simp only [aSeq, Nat.sub_self, mul_one, pow_zero]
   have h1q : 1 + q ≠ 0 := by linarith
   field_simp [h1q]; ring
 | m + 2 =>
   have hden : 1 - q ^ (2 * m + 4) ≠ 0 := by
     have : q ^ (2 * m + 4) < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by omega); linarith
   simp only [show m + 2 - 1 = m + 1 by omega, show 2 * (m + 2) = 2 * m + 4 by omega,
              show 2 * m + 4 - 2 = 2 * m + 2 by omega]
   dsimp only [aSeq]
   have hp : q ^ (2 * m + 2) = q * q ^ (2 * m + 1) := by rw [pow_succ]; ring
   rw [hp]
   field_simp [hden]; ring
lemma bSeq_sign {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
   ∀ j : ℕ, 0 < (-1 : ℝ) ^ j * bSeq q j := by
 intro j; induction j with
 | zero => simp [bSeq]
 | succ j ih =>
   have heq : (-1 : ℝ) ^ (j + 1) * bSeq q (j + 1) =
       q * ((1 - q ^ (2 * j + 1)) / (1 - q ^ (2 * j + 2))) * ((-1 : ℝ) ^ j * bSeq q j) := by
     dsimp only [bSeq]; rw [pow_succ]; ring
   rw [heq]
   have hnum : 0 < 1 - q ^ (2 * j + 1) := by
     have : q ^ (2 * j + 1) < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by omega); linarith
   have hden : 0 < 1 - q ^ (2 * j + 2) := by
     have : q ^ (2 * j + 2) < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by omega); linarith
   positivity
lemma bSeq_abs_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
   ∀ j : ℕ, |bSeq q j| ≤ q ^ j := by
 intro j; induction j with
 | zero => simp [bSeq]
 | succ j ih =>
   have hnum : 0 < 1 - q ^ (2 * j + 1) := by
     have : q ^ (2 * j + 1) < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by omega); linarith
   have hden : 0 < 1 - q ^ (2 * j + 2) := by
     have : q ^ (2 * j + 2) < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by omega); linarith
   have hfrac : (1 - q ^ (2 * j + 1)) / (1 - q ^ (2 * j + 2)) ≤ 1 := by
     rw [div_le_one hden]
     have : q ^ (2 * j + 2) ≤ q ^ (2 * j + 1) :=
       pow_le_pow_of_le_one (le_of_lt hq0) (le_of_lt hq1) (by omega)
     linarith
   dsimp only [bSeq]
   rw [abs_mul, abs_mul, abs_neg, abs_of_pos hq0, abs_of_pos (div_pos hnum hden), pow_succ]
   calc q * ((1 - q ^ (2 * j + 1)) / (1 - q ^ (2 * j + 2))) * |bSeq q j|
       ≤ q * 1 * q ^ j := by
         apply mul_le_mul _ ih (abs_nonneg _) (by positivity)
         exact mul_le_mul_of_nonneg_left hfrac (le_of_lt hq0)
     _ = q ^ j * q := by ring
lemma bSeq_rec {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
   ∀ j : ℕ, 1 ≤ j →
     bSeq q j + q * bSeq q (j - 1) = q ^ (2 * j) * bSeq q j + q ^ (2 * j) * bSeq q (j - 1) := by
 intro j hj
 match j with
 | 0 => omega
 | m + 1 =>
   have hden : 1 - q ^ (2 * m + 2) ≠ 0 := by
     have : q ^ (2 * m + 2) < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by omega); linarith
   simp only [show m + 1 - 1 = m by omega, show 2 * (m + 1) = 2 * m + 2 by omega]
   dsimp only [bSeq]
   have hp : q ^ (2 * m + 2) = q * q ^ (2 * m + 1) := by rw [pow_succ]; ring
   field_simp [hden]; rw [hp]; ring
noncomputable def aVec (n : ℕ) (q : ℝ) (k : ℕ) (r : Fin (2 * n)) : ℝ :=
 if r.val < n then q ^ (2 * k * r.val) * aSeq q r.val else 0
noncomputable def bVec (n : ℕ) (q : ℝ) (k : ℕ) (r : Fin (2 * n)) : ℝ :=
 if r.val = 0 then bSeq q 0
 else if n < r.val then q ^ (2 * k * (2 * n - r.val)) * bSeq q (2 * n - r.val)
 else 0
lemma aVec_bVec_lower {n : ℕ} (hn : 0 < n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
   {r0 : ℕ} (hr1 : 1 ≤ r0) (hrn : r0 < n) :
   |aSeq q r0| ≤ |cycConv (aVec n q 0) (bVec n q 0) ⟨r0, by omega⟩| := by
 have hp : 0 < 2 * n := by omega
 rw [cycConv_comm]
 have hterm_nn : ∀ s : Fin (2 * n),
     0 ≤ (-1 : ℝ) ^ (r0 - 1) * (bVec n q 0 s *
       aVec n q 0 ⟨(r0 + 2 * n - s.val) % (2 * n), Nat.mod_lt _ hp⟩) := by
   intro s
   by_cases hs0 : s.val = 0
   · have harg : (⟨(r0 + 2 * n - s.val) % (2 * n), Nat.mod_lt _ hp⟩ : Fin (2 * n)) = ⟨r0, by omega⟩ := by
       apply Fin.ext; dsimp only; rw [hs0, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
     rw [harg]; dsimp only [bVec, aVec]
     rw [if_pos hs0, if_pos hrn, bSeq, mul_zero, zero_mul, pow_zero, one_mul, one_mul]
     exact le_of_lt (aSeq_sign hq0 hq1 r0 hr1)
   · by_cases hsn : n < s.val
     · set j := 2 * n - s.val
       have hj1 : 1 ≤ j := by have := s.isLt; omega
       have hjn : j < n := by omega
       have hmod : (r0 + 2 * n - s.val) % (2 * n) = r0 + j := by
         have : r0 + 2 * n - s.val = r0 + j := by have := s.isLt; omega
         rw [this, Nat.mod_eq_of_lt (by omega)]
       dsimp only [bVec, aVec]
       simp only [if_neg hs0, if_pos hsn, hmod]
       by_cases hlt : r0 + j < n
       · rw [if_pos hlt]
         simp only [mul_zero, zero_mul, pow_zero, one_mul]
         have hsign_eq : (-1 : ℝ) ^ (r0 - 1) * (bSeq q j * aSeq q (r0 + j)) =
             ((-1 : ℝ) ^ j * bSeq q j) * ((-1 : ℝ) ^ (r0 + j - 1) * aSeq q (r0 + j)) := by
           have hpow : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (r0 + j - 1) = (-1 : ℝ) ^ (r0 - 1) := by
             rw [← pow_add, show j + (r0 + j - 1) = (r0 - 1) + 2 * j by omega, pow_add, pow_mul]
             norm_num
           rw [← hpow]; ring
         rw [hsign_eq]
         exact mul_nonneg (le_of_lt (bSeq_sign hq0 hq1 j)) (le_of_lt (aSeq_sign hq0 hq1 (r0 + j) (by omega)))
       · rw [if_neg hlt, mul_zero, mul_zero]
     · dsimp only [bVec]; rw [if_neg hs0, if_neg hsn, zero_mul, mul_zero]
 have hsum_ge : (-1 : ℝ) ^ (r0 - 1) * aSeq q r0 ≤
     (-1 : ℝ) ^ (r0 - 1) * cycConv (bVec n q 0) (aVec n q 0) ⟨r0, by omega⟩ := by
   dsimp only [cycConv]
   rw [Finset.mul_sum]
   have h0 : (-1 : ℝ) ^ (r0 - 1) * aSeq q r0 =
       (-1 : ℝ) ^ (r0 - 1) * (bVec n q 0 ⟨0, hp⟩ *
         aVec n q 0 ⟨(r0 + 2 * n - (⟨0, hp⟩ : Fin (2 * n)).val) % (2 * n), Nat.mod_lt _ hp⟩) := by
     have harg : (⟨(r0 + 2 * n - 0) % (2 * n), Nat.mod_lt _ hp⟩ : Fin (2 * n)) = ⟨r0, by omega⟩ := by
       apply Fin.ext; dsimp only; rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
     dsimp only
     rw [harg]; dsimp only [bVec, aVec]
     rw [if_pos rfl, if_pos hrn, bSeq, mul_zero, zero_mul, pow_zero, one_mul, one_mul]
   rw [h0]
   exact Finset.single_le_sum (fun s _ => hterm_nn s) (Finset.mem_univ (⟨0, hp⟩ : Fin (2 * n)))
 have hpos := aSeq_sign hq0 hq1 r0 hr1
 have habs_a : |aSeq q r0| = (-1 : ℝ) ^ (r0 - 1) * aSeq q r0 := by
   rw [← abs_of_pos hpos, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
 have habs_c : (-1 : ℝ) ^ (r0 - 1) * cycConv (bVec n q 0) (aVec n q 0) ⟨r0, by omega⟩ ≤
     |cycConv (bVec n q 0) (aVec n q 0) ⟨r0, by omega⟩| := by
   have h1 := le_abs_self ((-1 : ℝ) ^ (r0 - 1) * cycConv (bVec n q 0) (aVec n q 0) ⟨r0, by omega⟩)
   rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at h1
   exact h1
 linarith
def pPlus (n : ℕ) (q : ℝ) : ℕ → (Fin (2 * n) → ℝ)
 | 0 => cycDelta (2 * n)
 | N + 1 => cycConv (shiftPlus (q ^ (2 * N + 1))) (pPlus n q N)
def pMinus (n : ℕ) (q : ℝ) : ℕ → (Fin (2 * n) → ℝ)
 | 0 => cycDelta (2 * n)
 | N + 1 => cycConv (shiftMinus (q ^ (2 * N + 1))) (pMinus n q N)
def qPlus (n : ℕ) (q : ℝ) : ℕ → (Fin (2 * n) → ℝ)
 | 0 => cycDelta (2 * n)
 | N + 1 => cycConv (shiftPlus (q ^ (2 * N))) (qPlus n q N)
def qMinus (n : ℕ) (q : ℝ) : ℕ → (Fin (2 * n) → ℝ)
 | 0 => cycDelta (2 * n)
 | N + 1 => cycConv (shiftMinus (q ^ (2 * N + 2))) (qMinus n q N)
def qProdHalf (n : ℕ) (q : ℝ) : ℕ → (Fin (2 * n) → ℝ)
 | 0 => cycDelta (2 * n)
 | N + 1 => cycConv (shiftMinus (q ^ (2 * N + 2))) (cycConv (shiftPlus (q ^ (2 * N))) (qProdHalf n q N))
lemma qProd_eq_pPlus_pMinus {n : ℕ} (q : ℝ) :
   ∀ N : ℕ, qProd n q N = cycConv (pPlus n q N) (pMinus n q N) := by
 intro N; induction N with
 | zero => exact (cycConv_delta_left _).symm
 | succ N ih =>
   dsimp only [qProd, pPlus, pMinus]
   rw [ih]
   rw [cycConv_comm (shiftPlus (q ^ (2 * N + 1))) (pPlus n q N)]
   rw [cycConv_assoc (pPlus n q N) (shiftPlus (q ^ (2 * N + 1)))]
   rw [cycConv_comm (shiftPlus (q ^ (2 * N + 1))) (cycConv (shiftMinus (q ^ (2 * N + 1))) (pMinus n q N))]
   rw [← cycConv_assoc (pPlus n q N) (cycConv (shiftMinus (q ^ (2 * N + 1))) (pMinus n q N))]
   rw [cycConv_comm (pPlus n q N) (cycConv (shiftMinus (q ^ (2 * N + 1))) (pMinus n q N))]
   rw [cycConv_assoc (shiftMinus (q ^ (2 * N + 1))) (pMinus n q N) (pPlus n q N)]
   rw [cycConv_comm (pMinus n q N) (pPlus n q N)]
   rw [cycConv_comm (cycConv (shiftMinus (q ^ (2 * N + 1))) (cycConv (pPlus n q N) (pMinus n q N)))]
   rw [← cycConv_assoc (shiftPlus (q ^ (2 * N + 1))) (shiftMinus (q ^ (2 * N + 1)))]
   rw [cycConv_comm (shiftPlus (q ^ (2 * N + 1))) (shiftMinus (q ^ (2 * N + 1)))]
   rw [cycConv_assoc]
lemma qProdHalf_eq_qPlus_qMinus {n : ℕ} (q : ℝ) :
   ∀ N : ℕ, qProdHalf n q N = cycConv (qPlus n q N) (qMinus n q N) := by
 intro N; induction N with
 | zero => exact (cycConv_delta_left _).symm
 | succ N ih =>
   dsimp only [qProdHalf, qPlus, qMinus]
   rw [ih]
   rw [cycConv_comm (shiftPlus (q ^ (2 * N))) (qPlus n q N)]
   rw [cycConv_assoc (qPlus n q N) (shiftPlus (q ^ (2 * N)))]
   rw [cycConv_comm (shiftPlus (q ^ (2 * N))) (cycConv (shiftMinus (q ^ (2 * N + 2))) (qMinus n q N))]
   rw [← cycConv_assoc (qPlus n q N) (cycConv (shiftMinus (q ^ (2 * N + 2))) (qMinus n q N))]
   rw [cycConv_comm (qPlus n q N) (cycConv (shiftMinus (q ^ (2 * N + 2))) (qMinus n q N))]
   rw [cycConv_assoc (shiftMinus (q ^ (2 * N + 2))) (qMinus n q N) (qPlus n q N)]
   rw [cycConv_comm (qMinus n q N) (qPlus n q N)]
   rw [cycConv_comm (cycConv (shiftMinus (q ^ (2 * N + 2))) (cycConv (qPlus n q N) (qMinus n q N)))]
   rw [← cycConv_assoc (shiftPlus (q ^ (2 * N))) (shiftMinus (q ^ (2 * N + 2)))]
   rw [cycConv_comm (shiftPlus (q ^ (2 * N))) (shiftMinus (q ^ (2 * N + 2)))]
   rw [cycConv_assoc]
lemma l1Norm_shiftPlus_le {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 ≤ a) :
   l1Norm (shiftPlus (n := n) a) = 1 + a := by
 have hnn : ∀ r : Fin (2 * n), 0 ≤ shiftPlus (n := n) a r := fun r => by
   dsimp only [shiftPlus]; split_ifs <;> linarith
 dsimp only [l1Norm]
 simp_rw [fun r => abs_of_nonneg (hnn r)]
 exact sum_shiftPlus hn a
lemma l1Norm_shiftMinus_le {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 ≤ a) :
   l1Norm (shiftMinus (n := n) a) = 1 + a := by
 have hnn : ∀ r : Fin (2 * n), 0 ≤ shiftMinus (n := n) a r := fun r => by
   dsimp only [shiftMinus]; split_ifs <;> linarith
 dsimp only [l1Norm]
 simp_rw [fun r => abs_of_nonneg (hnn r)]
 exact sum_shiftMinus hn a
lemma l1Norm_cycDelta {p : ℕ} (hp : 0 < p) : l1Norm (cycDelta p) = 1 := by
 have hnn : ∀ r : Fin p, 0 ≤ cycDelta p r := fun r => by dsimp only [cycDelta]; split_ifs <;> norm_num
 dsimp only [l1Norm]; simp_rw [fun r => abs_of_nonneg (hnn r)]; exact sum_cycDelta hp
lemma l1Norm_qPlus_le {n : ℕ} (hn : 0 < n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
   ∀ N : ℕ, l1Norm (qPlus n q N) ≤ 2 * Real.exp (q ^ 2 / (1 - q ^ 2)) := by
 have hprod : ∀ N : ℕ, l1Norm (qPlus n q N) ≤ ∏ k ∈ Finset.range N, (1 + q ^ (2 * k)) := by
   intro N; induction N with
   | zero => simp [qPlus, l1Norm_cycDelta (by omega : 0 < 2 * n)]
   | succ N ih =>
     rw [Finset.prod_range_succ]
     dsimp only [qPlus]
     calc l1Norm (cycConv (shiftPlus (q ^ (2 * N))) (qPlus n q N))
         ≤ l1Norm (shiftPlus (n := n) (q ^ (2 * N))) * l1Norm (qPlus n q N) := l1Norm_cycConv_le (by omega) _ _
       _ = (1 + q ^ (2 * N)) * l1Norm (qPlus n q N) := by rw [l1Norm_shiftPlus_le hn (by positivity)]
       _ ≤ (1 + q ^ (2 * N)) * ∏ k ∈ Finset.range N, (1 + q ^ (2 * k)) :=
           mul_le_mul_of_nonneg_left ih (by positivity)
       _ = (∏ k ∈ Finset.range N, (1 + q ^ (2 * k))) * (1 + q ^ (2 * N)) := mul_comm _ _
 intro N
 cases N with
 | zero =>
   rw [show qPlus n q 0 = cycDelta (2 * n) from rfl, l1Norm_cycDelta (by omega : 0 < 2 * n)]
   have h1 : 1 ≤ Real.exp (q ^ 2 / (1 - q ^ 2)) :=
     Real.one_le_exp (div_nonneg (sq_nonneg q) (by nlinarith))
   linarith
 | succ N =>
   have h1 := hprod (N + 1)
   rw [Finset.prod_range_succ'] at h1
   simp only [mul_zero, pow_zero] at h1
   have h2 : ∏ k ∈ Finset.range N, (1 + q ^ (2 * (k + 1))) ≤ Real.exp (q ^ 2 / (1 - q ^ 2)) := by
     calc ∏ k ∈ Finset.range N, (1 + q ^ (2 * (k + 1)))
         ≤ ∏ k ∈ Finset.range N, Real.exp (q ^ (2 * (k + 1))) := by
           exact prod_le_prod_real _ _ _ (fun k _ => by positivity)
             (fun k _ => by linarith [Real.add_one_le_exp (q ^ (2 * (k + 1)))])
       _ = Real.exp (∑ k ∈ Finset.range N, q ^ (2 * (k + 1))) := (Real.exp_sum _ _).symm
       _ ≤ Real.exp (q ^ 2 / (1 - q ^ 2)) := by
           apply Real.exp_le_exp.mpr
           have hrew : ∀ k : ℕ, q ^ (2 * (k + 1)) = q ^ 2 * (q ^ 2) ^ k := fun k => by
             rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add, pow_mul]
           simp_rw [hrew, ← Finset.mul_sum]
           have hq2_lt : q ^ 2 < 1 := by nlinarith
           have hgeom : ∑ k ∈ Finset.range N, (q ^ 2) ^ k ≤ 1 / (1 - q ^ 2) := by
             rw [geom_sum_eq (ne_of_lt hq2_lt)]
             have hden : 0 < 1 - q ^ 2 := by linarith
             rw [show ((q ^ 2) ^ N - 1) / (q ^ 2 - 1) = (1 - (q ^ 2) ^ N) / (1 - q ^ 2) by
               have : q ^ 2 - 1 = -(1 - q ^ 2) := by ring
               rw [this, div_neg, ← neg_div]; congr 1; ring]
             exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (sq_nonneg q) N]) (le_of_lt hden)
           calc q ^ 2 * ∑ k ∈ Finset.range N, (q ^ 2) ^ k ≤ q ^ 2 * (1 / (1 - q ^ 2)) :=
                 mul_le_mul_of_nonneg_left hgeom (sq_nonneg q)
             _ = q ^ 2 / (1 - q ^ 2) := by ring
   linarith
lemma l1Norm_qMinus_le {n : ℕ} (hn : 0 < n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
   ∀ N : ℕ, l1Norm (qMinus n q N) ≤ Real.exp (q ^ 2 / (1 - q ^ 2)) := by
 have hprod : ∀ N : ℕ, l1Norm (qMinus n q N) ≤ ∏ k ∈ Finset.range N, (1 + q ^ (2 * k + 2)) := by
   intro N; induction N with
   | zero => simp [qMinus, l1Norm_cycDelta (by omega : 0 < 2 * n)]
   | succ N ih =>
     rw [Finset.prod_range_succ]
     dsimp only [qMinus]
     calc l1Norm (cycConv (shiftMinus (q ^ (2 * N + 2))) (qMinus n q N))
         ≤ l1Norm (shiftMinus (n := n) (q ^ (2 * N + 2))) * l1Norm (qMinus n q N) := l1Norm_cycConv_le (by omega) _ _
       _ = (1 + q ^ (2 * N + 2)) * l1Norm (qMinus n q N) := by rw [l1Norm_shiftMinus_le hn (by positivity)]
       _ ≤ (1 + q ^ (2 * N + 2)) * ∏ k ∈ Finset.range N, (1 + q ^ (2 * k + 2)) :=
           mul_le_mul_of_nonneg_left ih (by positivity)
       _ = (∏ k ∈ Finset.range N, (1 + q ^ (2 * k + 2))) * (1 + q ^ (2 * N + 2)) := mul_comm _ _
 intro N
 calc l1Norm (qMinus n q N)
     ≤ ∏ k ∈ Finset.range N, (1 + q ^ (2 * k + 2)) := hprod N
   _ ≤ ∏ k ∈ Finset.range N, Real.exp (q ^ (2 * k + 2)) := by
       exact prod_le_prod_real _ _ _ (fun k _ => by positivity)
         (fun k _ => by linarith [Real.add_one_le_exp (q ^ (2 * k + 2))])
   _ = Real.exp (∑ k ∈ Finset.range N, q ^ (2 * k + 2)) := (Real.exp_sum _ _).symm
   _ ≤ Real.exp (q ^ 2 / (1 - q ^ 2)) := by
       apply Real.exp_le_exp.mpr
       have hrew : ∀ k : ℕ, q ^ (2 * k + 2) = q ^ 2 * (q ^ 2) ^ k := fun k => by
         rw [show 2 * k + 2 = 2 + 2 * k by omega, pow_add, pow_mul]
       simp_rw [hrew, ← Finset.mul_sum]
       have hq2_lt : q ^ 2 < 1 := by nlinarith
       have hgeom : ∑ k ∈ Finset.range N, (q ^ 2) ^ k ≤ 1 / (1 - q ^ 2) := by
         rw [geom_sum_eq (ne_of_lt hq2_lt)]
         have hden : 0 < 1 - q ^ 2 := by linarith
         rw [show ((q ^ 2) ^ N - 1) / (q ^ 2 - 1) = (1 - (q ^ 2) ^ N) / (1 - q ^ 2) by
           have : q ^ 2 - 1 = -(1 - q ^ 2) := by ring
           rw [this, div_neg, ← neg_div]; congr 1; ring]
         exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (sq_nonneg q) N]) (le_of_lt hden)
       calc q ^ 2 * ∑ k ∈ Finset.range N, (q ^ 2) ^ k ≤ q ^ 2 * (1 / (1 - q ^ 2)) :=
             mul_le_mul_of_nonneg_left hgeom (sq_nonneg q)
         _ = q ^ 2 / (1 - q ^ 2) := by ring
lemma l1Norm_qPlus_le_pow2 {n : ℕ} (hn : 0 < n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
   ∀ N : ℕ, l1Norm (qPlus n q N) ≤ (2 : ℝ) ^ N := by
 intro N; induction N with
 | zero => simp [qPlus, l1Norm_cycDelta (by omega : 0 < 2 * n)]
 | succ N ih =>
   dsimp only [qPlus]
   calc l1Norm (cycConv (shiftPlus (q ^ (2 * N))) (qPlus n q N))
       ≤ l1Norm (shiftPlus (n := n) (q ^ (2 * N))) * l1Norm (qPlus n q N) := l1Norm_cycConv_le (by omega) _ _
     _ = (1 + q ^ (2 * N)) * l1Norm (qPlus n q N) := by rw [l1Norm_shiftPlus_le hn (by positivity)]
     _ ≤ 2 * (2 : ℝ) ^ N := by
         have h1 : q ^ (2 * N) ≤ 1 := pow_le_one₀ (le_of_lt hq0) (le_of_lt hq1)
         exact mul_le_mul (by linarith) ih (l1Norm_nonneg _) (by norm_num)
     _ = (2 : ℝ) ^ (N + 1) := by rw [pow_succ]; ring
lemma l1Norm_qMinus_le_pow2 {n : ℕ} (hn : 0 < n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
   ∀ N : ℕ, l1Norm (qMinus n q N) ≤ (2 : ℝ) ^ N := by
 intro N; induction N with
 | zero => simp [qMinus, l1Norm_cycDelta (by omega : 0 < 2 * n)]
 | succ N ih =>
   dsimp only [qMinus]
   calc l1Norm (cycConv (shiftMinus (q ^ (2 * N + 2))) (qMinus n q N))
       ≤ l1Norm (shiftMinus (n := n) (q ^ (2 * N + 2))) * l1Norm (qMinus n q N) := l1Norm_cycConv_le (by omega) _ _
     _ = (1 + q ^ (2 * N + 2)) * l1Norm (qMinus n q N) := by rw [l1Norm_shiftMinus_le hn (by positivity)]
     _ ≤ 2 * (2 : ℝ) ^ N := by
         have h1 : q ^ (2 * N + 2) ≤ 1 := pow_le_one₀ (le_of_lt hq0) (le_of_lt hq1)
         exact mul_le_mul (by linarith) ih (l1Norm_nonneg _) (by norm_num)
     _ = (2 : ℝ) ^ (N + 1) := by rw [pow_succ]; ring
lemma pPlus_aVec_step {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
   l1Norm (fun r : Fin (2 * n) =>
     cycConv (shiftPlus (q ^ (2 * k + 1))) (aVec n q k) r -
     cycConv (shiftPlus (q ^ (2 * k))) (aVec n q (k + 1)) r) ≤ 2 * q ^ (n - 2) := by
 have hn0 : 0 < n := by omega
 have hp : 0 < 2 * n := by omega
 dsimp only [l1Norm]
 have hzero : ∀ r : Fin (2 * n), r ≠ ⟨n, by omega⟩ →
     |cycConv (shiftPlus (q ^ (2 * k + 1))) (aVec n q k) r -
       cycConv (shiftPlus (q ^ (2 * k))) (aVec n q (k + 1)) r| = 0 := by
   intro r hrne
   rw [cycConv_shiftPlus_eval hn0, cycConv_shiftPlus_eval hn0]
   have hrne_val : r.val ≠ n := fun h => hrne (Fin.ext h)
   by_cases hr0 : r.val = 0
   · have hprev : (0 + 2 * n - 1) % (2 * n) = 2 * n - 1 := by
       rw [zero_add, Nat.mod_eq_of_lt (by omega)]
     dsimp only [aVec]
     simp only [hr0, hprev, if_pos hn0, if_neg (by omega : ¬ (2 * n - 1 < n))]
     simp [aSeq]
   · by_cases hrlt : r.val < n
     · have hprev : (r.val + 2 * n - 1) % (2 * n) = r.val - 1 := by
         rw [show r.val + 2 * n - 1 = (r.val - 1) + 2 * n by omega, Nat.add_mod_right,
             Nat.mod_eq_of_lt (by omega : r.val - 1 < 2 * n)]
       dsimp only [aVec]
       simp only [hprev, if_pos hrlt, if_pos (by omega : r.val - 1 < n)]
       have hrec := aSeq_rec hq0 hq1 r.val (by omega)
       have h1 : q ^ (2 * k * r.val) * aSeq q r.val +
           q ^ (2 * k + 1) * (q ^ (2 * k * (r.val - 1)) * aSeq q (r.val - 1)) =
           q ^ (2 * k * r.val) * (aSeq q r.val + q * aSeq q (r.val - 1)) := by
         have hp1 : q ^ (2 * k + 1) * q ^ (2 * k * (r.val - 1)) = q ^ (2 * k * r.val) * q := by
           rw [← pow_add, ← pow_succ]; congr 1
           have : 2 * k * (r.val - 1) + 2 * k = 2 * k * r.val := by
             rw [show 2 * k * (r.val - 1) + 2 * k = 2 * k * (r.val - 1) + 2 * k * 1 by ring,
                 ← Nat.mul_add, Nat.sub_add_cancel (by omega : 1 ≤ r.val)]
           omega
         rw [mul_add, ← mul_assoc, hp1]; ring
       have h2 : q ^ (2 * (k + 1) * r.val) * aSeq q r.val +
           q ^ (2 * k) * (q ^ (2 * (k + 1) * (r.val - 1)) * aSeq q (r.val - 1)) =
           q ^ (2 * k * r.val) * (q ^ (2 * r.val) * aSeq q r.val + q ^ (2 * r.val - 2) * aSeq q (r.val - 1)) := by
         have hp1 : q ^ (2 * (k + 1) * r.val) = q ^ (2 * k * r.val) * q ^ (2 * r.val) := by
           rw [← pow_add]; congr 1; ring
         have hp2 : q ^ (2 * k) * q ^ (2 * (k + 1) * (r.val - 1)) =
             q ^ (2 * k * r.val) * q ^ (2 * r.val - 2) := by
           rw [← pow_add, ← pow_add]; congr 1
           have hmul : 2 * (k + 1) * (r.val - 1) + 2 * (k + 1) = 2 * (k + 1) * r.val := by
             rw [show 2 * (k + 1) * (r.val - 1) + 2 * (k + 1) = 2 * (k + 1) * (r.val - 1) + 2 * (k + 1) * 1 by ring,
                 ← Nat.mul_add, Nat.sub_add_cancel (by omega : 1 ≤ r.val)]
           have h1 : 2 * (k + 1) * r.val = 2 * k * r.val + 2 * r.val := by ring
           have h2 : 2 * r.val = (2 * r.val - 2) + 2 := by omega
           linarith
         rw [hp1, ← mul_assoc, hp2]; ring
       rw [h1, h2, hrec, sub_self, abs_zero]
     · have hrgt : n < r.val := by omega
       have hprev : (r.val + 2 * n - 1) % (2 * n) = r.val - 1 := by
         have hrlt2 := r.isLt
         rw [show r.val + 2 * n - 1 = (r.val - 1) + 2 * n by omega, Nat.add_mod_right,
             Nat.mod_eq_of_lt (by omega : r.val - 1 < 2 * n)]
       dsimp only [aVec]
       simp only [hprev, if_neg hrlt, if_neg (by omega : ¬ (r.val - 1 < n))]
       simp
 rw [Finset.sum_eq_single ⟨n, by omega⟩ (fun r _ hne => hzero r hne) (by simp)]
 rw [cycConv_shiftPlus_eval hn0, cycConv_shiftPlus_eval hn0]
 have hprev : (n + 2 * n - 1) % (2 * n) = n - 1 := by
   rw [show n + 2 * n - 1 = (n - 1) + 2 * n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
 dsimp only [aVec]
 simp only [hprev, if_neg (by omega : ¬ (n < n)), if_pos (by omega : n - 1 < n), zero_add]
 have ha_bd : |aSeq q (n - 1)| ≤ q ^ (n - 2) := by
   have := aSeq_abs_le hq0 hq1 (n - 1) (by omega)
   simpa only [show n - 1 - 1 = n - 2 by omega] using this
 calc |q ^ (2 * k + 1) * (q ^ (2 * k * (n - 1)) * aSeq q (n - 1)) -
       q ^ (2 * k) * (q ^ (2 * (k + 1) * (n - 1)) * aSeq q (n - 1))|
     ≤ |q ^ (2 * k + 1) * (q ^ (2 * k * (n - 1)) * aSeq q (n - 1))| +
       |q ^ (2 * k) * (q ^ (2 * (k + 1) * (n - 1)) * aSeq q (n - 1))| := abs_sub _ _
   _ ≤ q ^ (n - 2) + q ^ (n - 2) := by
       apply add_le_add
       · rw [abs_mul, abs_mul, abs_of_pos (pow_pos hq0 _), abs_of_pos (pow_pos hq0 _)]
         have h1 : q ^ (2 * k + 1) ≤ 1 := pow_le_one₀ (le_of_lt hq0) (le_of_lt hq1)
         have h2 : q ^ (2 * k * (n - 1)) ≤ 1 := pow_le_one₀ (le_of_lt hq0) (le_of_lt hq1)
         have hinner : q ^ (2 * k * (n - 1)) * |aSeq q (n - 1)| ≤ 1 * q ^ (n - 2) :=
           mul_le_mul h2 ha_bd (abs_nonneg _) zero_le_one
         calc q ^ (2 * k + 1) * (q ^ (2 * k * (n - 1)) * |aSeq q (n - 1)|)
             ≤ 1 * (1 * q ^ (n - 2)) := mul_le_mul h1 hinner (by positivity) zero_le_one
           _ = q ^ (n - 2) := by ring
       · rw [abs_mul, abs_mul, abs_of_pos (pow_pos hq0 _), abs_of_pos (pow_pos hq0 _)]
         have h1 : q ^ (2 * k) ≤ 1 := pow_le_one₀ (le_of_lt hq0) (le_of_lt hq1)
         have h2 : q ^ (2 * (k + 1) * (n - 1)) ≤ 1 := pow_le_one₀ (le_of_lt hq0) (le_of_lt hq1)
         have hinner : q ^ (2 * (k + 1) * (n - 1)) * |aSeq q (n - 1)| ≤ 1 * q ^ (n - 2) :=
           mul_le_mul h2 ha_bd (abs_nonneg _) zero_le_one
         calc q ^ (2 * k) * (q ^ (2 * (k + 1) * (n - 1)) * |aSeq q (n - 1)|)
             ≤ 1 * (1 * q ^ (n - 2)) := mul_le_mul h1 hinner (by positivity) zero_le_one
           _ = q ^ (n - 2) := by ring
   _ = 2 * q ^ (n - 2) := by ring
lemma pMinus_bVec_step {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
   l1Norm (fun r : Fin (2 * n) =>
     cycConv (shiftMinus (q ^ (2 * k + 1))) (bVec n q k) r -
     cycConv (shiftMinus (q ^ (2 * k + 2))) (bVec n q (k + 1)) r) ≤ 2 * q ^ (n - 1) := by
 have hn0 : 0 < n := by omega
 have hp : 0 < 2 * n := by omega
 dsimp only [l1Norm]
 have hzero : ∀ r : Fin (2 * n), r ≠ ⟨n, by omega⟩ →
     |cycConv (shiftMinus (q ^ (2 * k + 1))) (bVec n q k) r -
       cycConv (shiftMinus (q ^ (2 * k + 2))) (bVec n q (k + 1)) r| = 0 := by
   intro r hrne
   rw [cycConv_shiftMinus_eval hn0, cycConv_shiftMinus_eval hn0]
   have hrne_val : r.val ≠ n := fun h => hrne (Fin.ext h)
   by_cases hr0 : r.val = 0
   · have hnext : (0 + 1) % (2 * n) = 1 := Nat.mod_eq_of_lt (by omega)
     dsimp only [bVec]
     simp only [hr0, hnext, if_pos rfl, if_neg (by omega : ¬ (1 = 0)), if_neg (by omega : ¬ (n < 1))]
     simp
   · by_cases hrlt : r.val < n
     · have hnext : (r.val + 1) % (2 * n) = r.val + 1 := Nat.mod_eq_of_lt (by omega)
       dsimp only [bVec]
       simp only [hnext, if_neg hr0, if_neg (by omega : ¬ (n < r.val)),
           if_neg (by omega : ¬ (r.val + 1 = 0)), if_neg (by omega : ¬ (n < r.val + 1))]
       simp
     · have hrgt : n < r.val := by omega
       have hrlt2 := r.isLt
       set j := 2 * n - r.val
       have hj1 : 1 ≤ j := by omega
       have hjn : j < n := by omega
       have hb_next : ∀ k' : ℕ,
           bVec n q k' ⟨(r.val + 1) % (2 * n), Nat.mod_lt _ hp⟩ =
             q ^ (2 * k' * (j - 1)) * bSeq q (j - 1) := by
         intro k'; dsimp only [bVec]
         by_cases hlast : r.val + 1 = 2 * n
         · have hj_eq : j = 1 := by omega
           simp only [hlast, Nat.mod_self, ↓reduceIte, hj_eq, Nat.sub_self, mul_zero, pow_zero, one_mul]
         · have hmod : (r.val + 1) % (2 * n) = r.val + 1 := Nat.mod_eq_of_lt (by omega)
           simp only [hmod, if_neg (by omega : ¬ (r.val + 1 = 0)), if_pos (by omega : n < r.val + 1)]
           have : 2 * n - (r.val + 1) = j - 1 := by omega
           rw [this]
       rw [hb_next k, hb_next (k + 1)]
       dsimp only [bVec]
       simp only [if_neg hr0, if_pos hrgt]
       have hrec := bSeq_rec hq0 hq1 j hj1
       have h1 : q ^ (2 * k * j) * bSeq q j +
           q ^ (2 * k + 1) * (q ^ (2 * k * (j - 1)) * bSeq q (j - 1)) =
           q ^ (2 * k * j) * (bSeq q j + q * bSeq q (j - 1)) := by
         have hp1 : q ^ (2 * k + 1) * q ^ (2 * k * (j - 1)) = q ^ (2 * k * j) * q := by
           rw [← pow_add, ← pow_succ]; congr 1
           have : 2 * k * (j - 1) + 2 * k = 2 * k * j := by
             rw [show 2 * k * (j - 1) + 2 * k = 2 * k * (j - 1) + 2 * k * 1 by ring,
                 ← Nat.mul_add, Nat.sub_add_cancel hj1]
           omega
         rw [mul_add, ← mul_assoc, hp1]; ring
       have h2 : q ^ (2 * (k + 1) * j) * bSeq q j +
           q ^ (2 * k + 2) * (q ^ (2 * (k + 1) * (j - 1)) * bSeq q (j - 1)) =
           q ^ (2 * k * j) * (q ^ (2 * j) * bSeq q j + q ^ (2 * j) * bSeq q (j - 1)) := by
         have hp1 : q ^ (2 * (k + 1) * j) = q ^ (2 * k * j) * q ^ (2 * j) := by
           rw [← pow_add]; congr 1; ring
         have hp2 : q ^ (2 * k + 2) * q ^ (2 * (k + 1) * (j - 1)) =
             q ^ (2 * k * j) * q ^ (2 * j) := by
           rw [← pow_add, ← pow_add]; congr 1
           have hmul : 2 * (k + 1) * (j - 1) + 2 * (k + 1) = 2 * (k + 1) * j := by
             rw [show 2 * (k + 1) * (j - 1) + 2 * (k + 1) = 2 * (k + 1) * (j - 1) + 2 * (k + 1) * 1 by ring,
                 ← Nat.mul_add, Nat.sub_add_cancel hj1]
           linarith [hmul, show 2 * (k + 1) * j = 2 * k * j + 2 * j by ring]
         rw [hp1, ← mul_assoc, hp2]; ring
       rw [h1, h2, hrec, sub_self, abs_zero]
 rw [Finset.sum_eq_single ⟨n, by omega⟩ (fun r _ hne => hzero r hne) (by simp)]
 rw [cycConv_shiftMinus_eval hn0, cycConv_shiftMinus_eval hn0]
 have hnext : (n + 1) % (2 * n) = n + 1 := Nat.mod_eq_of_lt (by omega)
 dsimp only [bVec]
 simp only [hnext, if_neg (by omega : ¬ (n = 0)), if_neg (by omega : ¬ (n < n)),
     if_neg (by omega : ¬ (n + 1 = 0)), if_pos (by omega : n < n + 1), zero_add]
 have hsub : 2 * n - (n + 1) = n - 1 := by omega
 rw [hsub]
 have hb_bd : |bSeq q (n - 1)| ≤ q ^ (n - 1) := bSeq_abs_le hq0 hq1 (n - 1)
 calc |q ^ (2 * k + 1) * (q ^ (2 * k * (n - 1)) * bSeq q (n - 1)) -
       q ^ (2 * k + 2) * (q ^ (2 * (k + 1) * (n - 1)) * bSeq q (n - 1))|
     ≤ |q ^ (2 * k + 1) * (q ^ (2 * k * (n - 1)) * bSeq q (n - 1))| +
       |q ^ (2 * k + 2) * (q ^ (2 * (k + 1) * (n - 1)) * bSeq q (n - 1))| := abs_sub _ _
   _ ≤ q ^ (n - 1) + q ^ (n - 1) := by
       apply add_le_add
       · rw [abs_mul, abs_mul, abs_of_pos (pow_pos hq0 _), abs_of_pos (pow_pos hq0 _)]
         have h1 : q ^ (2 * k + 1) ≤ 1 := pow_le_one₀ (le_of_lt hq0) (le_of_lt hq1)
         have h2 : q ^ (2 * k * (n - 1)) ≤ 1 := pow_le_one₀ (le_of_lt hq0) (le_of_lt hq1)
         have hinner : q ^ (2 * k * (n - 1)) * |bSeq q (n - 1)| ≤ 1 * q ^ (n - 1) :=
           mul_le_mul h2 hb_bd (abs_nonneg _) zero_le_one
         calc q ^ (2 * k + 1) * (q ^ (2 * k * (n - 1)) * |bSeq q (n - 1)|)
             ≤ 1 * (1 * q ^ (n - 1)) := mul_le_mul h1 hinner (by positivity) zero_le_one
           _ = q ^ (n - 1) := by ring
       · rw [abs_mul, abs_mul, abs_of_pos (pow_pos hq0 _), abs_of_pos (pow_pos hq0 _)]
         have h1 : q ^ (2 * k + 2) ≤ 1 := pow_le_one₀ (le_of_lt hq0) (le_of_lt hq1)
         have h2 : q ^ (2 * (k + 1) * (n - 1)) ≤ 1 := pow_le_one₀ (le_of_lt hq0) (le_of_lt hq1)
         have hinner : q ^ (2 * (k + 1) * (n - 1)) * |bSeq q (n - 1)| ≤ 1 * q ^ (n - 1) :=
           mul_le_mul h2 hb_bd (abs_nonneg _) zero_le_one
         calc q ^ (2 * k + 2) * (q ^ (2 * (k + 1) * (n - 1)) * |bSeq q (n - 1)|)
             ≤ 1 * (1 * q ^ (n - 1)) := mul_le_mul h1 hinner (by positivity) zero_le_one
           _ = q ^ (n - 1) := by ring
   _ = 2 * q ^ (n - 1) := by ring
lemma pPlus_aVec_approx {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
   ∀ N : ℕ, l1Norm (fun r => cycConv (pPlus n q N) (aVec n q 0) r - cycConv (qPlus n q N) (aVec n q N) r) ≤
     (N : ℝ) * (2 : ℝ) ^ N * (2 * q ^ (n - 2)) := by
 have hn0 : 0 < n := by omega
 have hp : 0 < 2 * n := by omega
 intro N; induction N with
 | zero =>
   dsimp only [pPlus, qPlus]; simp [l1Norm]
 | succ N ih =>
   dsimp only [pPlus, qPlus]
   have hsplit : (fun r => cycConv (cycConv (shiftPlus (q ^ (2 * N + 1))) (pPlus n q N)) (aVec n q 0) r -
         cycConv (cycConv (shiftPlus (q ^ (2 * N))) (qPlus n q N)) (aVec n q (N + 1)) r) =
       fun r =>
         cycConv (shiftPlus (q ^ (2 * N + 1)))
           (fun s => cycConv (pPlus n q N) (aVec n q 0) s - cycConv (qPlus n q N) (aVec n q N) s) r +
         cycConv (qPlus n q N)
           (fun s => cycConv (shiftPlus (q ^ (2 * N + 1))) (aVec n q N) s -
             cycConv (shiftPlus (q ^ (2 * N))) (aVec n q (N + 1)) s) r := by
     ext r
     have h1 : cycConv (shiftPlus (q ^ (2 * N + 1)))
         (fun s => cycConv (pPlus n q N) (aVec n q 0) s - cycConv (qPlus n q N) (aVec n q N) s) r =
         cycConv (cycConv (shiftPlus (q ^ (2 * N + 1))) (pPlus n q N)) (aVec n q 0) r -
         cycConv (shiftPlus (q ^ (2 * N + 1))) (cycConv (qPlus n q N) (aVec n q N)) r := by
       rw [cycConv_comm (shiftPlus _), cycConv_sub_left', cycConv_comm _ (shiftPlus _),
           cycConv_comm _ (shiftPlus _), ← cycConv_assoc]
     have h2 : cycConv (qPlus n q N)
         (fun s => cycConv (shiftPlus (q ^ (2 * N + 1))) (aVec n q N) s -
           cycConv (shiftPlus (q ^ (2 * N))) (aVec n q (N + 1)) s) r =
         cycConv (shiftPlus (q ^ (2 * N + 1))) (cycConv (qPlus n q N) (aVec n q N)) r -
         cycConv (cycConv (shiftPlus (q ^ (2 * N))) (qPlus n q N)) (aVec n q (N + 1)) r := by
       rw [cycConv_comm (qPlus n q N), cycConv_sub_left']
       congr 1
       · rw [cycConv_comm _ (qPlus n q N), ← cycConv_assoc, cycConv_comm (qPlus n q N) (shiftPlus _), cycConv_assoc]
       · rw [cycConv_comm _ (qPlus n q N), ← cycConv_assoc, cycConv_comm (qPlus n q N) (shiftPlus _)]
     rw [h1, h2]; ring
   rw [hsplit]
   have hstep := pPlus_aVec_step hn hq0 hq1 N
   have hs_l1 : l1Norm (shiftPlus (n := n) (q ^ (2 * N + 1))) ≤ 2 := by
     rw [l1Norm_shiftPlus_le hn0 (by positivity)]
     have : q ^ (2 * N + 1) ≤ 1 := pow_le_one₀ (le_of_lt hq0) (le_of_lt hq1); linarith
   have hq_l1 := l1Norm_qPlus_le_pow2 hn0 hq0 hq1 N
   have hle := l1Norm_add_le
     (cycConv (shiftPlus (q ^ (2 * N + 1)))
       (fun s => cycConv (pPlus n q N) (aVec n q 0) s - cycConv (qPlus n q N) (aVec n q N) s))
     (cycConv (qPlus n q N)
       (fun s => cycConv (shiftPlus (q ^ (2 * N + 1))) (aVec n q N) s -
         cycConv (shiftPlus (q ^ (2 * N))) (aVec n q (N + 1)) s))
   have ht1 : l1Norm (cycConv (shiftPlus (q ^ (2 * N + 1)))
       (fun s => cycConv (pPlus n q N) (aVec n q 0) s - cycConv (qPlus n q N) (aVec n q N) s)) ≤
       2 * ((N : ℝ) * (2 : ℝ) ^ N * (2 * q ^ (n - 2))) :=
     (l1Norm_cycConv_le hp _ _).trans (mul_le_mul hs_l1 ih (l1Norm_nonneg _) (by norm_num))
   have ht2 : l1Norm (cycConv (qPlus n q N)
       (fun s => cycConv (shiftPlus (q ^ (2 * N + 1))) (aVec n q N) s -
         cycConv (shiftPlus (q ^ (2 * N))) (aVec n q (N + 1)) s)) ≤
       (2 : ℝ) ^ N * (2 * q ^ (n - 2)) :=
     (l1Norm_cycConv_le hp _ _).trans (mul_le_mul hq_l1 hstep (l1Norm_nonneg _) (by positivity))
   push_cast; rw [pow_succ]
   have halg : 2 * ((N : ℝ) * (2 : ℝ) ^ N * (2 * q ^ (n - 2))) + (2 : ℝ) ^ N * (2 * q ^ (n - 2)) ≤
       ((N : ℝ) + 1) * ((2 : ℝ) ^ N * 2) * (2 * q ^ (n - 2)) := by
     have hnn : 0 ≤ (2 : ℝ) ^ N * (2 * q ^ (n - 2)) := by positivity
     linarith [show ((N : ℝ) + 1) * ((2 : ℝ) ^ N * 2) * (2 * q ^ (n - 2)) =
       2 * ((N : ℝ) * (2 : ℝ) ^ N * (2 * q ^ (n - 2))) + 2 * ((2 : ℝ) ^ N * (2 * q ^ (n - 2))) by ring]
   exact le_trans hle (le_trans (add_le_add ht1 ht2) halg)
lemma pMinus_bVec_approx {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
   ∀ N : ℕ, l1Norm (fun r => cycConv (pMinus n q N) (bVec n q 0) r - cycConv (qMinus n q N) (bVec n q N) r) ≤
     (N : ℝ) * (2 : ℝ) ^ N * (2 * q ^ (n - 1)) := by
 have hn0 : 0 < n := by omega
 have hp : 0 < 2 * n := by omega
 intro N; induction N with
 | zero =>
   dsimp only [pMinus, qMinus]; simp [l1Norm]
 | succ N ih =>
   dsimp only [pMinus, qMinus]
   have hsplit : (fun r => cycConv (cycConv (shiftMinus (q ^ (2 * N + 1))) (pMinus n q N)) (bVec n q 0) r -
         cycConv (cycConv (shiftMinus (q ^ (2 * N + 2))) (qMinus n q N)) (bVec n q (N + 1)) r) =
       fun r =>
         cycConv (shiftMinus (q ^ (2 * N + 1)))
           (fun s => cycConv (pMinus n q N) (bVec n q 0) s - cycConv (qMinus n q N) (bVec n q N) s) r +
         cycConv (qMinus n q N)
           (fun s => cycConv (shiftMinus (q ^ (2 * N + 1))) (bVec n q N) s -
             cycConv (shiftMinus (q ^ (2 * N + 2))) (bVec n q (N + 1)) s) r := by
     ext r
     have h1 : cycConv (shiftMinus (q ^ (2 * N + 1)))
         (fun s => cycConv (pMinus n q N) (bVec n q 0) s - cycConv (qMinus n q N) (bVec n q N) s) r =
         cycConv (cycConv (shiftMinus (q ^ (2 * N + 1))) (pMinus n q N)) (bVec n q 0) r -
         cycConv (shiftMinus (q ^ (2 * N + 1))) (cycConv (qMinus n q N) (bVec n q N)) r := by
       rw [cycConv_comm (shiftMinus _), cycConv_sub_left', cycConv_comm _ (shiftMinus _),
           cycConv_comm _ (shiftMinus _), ← cycConv_assoc]
     have h2 : cycConv (qMinus n q N)
         (fun s => cycConv (shiftMinus (q ^ (2 * N + 1))) (bVec n q N) s -
           cycConv (shiftMinus (q ^ (2 * N + 2))) (bVec n q (N + 1)) s) r =
         cycConv (shiftMinus (q ^ (2 * N + 1))) (cycConv (qMinus n q N) (bVec n q N)) r -
         cycConv (cycConv (shiftMinus (q ^ (2 * N + 2))) (qMinus n q N)) (bVec n q (N + 1)) r := by
       rw [cycConv_comm (qMinus n q N), cycConv_sub_left']
       congr 1
       · rw [cycConv_comm _ (qMinus n q N), ← cycConv_assoc, cycConv_comm (qMinus n q N) (shiftMinus _), cycConv_assoc]
       · rw [cycConv_comm _ (qMinus n q N), ← cycConv_assoc, cycConv_comm (qMinus n q N) (shiftMinus _)]
     rw [h1, h2]; ring
   rw [hsplit]
   have hstep := pMinus_bVec_step hn hq0 hq1 N
   have hs_l1 : l1Norm (shiftMinus (n := n) (q ^ (2 * N + 1))) ≤ 2 := by
     rw [l1Norm_shiftMinus_le hn0 (by positivity)]
     have : q ^ (2 * N + 1) ≤ 1 := pow_le_one₀ (le_of_lt hq0) (le_of_lt hq1); linarith
   have hq_l1 := l1Norm_qMinus_le_pow2 hn0 hq0 hq1 N
   have hle := l1Norm_add_le
     (cycConv (shiftMinus (q ^ (2 * N + 1)))
       (fun s => cycConv (pMinus n q N) (bVec n q 0) s - cycConv (qMinus n q N) (bVec n q N) s))
     (cycConv (qMinus n q N)
       (fun s => cycConv (shiftMinus (q ^ (2 * N + 1))) (bVec n q N) s -
         cycConv (shiftMinus (q ^ (2 * N + 2))) (bVec n q (N + 1)) s))
   have ht1 : l1Norm (cycConv (shiftMinus (q ^ (2 * N + 1)))
       (fun s => cycConv (pMinus n q N) (bVec n q 0) s - cycConv (qMinus n q N) (bVec n q N) s)) ≤
       2 * ((N : ℝ) * (2 : ℝ) ^ N * (2 * q ^ (n - 1))) :=
     (l1Norm_cycConv_le hp _ _).trans (mul_le_mul hs_l1 ih (l1Norm_nonneg _) (by norm_num))
   have ht2 : l1Norm (cycConv (qMinus n q N)
       (fun s => cycConv (shiftMinus (q ^ (2 * N + 1))) (bVec n q N) s -
         cycConv (shiftMinus (q ^ (2 * N + 2))) (bVec n q (N + 1)) s)) ≤
       (2 : ℝ) ^ N * (2 * q ^ (n - 1)) :=
     (l1Norm_cycConv_le hp _ _).trans (mul_le_mul hq_l1 hstep (l1Norm_nonneg _) (by positivity))
   push_cast; rw [pow_succ]
   have halg : 2 * ((N : ℝ) * (2 : ℝ) ^ N * (2 * q ^ (n - 1))) + (2 : ℝ) ^ N * (2 * q ^ (n - 1)) ≤
       ((N : ℝ) + 1) * ((2 : ℝ) ^ N * 2) * (2 * q ^ (n - 1)) := by
     have hnn : 0 ≤ (2 : ℝ) ^ N * (2 * q ^ (n - 1)) := by positivity
     linarith [show ((N : ℝ) + 1) * ((2 : ℝ) ^ N * 2) * (2 * q ^ (n - 1)) =
       2 * ((N : ℝ) * (2 : ℝ) ^ N * (2 * q ^ (n - 1))) + 2 * ((2 : ℝ) ^ N * (2 * q ^ (n - 1))) by ring]
   exact le_trans hle (le_trans (add_le_add ht1 ht2) halg)
lemma aVec_tail_l1 {n : ℕ} (hn : 0 < n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ) :
   l1Norm (fun r => aVec n q N r - cycDelta (2 * n) r) ≤ q ^ (2 * N) / (1 - q) := by
 have hp : 0 < 2 * n := by omega
 dsimp only [l1Norm]
 calc ∑ r : Fin (2 * n), |aVec n q N r - cycDelta (2 * n) r|
     ≤ ∑ r ∈ Finset.range n, if r = 0 then (0 : ℝ) else q ^ (2 * N) * q ^ (r - 1) := by
       have hsum_fin : ∑ r : Fin (2 * n), |aVec n q N r - cycDelta (2 * n) r| =
           ∑ m ∈ Finset.range (2 * n),
             if hm : m < 2 * n then |aVec n q N ⟨m, hm⟩ - cycDelta (2 * n) ⟨m, hm⟩| else 0 := by
         rw [← Fin.sum_univ_eq_sum_range (fun m => if hm : m < 2 * n then
           |aVec n q N ⟨m, hm⟩ - cycDelta (2 * n) ⟨m, hm⟩| else 0)]
         exact Finset.sum_congr rfl fun r _ => by rw [dif_pos r.isLt]
       rw [hsum_fin]
       have hsub : Finset.range n ⊆ Finset.range (2 * n) := Finset.range_mono (by omega)
       rw [← Finset.sum_subset hsub]
       · apply Finset.sum_le_sum; intro m hm
         have hmn : m < n := Finset.mem_range.mp hm
         rw [dif_pos (by omega : m < 2 * n)]
         dsimp only [aVec, cycDelta]
         by_cases hm0 : m = 0
         · subst hm0; rw [if_pos hn, if_pos rfl, if_pos rfl]; simp [aSeq]
         · rw [if_pos hmn, if_neg hm0, if_neg hm0, sub_zero, abs_mul, abs_of_pos (pow_pos hq0 _)]
           have ha := aSeq_abs_le hq0 hq1 m (by omega)
           have hpow : q ^ (2 * N * m) ≤ q ^ (2 * N) :=
             pow_le_pow_of_le_one (le_of_lt hq0) (le_of_lt hq1) (Nat.le_mul_of_pos_right (2 * N) (by omega))
           exact mul_le_mul hpow ha (abs_nonneg _) (by positivity)
       · intro m hm hmn
         have hm2 : m < 2 * n := Finset.mem_range.mp hm
         have hmge : ¬ (m < n) := fun h => hmn (Finset.mem_range.mpr h)
         rw [dif_pos hm2]; dsimp only [aVec, cycDelta]
         rw [if_neg hmge, if_neg (by omega : m ≠ 0), sub_self, abs_zero]
   _ ≤ q ^ (2 * N) / (1 - q) := by
       cases n with
       | zero => omega
       | succ n' =>
         rw [Finset.sum_range_succ']
         simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel, ← Finset.mul_sum]
         have hgeom : ∑ k ∈ Finset.range n', q ^ k ≤ 1 / (1 - q) := by
           rw [geom_sum_eq (ne_of_lt hq1)]
           have hden : 0 < 1 - q := by linarith
           rw [show (q ^ n' - 1) / (q - 1) = (1 - q ^ n') / (1 - q) by
             have hq1' : q - 1 = -(1 - q) := by ring
             rw [hq1', div_neg, ← neg_div]; congr 1; ring]
           exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (le_of_lt hq0) n']) (le_of_lt hden)
         calc q ^ (2 * N) * ∑ k ∈ Finset.range n', q ^ k ≤ q ^ (2 * N) * (1 / (1 - q)) :=
               mul_le_mul_of_nonneg_left hgeom (by positivity)
           _ = q ^ (2 * N) / (1 - q) := by ring
lemma bVec_tail_l1 {n : ℕ} (hn : 0 < n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ) :
   l1Norm (fun r => bVec n q N r - cycDelta (2 * n) r) ≤ q ^ (2 * N + 1) / (1 - q) := by
 have hp : 0 < 2 * n := by omega
 dsimp only [l1Norm]
 calc ∑ r : Fin (2 * n), |bVec n q N r - cycDelta (2 * n) r|
     ≤ ∑ j ∈ Finset.range n, if j = 0 then (0 : ℝ) else q ^ (2 * N) * q ^ j := by
       calc ∑ r : Fin (2 * n), |bVec n q N r - cycDelta (2 * n) r|
           = ∑ r : Fin (2 * n),
               (if n < r.val then |q ^ (2 * N * (2 * n - r.val)) * bSeq q (2 * n - r.val)| else 0) := by
             apply Finset.sum_congr rfl; intro r _
             dsimp only [bVec, cycDelta]
             by_cases hr0 : r.val = 0
             · rw [if_pos hr0, if_pos hr0, if_neg (by omega : ¬ (n < r.val))]; simp [bSeq]
             · by_cases hgt : n < r.val
               · rw [if_neg hr0, if_pos hgt, if_neg hr0, if_pos hgt, sub_zero]
               · rw [if_neg hr0, if_neg hgt, if_neg hr0, if_neg hgt, sub_self, abs_zero]
         _ = ∑ s : Fin (2 * n),
               (if 0 < s.val ∧ s.val < n then |q ^ (2 * N * s.val) * bSeq q s.val| else 0) := by
             refine Fintype.sum_equiv
               { toFun := fun r => ⟨(2 * n - r.val) % (2 * n), Nat.mod_lt _ hp⟩
                 invFun := fun s => ⟨(2 * n - s.val) % (2 * n), Nat.mod_lt _ hp⟩
                 left_inv := fun r => by
                   apply Fin.ext; dsimp only; have hr := r.isLt
                   by_cases h0 : r.val = 0
                   · simp [h0]
                   · rw [Nat.mod_eq_of_lt (by omega : 2 * n - r.val < 2 * n),
                         show 2 * n - (2 * n - r.val) = r.val by omega, Nat.mod_eq_of_lt hr]
                 right_inv := fun s => by
                   apply Fin.ext; dsimp only; have hs := s.isLt
                   by_cases h0 : s.val = 0
                   · simp [h0]
                   · rw [Nat.mod_eq_of_lt (by omega : 2 * n - s.val < 2 * n),
                         show 2 * n - (2 * n - s.val) = s.val by omega, Nat.mod_eq_of_lt hs] }
               _ _ ?_
             intro r; dsimp only [Equiv.coe_fn_mk]; have hr := r.isLt
             by_cases hgt : n < r.val
             · have hmod : (2 * n - r.val) % (2 * n) = 2 * n - r.val := Nat.mod_eq_of_lt (by omega)
               simp only [if_pos hgt, hmod, if_pos (by omega : 0 < 2 * n - r.val ∧ 2 * n - r.val < n)]
             · rw [if_neg hgt]
               by_cases h0 : r.val = 0
               · simp [h0]
               · have hmod : (2 * n - r.val) % (2 * n) = 2 * n - r.val := Nat.mod_eq_of_lt (by omega)
                 simp only [hmod, if_neg (by omega : ¬ (0 < 2 * n - r.val ∧ 2 * n - r.val < n))]
         _ ≤ ∑ j ∈ Finset.range n, if j = 0 then (0 : ℝ) else q ^ (2 * N) * q ^ j := by
             rw [Fin.sum_univ_eq_sum_range (fun j => if 0 < j ∧ j < n then |q ^ (2 * N * j) * bSeq q j| else 0)]
             rw [← Finset.sum_subset (Finset.range_mono (by omega : n ≤ 2 * n))]
             · apply Finset.sum_le_sum; intro j hj
               have hjn : j < n := Finset.mem_range.mp hj
               by_cases hj0 : j = 0
               · subst hj0; simp
               · rw [if_pos ⟨by omega, hjn⟩, if_neg hj0, abs_mul, abs_of_pos (pow_pos hq0 _)]
                 have hpow : q ^ (2 * N * j) ≤ q ^ (2 * N) :=
                   pow_le_pow_of_le_one (le_of_lt hq0) (le_of_lt hq1) (Nat.le_mul_of_pos_right (2 * N) (by omega))
                 exact mul_le_mul hpow (bSeq_abs_le hq0 hq1 j) (abs_nonneg _) (by positivity)
             · intro j _ hjn
               have : ¬ (j < n) := fun h => hjn (Finset.mem_range.mpr h)
               rw [if_neg (by omega)]
   _ ≤ q ^ (2 * N + 1) / (1 - q) := by
       cases n with
       | zero => omega
       | succ n' =>
         rw [Finset.sum_range_succ']
         simp only [↓reduceIte, add_zero, Nat.succ_ne_zero]
         have hrew : ∀ k : ℕ, q ^ (2 * N) * q ^ (k + 1) = q ^ (2 * N + 1) * q ^ k := fun k => by
           rw [pow_succ, pow_succ]; ring
         simp_rw [hrew, ← Finset.mul_sum]
         have hgeom : ∑ k ∈ Finset.range n', q ^ k ≤ 1 / (1 - q) := by
           rw [geom_sum_eq (ne_of_lt hq1)]
           have hden : 0 < 1 - q := by linarith
           rw [show (q ^ n' - 1) / (q - 1) = (1 - q ^ n') / (1 - q) by
             have hq1' : q - 1 = -(1 - q) := by ring
             rw [hq1', div_neg, ← neg_div]; congr 1; ring]
           exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (le_of_lt hq0) n']) (le_of_lt hden)
         calc q ^ (2 * N + 1) * ∑ k ∈ Finset.range n', q ^ k ≤ q ^ (2 * N + 1) * (1 / (1 - q)) :=
               mul_le_mul_of_nonneg_left hgeom (by positivity)
           _ = q ^ (2 * N + 1) / (1 - q) := by ring
lemma aVec_l1_le {n : ℕ} (hn : 0 < n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ) :
   l1Norm (aVec n q N) ≤ 1 + 1 / (1 - q) := by
 have h1 := aVec_tail_l1 hn hq0 hq1 N
 have h2 : l1Norm (aVec n q N) ≤ l1Norm (fun r => aVec n q N r - cycDelta (2 * n) r) + l1Norm (cycDelta (2 * n)) := by
   have hadd := l1Norm_add_le (fun r => aVec n q N r - cycDelta (2 * n) r) (cycDelta (2 * n))
   simpa only [sub_add_cancel] using hadd
 rw [l1Norm_cycDelta (by omega : 0 < 2 * n)] at h2
 have hqle : q ^ (2 * N) / (1 - q) ≤ 1 / (1 - q) :=
   div_le_div_of_nonneg_right (pow_le_one₀ (le_of_lt hq0) (le_of_lt hq1)) (by linarith)
 linarith
lemma bVec_l1_le {n : ℕ} (hn : 0 < n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ) :
   l1Norm (bVec n q N) ≤ 1 + 1 / (1 - q) := by
 have h1 := bVec_tail_l1 hn hq0 hq1 N
 have h2 : l1Norm (bVec n q N) ≤ l1Norm (fun r => bVec n q N r - cycDelta (2 * n) r) + l1Norm (cycDelta (2 * n)) := by
   have hadd := l1Norm_add_le (fun r => bVec n q N r - cycDelta (2 * n) r) (cycDelta (2 * n))
   simpa only [sub_add_cancel] using hadd
 rw [l1Norm_cycDelta (by omega : 0 < 2 * n)] at h2
 have hqle : q ^ (2 * N + 1) / (1 - q) ≤ 1 / (1 - q) :=
   div_le_div_of_nonneg_right (pow_le_one₀ (le_of_lt hq0) (le_of_lt hq1)) (by linarith)
 linarith
lemma qProdHalf_qInv_l1_approx {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ) :
   let E : ℝ := Real.exp (q ^ 2 / (1 - q ^ 2))
   let C0 : ℝ := 2 * E ^ 2 * (2 + 1 / (1 - q)) / (1 - q)
   l1Norm (fun r => cycConv (aVec n q 0) (bVec n q 0) r - cycConv (qProdHalf n q N) (qInv n q N) r) ≤
     Mq q * (C0 * q ^ (2 * N) +
       ((1 + 1 / (1 - q)) * (2 : ℝ) ^ N + 2 * E * (1 + 1 / (1 - q))) *
         ((N : ℝ) * (2 : ℝ) ^ N * (2 * q ^ (n - 2)))) := by
 have hn0 : 0 < n := by omega
 have hp : 0 < 2 * n := by omega
 set E : ℝ := Real.exp (q ^ 2 / (1 - q ^ 2))
 have hE1 : 1 ≤ E := Real.one_le_exp (div_nonneg (sq_nonneg q) (by nlinarith))
 set f1 := cycConv (pPlus n q N) (aVec n q 0)
 set g1 := cycConv (qPlus n q N) (aVec n q N)
 set f2 := cycConv (pMinus n q N) (bVec n q 0)
 set g2 := cycConv (qMinus n q N) (bVec n q N)
 have hlhs_eq : cycConv (qProd n q N) (cycConv (aVec n q 0) (bVec n q 0)) = cycConv f1 f2 := by
   rw [qProd_eq_pPlus_pMinus]
   dsimp only [f1, f2]
   rw [cycConv_assoc (pPlus n q N) (pMinus n q N),
       ← cycConv_assoc (pMinus n q N) (aVec n q 0) (bVec n q 0),
       cycConv_comm (pMinus n q N) (aVec n q 0),
       cycConv_assoc (aVec n q 0) (pMinus n q N) (bVec n q 0),
       ← cycConv_assoc (pPlus n q N) (aVec n q 0)]
 have hdiff_split : (fun r => cycConv f1 f2 r - qProdHalf n q N r) =
     fun r =>
       (cycConv (fun s => f1 s - g1 s) f2 r + cycConv g1 (fun s => f2 s - g2 s) r) +
       (cycConv (qProdHalf n q N) (cycConv (fun s => aVec n q N s - cycDelta (2 * n) s) (bVec n q N)) r +
        cycConv (qProdHalf n q N) (fun s => bVec n q N s - cycDelta (2 * n) s) r) := by
   ext r
   have h1 : cycConv (fun s => f1 s - g1 s) f2 r + cycConv g1 (fun s => f2 s - g2 s) r =
       cycConv f1 f2 r - cycConv g1 g2 r := by
     rw [cycConv_sub_left' f1 g1 f2 r, cycConv_comm g1 (fun s => f2 s - g2 s),
         cycConv_sub_left' f2 g2 g1 r, cycConv_comm f2 g1, cycConv_comm g2 g1]; ring
   have h2 : cycConv g1 g2 r - qProdHalf n q N r =
       cycConv (qProdHalf n q N) (cycConv (fun s => aVec n q N s - cycDelta (2 * n) s) (bVec n q N)) r +
       cycConv (qProdHalf n q N) (fun s => bVec n q N s - cycDelta (2 * n) s) r := by
     have hg12 : cycConv g1 g2 = cycConv (qProdHalf n q N) (cycConv (aVec n q N) (bVec n q N)) := by
       rw [qProdHalf_eq_qPlus_qMinus]
       dsimp only [g1, g2]
       rw [cycConv_assoc (qPlus n q N) (qMinus n q N),
           ← cycConv_assoc (qMinus n q N) (aVec n q N) (bVec n q N),
           cycConv_comm (qMinus n q N) (aVec n q N),
           cycConv_assoc (aVec n q N) (qMinus n q N) (bVec n q N),
           ← cycConv_assoc (qPlus n q N) (aVec n q N)]
     rw [hg12]
     have hterm1 : cycConv (qProdHalf n q N) (cycConv (fun s => aVec n q N s - cycDelta (2 * n) s) (bVec n q N)) r =
         cycConv (qProdHalf n q N) (cycConv (aVec n q N) (bVec n q N)) r -
         cycConv (qProdHalf n q N) (bVec n q N) r := by
       have hsub : cycConv (fun s => aVec n q N s - cycDelta (2 * n) s) (bVec n q N) =
           fun s => cycConv (aVec n q N) (bVec n q N) s - bVec n q N s := by
         ext s; rw [cycConv_sub_left', cycConv_delta_left]
       rw [hsub, cycConv_comm (qProdHalf n q N), cycConv_sub_left',
           cycConv_comm _ (qProdHalf n q N), cycConv_comm _ (qProdHalf n q N)]
     have hterm2 : cycConv (qProdHalf n q N) (fun s => bVec n q N s - cycDelta (2 * n) s) r =
         cycConv (qProdHalf n q N) (bVec n q N) r - qProdHalf n q N r := by
       rw [cycConv_comm (qProdHalf n q N), cycConv_sub_left',
           cycConv_comm _ (qProdHalf n q N), cycConv_delta_left]
     rw [hterm1, hterm2]; ring
   rw [h1, ← h2]; ring
 have hf2_l1 : l1Norm f2 ≤ (2 : ℝ) ^ N * (1 + 1 / (1 - q)) := by
   have hp_l1 : l1Norm (pMinus n q N) ≤ (2 : ℝ) ^ N := by
     clear hdiff_split hlhs_eq f1 g1 f2 g2
     induction N with
     | zero => simp [pMinus, l1Norm_cycDelta hp]
     | succ N ih =>
       dsimp only [pMinus]
       calc l1Norm (cycConv (shiftMinus (q ^ (2 * N + 1))) (pMinus n q N))
           ≤ l1Norm (shiftMinus (n := n) (q ^ (2 * N + 1))) * l1Norm (pMinus n q N) := l1Norm_cycConv_le hp _ _
         _ = (1 + q ^ (2 * N + 1)) * l1Norm (pMinus n q N) := by rw [l1Norm_shiftMinus_le hn0 (by positivity)]
         _ ≤ 2 * (2 : ℝ) ^ N := by
             have : q ^ (2 * N + 1) ≤ 1 := pow_le_one₀ (le_of_lt hq0) (le_of_lt hq1)
             exact mul_le_mul (by linarith) ih (l1Norm_nonneg _) (by norm_num)
         _ = (2 : ℝ) ^ (N + 1) := by rw [pow_succ]; ring
   exact (l1Norm_cycConv_le hp _ _).trans (mul_le_mul hp_l1 (bVec_l1_le hn0 hq0 hq1 0) (l1Norm_nonneg _) (by positivity))
 have hg1_l1 : l1Norm g1 ≤ 2 * E * (1 + 1 / (1 - q)) :=
   (l1Norm_cycConv_le hp _ _).trans
     (mul_le_mul (l1Norm_qPlus_le hn0 hq0 hq1 N) (aVec_l1_le hn0 hq0 hq1 N) (l1Norm_nonneg _) (by positivity))
 have hqh_l1 : l1Norm (qProdHalf n q N) ≤ 2 * E ^ 2 := by
   rw [qProdHalf_eq_qPlus_qMinus]
   calc l1Norm (cycConv (qPlus n q N) (qMinus n q N))
       ≤ l1Norm (qPlus n q N) * l1Norm (qMinus n q N) := l1Norm_cycConv_le hp _ _
     _ ≤ (2 * E) * E := mul_le_mul (l1Norm_qPlus_le hn0 hq0 hq1 N) (l1Norm_qMinus_le hn0 hq0 hq1 N)
           (l1Norm_nonneg _) (by positivity)
     _ = 2 * E ^ 2 := by ring
 have herr_a := pPlus_aVec_approx hn hq0 hq1 N
 have herr_b : l1Norm (fun r => f2 r - g2 r) ≤ (N : ℝ) * (2 : ℝ) ^ N * (2 * q ^ (n - 2)) := by
   have h1 := pMinus_bVec_approx hn hq0 hq1 N
   have hq_le : q ^ (n - 1) ≤ q ^ (n - 2) := pow_le_pow_of_le_one (le_of_lt hq0) (le_of_lt hq1) (by omega)
   have hnn : 0 ≤ (N : ℝ) * (2 : ℝ) ^ N := by positivity
   nlinarith
 have hpiece1 : l1Norm (cycConv (fun s => f1 s - g1 s) f2) ≤
     ((1 + 1 / (1 - q)) * (2 : ℝ) ^ N) * ((N : ℝ) * (2 : ℝ) ^ N * (2 * q ^ (n - 2))) := by
   calc l1Norm (cycConv (fun s => f1 s - g1 s) f2)
       ≤ l1Norm (fun s => f1 s - g1 s) * l1Norm f2 := l1Norm_cycConv_le hp _ _
     _ ≤ ((N : ℝ) * (2 : ℝ) ^ N * (2 * q ^ (n - 2))) * ((2 : ℝ) ^ N * (1 + 1 / (1 - q))) :=
         mul_le_mul herr_a hf2_l1 (l1Norm_nonneg _) (by positivity)
     _ = ((1 + 1 / (1 - q)) * (2 : ℝ) ^ N) * ((N : ℝ) * (2 : ℝ) ^ N * (2 * q ^ (n - 2))) := by ring
 have hpiece2 : l1Norm (cycConv g1 (fun s => f2 s - g2 s)) ≤
     (2 * E * (1 + 1 / (1 - q))) * ((N : ℝ) * (2 : ℝ) ^ N * (2 * q ^ (n - 2))) :=
   (l1Norm_cycConv_le hp _ _).trans (mul_le_mul hg1_l1 herr_b (l1Norm_nonneg _) (by positivity))
 have hpiece3 : l1Norm (cycConv (qProdHalf n q N)
     (cycConv (fun s => aVec n q N s - cycDelta (2 * n) s) (bVec n q N))) ≤
     2 * E ^ 2 * ((q ^ (2 * N) / (1 - q)) * (1 + 1 / (1 - q))) := by
   have hinner := (l1Norm_cycConv_le hp _ _).trans
     (mul_le_mul (aVec_tail_l1 hn0 hq0 hq1 N) (bVec_l1_le hn0 hq0 hq1 N) (l1Norm_nonneg _) (by positivity))
   exact (l1Norm_cycConv_le hp _ _).trans (mul_le_mul hqh_l1 hinner (l1Norm_nonneg _) (by positivity))
 have hpiece4 : l1Norm (cycConv (qProdHalf n q N) (fun s => bVec n q N s - cycDelta (2 * n) s)) ≤
     2 * E ^ 2 * (q ^ (2 * N) / (1 - q)) := by
   have hb := bVec_tail_l1 hn0 hq0 hq1 N
   have hqle : q ^ (2 * N + 1) / (1 - q) ≤ q ^ (2 * N) / (1 - q) :=
     div_le_div_of_nonneg_right (pow_le_pow_of_le_one (le_of_lt hq0) (le_of_lt hq1) (by omega)) (by linarith)
   exact (l1Norm_cycConv_le hp _ _).trans (mul_le_mul hqh_l1 (le_trans hb hqle) (l1Norm_nonneg _) (by positivity))
 have hprod_diff : l1Norm (fun r => cycConv (qProd n q N) (cycConv (aVec n q 0) (bVec n q 0)) r - qProdHalf n q N r) ≤
     (2 * E ^ 2 * (2 + 1 / (1 - q)) / (1 - q)) * q ^ (2 * N) +
     ((1 + 1 / (1 - q)) * (2 : ℝ) ^ N + 2 * E * (1 + 1 / (1 - q))) *
       ((N : ℝ) * (2 : ℝ) ^ N * (2 * q ^ (n - 2))) := by
   rw [hlhs_eq, hdiff_split]
   have h1 := l1Norm_add_le
     (fun r => cycConv (fun s => f1 s - g1 s) f2 r + cycConv g1 (fun s => f2 s - g2 s) r)
     (fun r => cycConv (qProdHalf n q N) (cycConv (fun s => aVec n q N s - cycDelta (2 * n) s) (bVec n q N)) r +
               cycConv (qProdHalf n q N) (fun s => bVec n q N s - cycDelta (2 * n) s) r)
   have h2 := l1Norm_add_le (cycConv (fun s => f1 s - g1 s) f2) (cycConv g1 (fun s => f2 s - g2 s))
   have h3 := l1Norm_add_le
     (cycConv (qProdHalf n q N) (cycConv (fun s => aVec n q N s - cycDelta (2 * n) s) (bVec n q N)))
     (cycConv (qProdHalf n q N) (fun s => bVec n q N s - cycDelta (2 * n) s))
   have halg : 2 * E ^ 2 * (q ^ (2 * N) / (1 - q) * (1 + 1 / (1 - q))) + 2 * E ^ 2 * (q ^ (2 * N) / (1 - q)) =
       (2 * E ^ 2 * (2 + 1 / (1 - q)) / (1 - q)) * q ^ (2 * N) := by ring
   linarith
 have hconv_id : (fun r => cycConv (aVec n q 0) (bVec n q 0) r - cycConv (qProdHalf n q N) (qInv n q N) r) =
     cycConv (qInv n q N)
       (fun s => cycConv (qProd n q N) (cycConv (aVec n q 0) (bVec n q 0)) s - qProdHalf n q N s) := by
   ext r
   rw [cycConv_comm (qInv n q N), cycConv_sub_left',
       cycConv_comm (cycConv (qProd n q N) _) (qInv n q N),
       ← cycConv_assoc, qInv_mul_qProd hn0 hq0 hq1 N, cycConv_delta_left]
 rw [hconv_id]
 exact (l1Norm_cycConv_le hp _ _).trans
   (mul_le_mul (qInv_l1Norm_le hn0 hq0 hq1 N) hprod_diff (l1Norm_nonneg _) (by linarith [Mq_ge_one hq0 hq1]))
def sInt (n : ℕ) (r : Fin (2 * n)) : ℤ :=
 if r.val ≤ n then (r.val : ℤ) else (r.val : ℤ) - (2 * n : ℤ)
lemma sInt_sq_sub_nonneg (u : ℤ) : 0 ≤ u ^ 2 - u := by
 have : u ^ 2 - u = u * (u - 1) := by ring
 rw [this]
 rcases le_or_gt u 0 with h | h
 · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
 · exact mul_nonneg (by omega) (by omega)
lemma qProdHalf_eq_zpow_qProd {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
   ∀ N : ℕ, N + 1 < n → ∀ r : Fin (2 * n),
     qProdHalf n q N r = q ^ (-sInt n r) * qProd n q N r := by
 intro N; induction N with
 | zero =>
   intro h0 r; dsimp only [qProdHalf, qProd, cycDelta]
   by_cases hr : r.val = 0
   · rw [if_pos hr]; dsimp only [sInt]; rw [hr, if_pos (Nat.zero_le _)]; simp
   · rw [if_neg hr, mul_zero]
 | succ N ih =>
   intro hNn r
   have hn0 : 0 < n := by omega
   have hp : 0 < 2 * n := by omega
   have hNlt : N + 1 < n := by omega
   have hqne : q ≠ 0 := ne_of_gt hq0
   have hsupp : ∀ s : Fin (2 * n), N < (sInt n s).natAbs → qProd n q N s = 0 := by
     intro s hs
     have hev := qProd_eval hq0 hq1 N (by omega) s
     dsimp only [sInt] at hs
     rw [hev, if_neg (by omega)]
   have hplus : ∀ s : Fin (2 * n),
       cycConv (shiftPlus (q ^ (2 * N))) (qProdHalf n q N) s =
       q ^ (-sInt n s) * cycConv (shiftPlus (q ^ (2 * N + 1))) (qProd n q N) s := by
     intro s
     rw [cycConv_shiftPlus_eval hn0, cycConv_shiftPlus_eval hn0, ih hNlt s, ih hNlt]
     set s_prev : Fin (2 * n) := ⟨(s.val + 2 * n - 1) % (2 * n), Nat.mod_lt _ hp⟩
     by_cases hprev_in : (sInt n s_prev).natAbs ≤ N
     · have hs_eq : sInt n s = sInt n s_prev + 1 := by
         dsimp only [sInt, s_prev] at hprev_in ⊢
         have hs := s.isLt
         by_cases hs0 : s.val = 0
         · have hmod : (0 + 2 * n - 1) % (2 * n) = 2 * n - 1 := by rw [zero_add, Nat.mod_eq_of_lt (by omega)]
           simp only [hs0, hmod, if_pos (Nat.zero_le _), if_neg (by omega : ¬ (2 * n - 1 ≤ n))]
           omega
         · have hmod : (s.val + 2 * n - 1) % (2 * n) = s.val - 1 := by
             rw [show s.val + 2 * n - 1 = (s.val - 1) + 2 * n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
           simp only [hmod] at hprev_in ⊢
           by_cases hle : s.val ≤ n
           · rw [if_pos hle, if_pos (by omega : s.val - 1 ≤ n)]; omega
           · by_cases hle' : s.val - 1 ≤ n
             · rw [if_pos hle'] at hprev_in; omega
             · rw [if_neg hle, if_neg hle']; omega
       have hpow : q ^ (2 * N) * q ^ (-sInt n s_prev) = q ^ (-sInt n s) * q ^ (2 * N + 1) := by
         rw [← zpow_natCast q (2 * N), ← zpow_natCast q (2 * N + 1), ← zpow_add₀ hqne, ← zpow_add₀ hqne]
         congr 1; rw [hs_eq]; push_cast; ring
       rw [mul_add, ← mul_assoc, hpow]; ring
     · have h0 := hsupp s_prev (by omega)
       rw [h0]; ring
   dsimp only [qProdHalf, qProd]
   rw [cycConv_shiftMinus_eval hn0, cycConv_shiftMinus_eval hn0, hplus r, hplus]
   set r_next : Fin (2 * n) := ⟨(r.val + 1) % (2 * n), Nat.mod_lt _ hp⟩
   by_cases hnext_good : (sInt n r_next).natAbs ≤ N + 1 ∧ r.val ≠ n ∧ r_next.val ≠ n
   · obtain ⟨hnext_in, hr_ne_n, hnext_ne_n⟩ := hnext_good
     have hr_eq : sInt n r_next = sInt n r + 1 := by
       dsimp only [sInt, r_next] at hnext_in hnext_ne_n ⊢
       have hr := r.isLt
       by_cases hlast : r.val + 1 = 2 * n
       · simp only [hlast, Nat.mod_self, if_pos (Nat.zero_le _), if_neg (by omega : ¬ (r.val ≤ n))]; omega
       · have hmod : (r.val + 1) % (2 * n) = r.val + 1 := Nat.mod_eq_of_lt (by omega)
         simp only [hmod] at hnext_in hnext_ne_n ⊢
         by_cases hle : r.val + 1 ≤ n
         · rw [if_pos hle, if_pos (by omega : r.val ≤ n)]; omega
         · rw [if_neg hle, if_neg (by omega : ¬ (r.val ≤ n))]; omega
     have hpow : q ^ (2 * N + 2) * q ^ (-sInt n r_next) = q ^ (-sInt n r) * q ^ (2 * N + 1) := by
       rw [← zpow_natCast q (2 * N + 2), ← zpow_natCast q (2 * N + 1), ← zpow_add₀ hqne, ← zpow_add₀ hqne]
       congr 1; rw [hr_eq]; push_cast; ring
     rw [mul_add, ← mul_assoc, hpow]; ring
   ·
     have h0 : cycConv (shiftPlus (q ^ (2 * N + 1))) (qProd n q N) r_next = 0 := by
       rw [cycConv_shiftPlus_eval hn0]
       set rn_prev : Fin (2 * n) := ⟨(r_next.val + 2 * n - 1) % (2 * n), Nat.mod_lt _ hp⟩
       have hrn_prev : rn_prev = r := by
         apply Fin.ext; dsimp only [rn_prev, r_next]; have hr := r.isLt
         by_cases hlast : r.val + 1 = 2 * n
         · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
         · rw [Nat.mod_eq_of_lt (by omega : r.val + 1 < 2 * n),
               show r.val + 1 + 2 * n - 1 = r.val + 2 * n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
       rw [hrn_prev]
       have hboth : N < (sInt n r_next).natAbs ∧ N < (sInt n r).natAbs := by
         have hr := r.isLt
         dsimp only [sInt, r_next] at hnext_good ⊢
         by_cases hlast : r.val + 1 = 2 * n
         · simp only [hlast, Nat.mod_self, if_pos (Nat.zero_le _)] at hnext_good ⊢
           omega
         · simp only [Nat.mod_eq_of_lt (by omega : r.val + 1 < 2 * n)] at hnext_good ⊢
           split_ifs at hnext_good ⊢ <;> omega
       rw [hsupp r_next hboth.1, hsupp r hboth.2, mul_zero, add_zero]
     rw [h0]; ring
lemma qProdHalf_eval {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
   (N : ℕ) (hNn : N + 1 < n) (r : Fin (2 * n)) :
   qProdHalf n q N r =
     if (sInt n r).natAbs ≤ N then
       qBinom (q ^ 2) (2 * N) (N + (sInt n r).natAbs) * q ^ ((sInt n r ^ 2 - sInt n r).toNat)
     else 0 := by
 have h1 := qProdHalf_eq_zpow_qProd hq0 hq1 N hNn r
 have h2 := qProd_eval hq0 hq1 N (by omega) r
 rw [h1, h2]
 set u : ℤ := sInt n r
 change q ^ (-u) * (if u.natAbs ≤ N then qBinom (q ^ 2) (2 * N) (N + u.natAbs) * q ^ (u.natAbs ^ 2) else 0) =
   if u.natAbs ≤ N then qBinom (q ^ 2) (2 * N) (N + u.natAbs) * q ^ ((u ^ 2 - u).toNat) else 0
 split_ifs with hle
 · have hqne : q ≠ 0 := ne_of_gt hq0
   have hpow : q ^ (-u) * q ^ (u.natAbs ^ 2) = q ^ ((u ^ 2 - u).toNat) := by
     rw [← zpow_natCast q (u.natAbs ^ 2), ← zpow_add₀ hqne, ← zpow_natCast q ((u ^ 2 - u).toNat),
         Int.toNat_of_nonneg (sInt_sq_sub_nonneg u)]
     congr 1
     have hsq : ((u.natAbs ^ 2 : ℕ) : ℤ) = u ^ 2 := by
       rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs]
     rw [hsq]; ring
   rw [mul_left_comm, hpow]
 · ring
noncomputable def gGaussHalf (q : ℝ) (n : ℕ) (r : Fin (2 * n)) : ℝ :=
 Real.sqrt q * q ^ ((sInt n r ^ 2 - sInt n r).toNat) /
   ∑ s : Fin (2 * n), q ^ ((if s.val ≤ n then s.val else 2 * n - s.val) ^ 2)
noncomputable def qKernHalf (n : ℕ) (q : ℝ) (N : ℕ) (r : Fin (2 * n)) : ℝ :=
 Real.sqrt q * qProdHalf n q N r / ∑ s : Fin (2 * n), qProd n q N s
lemma cycConv_qKernHalf_qKernInv {n : ℕ} (hn : 0 < n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
   (N : ℕ) (r : Fin (2 * n)) :
   cycConv (qKernHalf n q N) (qKernInv n q N) r =
     Real.sqrt q * cycConv (qProdHalf n q N) (qInv n q N) r := by
 set S : ℝ := ∑ s : Fin (2 * n), qProd n q N s
 have hSpos : 0 < S := sum_qProd_pos hn hq0 N
 have hSne : S ≠ 0 := ne_of_gt hSpos
 have h1 : qKernHalf n q N = fun s => (Real.sqrt q / S) * qProdHalf n q N s := by
   ext s; dsimp only [qKernHalf, S]; ring
 have h2 : qKernInv n q N = fun s => S * qInv n q N s := rfl
 rw [h1, h2, cycConv_smul_left, cycConv_comm, cycConv_smul_left, cycConv_comm]
 field_simp [hSne]
lemma ratio_l1_le {n : ℕ} (hn : 0 < n) (a b c d : Fin (2 * n) → ℝ)
   (hc_nn : ∀ r, 0 ≤ c r) (hd_nn : ∀ r, 0 ≤ d r)
   (hc0 : c ⟨0, by omega⟩ = 1) (hd0 : d ⟨0, by omega⟩ = 1) :
   ∑ r : Fin (2 * n), |a r / (∑ s : Fin (2 * n), c s) - b r / (∑ s : Fin (2 * n), d s)| ≤
     (∑ r : Fin (2 * n), |a r - b r|) +
     (∑ r : Fin (2 * n), |b r|) * (∑ r : Fin (2 * n), |c r - d r|) := by
 set Sc : ℝ := ∑ s : Fin (2 * n), c s
 set Sd : ℝ := ∑ s : Fin (2 * n), d s
 have hSc1 : 1 ≤ Sc := by
   have := Finset.single_le_sum (f := c) (fun r _ => hc_nn r) (Finset.mem_univ (⟨0, by omega⟩ : Fin (2 * n)))
   linarith
 have hSd1 : 1 ≤ Sd := by
   have := Finset.single_le_sum (f := d) (fun r _ => hd_nn r) (Finset.mem_univ (⟨0, by omega⟩ : Fin (2 * n)))
   linarith
 have hSc_pos : 0 < Sc := by linarith
 have hSd_pos : 0 < Sd := by linarith
 have hScSd1 : 1 ≤ Sc * Sd := by nlinarith
 have hdiff_le : |Sd - Sc| ≤ ∑ r : Fin (2 * n), |c r - d r| := by
   have heq : Sd - Sc = -(∑ r : Fin (2 * n), (c r - d r)) := by
     dsimp only [Sc, Sd]; rw [Finset.sum_sub_distrib]; ring
   rw [heq, abs_neg]
   exact Finset.abs_sum_le_sum_abs _ _
 have hterm : ∀ r : Fin (2 * n),
     |a r / Sc - b r / Sd| ≤ |a r - b r| + |b r| * |Sd - Sc| := by
   intro r
   have hsplit : a r / Sc - b r / Sd = (a r - b r) / Sc + b r * (Sd - Sc) / (Sc * Sd) := by
     field_simp [ne_of_gt hSc_pos, ne_of_gt hSd_pos]; ring
   rw [hsplit]
   calc |(a r - b r) / Sc + b r * (Sd - Sc) / (Sc * Sd)|
       ≤ |(a r - b r) / Sc| + |b r * (Sd - Sc) / (Sc * Sd)| := abs_add_le _ _
     _ = |a r - b r| / Sc + |b r| * |Sd - Sc| / (Sc * Sd) := by
         rw [abs_div, abs_of_pos hSc_pos, abs_div, abs_mul, abs_of_pos (mul_pos hSc_pos hSd_pos)]
     _ ≤ |a r - b r| + |b r| * |Sd - Sc| := by
         have h1 : |a r - b r| / Sc ≤ |a r - b r| := div_le_self (abs_nonneg _) hSc1
         have h2 : |b r| * |Sd - Sc| / (Sc * Sd) ≤ |b r| * |Sd - Sc| :=
           div_le_self (by positivity) hScSd1
         linarith
 calc ∑ r : Fin (2 * n), |a r / Sc - b r / Sd|
     ≤ ∑ r : Fin (2 * n), (|a r - b r| + |b r| * |Sd - Sc|) := Finset.sum_le_sum fun r _ => hterm r
   _ = (∑ r : Fin (2 * n), |a r - b r|) + (∑ r : Fin (2 * n), |b r|) * |Sd - Sc| := by
       rw [Finset.sum_add_distrib, ← Finset.sum_mul]
   _ ≤ (∑ r : Fin (2 * n), |a r - b r|) + (∑ r : Fin (2 * n), |b r|) * (∑ r : Fin (2 * n), |c r - d r|) := by
       have hbn : 0 ≤ ∑ r : Fin (2 * n), |b r| := Finset.sum_nonneg fun _ _ => abs_nonneg _
       linarith [mul_le_mul_of_nonneg_left hdiff_le hbn]
lemma halfGauss_num_l1_le {n : ℕ} (hn : 0 < n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
   ∑ r : Fin (2 * n), |Real.sqrt q * q ^ ((sInt n r ^ 2 - sInt n r).toNat)| ≤ 3 / (1 - q) := by
 have h1q : 0 < 1 - q := by linarith
 have hsq_le : Real.sqrt q ≤ 1 := by
   rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (le_of_lt hq1)
 have hterm_le : ∀ r : Fin (2 * n),
     |Real.sqrt q * q ^ ((sInt n r ^ 2 - sInt n r).toNat)| ≤
       q ^ ((if r.val ≤ n then r.val else 2 * n - r.val) - 1) := by
   intro r
   rw [abs_of_nonneg (by positivity)]
   have hexp : (if r.val ≤ n then r.val else 2 * n - r.val) - 1 ≤ (sInt n r ^ 2 - sInt n r).toNat := by
     dsimp only [sInt]
     have hr := r.isLt
     split_ifs with hle
     · have hsq : ((r.val - 1 : ℕ) : ℤ) ≤ (r.val : ℤ) ^ 2 - (r.val : ℤ) := by
         by_cases hr0 : r.val = 0
         · rw [hr0]; norm_num
         · have h1 : (r.val : ℤ) - 1 ≤ (r.val : ℤ) ^ 2 - (r.val : ℤ) := by
             have : 0 ≤ ((r.val : ℤ) - 1) ^ 2 := sq_nonneg _
             nlinarith
           omega
       omega
     · have hsq : ((2 * n - r.val - 1 : ℕ) : ℤ) ≤
           ((r.val : ℤ) - (2 * n : ℤ)) ^ 2 - ((r.val : ℤ) - (2 * n : ℤ)) := by
         have : 0 ≤ ((r.val : ℤ) - (2 * n : ℤ)) ^ 2 := sq_nonneg _
         omega
       omega
   calc Real.sqrt q * q ^ ((sInt n r ^ 2 - sInt n r).toNat)
       ≤ 1 * q ^ ((sInt n r ^ 2 - sInt n r).toNat) := mul_le_mul_of_nonneg_right hsq_le (by positivity)
     _ = q ^ ((sInt n r ^ 2 - sInt n r).toNat) := one_mul _
     _ ≤ q ^ ((if r.val ≤ n then r.val else 2 * n - r.val) - 1) :=
         pow_le_pow_of_le_one (le_of_lt hq0) (le_of_lt hq1) hexp
 have hsum_le : ∑ r : Fin (2 * n), q ^ ((if r.val ≤ n then r.val else 2 * n - r.val) - 1) ≤
     1 + 2 * (1 / (1 - q)) := by
   have hsplit : ∑ r : Fin (2 * n), q ^ ((if r.val ≤ n then r.val else 2 * n - r.val) - 1) =
       (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => r.val ≤ n), q ^ (r.val - 1)) +
       (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => ¬ (r.val ≤ n)), q ^ (2 * n - r.val - 1)) := by
     have := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
       (p := fun r : Fin (2 * n) => r.val ≤ n)
       (f := fun r : Fin (2 * n) => q ^ ((if r.val ≤ n then r.val else 2 * n - r.val) - 1))).symm
     rw [this]; congr 1
     · apply Finset.sum_congr rfl; intro r hr; rw [Finset.mem_filter] at hr; rw [if_pos hr.2]
     · apply Finset.sum_congr rfl; intro r hr; rw [Finset.mem_filter] at hr; rw [if_neg hr.2]
   rw [hsplit]
   have hgeom : ∀ m : ℕ, ∑ j ∈ Finset.range m, q ^ j ≤ 1 / (1 - q) := by
     intro m; rw [geom_sum_eq (ne_of_lt hq1)]
     rw [show (q ^ m - 1) / (q - 1) = (1 - q ^ m) / (1 - q) by field_simp [ne_of_gt h1q, (by linarith : q - 1 ≠ 0)]; ring]
     exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (le_of_lt hq0) m]) (le_of_lt h1q)
   have hpart1 : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => r.val ≤ n), q ^ (r.val - 1) ≤
       1 + 1 / (1 - q) := by
     have h0 : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => r.val ≤ n), q ^ (r.val - 1) =
         1 + ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => 1 ≤ r.val ∧ r.val ≤ n), q ^ (r.val - 1) := by
       have hpart := (Finset.sum_filter_add_sum_filter_not
         (s := Finset.univ.filter (fun r : Fin (2 * n) => r.val ≤ n))
         (p := fun r : Fin (2 * n) => r.val = 0) (f := fun r => q ^ (r.val - 1))).symm
       rw [hpart]; congr 1
       · have hs : (Finset.univ.filter (fun r : Fin (2 * n) => r.val ≤ n)).filter (fun r => r.val = 0) =
             {⟨0, by omega⟩} := by
           ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
           constructor
           · exact fun h => h.2
           · intro h; exact ⟨by omega, h⟩
         rw [hs, Finset.sum_singleton]; simp
       · congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
     rw [h0]
     have hbij : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => 1 ≤ r.val ∧ r.val ≤ n), q ^ (r.val - 1) =
         ∑ j ∈ Finset.range n, q ^ j := by
       apply Finset.sum_nbij' (fun r => r.val - 1) (fun j => ⟨(j + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩)
       · intro r hr; rw [Finset.mem_filter] at hr; rw [Finset.mem_range]; omega
       · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_filter]
         refine ⟨Finset.mem_univ _, ?_⟩
         dsimp only; rw [Nat.mod_eq_of_lt (by omega : j + 1 < 2 * n)]; omega
       · intro r hr; rw [Finset.mem_filter] at hr; apply Fin.ext; dsimp only
         rw [show r.val - 1 + 1 = r.val by omega, Nat.mod_eq_of_lt r.isLt]
       · intro j hj; rw [Finset.mem_range] at hj; dsimp only
         rw [Nat.mod_eq_of_lt (by omega : j + 1 < 2 * n)]; omega
       · intro r _; rfl
     rw [hbij]; linarith [hgeom n]
   have hpart2 : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => ¬ (r.val ≤ n)), q ^ (2 * n - r.val - 1) ≤
       1 / (1 - q) := by
     have hbij : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => ¬ (r.val ≤ n)), q ^ (2 * n - r.val - 1) =
         ∑ j ∈ Finset.range (n - 1), q ^ j := by
       apply Finset.sum_nbij' (fun r => 2 * n - r.val - 1) (fun j => ⟨(2 * n - 1 - j) % (2 * n), Nat.mod_lt _ (by omega)⟩)
       · intro r hr; rw [Finset.mem_filter] at hr; rw [Finset.mem_range]; have := r.isLt; omega
       · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_filter]
         refine ⟨Finset.mem_univ _, ?_⟩
         dsimp only; rw [Nat.mod_eq_of_lt (by omega : 2 * n - 1 - j < 2 * n)]; omega
       · intro r hr; rw [Finset.mem_filter] at hr; apply Fin.ext; dsimp only; have := r.isLt
         rw [show 2 * n - 1 - (2 * n - r.val - 1) = r.val by omega, Nat.mod_eq_of_lt this]
       · intro j hj; rw [Finset.mem_range] at hj; dsimp only
         rw [Nat.mod_eq_of_lt (by omega : 2 * n - 1 - j < 2 * n)]; omega
       · intro r _; rfl
     rw [hbij]; exact hgeom (n - 1)
   linarith
 have h1le : (1 : ℝ) ≤ 1 / (1 - q) := by rw [le_div_iff₀ h1q]; linarith
 calc ∑ r : Fin (2 * n), |Real.sqrt q * q ^ ((sInt n r ^ 2 - sInt n r).toNat)|
     ≤ ∑ r : Fin (2 * n), q ^ ((if r.val ≤ n then r.val else 2 * n - r.val) - 1) :=
       Finset.sum_le_sum fun r _ => hterm_le r
   _ ≤ 1 + 2 * (1 / (1 - q)) := hsum_le
   _ ≤ 3 / (1 - q) := by linarith [show 1 + 2 * (1 / (1 - q)) ≤ 1 / (1 - q) + 2 * (1 / (1 - q)) by linarith,
                                   show 1 / (1 - q) + 2 * (1 / (1 - q)) = 3 / (1 - q) by ring]
lemma halfGauss_tail_sum_le {n : ℕ} (hn : 0 < n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
   (K : ℕ) (hK1 : 1 ≤ K) (hKn : K ≤ n) :
   ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) =>
       K < (if r.val ≤ n then r.val else 2 * n - r.val)),
       Real.sqrt q * q ^ ((sInt n r ^ 2 - sInt n r).toNat) ≤
     2 * q ^ (K ^ 2) / (1 - q) := by
 let uNat : Fin (2 * n) → ℕ := fun r => if r.val ≤ n then r.val else 2 * n - r.val
 have hsq_le : Real.sqrt q ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (le_of_lt hq1)
 have hstep : ∀ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r),
     Real.sqrt q * q ^ ((sInt n r ^ 2 - sInt n r).toNat) ≤ q ^ ((uNat r - 1) ^ 2) := by
   intro r hr; rw [Finset.mem_filter] at hr
   have huK : K < uNat r := hr.2
   have hexp : (uNat r - 1) ^ 2 ≤ (sInt n r ^ 2 - sInt n r).toNat := by
     dsimp only [uNat, sInt] at huK ⊢
     have hrlt := r.isLt
     split_ifs at huK ⊢ with hle
     · have h1 : (((r.val - 1 : ℕ) ^ 2 : ℕ) : ℤ) ≤ (r.val : ℤ) ^ 2 - (r.val : ℤ) := by
         have : ((r.val - 1 : ℕ) : ℤ) = (r.val : ℤ) - 1 := by omega
         rw [Nat.cast_pow, this]; nlinarith
       omega
     · have h1 : (((2 * n - r.val - 1 : ℕ) ^ 2 : ℕ) : ℤ) ≤
           ((r.val : ℤ) - (2 * n : ℤ)) ^ 2 - ((r.val : ℤ) - (2 * n : ℤ)) := by
         have : ((2 * n - r.val - 1 : ℕ) : ℤ) = (2 * n : ℤ) - (r.val : ℤ) - 1 := by omega
         rw [Nat.cast_pow, this]; nlinarith
       omega
   calc Real.sqrt q * q ^ ((sInt n r ^ 2 - sInt n r).toNat)
       ≤ 1 * q ^ ((sInt n r ^ 2 - sInt n r).toNat) := mul_le_mul_of_nonneg_right hsq_le (by positivity)
     _ = q ^ ((sInt n r ^ 2 - sInt n r).toNat) := one_mul _
     _ ≤ q ^ ((uNat r - 1) ^ 2) := pow_le_pow_of_le_one (le_of_lt hq0) (le_of_lt hq1) hexp
 have hsum_u : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r), q ^ ((uNat r - 1) ^ 2) ≤
     2 * q ^ (K ^ 2) / (1 - q) := by
   let b : Fin (2 * n) → ℝ := fun r => q ^ ((uNat r - 1) ^ 2)
   have hnn : ∀ r, 0 ≤ b r := fun r => by dsimp only [b]; positivity
   have hsub : Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r) ⊆
       (Finset.Icc (K + 1) n).image (fun u => (⟨u % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n))) ∪
       (Finset.Icc (K + 1) n).image (fun u => (⟨(2 * n - u) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n))) := by
     intro r hr; rw [Finset.mem_filter] at hr
     have huK := hr.2; dsimp only [uNat] at huK
     rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
     split_ifs at huK with hle
     · left; refine ⟨r.val, Finset.mem_Icc.mpr ⟨by omega, hle⟩, Fin.ext (Nat.mod_eq_of_lt r.isLt)⟩
     · right; refine ⟨2 * n - r.val, Finset.mem_Icc.mpr ⟨by omega, by have := r.isLt; omega⟩, ?_⟩
       apply Fin.ext; dsimp only; have := r.isLt
       rw [show 2 * n - (2 * n - r.val) = r.val by omega, Nat.mod_eq_of_lt this]
   have hle_u := Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => hnn r
   have hui := Finset.sum_union_inter (f := b)
     (s₁ := (Finset.Icc (K + 1) n).image (fun u => (⟨u % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n))))
     (s₂ := (Finset.Icc (K + 1) n).image (fun u => (⟨(2 * n - u) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n))))
   have hinter_nn : 0 ≤ ∑ r ∈
       ((Finset.Icc (K + 1) n).image (fun u => (⟨u % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n))) ∩
        (Finset.Icc (K + 1) n).image (fun u => (⟨(2 * n - u) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n)))), b r :=
     Finset.sum_nonneg fun r _ => hnn r
   have him1 : (∑ r ∈ (Finset.Icc (K + 1) n).image (fun u => (⟨u % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n))), b r) ≤
       ∑ u ∈ Finset.Icc (K + 1) n, q ^ ((u - 1) ^ 2) := by
     calc _ ≤ ∑ u ∈ Finset.Icc (K + 1) n, b ⟨u % (2 * n), Nat.mod_lt _ (by omega)⟩ :=
           Finset.sum_image_le_of_nonneg fun u _ => hnn _
       _ = ∑ u ∈ Finset.Icc (K + 1) n, q ^ ((u - 1) ^ 2) := by
           apply Finset.sum_congr rfl; intro u hu; rw [Finset.mem_Icc] at hu
           simp only [b, uNat, Nat.mod_eq_of_lt (by omega : u < 2 * n), hu.2, ↓reduceIte]
   have him2 : (∑ r ∈ (Finset.Icc (K + 1) n).image (fun u => (⟨(2 * n - u) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n))), b r) ≤
       ∑ u ∈ Finset.Icc (K + 1) n, q ^ ((u - 1) ^ 2) := by
     calc _ ≤ ∑ u ∈ Finset.Icc (K + 1) n, b ⟨(2 * n - u) % (2 * n), Nat.mod_lt _ (by omega)⟩ :=
           Finset.sum_image_le_of_nonneg fun u _ => hnn _
       _ = ∑ u ∈ Finset.Icc (K + 1) n, q ^ ((u - 1) ^ 2) := by
           apply Finset.sum_congr rfl; intro u hu; rw [Finset.mem_Icc] at hu
           simp only [b, uNat, Nat.mod_eq_of_lt (by omega : 2 * n - u < 2 * n)]
           split_ifs with hle <;> (congr 2; omega)
   have hgeom : ∑ u ∈ Finset.Icc (K + 1) n, q ^ ((u - 1) ^ 2) ≤ q ^ (K ^ 2) / (1 - q) := by
     have hterm : ∀ u ∈ Finset.Icc (K + 1) n, q ^ ((u - 1) ^ 2) ≤ q ^ (K ^ 2) * q ^ (u - (K + 1)) := by
       intro u hu; rw [Finset.mem_Icc] at hu; rw [← pow_add]
       apply pow_le_pow_of_le_one (le_of_lt hq0) (le_of_lt hq1)
       have : u - 1 = K + (u - (K + 1)) := by omega
       rw [this]; nlinarith
     calc ∑ u ∈ Finset.Icc (K + 1) n, q ^ ((u - 1) ^ 2)
         ≤ ∑ u ∈ Finset.Icc (K + 1) n, q ^ (K ^ 2) * q ^ (u - (K + 1)) := Finset.sum_le_sum hterm
       _ = q ^ (K ^ 2) * ∑ j ∈ Finset.range (n - K), q ^ j := by
           rw [← Finset.mul_sum]; congr 1
           apply Finset.sum_nbij' (fun u => u - (K + 1)) (fun j => K + 1 + j)
           · intro u hu; rw [Finset.mem_Icc] at hu; rw [Finset.mem_range]; omega
           · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
           · intro u hu; rw [Finset.mem_Icc] at hu; omega
           · intro j _; omega
           · intro u _; rfl
       _ ≤ q ^ (K ^ 2) * (1 / (1 - q)) := by
           apply mul_le_mul_of_nonneg_left _ (by positivity)
           rw [geom_sum_eq (ne_of_lt hq1)]
           have h1q : 0 < 1 - q := by linarith
           rw [show (q ^ (n - K) - 1) / (q - 1) = (1 - q ^ (n - K)) / (1 - q) by
             field_simp [ne_of_gt h1q, (by linarith : q - 1 ≠ 0)]; ring]
           exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (le_of_lt hq0) (n - K)]) (le_of_lt h1q)
       _ = q ^ (K ^ 2) / (1 - q) := by ring
   have hmul2 : 2 * (q ^ (K ^ 2) / (1 - q)) = 2 * q ^ (K ^ 2) / (1 - q) := by ring
   linarith
 exact (Finset.sum_le_sum hstep).trans hsum_u
lemma qKern_and_qKernHalf_l1_forall {q ε : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hε : 0 < ε) :
   ∃ N0 : ℕ, ∀ N ≥ N0, ∀ n : ℕ, N + 1 < n →
     l1Norm (fun r => qKern n q N r - gGauss q n r) < ε ∧
     l1Norm (fun r => qKernHalf n q N r - gGaussHalf q n r) < ε := by
 have h1q : 0 < 1 - q := by linarith
 have hr0 : 0 ≤ q ^ 2 := sq_nonneg q
 have hr1 : q ^ 2 < 1 := by nlinarith
 set δ : ℝ := ε * (1 - q) / 16
 have hδ : 0 < δ := by positivity
 have htend_q : Filter.Tendsto (fun k : ℕ => q ^ k) Filter.atTop (nhds 0) :=
   tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hq0) hq1
 obtain ⟨K0, hK0⟩ := (Metric.tendsto_atTop.mp htend_q) (δ * (1 - q) / 2) (by positivity)
 set K : ℕ := max K0 1
 have hK1 : 1 ≤ K := le_max_right _ _
 have hKtail : 2 * q ^ (K ^ 2) / (1 - q) < δ := by
   have hle : q ^ (K ^ 2) ≤ q ^ K0 :=
     pow_le_pow_of_le_one (le_of_lt hq0) (le_of_lt hq1) (by have : K0 ≤ K := le_max_left _ _; nlinarith)
   have h1 := hK0 K0 le_rfl
   rw [Real.dist_eq, sub_zero, abs_of_pos (pow_pos hq0 K0)] at h1
   rw [div_lt_iff₀ h1q]; linarith
 have htend_r : Filter.Tendsto (fun k : ℕ => (q ^ 2) ^ k) Filter.atTop (nhds 0) :=
   tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
 have hKR_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
 obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp htend_r)
   (δ / (((2 * K + 1 : ℕ) : ℝ) * (K : ℝ))) (by positivity)
 have hMcore : ((2 * K + 1 : ℕ) : ℝ) * ((K : ℝ) * (q ^ 2) ^ (M + 1)) < δ := by
   have h1 := hM (M + 1) (by omega)
   rw [Real.dist_eq, sub_zero, abs_of_pos (pow_pos (sq_pos_of_pos hq0) (M + 1))] at h1
   have hpos : (0 : ℝ) < ((2 * K + 1 : ℕ) : ℝ) * (K : ℝ) := by positivity
   have h2 := (lt_div_iff₀ hpos).mp h1
   linarith [show ((2 * K + 1 : ℕ) : ℝ) * ((K : ℝ) * (q ^ 2) ^ (M + 1)) =
     (q ^ 2) ^ (M + 1) * (((2 * K + 1 : ℕ) : ℝ) * (K : ℝ)) by ring]
 refine ⟨K + M, fun N hN n hNn => ?_⟩
 have hn0 : 0 < n := by omega
 have hKn : K ≤ n := by omega
 have hqB_pos : 0 < qBinom (q ^ 2) (2 * N) N := qBinom_pos hr0 hr1 (by omega)
 let uNat : Fin (2 * n) → ℕ := fun r => if r.val ≤ n then r.val else 2 * n - r.val
 let c : Fin (2 * n) → ℝ := fun r => qProd n q N r / qBinom (q ^ 2) (2 * N) N
 let d : Fin (2 * n) → ℝ := fun r => q ^ (uNat r ^ 2)
 let a : Fin (2 * n) → ℝ := fun r => Real.sqrt q * qProdHalf n q N r / qBinom (q ^ 2) (2 * N) N
 let b : Fin (2 * n) → ℝ := fun r => Real.sqrt q * q ^ ((sInt n r ^ 2 - sInt n r).toNat)
 have huNat_eq : ∀ r : Fin (2 * n), (sInt n r).natAbs = uNat r := by
   intro r; dsimp only [sInt, uNat]; have := r.isLt; split_ifs <;> omega
 have hc_eval : ∀ r : Fin (2 * n), c r =
     if uNat r ≤ N then qBinom (q ^ 2) (2 * N) (N + uNat r) / qBinom (q ^ 2) (2 * N) N * d r else 0 := by
   intro r; dsimp only [c, d]
   have hq := qProd_eval hq0 hq1 N (by omega) r
   change qProd n q N r = if (sInt n r).natAbs ≤ N then qBinom (q ^ 2) (2 * N) (N + (sInt n r).natAbs) * q ^ ((sInt n r).natAbs ^ 2) else 0 at hq
   rw [hq, huNat_eq r]
   split_ifs with h
   · ring
   · simp
 have ha_eval : ∀ r : Fin (2 * n), a r =
     if uNat r ≤ N then qBinom (q ^ 2) (2 * N) (N + uNat r) / qBinom (q ^ 2) (2 * N) N * b r else 0 := by
   intro r; dsimp only [a, b]
   rw [qProdHalf_eval hq0 hq1 N hNn r, huNat_eq r]
   split_ifs with h
   · ring
   · simp
 have hc_nn : ∀ r, 0 ≤ c r := fun r => by
   rw [hc_eval r]; split_ifs with h
   · have := qBinom_pos hr0 hr1 (show N + uNat r ≤ 2 * N by omega)
     dsimp only [d]; positivity
   · exact le_rfl
 have hd_nn : ∀ r, 0 ≤ d r := fun r => by dsimp only [d]; positivity
 have ha_nn : ∀ r, 0 ≤ a r := fun r => by
   rw [ha_eval r]; split_ifs with h
   · have := qBinom_pos hr0 hr1 (show N + uNat r ≤ 2 * N by omega)
     dsimp only [b]; positivity
   · exact le_rfl
 have hc_le_d : ∀ r, c r ≤ d r := fun r => by
   rw [hc_eval r]; split_ifs with h
   · have hhi := (qBinom_ratio_bounds hr0 hr1 N (uNat r) h).2
     have hdn : 0 ≤ d r := hd_nn r
     nlinarith
   · exact hd_nn r
 have ha_le_b : ∀ r, a r ≤ b r := fun r => by
   rw [ha_eval r]; split_ifs with h
   · have hhi := (qBinom_ratio_bounds hr0 hr1 N (uNat r) h).2
     have hbn : 0 ≤ b r := by dsimp only [b]; positivity
     nlinarith
   · dsimp only [b]; positivity
 have hc0 : c ⟨0, by omega⟩ = 1 := by
   rw [hc_eval ⟨0, by omega⟩]; simp [uNat, d, ne_of_gt hqB_pos]
 have hd0 : d ⟨0, by omega⟩ = 1 := by simp [uNat, d]
 have hcard_core : (Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K)).card ≤ 2 * K + 1 := by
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
   calc _ ≤ ((Finset.range (K + 1)).image _ ∪ (Finset.range K).image _).card := Finset.card_le_card hsub
     _ ≤ ((Finset.range (K + 1)).image _).card + ((Finset.range K).image _).card := Finset.card_union_le _ _
     _ ≤ (Finset.range (K + 1)).card + (Finset.range K).card :=
         Nat.add_le_add Finset.card_image_le Finset.card_image_le
     _ = 2 * K + 1 := by simp; omega
 have hratio_core : ∀ r : Fin (2 * n), uNat r ≤ K →
     1 - qBinom (q ^ 2) (2 * N) (N + uNat r) / qBinom (q ^ 2) (2 * N) N ≤ (K : ℝ) * (q ^ 2) ^ (M + 1) := by
   intro r huK
   have huN : uNat r ≤ N := by omega
   have hlo := (qBinom_ratio_bounds hr0 hr1 N (uNat r) huN).1
   have hpow_le : (q ^ 2) ^ (N - uNat r + 1) ≤ (q ^ 2) ^ (M + 1) :=
     pow_le_pow_of_le_one hr0 (le_of_lt hr1) (by omega)
   have hbern := one_sub_pow_ge_one_sub_mul (pow_nonneg hr0 (N - uNat r + 1))
     (pow_le_one₀ hr0 (le_of_lt hr1)) (uNat r)
   have huKR : (uNat r : ℝ) ≤ (K : ℝ) := by exact_mod_cast huK
   calc 1 - qBinom (q ^ 2) (2 * N) (N + uNat r) / qBinom (q ^ 2) (2 * N) N
       ≤ 1 - (1 - (q ^ 2) ^ (N - uNat r + 1)) ^ uNat r := by linarith
     _ ≤ (uNat r : ℝ) * (q ^ 2) ^ (N - uNat r + 1) := by linarith
     _ ≤ (K : ℝ) * (q ^ 2) ^ (M + 1) := mul_le_mul huKR hpow_le (by positivity) (Nat.cast_nonneg K)
 have hcd_sum : ∑ r : Fin (2 * n), |c r - d r| < 2 * δ := by
   have habs : ∀ r, |c r - d r| = d r - c r := fun r => by rw [abs_of_nonpos (by linarith [hc_le_d r])]; ring
   simp_rw [habs]
   have hsplit : ∑ r : Fin (2 * n), (d r - c r) =
       (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K), (d r - c r)) +
       (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r), (d r - c r)) := by
     have := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
       (p := fun r : Fin (2 * n) => uNat r ≤ K) (f := fun r => d r - c r)).symm
     rw [this]; congr 2; ext r; simp
   rw [hsplit]
   have hcore : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K), (d r - c r) < δ := by
     have ht : ∀ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K),
         d r - c r ≤ (K : ℝ) * (q ^ 2) ^ (M + 1) := by
       intro r hr; rw [Finset.mem_filter] at hr
       rw [hc_eval r, if_pos (by omega : uNat r ≤ N)]
       have h1 : d r - qBinom (q ^ 2) (2 * N) (N + uNat r) / qBinom (q ^ 2) (2 * N) N * d r =
           (1 - qBinom (q ^ 2) (2 * N) (N + uNat r) / qBinom (q ^ 2) (2 * N) N) * d r := by ring
       rw [h1]
       have hd1 : d r ≤ 1 := pow_le_one₀ (le_of_lt hq0) (le_of_lt hq1)
       exact (mul_le_mul (hratio_core r hr.2) hd1 (hd_nn r) (by positivity)).trans (by linarith)
     calc ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K), (d r - c r)
         ≤ ∑ _r ∈ Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K), ((K : ℝ) * (q ^ 2) ^ (M + 1)) :=
           Finset.sum_le_sum ht
       _ = ((Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K)).card : ℝ) * ((K : ℝ) * (q ^ 2) ^ (M + 1)) := by simp
       _ ≤ ((2 * K + 1 : ℕ) : ℝ) * ((K : ℝ) * (q ^ 2) ^ (M + 1)) :=
           mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_core) (by positivity)
       _ < δ := hMcore
   have htail : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r), (d r - c r) < δ := by
     have h1 : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r), (d r - c r) ≤
         ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r), d r :=
       Finset.sum_le_sum fun r _ => by linarith [hc_nn r]
     have h2 := geom_tail_sum_le hn0 hq0 hq1 K hKn
     have h3 : 2 * q ^ ((K + 1) ^ 2) / (1 - q) ≤ 2 * q ^ (K ^ 2) / (1 - q) :=
       div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
         (pow_le_pow_of_le_one (le_of_lt hq0) (le_of_lt hq1) (by nlinarith)) (by norm_num)) (le_of_lt h1q)
     exact lt_of_le_of_lt (le_trans (le_trans h1 h2) h3) hKtail
   linarith
 have hab_sum : ∑ r : Fin (2 * n), |a r - b r| < 2 * δ := by
   have habs : ∀ r, |a r - b r| = b r - a r := fun r => by rw [abs_of_nonpos (by linarith [ha_le_b r])]; ring
   simp_rw [habs]
   have hsplit : ∑ r : Fin (2 * n), (b r - a r) =
       (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K), (b r - a r)) +
       (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r), (b r - a r)) := by
     have := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
       (p := fun r : Fin (2 * n) => uNat r ≤ K) (f := fun r => b r - a r)).symm
     rw [this]; congr 2; ext r; simp
   rw [hsplit]
   have hcore : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K), (b r - a r) < δ := by
     have ht : ∀ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K),
         b r - a r ≤ (K : ℝ) * (q ^ 2) ^ (M + 1) := by
       intro r hr; rw [Finset.mem_filter] at hr
       rw [ha_eval r, if_pos (by omega : uNat r ≤ N)]
       have h1 : b r - qBinom (q ^ 2) (2 * N) (N + uNat r) / qBinom (q ^ 2) (2 * N) N * b r =
           (1 - qBinom (q ^ 2) (2 * N) (N + uNat r) / qBinom (q ^ 2) (2 * N) N) * b r := by ring
       rw [h1]
       have hb1 : b r ≤ 1 := by
         dsimp only [b]
         have hsq : Real.sqrt q ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (le_of_lt hq1)
         have hpow : q ^ ((sInt n r ^ 2 - sInt n r).toNat) ≤ 1 := pow_le_one₀ (le_of_lt hq0) (le_of_lt hq1)
         nlinarith [Real.sqrt_nonneg q]
       have hbn : 0 ≤ b r := by dsimp only [b]; positivity
       exact (mul_le_mul (hratio_core r hr.2) hb1 hbn (by positivity)).trans (by linarith)
     calc ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K), (b r - a r)
         ≤ ∑ _r ∈ Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K), ((K : ℝ) * (q ^ 2) ^ (M + 1)) :=
           Finset.sum_le_sum ht
       _ = ((Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K)).card : ℝ) * ((K : ℝ) * (q ^ 2) ^ (M + 1)) := by simp
       _ ≤ ((2 * K + 1 : ℕ) : ℝ) * ((K : ℝ) * (q ^ 2) ^ (M + 1)) :=
           mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_core) (by positivity)
       _ < δ := hMcore
   have htail : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r), (b r - a r) < δ := by
     have h1 : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r), (b r - a r) ≤
         ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r), b r :=
       Finset.sum_le_sum fun r _ => by linarith [ha_nn r]
     exact lt_of_le_of_lt (le_trans h1 (halfGauss_tail_sum_le hn0 hq0 hq1 K hK1 hKn)) hKtail
   linarith
 have hqB_ne : qBinom (q ^ 2) (2 * N) N ≠ 0 := ne_of_gt hqB_pos
 have hqK_eq : ∀ r, qKern n q N r = c r / ∑ s : Fin (2 * n), c s := fun r => by
   dsimp only [qKern, c]; rw [← Finset.sum_div, div_div_div_cancel_right₀ hqB_ne]
 have hqKH_eq : ∀ r, qKernHalf n q N r = a r / ∑ s : Fin (2 * n), c s := fun r => by
   dsimp only [qKernHalf, a, c]; rw [← Finset.sum_div, div_div_div_cancel_right₀ hqB_ne]
 have hgd : ∀ r, gGauss q n r = d r / ∑ s : Fin (2 * n), d s := fun _ => rfl
 have hgdh : ∀ r, gGaussHalf q n r = b r / ∑ s : Fin (2 * n), d s := fun _ => rfl
 constructor
 · dsimp only [l1Norm]
   simp_rw [hqK_eq, hgd]
   have h1 := normalized_l1_le hn0 c d hc_nn hd_nn hc0 hd0
   have h2 : 4 * δ ≤ ε := by
     dsimp only [δ]
     have : 4 * (ε * (1 - q) / 16) = ε * (1 - q) / 4 := by ring
     rw [this]; nlinarith
   linarith
 · dsimp only [l1Norm]
   simp_rw [hqKH_eq, hgdh]
   have h1 := ratio_l1_le hn0 a b c d hc_nn hd_nn hc0 hd0
   have h2 : ∑ r : Fin (2 * n), |b r| ≤ 3 / (1 - q) := halfGauss_num_l1_le hn0 hq0 hq1
   have h3 : (∑ r : Fin (2 * n), |b r|) * (∑ r : Fin (2 * n), |c r - d r|) ≤ (3 / (1 - q)) * (2 * δ) :=
     mul_le_mul h2 (le_of_lt hcd_sum) (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
   have h4 : 2 * δ + (3 / (1 - q)) * (2 * δ) < ε := by
     dsimp only [δ]
     have heq1 : (3 / (1 - q)) * (2 * (ε * (1 - q) / 16)) = 3 * ε / 8 := by field_simp [ne_of_gt h1q]; ring
     have heq2 : 2 * (ε * (1 - q) / 16) = ε * (1 - q) / 8 := by ring
     rw [heq1, heq2]; nlinarith
   linarith
noncomputable def rMixed {n : ℕ} (hn : 0 < n) (m s : ℕ) (r : Fin (2 * n)) : ℝ :=
 ((KshiftMod n ⟨(r.val + 2 * n - 1) % (2 * n), Nat.mod_lt _ (by omega)⟩ : ℝ) ^ s *
  (KshiftMod n r : ℝ) ^ (m - s)) / uScale hn m
lemma rMixed_nonneg {n : ℕ} (hn : 0 < n) (m s : ℕ) (r : Fin (2 * n)) :
   0 ≤ rMixed hn m s r := by
 dsimp only [rMixed]
 have hS : 0 < uScale hn m := uScale_pos hn m
 positivity
lemma rMixed_l1Norm_le_one {n : ℕ} (hn : 0 < n) (m s : ℕ) (hsm : s ≤ m) :
   l1Norm (rMixed hn m s) ≤ 1 := by
 have hp : 0 < 2 * n := by omega
 have hSpos : 0 < uScale hn m := uScale_pos hn m
 by_cases hm0 : m = 0
 · subst hm0; have hs0 : s = 0 := by omega
   subst hs0; dsimp only [l1Norm, rMixed, uScale]
   simp only [Nat.sub_self, pow_zero, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
   have hpos : (0 : ℝ) < (2 * n : ℕ) := by exact_mod_cast hp
   rw [abs_of_pos (div_pos one_pos hpos), mul_one_div_cancel (ne_of_gt hpos)]
 · have hm : 0 < m := by omega
   let w : Fin m → Fin (2 * n) := fun i =>
     if i.val < s then ⟨1 % (2 * n), Nat.mod_lt _ hp⟩ else ⟨0, hp⟩
   have hsum_eq : ∑ r : Fin (2 * n), |rMixed hn m s r| =
       (∑ r : Fin (2 * n), ∏ i : Fin m,
         (KshiftMod n ⟨(r.val + 2 * n - (w i).val) % (2 * n), Nat.mod_lt _ hp⟩ : ℝ)) / uScale hn m := by
     have habs : ∀ r, |rMixed hn m s r| = rMixed hn m s r := fun r => abs_of_nonneg (rMixed_nonneg hn m s r)
     simp_rw [habs]; dsimp only [rMixed]; rw [← Finset.sum_div]; congr 1
     apply Finset.sum_congr rfl; intro r _
     have hpart := (Finset.prod_filter_mul_prod_filter_not (s := Finset.univ)
       (p := fun i : Fin m => i.val < s)
       (f := fun i : Fin m => (KshiftMod n ⟨(r.val + 2 * n - (w i).val) % (2 * n), Nat.mod_lt _ hp⟩ : ℝ))).symm
     rw [hpart]; congr 1
     · have h1 : ∀ i ∈ Finset.univ.filter (fun i : Fin m => i.val < s),
           (KshiftMod n ⟨(r.val + 2 * n - (w i).val) % (2 * n), Nat.mod_lt _ hp⟩ : ℝ) =
           (KshiftMod n ⟨(r.val + 2 * n - 1) % (2 * n), Nat.mod_lt _ hp⟩ : ℝ) := by
         intro i hi; rw [Finset.mem_filter] at hi
         simp only [w, if_pos hi.2]
         congr 2; apply Fin.ext; dsimp only
         have h1mod : 1 % (2 * n) = 1 := Nat.mod_eq_of_lt (by omega)
         rw [h1mod]
       rw [Finset.prod_congr rfl h1, Finset.prod_const]
       congr 1
       have hcard : (Finset.univ.filter (fun i : Fin m => i.val < s)).card = s := by
         have heq : (Finset.univ.filter (fun i : Fin m => i.val < s)) =
             (Finset.range s).attach.image (fun j => (⟨j.1, by have := Finset.mem_range.mp j.2; omega⟩ : Fin m)) := by
           ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, true_and]
           constructor
           · intro hi; exact ⟨⟨i.val, Finset.mem_range.mpr hi⟩, Fin.ext rfl⟩
           · rintro ⟨⟨j, hj⟩, rfl⟩; exact Finset.mem_range.mp hj
         rw [heq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
             Finset.card_attach, Finset.card_range]
       exact hcard.symm
     · have h2 : ∀ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.val < s),
           (KshiftMod n ⟨(r.val + 2 * n - (w i).val) % (2 * n), Nat.mod_lt _ hp⟩ : ℝ) =
           (KshiftMod n r : ℝ) := by
         intro i hi; rw [Finset.mem_filter] at hi
         simp only [w, if_neg hi.2]
         congr 2; apply Fin.ext; dsimp only
         rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
       rw [Finset.prod_congr rfl h2, Finset.prod_const]
       congr 1
       have hcard1 : (Finset.univ.filter (fun i : Fin m => i.val < s)).card = s := by
         have heq : (Finset.univ.filter (fun i : Fin m => i.val < s)) =
             (Finset.range s).attach.image (fun j => (⟨j.1, by have := Finset.mem_range.mp j.2; omega⟩ : Fin m)) := by
           ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, true_and]
           constructor
           · intro hi; exact ⟨⟨i.val, Finset.mem_range.mpr hi⟩, Fin.ext rfl⟩
           · rintro ⟨⟨j, hj⟩, rfl⟩; exact Finset.mem_range.mp hj
         rw [heq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
             Finset.card_attach, Finset.card_range]
       have htot : (Finset.univ.filter (fun i : Fin m => i.val < s)).card +
           (Finset.univ.filter (fun i : Fin m => ¬ i.val < s)).card = m := by
         have h := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin m)))
           (p := fun i : Fin m => i.val < s) (f := fun _ => (1 : ℕ))
         simpa only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] using h
       rw [hcard1] at htot
       omega
   rw [l1Norm, hsum_eq, div_le_one hSpos]
   exact unshiftedMass_sum_le_scale hn hm w
lemma kshift_pow_approx {c δ M_core : ℝ} {n m K v k : ℕ}
   (hc : 0 < c) (hδ : 0 < δ) (hMpos : 0 < M_core)
   (hn100 : 100 ≤ n) (hmn_le : (m : ℝ) / (n : ℝ) ≤ c + 1)
   (hn_core : 16 * M_core * (c + 1) * (3600 * ((K + 1 : ℕ) : ℝ) ^ 2 + 3456 * 162 + 1) / δ + 2 ≤ (n : ℝ))
   (hv : v ≤ K + 1) (hk : k ≤ m) :
   |((Kshift n v : ℝ) / (Kshift n 0 : ℝ)) ^ k - (Real.exp (-9 * (v : ℝ) ^ 2 / (2 * (n : ℝ)))) ^ k| <
     δ / (8 * M_core) := by
 have hn0 : 0 < n := by omega
 have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
 have hK0pos : (0 : ℝ) < (Kshift n 0 : ℝ) := by exact_mod_cast Kshift_zero_pos hn0
 set K1 : ℕ := K + 1
 have hxv0 : 0 ≤ (Kshift n v : ℝ) / (Kshift n 0 : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt hK0pos)
 have hxv1 : (Kshift n v : ℝ) / (Kshift n 0 : ℝ) ≤ 1 :=
   (div_le_one hK0pos).mpr (Nat.cast_le.mpr (Kshift_antitone_le n (Nat.zero_le _)))
 have hyv0 : 0 ≤ Real.exp (-9 * (v : ℝ) ^ 2 / (2 * (n : ℝ))) := le_of_lt (Real.exp_pos _)
 have hyv1 : Real.exp (-9 * (v : ℝ) ^ 2 / (2 * (n : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr (by
   have : 0 ≤ 9 * (v : ℝ) ^ 2 / (2 * (n : ℝ)) := by positivity
   linarith [show -9 * (v : ℝ) ^ 2 / (2 * (n : ℝ)) = -(9 * (v : ℝ) ^ 2 / (2 * (n : ℝ))) by ring])
 have hpow := pow_sub_pow_abs_le hxv0 hxv1 hyv0 hyv1 k
 have hbd := Kshift_ratio_bound n hn100 (v : ℤ)
 simp only [Int.cast_natCast] at hbd
 have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
   have : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
   linarith
 have hbinom := pow_ten_ninths_ge n
 have hquad : (n : ℝ) * ((n : ℝ) - 1) / 162 ≤ (10 / 9 : ℝ) ^ n := by
   have : (0 : ℝ) ≤ (n : ℝ) / 9 := by positivity
   linarith
 have h109 : (10 / 9 : ℝ) ^ n * (9 / 10 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
 have h910 : (n : ℝ) * (9 / 10 : ℝ) ^ n ≤ 162 / ((n : ℝ) - 1) := by
   rw [le_div_iff₀ hn1_pos]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 9 / 10) n]
 have hvR : (v : ℝ) ≤ (K1 : ℝ) := by exact_mod_cast hv
 have hvsq : (v : ℝ) ^ 2 ≤ (K1 : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg v) hvR 2
 have hkR : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk
 have hinner : 3600 * (v : ℝ) ^ 2 / (n : ℝ) + 3456 * ((n : ℝ) * (9 / 10 : ℝ) ^ n) ≤
     (3600 * (K1 : ℝ) ^ 2 + 3456 * 162) / ((n : ℝ) - 1) := by
   have h1a : 3600 * (v : ℝ) ^ 2 / (n : ℝ) ≤ 3600 * (K1 : ℝ) ^ 2 / (n : ℝ) :=
     div_le_div_of_nonneg_right (by linarith) (le_of_lt hnR)
   have h1b : 3600 * (K1 : ℝ) ^ 2 / (n : ℝ) ≤ 3600 * (K1 : ℝ) ^ 2 / ((n : ℝ) - 1) :=
     div_le_div_of_nonneg_left (by positivity) hn1_pos (by linarith)
   have h2' : 3456 * ((n : ℝ) * (9 / 10 : ℝ) ^ n) ≤ 3456 * 162 / ((n : ℝ) - 1) := by
     have := mul_le_mul_of_nonneg_left h910 (by norm_num : (0 : ℝ) ≤ 3456)
     linarith [show 3456 * (162 / ((n : ℝ) - 1)) = 3456 * 162 / ((n : ℝ) - 1) by ring]
   rw [add_div]; linarith
 have hmul_eq : (m : ℝ) * (3600 * (v : ℝ) ^ 2 / (n : ℝ) ^ 2 + 3456 * (9 / 10 : ℝ) ^ n) =
     ((m : ℝ) / (n : ℝ)) * (3600 * (v : ℝ) ^ 2 / (n : ℝ) + 3456 * ((n : ℝ) * (9 / 10 : ℝ) ^ n)) := by
   field_simp [ne_of_gt hnR]
 have hlt_eps : (c + 1) * (3600 * (K1 : ℝ) ^ 2 + 3456 * 162) / ((n : ℝ) - 1) < δ / (8 * M_core) := by
   rw [div_lt_div_iff₀ hn1_pos (by positivity)]
   have h1' : 16 * M_core * (c + 1) * (3600 * (K1 : ℝ) ^ 2 + 3456 * 162 + 1) / δ < (n : ℝ) - 1 := by
     linarith
   have h2' := (div_lt_iff₀ hδ).mp h1'
   have h3' : (c + 1) * (3600 * (K1 : ℝ) ^ 2 + 3456 * 162) * (8 * M_core) <
       16 * M_core * (c + 1) * (3600 * (K1 : ℝ) ^ 2 + 3456 * 162 + 1) := by
     have : 0 < 8 * M_core * (c + 1) := by positivity
     nlinarith
   linarith
 calc |((Kshift n v : ℝ) / (Kshift n 0 : ℝ)) ^ k - (Real.exp (-9 * (v : ℝ) ^ 2 / (2 * (n : ℝ)))) ^ k|
     ≤ (k : ℝ) * |(Kshift n v : ℝ) / (Kshift n 0 : ℝ) - Real.exp (-9 * (v : ℝ) ^ 2 / (2 * (n : ℝ)))| := hpow
   _ ≤ (m : ℝ) * (3600 * (v : ℝ) ^ 2 / (n : ℝ) ^ 2 + 3456 * (9 / 10 : ℝ) ^ n) :=
       mul_le_mul hkR hbd (abs_nonneg _) (Nat.cast_nonneg m)
   _ = ((m : ℝ) / (n : ℝ)) * (3600 * (v : ℝ) ^ 2 / (n : ℝ) + 3456 * ((n : ℝ) * (9 / 10 : ℝ) ^ n)) := hmul_eq
   _ ≤ (c + 1) * ((3600 * (K1 : ℝ) ^ 2 + 3456 * 162) / ((n : ℝ) - 1)) :=
       mul_le_mul hmn_le hinner (by positivity) (by positivity)
   _ = (c + 1) * (3600 * (K1 : ℝ) ^ 2 + 3456 * 162) / ((n : ℝ) - 1) := by ring
   _ < δ / (8 * M_core) := hlt_eps
lemma half_ratio_diff {c δ M_core : ℝ} {n m K t : ℕ}
   (hδ : 0 < δ) (hMpos : 0 < M_core) (hn0 : 0 < n)
   (ht_abs : |2 * (t : ℝ) - (m : ℝ)| ≤ 1)
   (hmn_diff : |(m : ℝ) / (n : ℝ) - c| < δ / (16 * M_core * (9 * ((K + 1 : ℕ) : ℝ) ^ 2 / 2 + 1)))
   (hn_half : 16 * M_core * (9 * ((K + 1 : ℕ) : ℝ) ^ 2 / 2 + 1) / δ + 2 ≤ (n : ℝ)) :
   |(t : ℝ) / (n : ℝ) - c / 2| < δ / (16 * M_core * (9 * ((K + 1 : ℕ) : ℝ) ^ 2 / 2 + 1)) := by
 have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
 set K1 : ℕ := K + 1
 set D : ℝ := 9 * (K1 : ℝ) ^ 2 / 2 + 1
 have hDpos : 0 < D := by positivity
 have h1 : |(t : ℝ) / (n : ℝ) - ((m : ℝ) / (n : ℝ)) / 2| ≤ 1 / (2 * (n : ℝ)) := by
   have heq : (t : ℝ) / (n : ℝ) - ((m : ℝ) / (n : ℝ)) / 2 = (2 * (t : ℝ) - (m : ℝ)) / (2 * (n : ℝ)) := by
     field_simp [ne_of_gt hnR]
   rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
   exact div_le_div_of_nonneg_right ht_abs (by positivity)
 have h2 : |((m : ℝ) / (n : ℝ)) / 2 - c / 2| < δ / (32 * M_core * D) := by
   rw [show ((m : ℝ) / (n : ℝ)) / 2 - c / 2 = ((m : ℝ) / (n : ℝ) - c) / 2 by ring,
       abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
   have hhalf : δ / (16 * M_core * D) / 2 = δ / (32 * M_core * D) := by ring
   rw [← hhalf]
   exact div_lt_div_of_pos_right hmn_diff (by norm_num)
 have h3 : 1 / (2 * (n : ℝ)) < δ / (32 * M_core * D) := by
   rw [div_lt_div_iff₀ (by positivity) (by positivity)]
   have h1' : 16 * M_core * D / δ < (n : ℝ) := by linarith
   have h2' := (div_lt_iff₀ hδ).mp h1'
   linarith
 have htri := abs_sub_le ((t : ℝ) / (n : ℝ)) (((m : ℝ) / (n : ℝ)) / 2) (c / 2)
 have hsum : δ / (32 * M_core * D) + δ / (32 * M_core * D) = δ / (16 * M_core * D) := by ring
 linarith
lemma rMixed_core_term_bound {c δ M_core : ℝ} {n m K : ℕ}
   (hc : 0 < c) (hδ : 0 < δ) (hMpos : 0 < M_core)
   (hn100 : 100 ≤ n) (hK2n : K + 2 ≤ n)
   (hmn_le : (m : ℝ) / (n : ℝ) ≤ c + 1)
   (hmn_diff : |(m : ℝ) / (n : ℝ) - c| < δ / (16 * M_core * (9 * ((K + 1 : ℕ) : ℝ) ^ 2 / 2 + 1)))
   (hn_core : 16 * M_core * (c + 1) * (3600 * ((K + 1 : ℕ) : ℝ) ^ 2 + 3456 * 162 + 1) / δ + 2 ≤ (n : ℝ))
   (hn_half : 16 * M_core * (9 * ((K + 1 : ℕ) : ℝ) ^ 2 / 2 + 1) / δ + 2 ≤ (n : ℝ))
   (r : Fin (2 * n)) (huK : (if r.val ≤ n then r.val else 2 * n - r.val) ≤ K) :
   let s := m / 2
   let q := Real.exp (-9 * c / 2)
   |((KshiftMod n ⟨(r.val + 2 * n - 1) % (2 * n), Nat.mod_lt _ (by omega)⟩ : ℝ) / (Kshift n 0 : ℝ)) ^ s *
     ((KshiftMod n r : ℝ) / (Kshift n 0 : ℝ)) ^ (m - s) -
     Real.sqrt q * q ^ ((sInt n r ^ 2 - sInt n r).toNat)| < δ / (2 * M_core) := by
 intro s q
 have hn0 : 0 < n := by omega
 have hK0pos : (0 : ℝ) < (Kshift n 0 : ℝ) := by exact_mod_cast Kshift_zero_pos hn0
 set K1 : ℕ := K + 1
 set u : ℤ := sInt n r
 set r_prev : Fin (2 * n) := ⟨(r.val + 2 * n - 1) % (2 * n), Nat.mod_lt _ (by omega)⟩
 have hu_abs : u.natAbs = (if r.val ≤ n then r.val else 2 * n - r.val) := by
   dsimp only [u, sInt]; have := r.isLt; split_ifs <;> omega
 have hrprev_eq : sInt n r_prev = u - 1 := by
   dsimp only [u, sInt, r_prev]
   have hrlt := r.isLt
   by_cases hr0 : r.val = 0
   · simp only [hr0, zero_add, Nat.mod_eq_of_lt (by omega : 2 * n - 1 < 2 * n),
                Nat.zero_le, ↓reduceIte, show ¬ (2 * n - 1 ≤ n) by omega]
     omega
   · simp only [show r.val + 2 * n - 1 = (r.val - 1) + 2 * n by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : r.val - 1 < 2 * n)]
     split_ifs at huK ⊢ <;> omega
 have huprev_abs : (if r_prev.val ≤ n then r_prev.val else 2 * n - r_prev.val) = (u - 1).natAbs := by
   rw [← hrprev_eq]; dsimp only [sInt]; have := r_prev.isLt; split_ifs <;> omega
 have huprev_le : (u - 1).natAbs ≤ K1 := by omega
 have hu_le : u.natAbs ≤ K1 := by omega
 set x1 : ℝ := (Kshift n (u - 1).natAbs : ℝ) / (Kshift n 0 : ℝ)
 set x2 : ℝ := (Kshift n u.natAbs : ℝ) / (Kshift n 0 : ℝ)
 set y1 : ℝ := Real.exp (-9 * ((u - 1 : ℤ) : ℝ) ^ 2 / (2 * (n : ℝ)))
 set y2 : ℝ := Real.exp (-9 * (u : ℝ) ^ 2 / (2 * (n : ℝ)))
 have ha_eq' : ((KshiftMod n r_prev : ℝ) / (Kshift n 0 : ℝ)) ^ s *
     ((KshiftMod n r : ℝ) / (Kshift n 0 : ℝ)) ^ (m - s) = x1 ^ s * x2 ^ (m - s) := by
   dsimp only [x1, x2]
   rw [KshiftMod_eq_Kshift_uNat r_prev, KshiftMod_eq_Kshift_uNat r, huprev_abs, ← hu_abs]
 have hx2_0 : 0 ≤ x2 := div_nonneg (Nat.cast_nonneg _) (le_of_lt hK0pos)
 have hx2_1 : x2 ≤ 1 := (div_le_one hK0pos).mpr (Nat.cast_le.mpr (Kshift_antitone_le n (Nat.zero_le _)))
 have hy1_0 : 0 ≤ y1 := le_of_lt (Real.exp_pos _)
 have hy1_1 : y1 ≤ 1 := Real.exp_le_one_iff.mpr (by
   have : 0 ≤ 9 * ((u - 1 : ℤ) : ℝ) ^ 2 / (2 * (n : ℝ)) := by positivity
   linarith [show -9 * ((u - 1 : ℤ) : ℝ) ^ 2 / (2 * (n : ℝ)) = -(9 * ((u - 1 : ℤ) : ℝ) ^ 2 / (2 * (n : ℝ))) by ring])
 have hsq1 : (((u - 1).natAbs : ℕ) : ℝ) ^ 2 = ((u - 1 : ℤ) : ℝ) ^ 2 := by
   rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
 have hsq2 : ((u.natAbs : ℕ) : ℝ) ^ 2 = (u : ℝ) ^ 2 := by
   rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
 have hdiff1 : |x1 ^ s - y1 ^ s| < δ / (8 * M_core) := by
   dsimp only [x1, y1]; rw [← hsq1]
   exact kshift_pow_approx hc hδ hMpos hn100 hmn_le hn_core huprev_le (Nat.div_le_self m 2)
 have hdiff2 : |x2 ^ (m - s) - y2 ^ (m - s)| < δ / (8 * M_core) := by
   dsimp only [x2, y2]; rw [← hsq2]
   exact kshift_pow_approx hc hδ hMpos hn100 hmn_le hn_core hu_le (Nat.sub_le m s)
 have hxy_prod : |x1 ^ s * x2 ^ (m - s) - y1 ^ s * y2 ^ (m - s)| < δ / (4 * M_core) := by
   have hsp' : x1 ^ s * x2 ^ (m - s) - y1 ^ s * y2 ^ (m - s) =
       (x1 ^ s - y1 ^ s) * x2 ^ (m - s) + y1 ^ s * (x2 ^ (m - s) - y2 ^ (m - s)) := by ring
   rw [hsp']
   have h1 : |(x1 ^ s - y1 ^ s) * x2 ^ (m - s)| ≤ |x1 ^ s - y1 ^ s| := by
     rw [abs_mul, abs_of_nonneg (pow_nonneg hx2_0 _)]
     exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx2_0 hx2_1)
   have h2 : |y1 ^ s * (x2 ^ (m - s) - y2 ^ (m - s))| ≤ |x2 ^ (m - s) - y2 ^ (m - s)| := by
     rw [abs_mul, abs_of_nonneg (pow_nonneg hy1_0 _)]
     exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hy1_0 hy1_1)
   have hsum : δ / (8 * M_core) + δ / (8 * M_core) = δ / (4 * M_core) := by ring
   linarith [abs_add_le ((x1 ^ s - y1 ^ s) * x2 ^ (m - s)) (y1 ^ s * (x2 ^ (m - s) - y2 ^ (m - s)))]
 have hy_prod_eq : y1 ^ s * y2 ^ (m - s) =
     Real.exp (-9 * (((u - 1 : ℤ) : ℝ) ^ 2 * ((s : ℝ) / (n : ℝ)) +
       (u : ℝ) ^ 2 * (((m - s : ℕ) : ℝ) / (n : ℝ))) / 2) := by
   dsimp only [y1, y2]
   rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
   congr 1; ring
 have hb_eq : Real.sqrt q * q ^ ((u ^ 2 - u).toNat) =
     Real.exp (-9 * (((u - 1 : ℤ) : ℝ) ^ 2 * (c / 2) + (u : ℝ) ^ 2 * (c / 2)) / 2) := by
   dsimp only [q]
   rw [← Real.exp_nat_mul, show Real.sqrt (Real.exp (-9 * c / 2)) = Real.exp ((-9 * c / 2) / 2) by
     rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring, ← Real.exp_add]
   congr 1
   have htoNat : (((u ^ 2 - u).toNat : ℕ) : ℝ) = (u : ℝ) ^ 2 - (u : ℝ) := by
     have : (((u ^ 2 - u).toNat : ℕ) : ℤ) = u ^ 2 - u := Int.toNat_of_nonneg (sInt_sq_sub_nonneg u)
     exact_mod_cast this
   rw [htoNat]; push_cast; ring
 have h2s : 2 * s ≤ m ∧ m ≤ 2 * s + 1 := by omega
 have h2sR : (2 * s : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2s.1
 have hm2sR : (m : ℝ) ≤ (2 * s + 1 : ℝ) := by exact_mod_cast h2s.2
 have hs_diff : |(s : ℝ) / (n : ℝ) - c / 2| < δ / (16 * M_core * (9 * (K1 : ℝ) ^ 2 / 2 + 1)) :=
   half_ratio_diff hδ hMpos hn0 (abs_le.mpr ⟨by linarith, by linarith⟩) hmn_diff hn_half
 have hms_diff : |((m - s : ℕ) : ℝ) / (n : ℝ) - c / 2| < δ / (16 * M_core * (9 * (K1 : ℝ) ^ 2 / 2 + 1)) := by
   have hms_eq : ((m - s : ℕ) : ℝ) = (m : ℝ) - (s : ℝ) := Nat.cast_sub (Nat.div_le_self m 2)
   exact half_ratio_diff hδ hMpos hn0 (by rw [hms_eq]; exact abs_le.mpr ⟨by linarith, by linarith⟩) hmn_diff hn_half
 have hy_b : |y1 ^ s * y2 ^ (m - s) - Real.sqrt q * q ^ ((u ^ 2 - u).toNat)| < δ / (4 * M_core) := by
   rw [hy_prod_eq, hb_eq]
   have hx_le : -9 * (((u - 1 : ℤ) : ℝ) ^ 2 * ((s : ℝ) / (n : ℝ)) +
       (u : ℝ) ^ 2 * (((m - s : ℕ) : ℝ) / (n : ℝ))) / 2 ≤ 0 := by
     rw [show -9 * (((u - 1 : ℤ) : ℝ) ^ 2 * ((s : ℝ) / (n : ℝ)) +
       (u : ℝ) ^ 2 * (((m - s : ℕ) : ℝ) / (n : ℝ))) / 2 =
       -(9 * (((u - 1 : ℤ) : ℝ) ^ 2 * ((s : ℝ) / (n : ℝ)) +
       (u : ℝ) ^ 2 * (((m - s : ℕ) : ℝ) / (n : ℝ))) / 2) by ring]
     exact neg_nonpos.mpr (by positivity)
   have hy_le : -9 * (((u - 1 : ℤ) : ℝ) ^ 2 * (c / 2) + (u : ℝ) ^ 2 * (c / 2)) / 2 ≤ 0 := by
     rw [show -9 * (((u - 1 : ℤ) : ℝ) ^ 2 * (c / 2) + (u : ℝ) ^ 2 * (c / 2)) / 2 =
       -(9 * (((u - 1 : ℤ) : ℝ) ^ 2 * (c / 2) + (u : ℝ) ^ 2 * (c / 2)) / 2) by ring]
     exact neg_nonpos.mpr (by positivity)
   have hle := exp_sub_exp_abs_le hx_le hy_le
   have hdiff_eq :
       -9 * (((u - 1 : ℤ) : ℝ) ^ 2 * ((s : ℝ) / (n : ℝ)) +
         (u : ℝ) ^ 2 * (((m - s : ℕ) : ℝ) / (n : ℝ))) / 2 -
       -9 * (((u - 1 : ℤ) : ℝ) ^ 2 * (c / 2) + (u : ℝ) ^ 2 * (c / 2)) / 2 =
       -(9 * ((u - 1 : ℤ) : ℝ) ^ 2 / 2) * ((s : ℝ) / (n : ℝ) - c / 2) +
       -(9 * (u : ℝ) ^ 2 / 2) * (((m - s : ℕ) : ℝ) / (n : ℝ) - c / 2) := by ring
   rw [hdiff_eq] at hle
   have htri := abs_add_le
     (-(9 * ((u - 1 : ℤ) : ℝ) ^ 2 / 2) * ((s : ℝ) / (n : ℝ) - c / 2))
     (-(9 * (u : ℝ) ^ 2 / 2) * (((m - s : ℕ) : ℝ) / (n : ℝ) - c / 2))
   rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 9 * ((u - 1 : ℤ) : ℝ) ^ 2 / 2),
       abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 9 * (u : ℝ) ^ 2 / 2)] at htri
   have hu1_sq : ((u - 1 : ℤ) : ℝ) ^ 2 ≤ (K1 : ℝ) ^ 2 := by
     rw [← hsq1]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast huprev_le) 2
   have hu2_sq : (u : ℝ) ^ 2 ≤ (K1 : ℝ) ^ 2 := by
     rw [← hsq2]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hu_le) 2
   have hpos_den : (9 * (K1 : ℝ) ^ 2 / 2 + 1) ≠ 0 := by positivity
   have ht1 : (9 * ((u - 1 : ℤ) : ℝ) ^ 2 / 2) * |(s : ℝ) / (n : ℝ) - c / 2| < δ / (16 * M_core) := by
     calc (9 * ((u - 1 : ℤ) : ℝ) ^ 2 / 2) * |(s : ℝ) / (n : ℝ) - c / 2|
         ≤ (9 * (K1 : ℝ) ^ 2 / 2 + 1) * |(s : ℝ) / (n : ℝ) - c / 2| :=
           mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
       _ < (9 * (K1 : ℝ) ^ 2 / 2 + 1) * (δ / (16 * M_core * (9 * (K1 : ℝ) ^ 2 / 2 + 1))) :=
           mul_lt_mul_of_pos_left hs_diff (by positivity)
       _ = δ / (16 * M_core) := by field_simp [hpos_den, ne_of_gt hMpos]
   have ht2 : (9 * (u : ℝ) ^ 2 / 2) * |((m - s : ℕ) : ℝ) / (n : ℝ) - c / 2| < δ / (16 * M_core) := by
     calc (9 * (u : ℝ) ^ 2 / 2) * |((m - s : ℕ) : ℝ) / (n : ℝ) - c / 2|
         ≤ (9 * (K1 : ℝ) ^ 2 / 2 + 1) * |((m - s : ℕ) : ℝ) / (n : ℝ) - c / 2| :=
           mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
       _ < (9 * (K1 : ℝ) ^ 2 / 2 + 1) * (δ / (16 * M_core * (9 * (K1 : ℝ) ^ 2 / 2 + 1))) :=
           mul_lt_mul_of_pos_left hms_diff (by positivity)
       _ = δ / (16 * M_core) := by field_simp [hpos_den, ne_of_gt hMpos]
   have hsum : δ / (16 * M_core) + δ / (16 * M_core) < δ / (4 * M_core) := by
     have : 0 < δ / (8 * M_core) := by positivity
     linarith [show δ / (16 * M_core) + δ / (16 * M_core) = δ / (8 * M_core) by ring,
               show δ / (4 * M_core) = 2 * (δ / (8 * M_core)) by ring]
   linarith
 rw [ha_eq']
 have hsum2 : δ / (4 * M_core) + δ / (4 * M_core) = δ / (2 * M_core) := by ring
 exact lt_of_le_of_lt (abs_sub_le (x1 ^ s * x2 ^ (m - s)) (y1 ^ s * y2 ^ (m - s)) _)
   (by linarith)
lemma kshift_pow_tail_lt {c δ : ℝ} {n t K : ℕ}
   (hc : 0 < c) (hδ : 0 < δ) (hn4 : 4 ≤ n) (hKn : K ≤ n)
   (ht_ge : (c / 4) * (n : ℝ) ≤ (t : ℝ))
   (hKshift_le : ∀ v : ℕ, v ≤ Nat.sqrt n →
     (Kshift n v : ℝ) / (Kshift n 0 : ℝ) ≤ Real.exp (-(v : ℝ) ^ 2 / (2 * (n : ℝ))))
   (hKtail_ρ : 2 * (Real.exp (-c / 8)) ^ (K ^ 2) / (1 - Real.exp (-c / 8)) < δ / 6)
   (hn_far : 24 / ((c / 32) ^ 2 * δ) + 1 ≤ (n : ℝ)) :
   ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < (if r.val ≤ n then r.val else 2 * n - r.val)),
     ((Kshift n ((if r.val ≤ n then r.val else 2 * n - r.val : ℕ) : ℤ) : ℝ) / (Kshift n 0 : ℝ)) ^ t < δ / 3 := by
 have hn0 : 0 < n := by omega
 have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
 set ρ : ℝ := Real.exp (-c / 8)
 have hρ0 : 0 < ρ := Real.exp_pos _
 have hρ1 : ρ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
 have h1ρ : 0 < 1 - ρ := by linarith
 let uNat : Fin (2 * n) → ℕ := fun r => if r.val ≤ n then r.val else 2 * n - r.val
 set fpow : Fin (2 * n) → ℝ := fun r => ((Kshift n (uNat r) : ℝ) / (Kshift n 0 : ℝ)) ^ t
 have hsp : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r), fpow r =
     (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r ∧ uNat r ≤ Nat.sqrt n), fpow r) +
     (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r ∧ Nat.sqrt n < uNat r), fpow r) := by
   have := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r))
     (p := fun r : Fin (2 * n) => uNat r ≤ Nat.sqrt n) (f := fpow)).symm
   rw [this]; congr 1
   · congr 1; ext r; simp
   · congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
 change ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r), fpow r < δ / 3
 rw [hsp]
 have hnear : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r ∧ uNat r ≤ Nat.sqrt n), fpow r < δ / 6 := by
   have ht : ∀ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r ∧ uNat r ≤ Nat.sqrt n),
       fpow r ≤ ρ ^ (uNat r ^ 2) := by
     intro r hr; rw [Finset.mem_filter] at hr; dsimp only [fpow]
     have h1 := hKshift_le (uNat r) hr.2.2
     calc ((Kshift n (uNat r) : ℝ) / (Kshift n 0 : ℝ)) ^ t
         ≤ (Real.exp (-((uNat r : ℝ) ^ 2) / (2 * (n : ℝ)))) ^ t := pow_le_pow_left₀ (by positivity) h1 _
       _ = Real.exp (-((t : ℝ) / (n : ℝ)) * ((uNat r : ℝ) ^ 2) / 2) := by
           rw [← Real.exp_nat_mul]; congr 1; ring
       _ ≤ Real.exp (-(c / 4) * ((uNat r : ℝ) ^ 2) / 2) := by
           apply Real.exp_le_exp.mpr
           have hdiv : c / 4 ≤ (t : ℝ) / (n : ℝ) := (le_div_iff₀ hnR).mpr ht_ge
           have husq : (0 : ℝ) ≤ (uNat r : ℝ) ^ 2 := by positivity
           nlinarith
       _ = ρ ^ (uNat r ^ 2) := by dsimp only [ρ]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
   have hle_sum : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r ∧ uNat r ≤ Nat.sqrt n), fpow r ≤
       ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r), ρ ^ (uNat r ^ 2) :=
     le_trans (Finset.sum_le_sum ht)
       (Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => by simp_all) fun _ _ _ => by positivity)
   have h3 : 2 * ρ ^ ((K + 1) ^ 2) / (1 - ρ) ≤ 2 * ρ ^ (K ^ 2) / (1 - ρ) :=
     div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
       (pow_le_pow_of_le_one (le_of_lt hρ0) (le_of_lt hρ1) (Nat.pow_le_pow_left (Nat.le_succ K) 2)) (by norm_num)) (le_of_lt h1ρ)
   exact lt_of_le_of_lt (le_trans (le_trans hle_sum (geom_tail_sum_le hn0 hρ0 hρ1 K hKn)) h3) hKtail_ρ
 have hfar : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r ∧ Nat.sqrt n < uNat r), fpow r < δ / 6 := by
   have ht : ∀ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r ∧ Nat.sqrt n < uNat r),
       fpow r ≤ Real.exp (-(c / 32) * (n : ℝ)) := by
     intro r hr; rw [Finset.mem_filter] at hr; dsimp only [fpow]
     have h1 := tail_far_exp_le (m := t) hn4 hKshift_le hr.2.2
     have h2 : Real.exp (-(t : ℝ) / 8) ≤ Real.exp (-(c / 32) * (n : ℝ)) := by
       apply Real.exp_le_exp.mpr; linarith
     exact le_trans h1 h2
   have hcard : ((Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r ∧ Nat.sqrt n < uNat r)).card : ℝ) ≤ 2 * (n : ℝ) := by
     have : (Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r ∧ Nat.sqrt n < uNat r)).card ≤ 2 * n :=
       le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
     exact_mod_cast this
   calc ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r ∧ Nat.sqrt n < uNat r), fpow r
       ≤ ∑ _r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r ∧ Nat.sqrt n < uNat r),
           Real.exp (-(c / 32) * (n : ℝ)) := Finset.sum_le_sum ht
     _ = ((Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r ∧ Nat.sqrt n < uNat r)).card : ℝ) *
           Real.exp (-(c / 32) * (n : ℝ)) := by simp
     _ ≤ 2 * (n : ℝ) * Real.exp (-(c / 32) * (n : ℝ)) :=
         mul_le_mul_of_nonneg_right hcard (le_of_lt (Real.exp_pos _))
     _ ≤ 4 / ((c / 32) ^ 2 * (n : ℝ)) := n_mul_exp_neg_le (by positivity : 0 < c / 32) hn0
     _ < δ / 6 := by
         rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
         have h1' : 24 / ((c / 32) ^ 2 * δ) < (n : ℝ) := by linarith
         have h2' := (div_lt_iff₀ (by positivity : 0 < (c / 32) ^ 2 * δ)).mp h1'
         linarith
 linarith
lemma gKern_num_sum_lt {c δ : ℝ} {n m K : ℕ}
   (hc : 0 < c) (hδ : 0 < δ) (hn100 : 100 ≤ n) (hKn : K ≤ n)
   (hmn_le : (m : ℝ) / (n : ℝ) ≤ c + 1)
   (hmn_diff : |(m : ℝ) / (n : ℝ) - c| < δ / (16 * (2 * (K : ℝ) + 1) * (9 * ((K + 1 : ℕ) : ℝ) ^ 2 / 2 + 1)))
   (hn_core : 16 * (2 * (K : ℝ) + 1) * (c + 1) * (3600 * ((K + 1 : ℕ) : ℝ) ^ 2 + 3456 * 162 + 1) / δ + 2 ≤ (n : ℝ))
   (hcard_core : ((Finset.univ.filter (fun r : Fin (2 * n) => (if r.val ≤ n then r.val else 2 * n - r.val) ≤ K)).card : ℝ) ≤ 2 * (K : ℝ) + 1)
   (hcc_tail : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < (if r.val ≤ n then r.val else 2 * n - r.val)),
     ((KshiftMod n r : ℝ) / (Kshift n 0 : ℝ)) ^ m < δ / 3)
   (hKtail_q : 2 * (Real.exp (-9 * c / 2)) ^ (K ^ 2) / (1 - Real.exp (-9 * c / 2)) < δ / 6) :
   let uNat : Fin (2 * n) → ℕ := fun r => if r.val ≤ n then r.val else 2 * n - r.val
   let cc : Fin (2 * n) → ℝ := fun r => ((KshiftMod n r : ℝ) / (Kshift n 0 : ℝ)) ^ m
   let dd : Fin (2 * n) → ℝ := fun r => (Real.exp (-9 * c / 2)) ^ (uNat r ^ 2)
   ∑ r : Fin (2 * n), |cc r - dd r| < δ := by
 intro uNat cc dd
 have hn0 : 0 < n := by omega
 set q : ℝ := Real.exp (-9 * c / 2)
 have hq0 : 0 < q := Real.exp_pos _
 have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
 have h1q : 0 < 1 - q := by linarith
 set M_core : ℝ := 2 * (K : ℝ) + 1
 have hMpos : 0 < M_core := by positivity
 set K1 : ℕ := K + 1
 have hcc_nn : ∀ r, 0 ≤ cc r := fun r => by dsimp only [cc]; positivity
 have hdd_nn : ∀ r, 0 ≤ dd r := fun r => by dsimp only [dd]; positivity
 have hsplit : ∑ r : Fin (2 * n), |cc r - dd r| =
     (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K), |cc r - dd r|) +
     (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r), |cc r - dd r|) := by
   have := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
     (p := fun r : Fin (2 * n) => uNat r ≤ K) (f := fun r => |cc r - dd r|)).symm
   rw [this]; congr 2; ext r; simp
 rw [hsplit]
 have hcore : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K), |cc r - dd r| < δ / 2 := by
   have hterm : ∀ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K),
       |cc r - dd r| < δ / (2 * M_core) := by
     intro r hr; rw [Finset.mem_filter] at hr
     dsimp only [cc, dd]; rw [KshiftMod_eq_Kshift_uNat]
     have hKK1_sq : (K : ℝ) ^ 2 ≤ (K1 : ℝ) ^ 2 :=
       pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : K ≤ K1)) 2
     have h1 := gKern_l1_core_term (K := K) (ε := 2 * δ) hc (by positivity) hn100 hr.2 hmn_le
       (lt_of_lt_of_le hmn_diff (by
         have hden : 4 * (2 * (K : ℝ) + 1) * (9 * (K : ℝ) ^ 2 / 2 + 1) ≤
             16 * M_core * (9 * (K1 : ℝ) ^ 2 / 2 + 1) := by
           have hfac : 4 * (2 * (K : ℝ) + 1) ≤ 16 * M_core := by dsimp only [M_core]; linarith
           exact mul_le_mul hfac (by linarith) (by positivity) (by positivity)
         rw [show 2 * δ / (8 * (2 * (K : ℝ) + 1) * (9 * (K : ℝ) ^ 2 / 2 + 1)) =
           δ / (4 * (2 * (K : ℝ) + 1) * (9 * (K : ℝ) ^ 2 / 2 + 1)) by field_simp; ring]
         exact div_le_div_of_nonneg_left (le_of_lt hδ) (by positivity) hden))
       (le_trans (by
         have hnum : 8 * (2 * (K : ℝ) + 1) * (c + 1) * (3600 * (K : ℝ) ^ 2 + 3456 * 162 + 1) ≤
             32 * (2 * (K : ℝ) + 1) * (c + 1) * (3600 * (K1 : ℝ) ^ 2 + 3456 * 162 + 1) := by
           have hA : 8 * (2 * (K : ℝ) + 1) * (c + 1) ≤ 32 * (2 * (K : ℝ) + 1) * (c + 1) := by
             have : 0 < (2 * (K : ℝ) + 1) * (c + 1) := by positivity
             linarith [show 8 * (2 * (K : ℝ) + 1) * (c + 1) = 8 * ((2 * (K : ℝ) + 1) * (c + 1)) by ring,
                       show 32 * (2 * (K : ℝ) + 1) * (c + 1) = 32 * ((2 * (K : ℝ) + 1) * (c + 1)) by ring]
           exact mul_le_mul hA (by linarith) (by positivity) (by positivity)
         have := div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ 2 * δ)
         linarith [show 32 * (2 * (K : ℝ) + 1) * (c + 1) * (3600 * (K1 : ℝ) ^ 2 + 3456 * 162 + 1) / (2 * δ) =
           16 * (2 * (K : ℝ) + 1) * (c + 1) * (3600 * (K1 : ℝ) ^ 2 + 3456 * 162 + 1) / δ by ring]) hn_core)
     linarith [show 2 * δ / (4 * (2 * (K : ℝ) + 1)) = δ / (2 * M_core) by dsimp only [M_core]; field_simp; ring]
   have hne : (Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K)).Nonempty :=
     ⟨⟨0, by omega⟩, by simp [uNat]⟩
   calc ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K), |cc r - dd r|
       < ∑ _r ∈ Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K), (δ / (2 * M_core)) :=
         Finset.sum_lt_sum_of_nonempty hne hterm
     _ = ((Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K)).card : ℝ) * (δ / (2 * M_core)) := by simp
     _ ≤ M_core * (δ / (2 * M_core)) := mul_le_mul_of_nonneg_right hcard_core (by positivity)
     _ = δ / 2 := by field_simp [ne_of_gt hMpos]
 have htail : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r), |cc r - dd r| < δ / 2 := by
   have h1 : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r), |cc r - dd r| ≤
       (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r), cc r) +
       (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r), dd r) := by
     rw [← Finset.sum_add_distrib]
     exact Finset.sum_le_sum fun r _ => by
       have := abs_sub (cc r) (dd r); rw [abs_of_nonneg (hcc_nn r), abs_of_nonneg (hdd_nn r)] at this; exact this
   have h3 : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r), dd r < δ / 6 := by
     have hgt := geom_tail_sum_le hn0 hq0 hq1 K hKn
     have hpow : 2 * q ^ ((K + 1) ^ 2) / (1 - q) ≤ 2 * q ^ (K ^ 2) / (1 - q) :=
       div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
         (pow_le_pow_of_le_one (le_of_lt hq0) (le_of_lt hq1) (Nat.pow_le_pow_left (Nat.le_succ K) 2)) (by norm_num)) (le_of_lt h1q)
     exact lt_of_le_of_lt (le_trans hgt hpow) hKtail_q
   linarith
 linarith
lemma gKern_and_rMixed_tendsto_zero {ns ms : ℕ → ℕ} {c : ℝ}
   (hc : 0 < c) (hn_pos : ∀ j, 0 < ns j)
   (hn_inf : Filter.Tendsto (fun j => (ns j : ℝ)) Filter.atTop Filter.atTop)
   (hratio : Filter.Tendsto (fun j => (ms j : ℝ) / (ns j : ℝ)) Filter.atTop (nhds c)) :
   Filter.Tendsto
     (fun j => l1Norm (fun r => gKern (ns j) (ms j) r - gGauss (Real.exp (-9 * c / 2)) (ns j) r) +
               l1Norm (fun r => rMixed (hn_pos j) (ms j) (ms j / 2) r - gGaussHalf (Real.exp (-9 * c / 2)) (ns j) r))
     Filter.atTop (nhds 0) := by
 obtain ⟨N0, hN0⟩ := Kshift_ratio_le_exp
 set q : ℝ := Real.exp (-9 * c / 2)
 set ρ : ℝ := Real.exp (-c / 8)
 have hq0 : 0 < q := Real.exp_pos _
 have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
 have h1q : 0 < 1 - q := by linarith
 have hρ0 : 0 < ρ := Real.exp_pos _
 have hρ1 : ρ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
 have h1ρ : 0 < 1 - ρ := by linarith
 have hq_le_ρ : q ≤ ρ := Real.exp_le_exp.mpr (by linarith)
 rw [Metric.tendsto_atTop]
 intro ε hε
 set Cfac : ℝ := 3 + 3 / (1 - q)
 have hCfac : 0 < Cfac := by positivity
 set δ : ℝ := ε / (2 * Cfac)
 have hδ : 0 < δ := by positivity
 have htend_ρ : Filter.Tendsto (fun k : ℕ => ρ ^ k) Filter.atTop (nhds 0) :=
   tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hρ0) hρ1
 obtain ⟨K0, hK0⟩ := (Metric.tendsto_atTop.mp htend_ρ) ((δ / 6) * (1 - ρ) / 2) (by positivity)
 set K : ℕ := max K0 1
 have hK1 : 1 ≤ K := le_max_right _ _
 have hKtail_ρ : 2 * ρ ^ (K ^ 2) / (1 - ρ) < δ / 6 := by
   have hle : ρ ^ (K ^ 2) ≤ ρ ^ K0 :=
     pow_le_pow_of_le_one (le_of_lt hρ0) (le_of_lt hρ1) (by have : K0 ≤ K := le_max_left _ _; nlinarith)
   have h1 := hK0 K0 le_rfl
   rw [Real.dist_eq, sub_zero, abs_of_pos (pow_pos hρ0 K0)] at h1
   rw [div_lt_iff₀ h1ρ]; linarith
 have hKtail_q : 2 * q ^ (K ^ 2) / (1 - q) < δ / 6 := by
   have h1 : q ^ (K ^ 2) ≤ ρ ^ (K ^ 2) := pow_le_pow_left₀ (le_of_lt hq0) hq_le_ρ _
   have h2 : 1 - ρ ≤ 1 - q := by linarith
   calc 2 * q ^ (K ^ 2) / (1 - q)
       ≤ 2 * ρ ^ (K ^ 2) / (1 - q) := div_le_div_of_nonneg_right (by linarith) (le_of_lt h1q)
     _ ≤ 2 * ρ ^ (K ^ 2) / (1 - ρ) := div_le_div_of_nonneg_left (by positivity) h1ρ h2
     _ < δ / 6 := hKtail_ρ
 set M_core : ℝ := 2 * (K : ℝ) + 1
 have hMpos : 0 < M_core := by positivity
 set K1 : ℕ := K + 1
 set δ_c : ℝ := min (min (c / 2) 1) (δ / (16 * M_core * (9 * (K1 : ℝ) ^ 2 / 2 + 1)))
 have hδc_pos : 0 < δ_c := lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
 set N_far : ℝ := 24 / ((c / 32) ^ 2 * δ) + 1
 set N_core : ℝ := 16 * M_core * (c + 1) * (3600 * (K1 : ℝ) ^ 2 + 3456 * 162 + 1) / δ + 2
 set N_half : ℝ := 16 * M_core * (9 * (K1 : ℝ) ^ 2 / 2 + 1) / δ + 2
 obtain ⟨J1, hJ1⟩ := Filter.tendsto_atTop_atTop.mp hn_inf
   (max (max (max N0 100 : ℝ) ((K + 2 : ℕ) : ℝ)) (max (max N_far N_core) N_half))
 obtain ⟨J2, hJ2⟩ := (Metric.tendsto_atTop.mp hratio) δ_c hδc_pos
 refine ⟨max J1 J2, fun j hj => ?_⟩
 set n := ns j
 set m := ms j
 set s := m / 2
 have hn0 : 0 < n := hn_pos j
 have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
 have hn_big := hJ1 j (le_trans (le_max_left _ _) hj)
 have hnN0 : N0 ≤ n := by
   have : (N0 : ℝ) ≤ (n : ℝ) := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hn_big
   exact_mod_cast this
 have hn100 : 100 ≤ n := by
   have : (100 : ℝ) ≤ (n : ℝ) := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hn_big
   exact_mod_cast this
 have hK2n : K + 2 ≤ n := by
   have : ((K + 2 : ℕ) : ℝ) ≤ (n : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_big
   exact_mod_cast this
 have hK1n : K1 ≤ n := by omega
 have hKn : K ≤ n := by omega
 have hn_far : N_far ≤ (n : ℝ) :=
   le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hn_big
 have hn_core : N_core ≤ (n : ℝ) :=
   le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hn_big
 have hn_half : N_half ≤ (n : ℝ) :=
   le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_big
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
 have hmn_diff : |(m : ℝ) / (n : ℝ) - c| < δ / (16 * M_core * (9 * (K1 : ℝ) ^ 2 / 2 + 1)) :=
   lt_of_lt_of_le hmn_dist (min_le_right _ _)
 let uNat : Fin (2 * n) → ℕ := fun r => if r.val ≤ n then r.val else 2 * n - r.val
 let a : Fin (2 * n) → ℝ := fun r =>
   ((KshiftMod n ⟨(r.val + 2 * n - 1) % (2 * n), Nat.mod_lt _ (by omega)⟩ : ℝ) / (Kshift n 0 : ℝ)) ^ s *
   ((KshiftMod n r : ℝ) / (Kshift n 0 : ℝ)) ^ (m - s)
 let b : Fin (2 * n) → ℝ := fun r => Real.sqrt q * q ^ ((sInt n r ^ 2 - sInt n r).toNat)
 let cc : Fin (2 * n) → ℝ := fun r => ((KshiftMod n r : ℝ) / (Kshift n 0 : ℝ)) ^ m
 let dd : Fin (2 * n) → ℝ := fun r => q ^ (uNat r ^ 2)
 have hK0pos : (0 : ℝ) < (Kshift n 0 : ℝ) := by exact_mod_cast Kshift_zero_pos hn0
 have hK0m_ne : ((Kshift n 0 : ℝ) ^ m) ≠ 0 := ne_of_gt (pow_pos hK0pos m)
 have ha_eq : ∀ r, rMixed hn0 m s r = a r / ∑ t : Fin (2 * n), cc t := fun r => by
   have h1 : a r = ((KshiftMod n ⟨(r.val + 2 * n - 1) % (2 * n), Nat.mod_lt _ (by omega)⟩ : ℝ) ^ s *
       (KshiftMod n r : ℝ) ^ (m - s)) / (Kshift n 0 : ℝ) ^ m := by
     dsimp only [a]; rw [div_pow, div_pow, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le (Nat.div_le_self m 2)]
   have h2 : ∑ t : Fin (2 * n), cc t = (∑ t : Fin (2 * n), (KshiftMod n t : ℝ) ^ m) / (Kshift n 0 : ℝ) ^ m := by
     dsimp only [cc]; simp_rw [div_pow]; rw [← Finset.sum_div]
   rw [h1, h2, div_div_div_cancel_right₀ hK0m_ne]; rfl
 have hcc_nn : ∀ r, 0 ≤ cc r := fun r => by dsimp only [cc]; positivity
 have hdd_nn : ∀ r, 0 ≤ dd r := fun r => by dsimp only [dd]; positivity
 have hcc0 : cc ⟨0, by omega⟩ = 1 := by
   dsimp only [cc]; simp [KshiftMod, ne_of_gt hK0pos]
 have hdd0 : dd ⟨0, by omega⟩ = 1 := by simp [dd, uNat]
 have ha_nn : ∀ r, 0 ≤ a r := fun r => by dsimp only [a]; positivity
 have hb_nn : ∀ r, 0 ≤ b r := fun r => by dsimp only [b]; positivity
 have hcard_core : ((Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K)).card : ℝ) ≤ M_core := by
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
 have hms_ge : (c / 4) * (n : ℝ) ≤ ((m - s : ℕ) : ℝ) := by
   have hms_nat : m ≤ 2 * (m - s) := by omega
   have h1 : (m : ℝ) ≤ 2 * ((m - s : ℕ) : ℝ) := by exact_mod_cast hms_nat
   have h2 : (c / 2) * (n : ℝ) ≤ (m : ℝ) := (le_div_iff₀ hnR).mp hmn_ge
   linarith
 have ha_le_pow : ∀ r : Fin (2 * n),
     a r ≤ ((Kshift n (uNat r) : ℝ) / (Kshift n 0 : ℝ)) ^ (m - s) := by
   intro r; dsimp only [a]
   rw [KshiftMod_eq_Kshift_uNat r]
   have h1 : ((KshiftMod n ⟨(r.val + 2 * n - 1) % (2 * n), Nat.mod_lt _ (by omega)⟩ : ℝ) / (Kshift n 0 : ℝ)) ≤ 1 := by
     rw [KshiftMod_eq_Kshift_uNat, div_le_one hK0pos]
     exact_mod_cast Kshift_antitone_le n (Nat.zero_le _)
   have h2 : ((KshiftMod n ⟨(r.val + 2 * n - 1) % (2 * n), Nat.mod_lt _ (by omega)⟩ : ℝ) / (Kshift n 0 : ℝ)) ^ s ≤ 1 :=
     pow_le_one₀ (by positivity) h1
   nlinarith [pow_nonneg (show 0 ≤ (Kshift n (uNat r) : ℝ) / (Kshift n 0 : ℝ) by positivity) (m - s)]
 have hcc_le_pow : ∀ r : Fin (2 * n),
     cc r ≤ ((Kshift n (uNat r) : ℝ) / (Kshift n 0 : ℝ)) ^ (m - s) := by
   intro r; dsimp only [cc]; rw [KshiftMod_eq_Kshift_uNat r]
   have h1 : (Kshift n (uNat r) : ℝ) / (Kshift n 0 : ℝ) ≤ 1 := by
     rw [div_le_one hK0pos]; exact_mod_cast Kshift_antitone_le n (Nat.zero_le _)
   exact pow_le_pow_of_le_one (by positivity) h1 (Nat.sub_le m s)
 have hpow_tail : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r),
     ((Kshift n (uNat r) : ℝ) / (Kshift n 0 : ℝ)) ^ (m - s) < δ / 3 :=
   kshift_pow_tail_lt hc hδ (by omega : 4 ≤ n) hKn hms_ge (hN0 n hnN0) hKtail_ρ hn_far
 have hcd_sum : ∑ r : Fin (2 * n), |cc r - dd r| < δ :=
   gKern_num_sum_lt hc hδ hn100 hKn hmn_le hmn_diff hn_core hcard_core
     (lt_of_le_of_lt (Finset.sum_le_sum fun r _ => hcc_le_pow r) hpow_tail) hKtail_q
 have hab_sum : ∑ r : Fin (2 * n), |a r - b r| < δ := by
   have hsplit : ∑ r : Fin (2 * n), |a r - b r| =
       (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K), |a r - b r|) +
       (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r), |a r - b r|) := by
     have := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
       (p := fun r : Fin (2 * n) => uNat r ≤ K) (f := fun r => |a r - b r|)).symm
     rw [this]; congr 2; ext r; simp
   rw [hsplit]
   have hcore : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K), |a r - b r| < δ / 2 := by
     have hterm : ∀ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K),
         |a r - b r| < δ / (2 * M_core) := fun r hr =>
       rMixed_core_term_bound hc hδ hMpos hn100 hK2n hmn_le hmn_diff hn_core hn_half r (Finset.mem_filter.mp hr).2
     have hne : (Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K)).Nonempty :=
       ⟨⟨0, by omega⟩, by simp [uNat]⟩
     calc ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K), |a r - b r|
         < ∑ _r ∈ Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K), (δ / (2 * M_core)) :=
           Finset.sum_lt_sum_of_nonempty hne hterm
       _ = ((Finset.univ.filter (fun r : Fin (2 * n) => uNat r ≤ K)).card : ℝ) * (δ / (2 * M_core)) := by simp
       _ ≤ M_core * (δ / (2 * M_core)) := mul_le_mul_of_nonneg_right hcard_core (by positivity)
       _ = δ / 2 := by field_simp [ne_of_gt hMpos]
   have htail : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r), |a r - b r| < δ / 2 := by
     have h1 : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r), |a r - b r| ≤
         (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r), a r) +
         (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r), b r) := by
       rw [← Finset.sum_add_distrib]
       exact Finset.sum_le_sum fun r _ => by
         have := abs_sub (a r) (b r); rw [abs_of_nonneg (ha_nn r), abs_of_nonneg (hb_nn r)] at this; exact this
     have h2 : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r), a r < δ / 3 :=
       lt_of_le_of_lt (Finset.sum_le_sum fun r _ => ha_le_pow r) hpow_tail
     have h3 : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => K < uNat r), b r < δ / 6 :=
       lt_of_le_of_lt (halfGauss_tail_sum_le hn0 hq0 hq1 K hK1 hKn) hKtail_q
     linarith
   linarith
 have hnn1 : 0 ≤ l1Norm (fun r => gKern n m r - gGauss q n r) := l1Norm_nonneg _
 have hnn2 : 0 ≤ l1Norm (fun r => rMixed hn0 m s r - gGaussHalf q n r) := l1Norm_nonneg _
 rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg hnn1 hnn2)]
 have hg_le : l1Norm (fun r => gKern n m r - gGauss q n r) < 2 * δ := by
   dsimp only [l1Norm]
   have h1 : ∀ r, gKern n m r = cc r / ∑ t : Fin (2 * n), cc t := fun r => gKern_eq_ratio_div hn0 r
   have h2 : ∀ r, gGauss q n r = dd r / ∑ t : Fin (2 * n), dd t := fun _ => rfl
   simp_rw [h1, h2]
   exact lt_of_le_of_lt (normalized_l1_le hn0 cc dd hcc_nn hdd_nn hcc0 hdd0) (by linarith)
 have hr_le : l1Norm (fun r => rMixed hn0 m s r - gGaussHalf q n r) < δ + (3 / (1 - q)) * δ := by
   dsimp only [l1Norm]
   have hb2 : ∀ r, gGaussHalf q n r = b r / ∑ t : Fin (2 * n), dd t := fun _ => rfl
   simp_rw [ha_eq, hb2]
   have hrat := ratio_l1_le hn0 a b cc dd hcc_nn hdd_nn hcc0 hdd0
   have hb_l1 : ∑ r : Fin (2 * n), |b r| ≤ 3 / (1 - q) := halfGauss_num_l1_le hn0 hq0 hq1
   have hmul : (∑ r : Fin (2 * n), |b r|) * (∑ r : Fin (2 * n), |cc r - dd r|) ≤ (3 / (1 - q)) * δ :=
     mul_le_mul hb_l1 (le_of_lt hcd_sum) (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
   exact lt_of_le_of_lt (le_trans hrat (add_le_add le_rfl hmul)) (add_lt_add_of_lt_of_le hab_sum le_rfl)
 have hfin : 2 * δ + (δ + (3 / (1 - q)) * δ) = ε / 2 := by
   dsimp only [δ, Cfac]; field_simp [ne_of_gt hCfac]; ring
 linarith
lemma exists_mixed_lower_bound (extra : ℕ → ℕ) (a : ℝ) (ha : 0 < a)
   (hload : Filter.Tendsto (fun k : ℕ => ((extra (k + 1) + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))
     Filter.atTop (nhds a))
   (D : ℕ) (hD : 0 < D) :
   let q : ℝ := Real.exp (-9 * a / 2)
   let M : ℝ := Mq q
   ∃ c_min : ℝ, 0 < c_min ∧ ∃ Nq N1 : ℕ, ∀ k ≥ N1,
     let n := k + 1
     let m := extra n + 2
     let s := m / 2
     Nq + 1 < n ∧ D < n ∧ 0 < s ∧ s < m ∧
     l1Norm (fun r => gKern n m r - qKern n q Nq r) < min (1 / (4 * M)) (c_min / (8 * M ^ 2)) ∧
     ∀ r0 : ℕ, 1 ≤ r0 → r0 ≤ D →
       c_min ≤ |cycConv (rMixed (Nat.succ_pos k) m s) (qKernInv n q Nq) ⟨r0 % (2 * n), Nat.mod_lt _ (by omega)⟩| := by
 set q : ℝ := Real.exp (-9 * a / 2)
 have hq0 : 0 < q := Real.exp_pos _
 have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
 have h1q : 0 < 1 - q := by linarith
 set M : ℝ := Mq q
 have hM1 : 1 ≤ M := Mq_ge_one hq0 hq1
 have hMpos : 0 < M := by linarith
 have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
 have hApos : ∀ r0 ∈ Finset.Icc 1 D, 0 < |aSeq q r0| := by
   intro r0 hr0; rw [Finset.mem_Icc] at hr0
   have hs := aSeq_sign hq0 hq1 r0 hr0.1
   exact abs_pos.mpr fun h0 => by rw [h0, mul_zero] at hs; exact lt_irrefl 0 hs
 have hneIcc : (Finset.Icc 1 D).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hD⟩⟩
 obtain ⟨r_star, hr_star_mem, hr_star_min⟩ :=
   Finset.exists_min_image (Finset.Icc 1 D) (fun r0 => |aSeq q r0|) hneIcc
 set c0 : ℝ := Real.sqrt q * |aSeq q r_star|
 have hc0_pos : 0 < c0 := mul_pos hsq_pos (hApos r_star hr_star_mem)
 set c_min : ℝ := c0 / 2
 have hcmin_pos : 0 < c_min := by positivity
 set ε1 : ℝ := min (min (1 / (8 * M)) (c_min / (16 * M ^ 2))) (c0 / (8 * M))
 have hε1 : 0 < ε1 := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
 obtain ⟨Nk, hNk⟩ := qKern_and_qKernHalf_l1_forall hq0 hq1 hε1
 set E : ℝ := Real.exp (q ^ 2 / (1 - q ^ 2))
 set C0 : ℝ := 2 * E ^ 2 * (2 + 1 / (1 - q)) / (1 - q)
 have hC0_pos : 0 < C0 := by positivity
 have htend_q2 : Filter.Tendsto (fun N : ℕ => q ^ (2 * N)) Filter.atTop (nhds 0) := by
   have : (fun N : ℕ => q ^ (2 * N)) = fun N : ℕ => (q ^ 2) ^ N := by ext N; rw [pow_mul]
   rw [this]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg q) (by nlinarith)
 obtain ⟨Na, hNa⟩ := (Metric.tendsto_atTop.mp htend_q2) (c0 / (8 * Real.sqrt q * M * C0)) (by positivity)
 set Nq : ℕ := max Nk Na
 have hNq_tail : Real.sqrt q * (M * (C0 * q ^ (2 * Nq))) < c0 / 8 := by
   have h1 := hNa Nq (le_max_right _ _)
   rw [Real.dist_eq, sub_zero, abs_of_pos (pow_pos hq0 _)] at h1
   have hpos : 0 < 8 * Real.sqrt q * M * C0 := by positivity
   have h2 := (lt_div_iff₀ hpos).mp h1
   linarith [show Real.sqrt q * (M * (C0 * q ^ (2 * Nq))) * 8 =
     q ^ (2 * Nq) * (8 * Real.sqrt q * M * C0) by ring]
 set C1 : ℝ := ((1 + 1 / (1 - q)) * (2 : ℝ) ^ Nq + 2 * E * (1 + 1 / (1 - q))) * ((Nq : ℝ) * (2 : ℝ) ^ Nq * 2) + 1
 have hC1_pos : 0 < C1 := by positivity
 have htend_qn : Filter.Tendsto (fun k : ℕ => q ^ k) Filter.atTop (nhds 0) :=
   tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hq0) hq1
 obtain ⟨Nn, hNn⟩ := (Metric.tendsto_atTop.mp htend_qn) (c0 / (8 * Real.sqrt q * M * C1)) (by positivity)
 have hn_inf : Filter.Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
   rw [Filter.tendsto_atTop_atTop]; intro b; refine ⟨Nat.ceil b, fun k hk => ?_⟩
   have h1 : b ≤ (Nat.ceil b : ℝ) := Nat.le_ceil b
   have h2 : (Nat.ceil b : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
   push_cast; linarith
 have hgr_tend := gKern_and_rMixed_tendsto_zero (ns := fun k => k + 1) (ms := fun k => extra (k + 1) + 2)
   ha (fun k => Nat.succ_pos k) hn_inf hload
 obtain ⟨Ngr, hNgr⟩ := (Metric.tendsto_atTop.mp hgr_tend) ε1 hε1
 set N1 : ℕ := max (max (max (Nq + 2) (D + 2)) (Nn + 3)) Ngr
 refine ⟨c_min, hcmin_pos, Nq, N1, fun k hk => ?_⟩
 set n := k + 1
 set m := extra n + 2
 set s := m / 2
 have hn : 0 < n := Nat.succ_pos k
 have hp : 0 < 2 * n := by omega
 have hNq_lt : Nq + 1 < n := by
   have : Nq + 2 ≤ N1 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
   omega
 have hDn : D < n := by
   have : D + 2 ≤ N1 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
   omega
 have hNn_le : Nn ≤ n - 2 := by
   have : Nn + 3 ≤ N1 := le_trans (le_max_right _ _) (le_max_left _ _)
   omega
 have hNgr_le : Ngr ≤ k := le_trans (le_max_right _ _) hk
 have hs_pos : 0 < s := by dsimp only [s, m]; omega
 have hs_lt : s < m := by dsimp only [s, m]; omega
 have hqK_pair := hNk Nq (le_max_left _ _) n hNq_lt
 have hgr_sum : l1Norm (fun r => gKern n m r - gGauss q n r) +
     l1Norm (fun r => rMixed hn m s r - gGaussHalf q n r) < ε1 := by
   have h1 := hNgr k hNgr_le
   rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg (l1Norm_nonneg _) (l1Norm_nonneg _))] at h1
   exact h1
 have hg_l1 : l1Norm (fun r => gKern n m r - gGauss q n r) < ε1 := by linarith [l1Norm_nonneg (fun r => rMixed hn m s r - gGaussHalf q n r)]
 have hr_l1 : l1Norm (fun r => rMixed hn m s r - gGaussHalf q n r) < ε1 := by linarith [l1Norm_nonneg (fun r => gKern n m r - gGauss q n r)]
 have hgq_l1 : l1Norm (fun r => gKern n m r - qKern n q Nq r) < min (1 / (4 * M)) (c_min / (8 * M ^ 2)) := by
   have htri := l1Norm_sub_le (gKern n m) (gGauss q n) (qKern n q Nq)
   rw [l1Norm_sub_comm (gGauss q n) (qKern n q Nq)] at htri
   have hlt2 : l1Norm (fun r => gKern n m r - qKern n q Nq r) < 2 * ε1 := by linarith [hqK_pair.1]
   apply lt_min
   · have h1 : ε1 ≤ 1 / (8 * M) := le_trans (min_le_left _ _) (min_le_left _ _)
     have h2 : 2 * (1 / (8 * M)) = 1 / (4 * M) := by ring
     linarith
   · have h1 : ε1 ≤ c_min / (16 * M ^ 2) := le_trans (min_le_left _ _) (min_le_right _ _)
     have h2 : 2 * (c_min / (16 * M ^ 2)) = c_min / (8 * M ^ 2) := by ring
     linarith
 refine ⟨hNq_lt, hDn, hs_pos, hs_lt, hgq_l1, ?_⟩
 intro r0 hr0_1 hr0_D
 set idx : Fin (2 * n) := ⟨r0 % (2 * n), Nat.mod_lt _ (by omega)⟩
 have hidx_eq : idx = ⟨r0, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
 have hstep1 : |cycConv (rMixed hn m s) (qKernInv n q Nq) idx -
     cycConv (qKernHalf n q Nq) (qKernInv n q Nq) idx| < c0 / 4 := by
   rw [← cycConv_sub_left']
   have h1 : |cycConv (fun r => rMixed hn m s r - qKernHalf n q Nq r) (qKernInv n q Nq) idx| ≤
       l1Norm (fun r => rMixed hn m s r - qKernHalf n q Nq r) * M := by
     calc _ ≤ l1Norm (cycConv (fun r => rMixed hn m s r - qKernHalf n q Nq r) (qKernInv n q Nq)) :=
           abs_le_l1Norm _ idx
       _ ≤ l1Norm (fun r => rMixed hn m s r - qKernHalf n q Nq r) * l1Norm (qKernInv n q Nq) :=
           l1Norm_cycConv_le hp _ _
       _ ≤ l1Norm (fun r => rMixed hn m s r - qKernHalf n q Nq r) * M :=
           mul_le_mul_of_nonneg_left (qKernInv_l1Norm_le hn hq0 hq1 Nq) (l1Norm_nonneg _)
   have htri := l1Norm_sub_le (rMixed hn m s) (gGaussHalf q n) (qKernHalf n q Nq)
   rw [l1Norm_sub_comm (gGaussHalf q n) (qKernHalf n q Nq)] at htri
   have hlt2 : l1Norm (fun r => rMixed hn m s r - qKernHalf n q Nq r) < 2 * ε1 := by linarith [hqK_pair.2]
   have hεM : 2 * ε1 * M ≤ c0 / 4 := by
     have : ε1 ≤ c0 / (8 * M) := min_le_right _ _
     have := mul_le_mul_of_nonneg_right this (le_of_lt hMpos)
     have heq : c0 / (8 * M) * M = c0 / 8 := by field_simp [ne_of_gt hMpos]
     linarith
   have := mul_lt_mul_of_pos_right hlt2 hMpos
   linarith
 have hstep2 : |cycConv (qKernHalf n q Nq) (qKernInv n q Nq) idx -
     Real.sqrt q * cycConv (aVec n q 0) (bVec n q 0) idx| < c0 / 4 := by
   rw [cycConv_qKernHalf_qKernInv hn hq0 hq1 Nq idx, ← mul_sub, abs_mul, abs_of_pos hsq_pos, abs_sub_comm]
   have happ := qProdHalf_qInv_l1_approx (by omega : 2 ≤ n) hq0 hq1 Nq
   have hpt : |cycConv (aVec n q 0) (bVec n q 0) idx - cycConv (qProdHalf n q Nq) (qInv n q Nq) idx| ≤
       l1Norm (fun r => cycConv (aVec n q 0) (bVec n q 0) r - cycConv (qProdHalf n q Nq) (qInv n q Nq) r) :=
     abs_le_l1Norm _ idx
   have hterm2 : Real.sqrt q * (M * (((1 + 1 / (1 - q)) * (2 : ℝ) ^ Nq + 2 * E * (1 + 1 / (1 - q))) *
       ((Nq : ℝ) * (2 : ℝ) ^ Nq * (2 * q ^ (n - 2))))) < c0 / 8 := by
     have h1 := hNn (n - 2) hNn_le
     rw [Real.dist_eq, sub_zero, abs_of_pos (pow_pos hq0 _)] at h1
     have hpos : 0 < 8 * Real.sqrt q * M * C1 := by positivity
     have h2 := (lt_div_iff₀ hpos).mp h1
     have hleC1 : ((1 + 1 / (1 - q)) * (2 : ℝ) ^ Nq + 2 * E * (1 + 1 / (1 - q))) *
         ((Nq : ℝ) * (2 : ℝ) ^ Nq * 2) ≤ C1 := by dsimp only [C1]; linarith
     have hmul : Real.sqrt q * (M * (((1 + 1 / (1 - q)) * (2 : ℝ) ^ Nq + 2 * E * (1 + 1 / (1 - q))) *
         ((Nq : ℝ) * (2 : ℝ) ^ Nq * (2 * q ^ (n - 2))))) ≤
         Real.sqrt q * M * C1 * q ^ (n - 2) := by
       have heq : Real.sqrt q * (M * (((1 + 1 / (1 - q)) * (2 : ℝ) ^ Nq + 2 * E * (1 + 1 / (1 - q))) *
           ((Nq : ℝ) * (2 : ℝ) ^ Nq * (2 * q ^ (n - 2))))) =
           Real.sqrt q * M * (((1 + 1 / (1 - q)) * (2 : ℝ) ^ Nq + 2 * E * (1 + 1 / (1 - q))) *
             ((Nq : ℝ) * (2 : ℝ) ^ Nq * 2)) * q ^ (n - 2) := by ring
       rw [heq]
       exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hleC1 (by positivity)) (by positivity)
     linarith [show Real.sqrt q * M * C1 * q ^ (n - 2) * 8 = q ^ (n - 2) * (8 * Real.sqrt q * M * C1) by ring]
   have hpt2 := mul_le_mul_of_nonneg_left (le_trans hpt happ) (le_of_lt hsq_pos)
   have hdist : Real.sqrt q * (M * (C0 * q ^ (2 * Nq) +
       ((1 + 1 / (1 - q)) * (2 : ℝ) ^ Nq + 2 * E * (1 + 1 / (1 - q))) *
         ((Nq : ℝ) * (2 : ℝ) ^ Nq * (2 * q ^ (n - 2))))) =
       Real.sqrt q * (M * (C0 * q ^ (2 * Nq))) +
       Real.sqrt q * (M * (((1 + 1 / (1 - q)) * (2 : ℝ) ^ Nq + 2 * E * (1 + 1 / (1 - q))) *
         ((Nq : ℝ) * (2 : ℝ) ^ Nq * (2 * q ^ (n - 2))))) := by ring
   linarith
 have hstep3 : c0 ≤ |Real.sqrt q * cycConv (aVec n q 0) (bVec n q 0) idx| := by
   rw [hidx_eq, abs_mul, abs_of_pos hsq_pos]
   have h1 := aVec_bVec_lower hn hq0 hq1 hr0_1 (by omega : r0 < n)
   have h2 : |aSeq q r_star| ≤ |aSeq q r0| := hr_star_min r0 (Finset.mem_Icc.mpr ⟨hr0_1, hr0_D⟩)
   exact mul_le_mul_of_nonneg_left (le_trans h2 h1) (le_of_lt hsq_pos)
 have htri : |Real.sqrt q * cycConv (aVec n q 0) (bVec n q 0) idx| -
     |cycConv (rMixed hn m s) (qKernInv n q Nq) idx| ≤
     |cycConv (rMixed hn m s) (qKernInv n q Nq) idx -
       Real.sqrt q * cycConv (aVec n q 0) (bVec n q 0) idx| := by
   rw [abs_sub_comm]
   exact abs_sub_abs_le_abs_sub _ _
 have htri2 := abs_sub_le (cycConv (rMixed hn m s) (qKernInv n q Nq) idx)
   (cycConv (qKernHalf n q Nq) (qKernInv n q Nq) idx)
   (Real.sqrt q * cycConv (aVec n q 0) (bVec n q 0) idx)
 dsimp only [c_min]; linarith
noncomputable def rMixedRev {n : ℕ} (hn : 0 < n) (m s : ℕ) (r : Fin (2 * n)) : ℝ :=
 rMixed hn m s ⟨(2 * n - r.val) % (2 * n), Nat.mod_lt _ (by omega)⟩
lemma rMixedRev_l1Norm_le_one {n : ℕ} (hn : 0 < n) (m s : ℕ) (hsm : s ≤ m) :
   l1Norm (rMixedRev hn m s) ≤ 1 := by
 have hp : 0 < 2 * n := by omega
 have heq : l1Norm (rMixedRev hn m s) = l1Norm (rMixed hn m s) := by
   let e : Fin (2 * n) ≃ Fin (2 * n) :=
     { toFun := fun r => ⟨(2 * n - r.val) % (2 * n), Nat.mod_lt _ hp⟩
       invFun := fun r => ⟨(2 * n - r.val) % (2 * n), Nat.mod_lt _ hp⟩
       left_inv := fun r => by
         apply Fin.ext; dsimp only; have hr := r.isLt
         by_cases h0 : r.val = 0
         · simp [h0]
         · rw [Nat.mod_eq_of_lt (by omega : 2 * n - r.val < 2 * n),
               show 2 * n - (2 * n - r.val) = r.val by omega, Nat.mod_eq_of_lt hr]
       right_inv := fun r => by
         apply Fin.ext; dsimp only; have hr := r.isLt
         by_cases h0 : r.val = 0
         · simp [h0]
         · rw [Nat.mod_eq_of_lt (by omega : 2 * n - r.val < 2 * n),
               show 2 * n - (2 * n - r.val) = r.val by omega, Nat.mod_eq_of_lt hr] }
   exact Fintype.sum_equiv e (fun r => |rMixedRev hn m s r|) (fun r => |rMixed hn m s r|) (fun _ => rfl)
 rw [heq]; exact rMixed_l1Norm_le_one hn m s hsm
lemma cycConv_rMixedRev_qKernInv {n : ℕ} (hn : 0 < n) {q : ℝ} (m s N : ℕ)
   (r : Fin (2 * n)) :
   cycConv (rMixedRev hn m s) (qKernInv n q N) ⟨(2 * n - r.val) % (2 * n), Nat.mod_lt _ (by omega)⟩ =
     cycConv (rMixed hn m s) (qKernInv n q N) r := by
 have hp : 0 < 2 * n := by omega
 dsimp only [cycConv, rMixedRev]
 refine Fintype.sum_equiv
   { toFun := fun u => ⟨(2 * n - u.val) % (2 * n), Nat.mod_lt _ hp⟩
     invFun := fun u => ⟨(2 * n - u.val) % (2 * n), Nat.mod_lt _ hp⟩
     left_inv := fun u => by
       apply Fin.ext; dsimp only; have hu := u.isLt
       by_cases h0 : u.val = 0
       · simp [h0]
       · rw [Nat.mod_eq_of_lt (by omega : 2 * n - u.val < 2 * n),
             show 2 * n - (2 * n - u.val) = u.val by omega, Nat.mod_eq_of_lt hu]
     right_inv := fun u => by
       apply Fin.ext; dsimp only; have hu := u.isLt
       by_cases h0 : u.val = 0
       · simp [h0]
       · rw [Nat.mod_eq_of_lt (by omega : 2 * n - u.val < 2 * n),
             show 2 * n - (2 * n - u.val) = u.val by omega, Nat.mod_eq_of_lt hu] }
   _ _ ?_
 intro u; dsimp only [Equiv.coe_fn_mk]; congr 1
 rw [← qKernInv_even hn q N ⟨(r.val + 2 * n - (2 * n - u.val) % (2 * n)) % (2 * n), Nat.mod_lt _ hp⟩]
 congr 1; apply Fin.ext; dsimp only
 have hr := r.isLt; have hu := u.isLt
 set A := ((2 * n - r.val) % (2 * n) + 2 * n - u.val) % (2 * n)
 set B := (r.val + 2 * n - (2 * n - u.val) % (2 * n)) % (2 * n)
 have hA : A < 2 * n := Nat.mod_lt _ hp
 have hB : B < 2 * n := Nat.mod_lt _ hp
 have hAB : (A + B) % (2 * n) = 0 := by
   dsimp only [A, B]
   rw [Nat.mod_add_mod, Nat.add_mod_mod]
   by_cases hr0 : r.val = 0 <;> by_cases hu0 : u.val = 0
   · simp [hr0, hu0]
   · rw [hr0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega : 2 * n - u.val < 2 * n),
         show 0 + 2 * n - u.val + (0 + 2 * n - (2 * n - u.val)) = 2 * n by omega, Nat.mod_self]
   · simp only [hu0, Nat.sub_zero, Nat.mod_self]
     rw [Nat.mod_eq_of_lt (by omega : 2 * n - r.val < 2 * n),
         show 2 * n - r.val + 2 * n + (r.val + 2 * n) = 3 * (2 * n) by omega, Nat.mul_mod_left]
   · rw [Nat.mod_eq_of_lt (by omega : 2 * n - r.val < 2 * n),
         Nat.mod_eq_of_lt (by omega : 2 * n - u.val < 2 * n),
         show 2 * n - r.val + 2 * n - u.val + (r.val + 2 * n - (2 * n - u.val)) = 2 * (2 * n) by omega,
         Nat.mul_mod_left]
 by_cases hB0 : B = 0
 · rw [hB0, Nat.sub_zero, Nat.mod_self]
   rw [hB0, add_zero, Nat.mod_eq_of_lt hA] at hAB
   exact hAB
 · rw [Nat.mod_eq_of_lt (by omega : 2 * n - B < 2 * n)]
   have hsum : A + B = 2 * n := by
     have hlt : A + B < 2 * (2 * n) := by omega
     by_cases hlt1 : A + B < 2 * n
     · rw [Nat.mod_eq_of_lt hlt1] at hAB; omega
     · rw [show A + B = (A + B - 2 * n) + 2 * n by omega, Nat.add_mod_right,
           Nat.mod_eq_of_lt (by omega : A + B - 2 * n < 2 * n)] at hAB; omega
   omega
lemma uReading_mixedWord_eq_cycConv {n m : ℕ} (hn : 0 < n) (s : ℕ) (hsm : s ≤ m)
   (x : Fin (2 * n) → ℝ) (j : Fin (2 * n)) :
   uReading hn x (mixedWord (m := m) hn s j) = cycConv (rMixedRev hn m s) (shiftByN hn x) j := by
 have hp : 0 < 2 * n := by omega
 rw [cycConv_comm (rMixedRev hn m s) (shiftByN hn x)]
 dsimp only [uReading, uMass, cycConv]
 rw [Finset.sum_div]
 refine Fintype.sum_equiv
   { toFun := fun t => ⟨(t.val + n) % (2 * n), Nat.mod_lt _ hp⟩
     invFun := fun v => ⟨(v.val + n) % (2 * n), Nat.mod_lt _ hp⟩
     left_inv := fun t => by
       apply Fin.ext; dsimp only; have ht := t.isLt
       by_cases h : t.val < n
       · rw [Nat.mod_eq_of_lt (by omega : t.val + n < 2 * n),
             show t.val + n + n = t.val + 2 * n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
       · rw [show t.val + n = (t.val - n) + 2 * n by omega, Nat.add_mod_right,
             Nat.mod_eq_of_lt (by omega : t.val - n < 2 * n), Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt ht]
     right_inv := fun v => by
       apply Fin.ext; dsimp only; have hv := v.isLt
       by_cases h : v.val < n
       · rw [Nat.mod_eq_of_lt (by omega : v.val + n < 2 * n),
             show v.val + n + n = v.val + 2 * n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
       · rw [show v.val + n = (v.val - n) + 2 * n by omega, Nat.add_mod_right,
             Nat.mod_eq_of_lt (by omega : v.val - n < 2 * n), Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hv] }
   _ _ ?_
 intro t
 dsimp only [shiftByN, Equiv.coe_fn_mk]
 have htx : x ⟨((t.val + n) % (2 * n) + n) % (2 * n), Nat.mod_lt _ hp⟩ = x t := by
   congr 1; apply Fin.ext; dsimp only; have ht := t.isLt
   by_cases h : t.val < n
   · rw [Nat.mod_eq_of_lt (by omega : t.val + n < 2 * n),
         show t.val + n + n = t.val + 2 * n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
   · rw [show t.val + n = (t.val - n) + 2 * n by omega, Nat.add_mod_right,
         Nat.mod_eq_of_lt (by omega : t.val - n < 2 * n), Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt ht]
 rw [htx, mul_div_assoc]; congr 1
 set r0 : Fin (2 * n) := ⟨(2 * n - (j.val + 2 * n - (t.val + n) % (2 * n)) % (2 * n)) % (2 * n), Nat.mod_lt _ hp⟩
 have hr0_val : r0.val = (t.val + 2 * n - j.val + n) % (2 * n) := by
   dsimp only [r0]
   have ht := t.isLt; have hj := j.isLt
   set S := (t.val + n) % (2 * n)
   have hS : S < 2 * n := Nat.mod_lt _ hp
   set A := (j.val + 2 * n - S) % (2 * n)
   have hA : A < 2 * n := Nat.mod_lt _ hp
   set B := (t.val + 2 * n - j.val + n) % (2 * n)
   have hB : B < 2 * n := Nat.mod_lt _ hp
   have hS_eq : S = if t.val < n then t.val + n else t.val - n := by
     dsimp only [S]; split_ifs with h
     · exact Nat.mod_eq_of_lt (by omega)
     · rw [show t.val + n = (t.val - n) + 2 * n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
   have hAB : (A + B) % (2 * n) = 0 := by
     dsimp only [A, B]; rw [Nat.mod_add_mod, Nat.add_mod_mod, hS_eq]
     split_ifs with h
     · rw [show j.val + 2 * n - (t.val + n) + (t.val + 2 * n - j.val + n) = 2 * (2 * n) by omega, Nat.mul_mod_left]
     · rw [show j.val + 2 * n - (t.val - n) + (t.val + 2 * n - j.val + n) = 3 * (2 * n) by omega, Nat.mul_mod_left]
   by_cases hA0 : A = 0
   · rw [hA0, Nat.sub_zero, Nat.mod_self]
     rw [hA0, zero_add, Nat.mod_eq_of_lt hB] at hAB; exact hAB.symm
   · rw [Nat.mod_eq_of_lt (by omega : 2 * n - A < 2 * n)]
     have hsum : A + B = 2 * n := by
       have hlt : A + B < 2 * (2 * n) := by omega
       by_cases hlt1 : A + B < 2 * n
       · rw [Nat.mod_eq_of_lt hlt1] at hAB; omega
       · rw [show A + B = (A + B - 2 * n) + 2 * n by omega, Nat.add_mod_right,
             Nat.mod_eq_of_lt (by omega : A + B - 2 * n < 2 * n)] at hAB; omega
     omega
 have hr0_prev : (r0.val + 2 * n - 1) % (2 * n) = (t.val + 2 * n - (j.val + 1) % (2 * n) + n) % (2 * n) := by
   rw [hr0_val]
   have ht := t.isLt; have hj := j.isLt
   have h1 : ((t.val + 2 * n - j.val + n) % (2 * n) + 2 * n - 1) % (2 * n) =
       (t.val + 2 * n - j.val + n + (2 * n - 1)) % (2 * n) := by
     rw [show (t.val + 2 * n - j.val + n) % (2 * n) + 2 * n - 1 =
       (t.val + 2 * n - j.val + n) % (2 * n) + (2 * n - 1) by omega, Nat.mod_add_mod]
   rw [h1]
   by_cases hlast : j.val + 1 = 2 * n
   · rw [hlast, Nat.mod_self, Nat.sub_zero]
     rw [show t.val + 2 * n - j.val + n + (2 * n - 1) = t.val + 2 * n + n by omega]
   · rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < 2 * n)]
     rw [show t.val + 2 * n - j.val + n + (2 * n - 1) = (t.val + 2 * n - (j.val + 1) + n) + 2 * n by omega,
         Nat.add_mod_right]
 have hprod : (∏ i : Fin m,
       (KshiftMod n ⟨(t.val + 2 * n - (mixedWord hn s j i).val + n) % (2 * n), Nat.mod_lt _ hp⟩ : ℝ)) =
     (KshiftMod n ⟨(r0.val + 2 * n - 1) % (2 * n), Nat.mod_lt _ hp⟩ : ℝ) ^ s *
     (KshiftMod n r0 : ℝ) ^ (m - s) := by
   have hpart := (Finset.prod_filter_mul_prod_filter_not (s := Finset.univ)
     (p := fun i : Fin m => i.val < s)
     (f := fun i : Fin m =>
       (KshiftMod n ⟨(t.val + 2 * n - (mixedWord hn s j i).val + n) % (2 * n), Nat.mod_lt _ hp⟩ : ℝ))).symm
   rw [hpart]; congr 1
   · have h1 : ∀ i ∈ Finset.univ.filter (fun i : Fin m => i.val < s),
         (KshiftMod n ⟨(t.val + 2 * n - (mixedWord hn s j i).val + n) % (2 * n), Nat.mod_lt _ hp⟩ : ℝ) =
         (KshiftMod n ⟨(r0.val + 2 * n - 1) % (2 * n), Nat.mod_lt _ hp⟩ : ℝ) := by
       intro i hi; rw [Finset.mem_filter] at hi
       simp only [mixedWord, if_pos hi.2]
       congr 2; exact Fin.ext hr0_prev.symm
     rw [Finset.prod_congr rfl h1, Finset.prod_const]
     congr 1
     have hcard : (Finset.univ.filter (fun i : Fin m => i.val < s)).card = s := by
       have heq : (Finset.univ.filter (fun i : Fin m => i.val < s)) =
           (Finset.range s).attach.image (fun a => (⟨a.1, by have := Finset.mem_range.mp a.2; omega⟩ : Fin m)) := by
         ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, true_and]
         constructor
         · intro hi; exact ⟨⟨i.val, Finset.mem_range.mpr hi⟩, Fin.ext rfl⟩
         · rintro ⟨⟨a, ha⟩, rfl⟩; exact Finset.mem_range.mp ha
       rw [heq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
           Finset.card_attach, Finset.card_range]
     exact hcard
   · have h2 : ∀ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.val < s),
         (KshiftMod n ⟨(t.val + 2 * n - (mixedWord hn s j i).val + n) % (2 * n), Nat.mod_lt _ hp⟩ : ℝ) =
         (KshiftMod n r0 : ℝ) := by
       intro i hi; rw [Finset.mem_filter] at hi
       simp only [mixedWord, if_neg hi.2]
       congr 2; exact Fin.ext hr0_val.symm
     rw [Finset.prod_congr rfl h2, Finset.prod_const]
     congr 1
     have hcard1 : (Finset.univ.filter (fun i : Fin m => i.val < s)).card = s := by
       have heq : (Finset.univ.filter (fun i : Fin m => i.val < s)) =
           (Finset.range s).attach.image (fun a => (⟨a.1, by have := Finset.mem_range.mp a.2; omega⟩ : Fin m)) := by
         ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, true_and]
         constructor
         · intro hi; exact ⟨⟨i.val, Finset.mem_range.mpr hi⟩, Fin.ext rfl⟩
         · rintro ⟨⟨a, ha⟩, rfl⟩; exact Finset.mem_range.mp ha
       rw [heq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
           Finset.card_attach, Finset.card_range]
     have htot : (Finset.univ.filter (fun i : Fin m => i.val < s)).card +
         (Finset.univ.filter (fun i : Fin m => ¬ i.val < s)).card = m := by
       have h := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin m)))
         (p := fun i : Fin m => i.val < s) (f := fun _ => (1 : ℕ))
       simpa only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] using h
     rw [hcard1] at htot
     omega
 dsimp only [rMixedRev, rMixed]
 rw [hprod]
lemma mixed_deconv_lower_bound {n m s Nq : ℕ} {q c_min η : ℝ}
   (hn : 0 < n) (hsm : s ≤ m) (hq0 : 0 < q) (hq1 : q < 1)
   (hcmin : 0 < c_min) (hη : 0 < η)
   (hη_le : η ≤ c_min / (8 * Mq q * (Mq q + 1)))
   (y : Fin (2 * n) → ℝ) (hy_norm : ‖y‖ = 1)
   (j_max j_star : Fin (2 * n))
   (hz_jmax : 1 / (2 * Mq q) ≤ |cycConv (gKern n m) y j_max|)
   (hconst_lt : ∀ j : Fin (2 * n), j ≠ j_max → |cycConv (gKern n m) y j| < η)
   (hgq_l1 : l1Norm (fun r => gKern n m r - qKern n q Nq r) < c_min / (8 * Mq q ^ 2))
   (hlow_r0 : c_min ≤ |cycConv (rMixed hn m s) (qKernInv n q Nq)
     ⟨(j_max.val + 2 * n - j_star.val) % (2 * n), Nat.mod_lt _ (by omega)⟩|)
   (hr0_ne : (j_max.val + 2 * n - j_star.val) % (2 * n) ≠ 0) :
   η ≤ |cycConv (rMixedRev hn m s) y j_star| := by
 have hp : 0 < 2 * n := by omega
 set M : ℝ := Mq q
 have hM1 : 1 ≤ M := Mq_ge_one hq0 hq1
 have hMpos : 0 < M := by linarith
 set z : Fin (2 * n) → ℝ := cycConv (gKern n m) y
 set r0 : ℕ := (j_max.val + 2 * n - j_star.val) % (2 * n)
 have hr0_lt : r0 < 2 * n := Nat.mod_lt _ hp
 set H : Fin (2 * n) → ℝ := cycConv (rMixedRev hn m s) (qKernInv n q Nq)
 have hH_l1 : l1Norm H ≤ M := by
   calc l1Norm H ≤ l1Norm (rMixedRev hn m s) * l1Norm (qKernInv n q Nq) := l1Norm_cycConv_le hp _ _
     _ ≤ 1 * M := mul_le_mul (rMixedRev_l1Norm_le_one hn m s hsm) (qKernInv_l1Norm_le hn hq0 hq1 Nq)
           (l1Norm_nonneg _) (by norm_num)
     _ = M := one_mul M
 let err : Fin (2 * n) → ℝ := fun j => if j = j_max then 0 else z j
 have herr_norm : ‖err‖ ≤ η := by
   refine (pi_norm_le_iff_of_nonneg (le_of_lt hη)).mpr fun j => ?_
   dsimp only [err]
   split_ifs with h
   · simpa using le_of_lt hη
   · exact le_of_lt (hconst_lt j h)
 let spike : Fin (2 * n) → ℝ := fun j => if j = j_max then z j_max else 0
 have hz_split : z = fun j => spike j + err j := by
   ext j; dsimp only [spike, err]; split_ifs with h
   · rw [h]; ring
   · ring
 have hy_decomp : cycConv (rMixedRev hn m s) y =
     fun j => cycConv H spike j + cycConv H err j +
       cycConv H (cycConv (fun r => qKern n q Nq r - gKern n m r) y) j := by
   have h1 : cycConv (rMixedRev hn m s) y = cycConv H (cycConv (qKern n q Nq) y) := by
     dsimp only [H]
     rw [cycConv_assoc, ← cycConv_assoc (qKernInv n q Nq), qKernInv_mul_qKern hn hq0 hq1 Nq, cycConv_delta_left]
   rw [h1]
   have h2 : cycConv (qKern n q Nq) y = fun j =>
       (spike j + err j) + cycConv (fun r => qKern n q Nq r - gKern n m r) y j := by
     ext j; have := congrFun hz_split j; dsimp only [z] at this ⊢; rw [← this, cycConv_sub_left']; ring
   have hadd : ∀ (g1 g2 : Fin (2 * n) → ℝ) (j : Fin (2 * n)),
       cycConv H (fun s => g1 s + g2 s) j = cycConv H g1 j + cycConv H g2 j := fun g1 g2 j => by
     dsimp only [cycConv]; rw [← Finset.sum_add_distrib]
     exact Finset.sum_congr rfl fun s _ => by ring
   rw [h2]; ext j; rw [hadd, hadd]
 have hmain_eq : cycConv H spike j_star =
     z j_max * cycConv (rMixed hn m s) (qKernInv n q Nq) ⟨r0, hr0_lt⟩ := by
   rw [cycConv_comm H spike]; dsimp only [cycConv, spike]
   rw [Finset.sum_eq_single j_max (fun j _ hj => by rw [if_neg hj, zero_mul])
       (fun h => absurd (Finset.mem_univ j_max) h)]
   rw [if_pos rfl]; congr 1
   change cycConv (rMixedRev hn m s) (qKernInv n q Nq) _ =
     cycConv (rMixed hn m s) (qKernInv n q Nq) ⟨r0, hr0_lt⟩
   rw [← cycConv_rMixedRev_qKernInv hn m s Nq ⟨r0, hr0_lt⟩]
   congr 1; apply Fin.ext; dsimp only
   have hj := j_star.isLt; have hjm := j_max.isLt
   set A := (j_star.val + 2 * n - j_max.val) % (2 * n)
   have hA : A < 2 * n := Nat.mod_lt _ hp
   have hAB : (A + r0) % (2 * n) = 0 := by
     dsimp only [A, r0]; rw [Nat.mod_add_mod, Nat.add_mod_mod]
     rw [show j_star.val + 2 * n - j_max.val + (j_max.val + 2 * n - j_star.val) = 2 * (2 * n) by omega,
         Nat.mul_mod_left]
   rw [Nat.mod_eq_of_lt (by omega : 2 * n - r0 < 2 * n)]
   have hsum : A + r0 = 2 * n := by
     have hlt : A + r0 < 2 * (2 * n) := by omega
     by_cases hlt1 : A + r0 < 2 * n
     · rw [Nat.mod_eq_of_lt hlt1] at hAB; omega
     · rw [show A + r0 = (A + r0 - 2 * n) + 2 * n by omega, Nat.add_mod_right,
           Nat.mod_eq_of_lt (by omega : A + r0 - 2 * n < 2 * n)] at hAB; omega
   omega
 have hmain_ge : c_min / (2 * M) ≤ |cycConv H spike j_star| := by
   rw [hmain_eq, abs_mul]
   have h2 := mul_le_mul hz_jmax hlow_r0 (le_of_lt hcmin) (abs_nonneg _)
   linarith [show 1 / (2 * M) * c_min = c_min / (2 * M) by ring]
 have herr1_le : |cycConv H err j_star| ≤ M * η := by
   calc |cycConv H err j_star| ≤ ‖cycConv H err‖ := norm_le_pi_norm _ _
     _ ≤ l1Norm H * ‖err‖ := norm_cycConv_le H err
     _ ≤ M * η := mul_le_mul hH_l1 herr_norm (norm_nonneg _) (le_of_lt hMpos)
 have herr2_le : |cycConv H (cycConv (fun r => qKern n q Nq r - gKern n m r) y) j_star| ≤
     c_min / (8 * M) := by
   have hqg : l1Norm (fun r => qKern n q Nq r - gKern n m r) < c_min / (8 * M ^ 2) := by
     rw [l1Norm_sub_comm]; exact hgq_l1
   have h1 : ‖cycConv (fun r => qKern n q Nq r - gKern n m r) y‖ ≤ c_min / (8 * M ^ 2) := by
     calc _ ≤ l1Norm (fun r => qKern n q Nq r - gKern n m r) * ‖y‖ := norm_cycConv_le _ y
       _ ≤ c_min / (8 * M ^ 2) * 1 := by rw [hy_norm]; exact mul_le_mul_of_nonneg_right (le_of_lt hqg) (by norm_num)
       _ = c_min / (8 * M ^ 2) := mul_one _
   calc |cycConv H (cycConv (fun r => qKern n q Nq r - gKern n m r) y) j_star|
       ≤ ‖cycConv H (cycConv (fun r => qKern n q Nq r - gKern n m r) y)‖ := norm_le_pi_norm _ _
     _ ≤ l1Norm H * ‖cycConv (fun r => qKern n q Nq r - gKern n m r) y‖ := norm_cycConv_le H _
     _ ≤ M * (c_min / (8 * M ^ 2)) := mul_le_mul hH_l1 h1 (norm_nonneg _) (le_of_lt hMpos)
     _ = c_min / (8 * M) := by field_simp [ne_of_gt hMpos]
 have hMη_le : M * η ≤ c_min / (8 * M) := by
   have h2 : M * η ≤ M * (c_min / (8 * M * (M + 1))) := mul_le_mul_of_nonneg_left hη_le (le_of_lt hMpos)
   have h3 : M * (c_min / (8 * M * (M + 1))) = c_min / (8 * (M + 1)) := by field_simp [ne_of_gt hMpos]
   have h4 : c_min / (8 * (M + 1)) ≤ c_min / (8 * M) :=
     div_le_div_of_nonneg_left (le_of_lt hcmin) (mul_pos (by norm_num) hMpos) (by linarith)
   exact le_trans h2 (h3 ▸ h4)
 have hη_le_c : η ≤ c_min / (4 * M) := by
   have h4M : 0 < 4 * M := mul_pos (by norm_num) hMpos
   have hden : 4 * M ≤ 8 * M * (M + 1) := by
     have hmul := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * (M + 1) by linarith) (le_of_lt h4M)
     rw [mul_one, show 4 * M * (2 * (M + 1)) = 8 * M * (M + 1) by ring] at hmul
     exact hmul
   exact le_trans hη_le (div_le_div_of_nonneg_left (le_of_lt hcmin) h4M hden)
 rw [congrFun hy_decomp j_star]
 set A := cycConv H spike j_star
 set B1 := cycConv H err j_star
 set B2 := cycConv H (cycConv (fun r => qKern n q Nq r - gKern n m r) y) j_star
 have htri1 : |A| - |A + B1 + B2| ≤ |B1 + B2| := by
   have hsub := abs_sub_abs_le_abs_sub A (A + B1 + B2)
   rw [show A - (A + B1 + B2) = -(B1 + B2) by ring, abs_neg] at hsub
   exact hsub
 have htri2 : |B1 + B2| ≤ |B1| + |B2| := abs_add_le B1 B2
 have hB12 : |B1| + |B2| ≤ c_min / (4 * M) := by
   have h12 : |B1| + |B2| ≤ M * η + c_min / (8 * M) := add_le_add herr1_le herr2_le
   have h34 : M * η + c_min / (8 * M) ≤ c_min / (8 * M) + c_min / (8 * M) := add_le_add hMη_le le_rfl
   have hsum : c_min / (8 * M) + c_min / (8 * M) = c_min / (4 * M) := by ring
   exact le_trans h12 (hsum ▸ h34)
 have hA_sub : c_min / (2 * M) - c_min / (4 * M) ≤ |A + B1 + B2| := by
   have hlow' : |A| - (|B1| + |B2|) ≤ |A + B1 + B2| :=
     sub_le_iff_le_add.mpr (by linarith [le_trans htri1 htri2])
   exact le_trans (sub_le_sub hmain_ge hB12) hlow'
 have hhalf : c_min / (2 * M) - c_min / (4 * M) = c_min / (4 * M) := by ring
 exact le_trans hη_le_c (hhalf ▸ hA_sub)
lemma dense_implies_stable_true (extra budget : ℕ → ℕ) (a : ℝ) (ha : 0 < a)
   (hload : Filter.Tendsto (fun k : ℕ => ((extra (k + 1) + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))
     Filter.atTop (nhds a))
   (hdense : ∃ D : ℕ, 0 < D ∧ ∃ N : ℕ, ∀ n ≥ N, 2 * n ≤ D * budget n) :
   ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ k ≥ N, worksCore extra budget true k η := by
 obtain ⟨D0, hD0, ND, hND⟩ := hdense
 set D : ℕ := D0 + 1
 have hD : 0 < D := by omega
 set q : ℝ := Real.exp (-9 * a / 2)
 have hq0 : 0 < q := Real.exp_pos _
 have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
 set M : ℝ := Mq q
 have hM1 : 1 ≤ M := Mq_ge_one hq0 hq1
 have hMpos : 0 < M := by linarith
 obtain ⟨c_min, hcmin, Nq, N1, hspec⟩ := exists_mixed_lower_bound extra a ha hload D hD
 set η : ℝ := min (1 / (2 * M)) (c_min / (8 * M * (M + 1)))
 have hη : 0 < η := lt_min (by positivity) (by positivity)
 set N2 : ℕ := max (max N1 ND) (D * D0 + 1)
 refine ⟨η, hη, N2, fun k hk => ?_⟩
 set n := k + 1
 have hn : 0 < n := Nat.succ_pos k
 have hp : 0 < 2 * n := by omega
 set m := extra n + 2
 set s := m / 2
 have hkN1 : N1 ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk)
 have hnND : ND ≤ n := by
   have : ND ≤ N2 := le_trans (le_max_right _ _) (le_max_left _ _)
   omega
 have hbud_ge : 2 * n ≤ D0 * budget n := hND n hnND
 obtain ⟨hNq_lt, hDn, hs_pos, hs_lt, hgq_l1, hlow⟩ := hspec k hkN1
 have hsm : s ≤ m := le_of_lt hs_lt
 set qB : ℕ := (2 * n + D - 1) / D
 have hqB_le : qB ≤ budget n := by
   have hn_big : D * D0 ≤ n := by
     have : D * D0 + 1 ≤ N2 := le_max_right _ _
     omega
   have hmul : 2 * n + D - 1 < (budget n + 1) * D := by
     have h1 : D * budget n = D0 * budget n + budget n := by dsimp only [D]; ring
     have h2 : D ≤ budget n := Nat.le_of_mul_le_mul_left (show D0 * D ≤ D0 * budget n by nlinarith) hD0
     have h3 : (budget n + 1) * D = D0 * budget n + budget n + D := by dsimp only [D]; ring
     omega
   exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hD).mpr hmul)
 let anchors : Finset (Fin (2 * n)) :=
   (Finset.range qB).image (fun t => ⟨(t * D) % (2 * n), Nat.mod_lt _ hp⟩)
 let B : Finset (Fin m → Fin (2 * n)) :=
   anchors.image (fun j => mixedWord hn s j)
 have hB_card : B.card ≤ budget n := by
   calc B.card ≤ anchors.card := Finset.card_image_le
     _ ≤ (Finset.range qB).card := Finset.card_image_le
     _ = qB := Finset.card_range qB
     _ ≤ budget n := hqB_le
 have hB_disj : Disjoint B (constantsCore n m) := by
   rw [Finset.disjoint_left]
   intro w hwB hwC
   rw [Finset.mem_image] at hwB
   obtain ⟨j, _, rfl⟩ := hwB
   dsimp only [constantsCore] at hwC
   rw [Finset.mem_image] at hwC
   obtain ⟨j', _, hj'⟩ := hwC
   have h0 := congrFun hj' ⟨0, by omega⟩
   have hs' := congrFun hj' ⟨s, hs_lt⟩
   dsimp only [mixedWord] at h0 hs'
   rw [if_pos hs_pos] at h0
   rw [if_neg (lt_irrefl s)] at hs'
   have heq : (⟨(j.val + 1) % (2 * n), Nat.mod_lt _ hp⟩ : Fin (2 * n)) = j := by rw [← h0, hs']
   have hval := congrArg Fin.val heq
   dsimp only at hval
   have hjlt := j.isLt
   by_cases hlast : j.val + 1 = 2 * n
   · rw [hlast, Nat.mod_self] at hval; omega
   · rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < 2 * n)] at hval; omega
 have hB_mixed : true = true → ∃ s' : ℕ, 0 < s' ∧ s' < m ∧
     ∀ w ∈ B, ∃ j : Fin (2 * n), w = mixedWord hn s' j := fun _ => by
   refine ⟨s, hs_pos, hs_lt, fun w hw => ?_⟩
   rw [Finset.mem_image] at hw
   obtain ⟨j, _, rfl⟩ := hw
   exact ⟨j, rfl⟩
 refine ⟨B, hB_disj, hB_card, hB_mixed, ?_⟩
 intro lost x hx
 set y : Fin (2 * n) → ℝ := shiftByN hn x
 have hy_norm : ‖y‖ = 1 := by rw [norm_shiftByN hn x, hx.2]
 set z : Fin (2 * n) → ℝ := cycConv (gKern n m) y
 suffices hex : ∃ w ∈ constantsCore n m ∪ B, w ≠ lost ∧ η ≤ |uReading hn x w| by
   obtain ⟨w, hw_mem, hw_ne, hw_ge⟩ := hex
   set f : (Fin m → Fin (2 * n)) → ℝ := fun u =>
     if u ∈ constantsCore n m ∪ B ∧ u ≠ lost then uReading hn x u else 0
   have hle : ‖f w‖ ≤ ‖f‖ := norm_le_pi_norm f w
   have hfw : ‖f w‖ = |uReading hn x w| := by dsimp only [f]; rw [if_pos ⟨hw_mem, hw_ne⟩]; rfl
   linarith
 have hz_norm : 1 / (2 * M) ≤ ‖z‖ := by
   have hinv : y = cycConv (qKernInv n q Nq) (cycConv (qKern n q Nq) y) := by
     rw [← cycConv_assoc, qKernInv_mul_qKern hn hq0 hq1 Nq, cycConv_delta_left]
   have hq_diff : cycConv (qKern n q Nq) y = fun j => z j + cycConv (fun r => qKern n q Nq r - gKern n m r) y j := by
     ext j; dsimp only [z]; rw [cycConv_sub_left']; ring
   have h1 : ‖y‖ ≤ l1Norm (qKernInv n q Nq) * ‖cycConv (qKern n q Nq) y‖ := by
     calc ‖y‖ = ‖cycConv (qKernInv n q Nq) (cycConv (qKern n q Nq) y)‖ := congrArg norm hinv
       _ ≤ l1Norm (qKernInv n q Nq) * ‖cycConv (qKern n q Nq) y‖ := norm_cycConv_le _ _
   have h2 : ‖cycConv (qKern n q Nq) y‖ ≤ ‖z‖ + l1Norm (fun r => gKern n m r - qKern n q Nq r) * ‖y‖ := by
     rw [hq_diff]
     have htri : ‖fun j => z j + cycConv (fun r => qKern n q Nq r - gKern n m r) y j‖ ≤
         ‖z‖ + ‖cycConv (fun r => qKern n q Nq r - gKern n m r) y‖ := norm_add_le z _
     have hconv : ‖cycConv (fun r => qKern n q Nq r - gKern n m r) y‖ ≤
         l1Norm (fun r => qKern n q Nq r - gKern n m r) * ‖y‖ := norm_cycConv_le _ y
     rw [l1Norm_sub_comm] at hconv
     linarith
   have h3 : l1Norm (qKernInv n q Nq) ≤ M := qKernInv_l1Norm_le hn hq0 hq1 Nq
   have h4 : l1Norm (fun r => gKern n m r - qKern n q Nq r) < 1 / (4 * M) :=
     lt_of_lt_of_le hgq_l1 (min_le_left _ _)
   rw [hy_norm] at h1
   rw [hy_norm, mul_one] at h2
   have h5 : 1 ≤ M * (‖z‖ + 1 / (4 * M)) := by
     have hnn : 0 ≤ ‖cycConv (qKern n q Nq) y‖ := norm_nonneg _
     nlinarith
   have h6 : M * (1 / (4 * M)) = 1 / 4 := by field_simp [ne_of_gt hMpos]
   have h7 : 1 / 2 ≤ M * ‖z‖ := by nlinarith
   rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * M)]
   linarith
 have hneF : (Finset.univ : Finset (Fin (2 * n))).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
 obtain ⟨j_max, _, hj_max⟩ := Finset.exists_max_image Finset.univ (fun j : Fin (2 * n) => |z j|) hneF
 have hz_jmax : 1 / (2 * M) ≤ |z j_max| := by
   have hnorm_le : ‖z‖ ≤ |z j_max| :=
     (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j => hj_max j (Finset.mem_univ j)
   linarith
 by_cases hconst : ∃ j : Fin (2 * n), (fun _ : Fin m => j) ≠ lost ∧ η ≤ |z j|
 · obtain ⟨j, hne, hge⟩ := hconst
   refine ⟨fun _ : Fin m => j, Finset.mem_union_left _ ?_, hne, ?_⟩
   · dsimp only [constantsCore]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
   · rw [uReading_const_eq_cycConv hn x j]; exact hge
 · push_neg at hconst
   have hη_le : η ≤ 1 / (2 * M) := min_le_left _ _
   have hlost_eq : lost = fun _ : Fin m => j_max := by
     by_contra hne
     have hlt := hconst j_max (Ne.symm hne)
     linarith
   set j1 : ℕ := (j_max.val + 2 * n - 1) % (2 * n)
   have hj1_lt : j1 < 2 * n := Nat.mod_lt _ hp
   set t_star : ℕ := j1 / D
   have ht_lt : t_star < qB := by
     dsimp only [t_star, qB]
     have h1 : (j1 / D) * D ≤ j1 := Nat.div_mul_le_self j1 D
     have h2 : j1 + 1 ≤ 2 * n := hj1_lt
     exact (Nat.lt_div_iff_mul_lt hD).mpr (by omega)
   set j_star : Fin (2 * n) := ⟨(t_star * D) % (2 * n), Nat.mod_lt _ hp⟩
   have hjstar_val : j_star.val = t_star * D := by
     dsimp only [j_star]
     have h1 : t_star * D ≤ j1 := Nat.div_mul_le_self j1 D
     exact Nat.mod_eq_of_lt (by omega)
   have hjstar_mem : j_star ∈ anchors :=
     Finset.mem_image.mpr ⟨t_star, Finset.mem_range.mpr ht_lt, rfl⟩
   set r0 : ℕ := (j_max.val + 2 * n - j_star.val) % (2 * n)
   have hr0_eq : r0 = j1 % D + 1 := by
     dsimp only [r0]; rw [hjstar_val]
     have hdiv : t_star * D + j1 % D = j1 := by
       dsimp only [t_star]; rw [mul_comm]; exact Nat.div_add_mod j1 D
     have hjlt := j_max.isLt
     by_cases hj0 : j_max.val = 0
     · have hj1_eq : j1 = 2 * n - 1 := by dsimp only [j1]; rw [hj0, zero_add, Nat.mod_eq_of_lt (by omega)]
       rw [hj0, zero_add]
       have hlt : 2 * n - t_star * D < 2 * n := by
         have : j1 % D < D := Nat.mod_lt _ hD
         omega
       rw [Nat.mod_eq_of_lt hlt]; omega
     · have hj1_eq : j1 = j_max.val - 1 := by
         dsimp only [j1]
         rw [show j_max.val + 2 * n - 1 = (j_max.val - 1) + 2 * n by omega, Nat.add_mod_right,
             Nat.mod_eq_of_lt (by omega)]
       rw [show j_max.val + 2 * n - t_star * D = (j_max.val - t_star * D) + 2 * n by omega,
           Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j_max.val - t_star * D < 2 * n)]
       omega
   have hr0_1 : 1 ≤ r0 := by omega
   have hr0_D : r0 ≤ D := by have := Nat.mod_lt j1 hD; omega
   have hr0_lt : r0 < 2 * n := by omega
   set w_star := mixedWord hn s j_star
   have hw_mem : w_star ∈ B := Finset.mem_image.mpr ⟨j_star, hjstar_mem, rfl⟩
   have hw_ne : w_star ≠ lost := by
     intro heq; subst heq
     have hC : w_star ∈ constantsCore n m := by
       rw [hlost_eq]; exact Finset.mem_image.mpr ⟨j_max, Finset.mem_univ _, rfl⟩
     exact Finset.disjoint_left.mp hB_disj hw_mem hC
   refine ⟨w_star, Finset.mem_union_right _ hw_mem, hw_ne, ?_⟩
   rw [uReading_mixedWord_eq_cycConv hn s hsm x j_star]
   have hlow_r0 := hlow r0 hr0_1 hr0_D
   have hidx_eq : (⟨r0 % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n)) = ⟨r0, hr0_lt⟩ :=
     Fin.ext (Nat.mod_eq_of_lt hr0_lt)
   rw [hidx_eq] at hlow_r0
   exact mixed_deconv_lower_bound hn hsm hq0 hq1 hcmin hη (min_le_right _ _) y hy_norm j_max j_star hz_jmax
     (fun j hj => hconst j (by rw [hlost_eq]; intro heq; exact hj (congrFun heq ⟨0, by omega⟩)))
     (lt_of_lt_of_le hgq_l1 (min_le_right _ _)) hlow_r0 (by omega)
lemma stable_false_implies_dense (extra budget : ℕ → ℕ) (a : ℝ) (ha : 0 < a)
   (hload : Filter.Tendsto (fun k : ℕ => ((extra (k + 1) + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))
     Filter.atTop (nhds a))
   (hstab : ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ k ≥ N, worksCore extra budget false k η) :
   ∃ D : ℕ, 0 < D ∧ ∃ N : ℕ, ∀ n ≥ N, 2 * n ≤ D * budget n := by
 obtain ⟨η, hη, N0, hN0⟩ := hstab
 set q : ℝ := Real.exp (-9 * a / 2)
 have hq0 : 0 < q := Real.exp_pos _
 have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
 set M : ℝ := Mq q
 have hM1 : 1 ≤ M := Mq_ge_one hq0 hq1
 have hMpos : 0 < M := by linarith
 set ε0 : ℝ := min (1 / (8 * M)) (η / (16 * M))
 have hε0 : 0 < ε0 := lt_min (by positivity) (by positivity)
 obtain ⟨Nq, hNq⟩ := qKern_and_qKernHalf_l1_forall hq0 hq1 hε0
 have hg_tend := gKern_and_rMixed_tendsto_zero (ns := fun k => k + 1) (ms := fun k => extra (k + 1) + 2)
   ha (fun k => Nat.succ_pos k)
   (by
     rw [Filter.tendsto_atTop_atTop]
     intro b; refine ⟨Nat.ceil b, fun k hk => ?_⟩
     have h1 : b ≤ (Nat.ceil b : ℝ) := Nat.le_ceil b
     have h2 : (Nat.ceil b : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
     push_cast; linarith)
   hload
 obtain ⟨Ng, hNg⟩ := (Metric.tendsto_atTop.mp hg_tend) ε0 hε0
 set N1 : ℕ := max (max N0 (Nq + 2)) (max Ng (max 4 (Nat.ceil (2 / η) + 1)))
 set D : ℕ := Nat.ceil (2 * (M + 1) / η) + 1
 refine ⟨D, by omega, N1 + 1, ?_⟩
 intro n hnN1
 obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
 let n : ℕ := k + 1
 have hk_ge : N1 ≤ k := by omega
 have hn : 0 < n := Nat.succ_pos k
 have hp : 0 < 2 * n := by omega
 set m : ℕ := extra n + 2
 have hm : 0 < m := by omega
 have hNq_lt : Nq + 1 < n := by
   have : Nq + 2 ≤ N1 := le_trans (le_max_right _ _) (le_max_left _ _)
   omega
 have hNg_le : Ng ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk_ge)
 have hN0_le : N0 ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk_ge)
 have hworks := hN0 k hN0_le
 dsimp only [worksCore] at hworks
 obtain ⟨B, hBdisj, hBcard, _, hBobs⟩ := hworks
 have hl1_gq : l1Norm (fun r => gKern n m r - qKern n q Nq r) < 2 * ε0 := by
   have h1 : l1Norm (fun r => gKern n m r - gGauss q n r) < ε0 := by
     have hg := hNg k hNg_le
     have hnn1 : 0 ≤ l1Norm (fun r => gKern (k + 1) (extra (k + 1) + 2) r - gGauss q (k + 1) r) := l1Norm_nonneg _
     have hnn2 : 0 ≤ l1Norm (fun r => rMixed (Nat.succ_pos k) (extra (k + 1) + 2) ((extra (k + 1) + 2) / 2) r - gGaussHalf q (k + 1) r) := l1Norm_nonneg _
     rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg hnn1 hnn2)] at hg
     exact lt_of_le_of_lt (le_add_of_nonneg_right hnn2) hg
   have h2 : l1Norm (fun r => qKern n q Nq r - gGauss q n r) < ε0 := (hNq Nq le_rfl n hNq_lt).1
   have h3 := l1Norm_sub_le (gKern n m) (gGauss q n) (qKern n q Nq)
   rw [l1Norm_sub_comm (gGauss q n) (qKern n q Nq)] at h3
   linarith
 set v : Fin (2 * n) → ℝ := qKernInv n q Nq
 have hv_l1 : l1Norm v ≤ M := qKernInv_l1Norm_le hn hq0 hq1 Nq
 have hv_sum : ∑ r : Fin (2 * n), v r = 1 := qKernInv_sum_one hn hq0 hq1 Nq
 let v' : Fin (2 * n) → ℝ := fun r => v r - 1 / (2 * n : ℝ)
 have hv'_sum : ∑ r : Fin (2 * n), v' r = 0 := by
   dsimp only [v']
   rw [Finset.sum_sub_distrib, hv_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
   have h2n_ne : (2 * n : ℝ) ≠ 0 := by positivity
   push_cast
   field_simp [h2n_ne]; ring
 have hv'_l1 : l1Norm v' ≤ M + 1 := by
   have h1 : l1Norm v' ≤ l1Norm v + l1Norm (fun _ : Fin (2 * n) => -(1 / (2 * n : ℝ))) := by
     have heq : v' = fun r => v r + (-(1 / (2 * n : ℝ))) := by ext r; dsimp only [v']; ring
     rw [heq]; exact l1Norm_add_le _ _
   have h2 : l1Norm (fun _ : Fin (2 * n) => -(1 / (2 * n : ℝ))) = 1 := by
     dsimp only [l1Norm]
     simp only [abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * n : ℝ)),
       Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
     push_cast; field_simp [(by positivity : (2 * n : ℝ) ≠ 0)]
   linarith
 have hconv_v' : ∀ r : Fin (2 * n),
     |cycConv (gKern n m) v' r - (cycDelta (2 * n) r - 1 / (2 * n : ℝ))| < M * (2 * ε0) := by
   intro r
   have hsplit : cycConv (gKern n m) v' r =
       cycConv (gKern n m) v r - 1 / (2 * n : ℝ) := by
     dsimp only [cycConv, v']
     have h1 : ∀ s : Fin (2 * n),
         gKern n m s * (v ⟨(r.val + 2 * n - s.val) % (2 * n), Nat.mod_lt _ hp⟩ - 1 / (2 * n : ℝ)) =
         gKern n m s * v ⟨(r.val + 2 * n - s.val) % (2 * n), Nat.mod_lt _ hp⟩ -
         gKern n m s * (1 / (2 * n : ℝ)) := fun s => by ring
     simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, gKern_sum_one hn, one_mul]
   have hq_eq : cycConv (qKern n q Nq) v r = cycDelta (2 * n) r := by
     rw [cycConv_comm]; exact congrFun (qKernInv_mul_qKern hn hq0 hq1 Nq) r
   have hdiff : cycConv (gKern n m) v r - cycDelta (2 * n) r =
       cycConv (fun s => gKern n m s - qKern n q Nq s) v r := by
     rw [← hq_eq, cycConv_sub_left']
   rw [hsplit, show cycConv (gKern n m) v r - 1 / (2 * n : ℝ) - (cycDelta (2 * n) r - 1 / (2 * n : ℝ)) =
       cycConv (gKern n m) v r - cycDelta (2 * n) r by ring, hdiff]
   calc |cycConv (fun s => gKern n m s - qKern n q Nq s) v r|
       ≤ l1Norm (cycConv (fun s => gKern n m s - qKern n q Nq s) v) := abs_le_l1Norm _ r
     _ ≤ l1Norm (fun s => gKern n m s - qKern n q Nq s) * l1Norm v := l1Norm_cycConv_le hp _ _
     _ ≤ l1Norm (fun s => gKern n m s - qKern n q Nq s) * M :=
         mul_le_mul_of_nonneg_left hv_l1 (l1Norm_nonneg _)
     _ < (2 * ε0) * M := mul_lt_mul_of_pos_right hl1_gq hMpos
     _ = M * (2 * ε0) := mul_comm _ _
 have h1_2n_lt : 1 / (2 * n : ℝ) < min (1 / 4) (η / 4) := by
   have h4 : 4 ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk_ge))
   have hceil : Nat.ceil (2 / η) + 1 ≤ k :=
     le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk_ge))
   apply lt_min
   · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
     have : (4 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 4 < n)
     linarith
   · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
     have h1 : 2 / η ≤ (Nat.ceil (2 / η) : ℝ) := Nat.le_ceil (2 / η)
     have h2 : (Nat.ceil (2 / η) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil (2 / η) < n)
     have h3 : 2 / η < (n : ℝ) := lt_of_le_of_lt h1 h2
     have h4' := (div_lt_iff₀ hη).mp h3
     linarith
 have hM2ε : M * (2 * ε0) ≤ min (1 / 4) (η / 8) := by
   apply le_min
   · have h1 : ε0 ≤ 1 / (8 * M) := min_le_left _ _
     have h2 : M * (2 * ε0) ≤ M * (2 * (1 / (8 * M))) := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hMpos)
     have h3 : M * (2 * (1 / (8 * M))) = 1 / 4 := by field_simp [ne_of_gt hMpos]; ring
     linarith
   · have h1 : ε0 ≤ η / (16 * M) := min_le_right _ _
     have h2 : M * (2 * ε0) ≤ M * (2 * (η / (16 * M))) := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hMpos)
     have h3 : M * (2 * (η / (16 * M))) = η / 8 := by field_simp [ne_of_gt hMpos]; ring
     linarith
 have hv'_norm_ge : (1 / 2 : ℝ) ≤ ‖v'‖ := by
   have h0 := hconv_v' ⟨0, hp⟩
   dsimp only [cycDelta] at h0
   rw [if_pos rfl] at h0
   have h1 : (1 / 2 : ℝ) ≤ |cycConv (gKern n m) v' ⟨0, hp⟩| := by
     have h2 : 1 / (2 * n : ℝ) < 1 / 4 := lt_of_lt_of_le h1_2n_lt (min_le_left _ _)
     have h3 : M * (2 * ε0) ≤ 1 / 4 := le_trans hM2ε (min_le_left _ _)
     have h4 := abs_sub_le_iff.mp (le_of_lt h0)
     have h5 : (1 / 2 : ℝ) ≤ cycConv (gKern n m) v' ⟨0, hp⟩ := by linarith
     exact le_trans h5 (le_abs_self _)
   have h2 : |cycConv (gKern n m) v' ⟨0, hp⟩| ≤ ‖cycConv (gKern n m) v'‖ :=
     norm_le_pi_norm (cycConv (gKern n m) v') ⟨0, hp⟩
   have h3 : ‖cycConv (gKern n m) v'‖ ≤ (∑ r : Fin (2 * n), |gKern n m r|) * ‖v'‖ :=
     norm_cycConv_le (gKern n m) v'
   have h4 : ∑ r : Fin (2 * n), |gKern n m r| = 1 := by
     have : ∀ r : Fin (2 * n), |gKern n m r| = gKern n m r := fun r => abs_of_nonneg (gKern_nonneg n m r)
     simp_rw [this]; exact gKern_sum_one hn
   rw [h4, one_mul] at h3
   linarith
 have hv'_norm_pos : 0 < ‖v'‖ := by linarith
 let x0 : Fin (2 * n) → ℝ := fun r => v' r / ‖v'‖
 have hx0_sum : ∑ r : Fin (2 * n), x0 r = 0 := by
   dsimp only [x0]; rw [← Finset.sum_div, hv'_sum, zero_div]
 have hx0_norm : ‖x0‖ = 1 := by
   have heq : x0 = (‖v'‖⁻¹) • v' := by ext r; dsimp only [x0]; rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
   rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv'_norm_pos), inv_mul_cancel₀ (ne_of_gt hv'_norm_pos)]
 have hx0_l1 : l1Norm x0 ≤ 2 * (M + 1) := by
   have heq : x0 = fun r => (1 / ‖v'‖) * v' r := by ext r; dsimp only [x0]; ring
   rw [heq, l1Norm_smul, abs_of_pos (by positivity)]
   have hinv : 1 / ‖v'‖ ≤ 2 := by rw [div_le_iff₀ hv'_norm_pos]; linarith
   calc (1 / ‖v'‖) * l1Norm v' ≤ 2 * l1Norm v' := mul_le_mul_of_nonneg_right hinv (l1Norm_nonneg _)
     _ ≤ 2 * (M + 1) := by linarith
 have hx0_off : ∀ r : Fin (2 * n), r.val ≠ 0 → |cycConv (gKern n m) x0 r| < η := by
   intro r hr0
   have hscale : cycConv (gKern n m) x0 r = cycConv (gKern n m) v' r / ‖v'‖ := by
     dsimp only [cycConv, x0]
     rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro s _; ring
   rw [hscale, abs_div, abs_of_pos hv'_norm_pos]
   have hcv := hconv_v' r
   dsimp only [cycDelta] at hcv
   rw [if_neg hr0, zero_sub] at hcv
   have habs : |cycConv (gKern n m) v' r| < 1 / (2 * n : ℝ) + M * (2 * ε0) := by
     have h1 := abs_lt.mp hcv
     have hpos2n : (0 : ℝ) < 1 / (2 * n : ℝ) := by positivity
     rw [abs_lt]; constructor <;> linarith
   have h1 : 1 / (2 * n : ℝ) < η / 4 := lt_of_lt_of_le h1_2n_lt (min_le_right _ _)
   have h2 : M * (2 * ε0) ≤ η / 8 := le_trans hM2ε (min_le_right _ _)
   have hnum : |cycConv (gKern n m) v' r| < η / 2 := by linarith
   rw [div_lt_iff₀ hv'_norm_pos]
   have hhalf : η / 2 ≤ η * ‖v'‖ := by
     have := mul_le_mul_of_nonneg_left hv'_norm_ge (le_of_lt hη); linarith
   linarith
 let probe : Fin (2 * n) → Fin (2 * n) → ℝ := fun j0 =>
   shiftByN hn (fun s => x0 ⟨(s.val + 2 * n - j0.val) % (2 * n), Nat.mod_lt _ hp⟩)
 have hprobe_adm : ∀ j0 : Fin (2 * n), admissibleCore (probe j0) := by
   intro j0
   constructor
   · dsimp only [probe]; rw [sum_shiftByN]
     have hsum : ∑ s : Fin (2 * n), x0 ⟨(s.val + 2 * n - j0.val) % (2 * n), Nat.mod_lt _ hp⟩ =
         ∑ t : Fin (2 * n), x0 t := by
       let e : Fin (2 * n) ≃ Fin (2 * n) :=
         { toFun := fun s => ⟨(s.val + 2 * n - j0.val) % (2 * n), Nat.mod_lt _ hp⟩
           invFun := fun t => ⟨(t.val + j0.val) % (2 * n), Nat.mod_lt _ hp⟩
           left_inv := fun s => by
             apply Fin.ext; dsimp only; have hs := s.isLt; have hj := j0.isLt
             by_cases h : j0.val ≤ s.val
             · rw [show s.val + 2 * n - j0.val = (s.val - j0.val) + 2 * n by omega, Nat.add_mod_right,
                   Nat.mod_eq_of_lt (by omega : s.val - j0.val < 2 * n), Nat.sub_add_cancel h, Nat.mod_eq_of_lt hs]
             · rw [Nat.mod_eq_of_lt (by omega : s.val + 2 * n - j0.val < 2 * n),
                   show s.val + 2 * n - j0.val + j0.val = s.val + 2 * n by omega, Nat.add_mod_right,
                   Nat.mod_eq_of_lt hs]
           right_inv := fun t => by
             apply Fin.ext; dsimp only; have ht := t.isLt; have hj := j0.isLt
             by_cases h : t.val + j0.val < 2 * n
             · rw [Nat.mod_eq_of_lt h, show t.val + j0.val + 2 * n - j0.val = t.val + 2 * n by omega,
                   Nat.add_mod_right, Nat.mod_eq_of_lt ht]
             · rw [show t.val + j0.val = (t.val + j0.val - 2 * n) + 2 * n by omega, Nat.add_mod_right,
                   Nat.mod_eq_of_lt (by omega : t.val + j0.val - 2 * n < 2 * n),
                   show t.val + j0.val - 2 * n + 2 * n - j0.val = t.val by omega, Nat.mod_eq_of_lt ht] }
       exact Fintype.sum_equiv e (fun s => x0 (e s)) x0 (fun _ => rfl)
     rw [hsum, hx0_sum]
   · dsimp only [probe]; rw [norm_shiftByN]
     have hle1 : ‖fun s : Fin (2 * n) => x0 ⟨(s.val + 2 * n - j0.val) % (2 * n), Nat.mod_lt _ hp⟩‖ ≤ ‖x0‖ :=
       (pi_norm_le_iff_of_nonneg (norm_nonneg x0)).mpr fun s => norm_le_pi_norm x0 _
     have hle2 : ‖x0‖ ≤ ‖fun s : Fin (2 * n) => x0 ⟨(s.val + 2 * n - j0.val) % (2 * n), Nat.mod_lt _ hp⟩‖ :=
       (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun t => by
         have hs := norm_le_pi_norm
           (fun s : Fin (2 * n) => x0 ⟨(s.val + 2 * n - j0.val) % (2 * n), Nat.mod_lt _ hp⟩)
           ⟨(t.val + j0.val) % (2 * n), Nat.mod_lt _ hp⟩
         have harg : (⟨((t.val + j0.val) % (2 * n) + 2 * n - j0.val) % (2 * n), Nat.mod_lt _ hp⟩ : Fin (2 * n)) = t := by
           apply Fin.ext; dsimp only; have ht := t.isLt; have hj := j0.isLt
           by_cases h : t.val + j0.val < 2 * n
           · rw [Nat.mod_eq_of_lt h, show t.val + j0.val + 2 * n - j0.val = t.val + 2 * n by omega,
                 Nat.add_mod_right, Nat.mod_eq_of_lt ht]
           · rw [show t.val + j0.val = (t.val + j0.val - 2 * n) + 2 * n by omega, Nat.add_mod_right,
                 Nat.mod_eq_of_lt (by omega : t.val + j0.val - 2 * n < 2 * n),
                 show t.val + j0.val - 2 * n + 2 * n - j0.val = t.val by omega, Nat.mod_eq_of_lt ht]
         simpa only [harg] using hs
     linarith [hx0_norm]
 have hprobe_const : ∀ j0 j : Fin (2 * n), j ≠ j0 → |uReading hn (probe j0) (fun _ : Fin m => j)| < η := by
   intro j0 j hjne
   rw [uReading_const_eq_cycConv hn]
   dsimp only [probe]
   rw [shiftByN_inv]
   have hshift : cycConv (gKern n m) (fun s => x0 ⟨(s.val + 2 * n - j0.val) % (2 * n), Nat.mod_lt _ hp⟩) j =
       cycConv (gKern n m) x0 ⟨(j.val + 2 * n - j0.val) % (2 * n), Nat.mod_lt _ hp⟩ := by
     dsimp only [cycConv]
     apply Finset.sum_congr rfl; intro s _; congr 2; apply Fin.ext; dsimp only
     have hj := j.isLt; have hj0 := j0.isLt; have hs := s.isLt
     have h1 : (((j.val + 2 * n - s.val) % (2 * n) + 2 * n - j0.val) % (2 * n)) =
         ((j.val + 2 * n - j0.val) % (2 * n) + 2 * n - s.val) % (2 * n) := by
       have hmod : ∀ a b : ℕ, a < 2 * n → b < 2 * n →
           (((a + 2 * n - b) % (2 * n) : ℕ) : ℤ) ≡ (a : ℤ) - (b : ℤ) [ZMOD (2 * n : ℤ)] := fun a b _ _ => by
         rw [Int.ModEq, Int.natCast_emod, Nat.cast_mul, Nat.cast_ofNat, Int.emod_emod]
         have : ((a + 2 * n - b : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) + 2 * (n : ℤ) := by omega
         rw [this, Int.add_emod_right]
       have hl : ((((j.val + 2 * n - s.val) % (2 * n) + 2 * n - j0.val) % (2 * n) : ℕ) : ℤ) ≡
           (j.val : ℤ) - (s.val : ℤ) - (j0.val : ℤ) [ZMOD (2 * n : ℤ)] :=
         (hmod _ j0.val (Nat.mod_lt _ hp) hj0).trans ((hmod j.val s.val hj hs).sub_right (j0.val : ℤ))
       have hr : ((((j.val + 2 * n - j0.val) % (2 * n) + 2 * n - s.val) % (2 * n) : ℕ) : ℤ) ≡
           (j.val : ℤ) - (j0.val : ℤ) - (s.val : ℤ) [ZMOD (2 * n : ℤ)] :=
         (hmod _ s.val (Nat.mod_lt _ hp) hs).trans ((hmod j.val j0.val hj hj0).sub_right (s.val : ℤ))
       have heq_z : ((((j.val + 2 * n - s.val) % (2 * n) + 2 * n - j0.val) % (2 * n) : ℕ) : ℤ) ≡
           ((((j.val + 2 * n - j0.val) % (2 * n) + 2 * n - s.val) % (2 * n) : ℕ) : ℤ) [ZMOD (2 * n : ℤ)] := by
         refine hl.trans ?_
         rw [show (j.val : ℤ) - (s.val : ℤ) - (j0.val : ℤ) = (j.val : ℤ) - (j0.val : ℤ) - (s.val : ℤ) by ring]
         exact hr.symm
       rw [Int.ModEq] at heq_z
       rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast Nat.mod_lt _ hp),
           Int.emod_eq_of_lt (by omega) (by exact_mod_cast Nat.mod_lt _ hp)] at heq_z
       exact Int.ofNat.inj heq_z
     exact h1
   rw [hshift]
   apply hx0_off
   intro h0; dsimp only at h0
   have hj := j.isLt; have hj0 := j0.isLt
   by_cases hle : j0.val ≤ j.val
   · rw [show j.val + 2 * n - j0.val = (j.val - j0.val) + 2 * n by omega, Nat.add_mod_right,
         Nat.mod_eq_of_lt (by omega : j.val - j0.val < 2 * n)] at h0
     exact hjne (Fin.ext (by omega))
   · rw [Nat.mod_eq_of_lt (by omega : j.val + 2 * n - j0.val < 2 * n)] at h0
     omega
 have hhit_B : ∀ j0 : Fin (2 * n), η ≤ ∑ w ∈ B, |uReading hn (probe j0) w| := by
   intro j0
   obtain ⟨w, hwU, hwne, hwge⟩ := worksCore_exists_word (extra := extra) (budget := budget) (mixed := false)
     (k := k) hη hBobs (fun _ => j0) (probe j0) (hprobe_adm j0)
   have hwB : w ∈ B := by
     rcases Finset.mem_union.mp hwU with hwC | hwB
     · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hwC
       have hjne : j ≠ j0 := fun h => hwne (by subst h; rfl)
       have hlt := hprobe_const j0 j hjne
       linarith
     · exact hwB
   exact le_trans hwge (Finset.single_le_sum (f := fun w => |uReading hn (probe j0) w|) (fun _ _ => abs_nonneg _) hwB)
 have hword_avg : ∀ w : Fin m → Fin (2 * n),
     ∑ j0 : Fin (2 * n), |uReading hn (probe j0) w| ≤ 2 * (M + 1) := by
   intro w
   have hSpos := uScale_pos (m := m) hn
   have hMnn : ∀ t : Fin (2 * n), 0 ≤ uMass hn w t := fun t =>
     Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
   calc ∑ j0 : Fin (2 * n), |uReading hn (probe j0) w|
       = ∑ j0 : Fin (2 * n), |∑ t : Fin (2 * n), probe j0 t * uMass hn w t| / uScale (m := m) hn := by
         apply Finset.sum_congr rfl; intro j0 _
         dsimp only [uReading]; rw [abs_div, abs_of_pos hSpos]
     _ ≤ ∑ j0 : Fin (2 * n), (∑ t : Fin (2 * n), |probe j0 t| * uMass hn w t) / uScale (m := m) hn := by
         apply Finset.sum_le_sum; intro j0 _
         apply div_le_div_of_nonneg_right _ (le_of_lt hSpos)
         calc |∑ t : Fin (2 * n), probe j0 t * uMass hn w t|
             ≤ ∑ t : Fin (2 * n), |probe j0 t * uMass hn w t| := Finset.abs_sum_le_sum_abs _ _
           _ = ∑ t : Fin (2 * n), |probe j0 t| * uMass hn w t :=
               Finset.sum_congr rfl fun t _ => by rw [abs_mul, abs_of_nonneg (hMnn t)]
     _ = (∑ t : Fin (2 * n), uMass hn w t * ∑ j0 : Fin (2 * n), |probe j0 t|) / uScale (m := m) hn := by
         rw [← Finset.sum_div, Finset.sum_comm]
         congr 1; apply Finset.sum_congr rfl; intro t _
         rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j0 _; ring
     _ = (∑ t : Fin (2 * n), uMass hn w t * l1Norm x0) / uScale (m := m) hn := by
         congr 1; apply Finset.sum_congr rfl; intro t _; congr 1
         let e : Fin (2 * n) ≃ Fin (2 * n) :=
           { toFun := fun j0 => ⟨((t.val + n) % (2 * n) + 2 * n - j0.val) % (2 * n), Nat.mod_lt _ hp⟩
             invFun := fun r => ⟨((t.val + n) % (2 * n) + 2 * n - r.val) % (2 * n), Nat.mod_lt _ hp⟩
             left_inv := fun j0 => by
               apply Fin.ext; dsimp only; set T := (t.val + n) % (2 * n)
               have hT : T < 2 * n := Nat.mod_lt _ hp; have hj := j0.isLt
               by_cases h : j0.val ≤ T
               · rw [show T + 2 * n - j0.val = (T - j0.val) + 2 * n by omega, Nat.add_mod_right,
                     Nat.mod_eq_of_lt (by omega : T - j0.val < 2 * n),
                     show T + 2 * n - (T - j0.val) = j0.val + 2 * n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
               · rw [Nat.mod_eq_of_lt (by omega : T + 2 * n - j0.val < 2 * n),
                     show T + 2 * n - (T + 2 * n - j0.val) = j0.val by omega, Nat.mod_eq_of_lt hj]
             right_inv := fun r => by
               apply Fin.ext; dsimp only; set T := (t.val + n) % (2 * n)
               have hT : T < 2 * n := Nat.mod_lt _ hp; have hr := r.isLt
               by_cases h : r.val ≤ T
               · rw [show T + 2 * n - r.val = (T - r.val) + 2 * n by omega, Nat.add_mod_right,
                     Nat.mod_eq_of_lt (by omega : T - r.val < 2 * n),
                     show T + 2 * n - (T - r.val) = r.val + 2 * n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
               · rw [Nat.mod_eq_of_lt (by omega : T + 2 * n - r.val < 2 * n),
                     show T + 2 * n - (T + 2 * n - r.val) = r.val by omega, Nat.mod_eq_of_lt hr] }
         exact Fintype.sum_equiv e (fun j0 => |probe j0 t|) (fun r => |x0 r|) (fun _ => rfl)
     _ = ((∑ t : Fin (2 * n), uMass hn w t) / uScale (m := m) hn) * l1Norm x0 := by
         rw [← Finset.sum_mul, mul_div_right_comm]
     _ ≤ 1 * (2 * (M + 1)) := by
         apply mul_le_mul _ hx0_l1 (l1Norm_nonneg _) (by norm_num)
         exact (div_le_one hSpos).mpr (uMass_sum_le_uScale hn hm w)
     _ = 2 * (M + 1) := one_mul _
 have hmain_real : ((2 * n : ℕ) : ℝ) * η ≤ (budget n : ℝ) * (2 * (M + 1)) := by
   calc ((2 * n : ℕ) : ℝ) * η
       = ∑ _j0 : Fin (2 * n), η := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
     _ ≤ ∑ j0 : Fin (2 * n), ∑ w ∈ B, |uReading hn (probe j0) w| := Finset.sum_le_sum fun j0 _ => hhit_B j0
     _ = ∑ w ∈ B, ∑ j0 : Fin (2 * n), |uReading hn (probe j0) w| := Finset.sum_comm
     _ ≤ ∑ _w ∈ B, (2 * (M + 1)) := Finset.sum_le_sum fun w _ => hword_avg w
     _ = (B.card : ℝ) * (2 * (M + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
     _ ≤ (budget n : ℝ) * (2 * (M + 1)) :=
         mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hBcard) (by positivity)
 have hD_ge : 2 * (M + 1) / η ≤ (D : ℝ) := by
   dsimp only [D]; push_cast
   linarith [Nat.le_ceil (2 * (M + 1) / η)]
 have h2n_le : ((2 * n : ℕ) : ℝ) ≤ ((D * budget n : ℕ) : ℝ) := by
   have h1 : ((2 * n : ℕ) : ℝ) ≤ (budget n : ℝ) * (2 * (M + 1) / η) := by
     rw [mul_div_assoc', le_div_iff₀ hη]; exact hmain_real
   have h2 : (budget n : ℝ) * (2 * (M + 1) / η) ≤ (budget n : ℝ) * (D : ℝ) :=
     mul_le_mul_of_nonneg_left hD_ge (Nat.cast_nonneg _)
   calc ((2 * n : ℕ) : ℝ) ≤ (budget n : ℝ) * (2 * (M + 1) / η) := h1
     _ ≤ (budget n : ℝ) * (D : ℝ) := h2
     _ = ((D * budget n : ℕ) : ℝ) := by rw [Nat.cast_mul, mul_comm]
 exact_mod_cast h2n_le
lemma main_core (extra budget : ℕ → ℕ) (a : ℝ) (ha : 0 < a)
   (hload : Filter.Tendsto (fun k : ℕ => ((extra (k + 1) + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))
     Filter.atTop (nhds a)) :
   ((∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ k ≥ N, worksCore extra budget false k η) →
     (∃ D : ℕ, 0 < D ∧ ∃ N : ℕ, ∀ n ≥ N, 2 * n ≤ D * budget n)) ∧
   ((∃ D : ℕ, 0 < D ∧ ∃ N : ℕ, ∀ n ≥ N, 2 * n ≤ D * budget n) →
     (∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ k ≥ N, worksCore extra budget true k η)) :=
 ⟨stable_false_implies_dense extra budget a ha hload,
  dense_implies_stable_true extra budget a ha hload⟩
lemma uReading_eq_gridReading {n m : ℕ} (hn : 0 < n) [NeZero m] [NeZero (2 * n)]
   (x : Fin (2 * n) → ℝ) (w : Fin m → Fin (2 * n))
   (mass : (Fin m → Fin (2 * n)) → Fin (2 * n) → ℕ)
   (hmass : ∀ u t, mass u t = 3 ^ (m + 1) * ∏ i : Fin m,
     KshiftMod n ⟨((t.val + 2 * n - (u i).val) + n) % (2 * n), Nat.mod_lt _ (by omega)⟩) :
   (∑ t : Fin (2 * n), x t * (mass w t : ℝ)) /
     (∑ t : Fin (2 * n), (mass (fun _ => Fin.ofNat (2 * n) 0) t : ℝ)) =
   uReading hn x w := by
 have hp : 0 < 2 * n := by omega
 have h3pos : (0 : ℝ) < (3 : ℝ) ^ (m + 1) := by positivity
 have h3ne : (3 : ℝ) ^ (m + 1) ≠ 0 := ne_of_gt h3pos
 have hnum : ∑ t : Fin (2 * n), x t * (mass w t : ℝ) =
     (3 : ℝ) ^ (m + 1) * ∑ t : Fin (2 * n), x t * uMass hn w t := by
   rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _
   rw [hmass w t]; dsimp only [uMass]; push_cast; ring
 have hden : ∑ t : Fin (2 * n), (mass (fun _ => Fin.ofNat (2 * n) 0) t : ℝ) =
     (3 : ℝ) ^ (m + 1) * uScale hn m := by
   dsimp only [uScale]; rw [Finset.mul_sum]
   have h0val : (Fin.ofNat (2 * n) 0 : Fin (2 * n)).val = 0 := by
     haveI : NeZero (2 * n) := ⟨by omega⟩
     exact Nat.zero_mod (2 * n)
   have hrew : ∑ t : Fin (2 * n), (mass (fun _ => Fin.ofNat (2 * n) 0) t : ℝ) =
       ∑ t : Fin (2 * n), (3 : ℝ) ^ (m + 1) *
         (KshiftMod n ⟨(t.val + n) % (2 * n), Nat.mod_lt _ hp⟩ : ℝ) ^ m := by
     apply Finset.sum_congr rfl; intro t _
     rw [hmass]; push_cast
     have hprod : (∏ _i : Fin m, (KshiftMod n ⟨(t.val + 2 * n - (Fin.ofNat (2 * n) 0 : Fin (2 * n)).val + n) % (2 * n), Nat.mod_lt _ hp⟩ : ℝ)) =
         (KshiftMod n ⟨(t.val + n) % (2 * n), Nat.mod_lt _ hp⟩ : ℝ) ^ m := by
       rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
       congr 3; apply Fin.ext; dsimp only
       rw [h0val, Nat.sub_zero, show t.val + 2 * n + n = (t.val + n) + 2 * n by omega, Nat.add_mod_right]
     rw [hprod]
   rw [hrew]
   let e : Fin (2 * n) ≃ Fin (2 * n) :=
     { toFun := fun t => ⟨(t.val + n) % (2 * n), Nat.mod_lt _ hp⟩
       invFun := fun s => ⟨(s.val + n) % (2 * n), Nat.mod_lt _ hp⟩
       left_inv := fun t => by
         apply Fin.ext; dsimp only; have ht := t.isLt
         by_cases h : t.val < n
         · rw [Nat.mod_eq_of_lt (by omega : t.val + n < 2 * n),
               show t.val + n + n = t.val + 2 * n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
         · rw [show t.val + n = (t.val - n) + 2 * n by omega, Nat.add_mod_right,
               Nat.mod_eq_of_lt (by omega : t.val - n < 2 * n), Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt ht]
       right_inv := fun s => by
         apply Fin.ext; dsimp only; have hs := s.isLt
         by_cases h : s.val < n
         · rw [Nat.mod_eq_of_lt (by omega : s.val + n < 2 * n),
               show s.val + n + n = s.val + 2 * n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hs]
         · rw [show s.val + n = (s.val - n) + 2 * n by omega, Nat.add_mod_right,
               Nat.mod_eq_of_lt (by omega : s.val - n < 2 * n), Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hs] }
   exact Fintype.sum_equiv e (fun t => (3 : ℝ) ^ (m + 1) * (KshiftMod n (e t) : ℝ) ^ m)
     (fun s => (3 : ℝ) ^ (m + 1) * (KshiftMod n s : ℝ) ^ m) (fun _ => rfl)
 rw [hnum, hden, mul_div_mul_left _ _ h3ne]; rfl
lemma card_filter_univ_eq {α : Type*} {f1 f2 : Fintype α}
   {p q : α → Prop} {d1 : DecidablePred p} {d2 : DecidablePred q}
   (h : ∀ x, p x ↔ q x) :
   (@Finset.filter α p d1 (@Finset.univ α f1)).card =
   (@Finset.filter α q d2 (@Finset.univ α f2)).card := by
 apply congrArg Finset.card
 ext x
 rw [Finset.mem_filter, Finset.mem_filter]
 exact and_congr (iff_of_true (@Finset.mem_univ α f1 x) (@Finset.mem_univ α f2 x)) (h x)
lemma gridOk_card_eq {n m : ℕ} (hn : 0 < n) [NeZero m]
   (word : Fin m → Fin (2 * n)) (t : Fin (2 * n)) :
   letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
   let p := 2 * n
   let h := 3 * n
   let bottom := fun (i : Nat) => 1 + i * (h + 1)
   let Y := bottom m
   let live := fun (x y : Nat) => ∀ i < m, ¬ (x = 2 ∧ bottom i < y ∧ y < bottom i + h)
   let step := fun (a b : Fin 3) => if (a.val + 1) % 3 = b.val then (1 : Int) else -1
   let ok := fun (f : Fin 5 → Fin (Y + 1) → Fin 3) (name : Nat → Nat) (t : Nat) =>
     let c := fun (x y : Nat) => f (Fin.ofNat 5 x) (Fin.ofNat (Y + 1) y)
     (∀ x ≤ 4, ∀ y ≤ Y,
       (¬ live x y → c x y = 0) ∧
       (live x y → (x < 4 → live (x + 1) y → c x y ≠ c (x + 1) y) ∧
         (y < Y → live x (y + 1) → c x y ≠ c x (y + 1)))) ∧
     (∀ x ≤ 4, x ≠ 2 →
       let b : Fin 3 := if x = 0 ∨ x = 4 then 1 else 0
       let u : Fin 3 := if x = 0 ∨ x = 4 then 0 else 1
       c x 0 = u ∧ c x Y = b ∧ ∀ i < m, c x (bottom i) = b ∧ c x (bottom i + h) = u) ∧
     (∀ i < m,
       let y := bottom i
       let rise :=
         (∑ x ∈ Finset.range 2, (step (c (1 + x) y) (c (2 + x) y) -
           step (c (1 + x) (y + h)) (c (2 + x) (y + h)))) +
         (∑ j ∈ Finset.range h, (step (c 3 (y + j)) (c 3 (y + j + 1)) -
           step (c 1 (y + j)) (c 1 (y + j + 1))))
       rise % (6 * (p : Int)) = (6 * ((n : Int) - (name i : Int) + (t : Int))) % (6 * (p : Int)))
   (Finset.univ.filter (fun f : Fin 5 → Fin (Y + 1) → Fin 3 =>
     ok f (fun i => (word (Fin.ofNat m i)).val) t.val)).card =
   3 ^ (m + 1) * ∏ i : Fin m,
     KshiftMod n ⟨((t.val + 2 * n - (word i).val) + n) % (2 * n), Nat.mod_lt _ (Nat.mul_pos (Nat.succ_pos 1) hn)⟩ := by
 intro p h bottom Y live step ok
 rw [← mass_eq_factorized hn word t]
 refine card_filter_univ_eq (α := Fin 5 → Fin (gridBot n m + 1) → Fin 3) fun f => ?_
 dsimp only [ok, live, bottom, Y, h, p, gridOk, gridBot]
 refine and_congr Iff.rfl (and_congr ?_ ?_)
 · apply forall_congr'; intro x
   apply imp_congr_right; intro _
   apply imp_congr_right; intro _
   have hb : @ite (Fin 3) (x = 0 ∨ x = 4) (Classical.propDecidable _) 1 0 =
       (if x = 0 ∨ x = 4 then (1 : Fin 3) else 0) := by split_ifs <;> rfl
   have hu : @ite (Fin 3) (x = 0 ∨ x = 4) (Classical.propDecidable _) 0 1 =
       (if x = 0 ∨ x = 4 then (0 : Fin 3) else 1) := by split_ifs <;> rfl
   simp only [hb, hu]
 · apply forall_congr'; intro i
   apply imp_congr_right; intro _
   have hstep : ∀ a b : Fin 3,
       step a b = step3 a b := fun a b => by
     dsimp only [step, step3]; split_ifs <;> rfl
   simp only [hstep]
lemma pi_norm_eq_of_eq {α : Type*} {f1 : Fintype α} {f2 : Fintype α}
   {u v : α → ℝ} (h : u = v) :
   @Norm.norm (α → ℝ) (@SeminormedAddCommGroup.toNorm _ (@Pi.seminormedAddCommGroup _ _ f1 _)) u =
   @Norm.norm (α → ℝ) (@SeminormedAddCommGroup.toNorm _ (@Pi.seminormedAddCommGroup _ _ f2 _)) v := by
 subst h; cases Subsingleton.elim f1 f2; rfl
lemma main_wrapped :
   (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
   ∀ extra budget : Nat → Nat,
     let load := fun (k : Nat) => ((extra (k+1) + 2 : Nat) : ℝ) / ((k+1 : Nat) : ℝ)
     let works := fun (mixed : Bool) (k : Nat) (η : ℝ) =>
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
       let constants : Finset (Fin m → Fin p) := Finset.univ.image (fun j : Fin p => fun _ : Fin m => j)
       ∃ B : Finset (Fin m → Fin p), Disjoint B constants ∧ B.card ≤ budget n ∧
         (mixed = true → ∃ s : Nat, 0 < s ∧ s < m ∧ ∀ w ∈ B, ∃ j : Fin p,
           ∀ i : Fin m, w i = (if i.val < s then Fin.ofNat p (j.val+1) else j)) ∧
         ∀ lost : Fin m → Fin p, ∀ x, admissible x →
           η ≤ ‖fun w : Fin m → Fin p =>
             if w ∈ constants ∪ B ∧ w ≠ lost then reading x w else 0‖
     let stable := fun mixed => ∃ η : ℝ, 0 < η ∧ ∃ N : Nat, ∀ k ≥ N, works mixed k η
     let dense := ∃ D : Nat, 0 < D ∧ ∃ N : Nat, ∀ n ≥ N, 2*n ≤ D*budget n
     ∀ a : ℝ, 0 < a → Filter.Tendsto load Filter.atTop (nhds a) →
       (stable false → dense) ∧ (dense → stable true)) := by
 intro extra budget load works stable dense a ha hload
 have hworks_iff : ∀ (mixed : Bool) (k : ℕ) (η : ℝ),
     (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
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
      let constants : Finset (Fin m → Fin p) := Finset.univ.image (fun j : Fin p => fun _ : Fin m => j)
      ∃ B : Finset (Fin m → Fin p), Disjoint B constants ∧ B.card ≤ budget n ∧
        (mixed = true → ∃ s : Nat, 0 < s ∧ s < m ∧ ∀ w ∈ B, ∃ j : Fin p,
          ∀ i : Fin m, w i = (if i.val < s then Fin.ofNat p (j.val+1) else j)) ∧
        ∀ lost : Fin m → Fin p, ∀ x, admissible x →
          η ≤ ‖fun w : Fin m → Fin p =>
            if w ∈ constants ∪ B ∧ w ≠ lost then reading x w else 0‖) ↔
     worksCore extra budget mixed k η := by
   intro mixed k η
   have hn : 0 < k + 1 := Nat.succ_pos k
   haveI : NeZero (extra (k + 1) + 2) := ⟨Nat.succ_ne_zero _⟩
   haveI : NeZero (2 * (k + 1)) := ⟨Nat.mul_ne_zero (by decide) (Nat.succ_ne_zero k)⟩
   letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
   let n := k + 1
   let m := extra n + 2
   let p := 2 * n
   let h := 3 * n
   let bottom := fun (i : Nat) => 1 + i * (h + 1)
   let mass := fun (word : Fin m → Fin p) (t : Fin p) =>
     let Y := bottom m
     let live := fun (x y : Nat) => ∀ i < m, ¬ (x = 2 ∧ bottom i < y ∧ y < bottom i + h)
     let step := fun (a b : Fin 3) => if (a.val + 1) % 3 = b.val then (1 : Int) else -1
     let ok := fun (f : Fin 5 → Fin (Y + 1) → Fin 3) (name : Nat → Nat) (t : Nat) =>
       let c := fun (x y : Nat) => f (Fin.ofNat 5 x) (Fin.ofNat (Y + 1) y)
       (∀ x ≤ 4, ∀ y ≤ Y,
         (¬ live x y → c x y = 0) ∧
         (live x y → (x < 4 → live (x + 1) y → c x y ≠ c (x + 1) y) ∧
           (y < Y → live x (y + 1) → c x y ≠ c x (y + 1)))) ∧
       (∀ x ≤ 4, x ≠ 2 →
         let b : Fin 3 := if x = 0 ∨ x = 4 then 1 else 0
         let u : Fin 3 := if x = 0 ∨ x = 4 then 0 else 1
         c x 0 = u ∧ c x Y = b ∧ ∀ i < m, c x (bottom i) = b ∧ c x (bottom i + h) = u) ∧
       (∀ i < m,
         let y := bottom i
         let rise :=
           (∑ x ∈ Finset.range 2, (step (c (1 + x) y) (c (2 + x) y) -
             step (c (1 + x) (y + h)) (c (2 + x) (y + h)))) +
           (∑ j ∈ Finset.range h, (step (c 3 (y + j)) (c 3 (y + j + 1)) -
             step (c 1 (y + j)) (c 1 (y + j + 1))))
         rise % (6 * (p : Int)) = (6 * ((n : Int) - (name i : Int) + (t : Int))) % (6 * (p : Int)))
     (Finset.univ.filter (fun f : Fin 5 → Fin (Y + 1) → Fin 3 =>
       ok f (fun i => (word (Fin.ofNat m i)).val) t.val)).card
   have hread : ∀ x w,
       (∑ t : Fin p, x t * (mass w t : ℝ)) /
         (∑ t : Fin p, (mass (fun _ => Fin.ofNat p 0) t : ℝ)) = uReading hn x w :=
     fun x w => uReading_eq_gridReading hn x w mass (fun u t => gridOk_card_eq hn u t)
   have hmix_iff : ∀ (s : ℕ) (w : Fin (extra (k + 1) + 2) → Fin (2 * (k + 1))) (j : Fin (2 * (k + 1))),
       (∀ i : Fin (extra (k + 1) + 2), w i = (if i.val < s then Fin.ofNat (2 * (k + 1)) (j.val + 1) else j)) ↔
       w = mixedWord hn s j := by
     intro s w j
     constructor
     · intro h; ext i; have hi := h i; rw [hi]; dsimp only [mixedWord]
       split_ifs <;> rfl
     · intro h i; rw [h]; dsimp only [mixedWord]
       split_ifs <;> rfl
   have hconst_eq : (@Finset.image (Fin p) (Fin m → Fin p) (fun a b => Classical.propDecidable (a = b))
       (fun j : Fin p => fun _ : Fin m => j) Finset.univ) = constantsCore n m := by
     ext w; simp only [constantsCore, Finset.mem_image, Finset.mem_univ, true_and]; exact Iff.rfl
   dsimp only [worksCore, admissibleCore]
   apply exists_congr; intro B
   rw [hconst_eq]
   apply and_congr_right; intro _
   apply and_congr_right; intro _
   apply and_congr
   · apply imp_congr_right; intro _
     apply exists_congr; intro s
     apply and_congr_right; intro _
     apply and_congr_right; intro _
     apply forall_congr'; intro w
     apply imp_congr_right; intro _
     apply exists_congr; intro j
     exact hmix_iff s w j
   · apply forall_congr'; intro lost
     apply forall_congr'; intro x
     apply imp_congr_right; intro _
     refine Iff.of_eq (congrArg (fun r => η ≤ r) (pi_norm_eq_of_eq ?_))
     funext w
     split_ifs with h1 h2 h2
     · exact hread x w
     · exfalso; apply h2; simp only [Finset.mem_union] at h1 ⊢; exact h1
     · exfalso; apply h1; simp only [Finset.mem_union] at h2 ⊢; exact h2
     · rfl
 have hmc := main_core extra budget a ha hload
 constructor
 · intro hstab
   apply hmc.1
   obtain ⟨η, hη, N, hN⟩ := hstab
   exact ⟨η, hη, N, fun k hk => (hworks_iff false k η).mp (hN k hk)⟩
 · intro hdense
   obtain ⟨η, hη, N, hN⟩ := hmc.2 hdense
   exact ⟨η, hη, N, fun k hk => (hworks_iff true k η).mpr (hN k hk)⟩

end PEqualNP.Outside.L_lib_2585

theorem PEqualNP.Outside.L_lib_2585 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ extra budget : Nat → Nat,
  let load := fun (k : Nat) => ((extra (k+1) + 2 : Nat) : ℝ) / ((k+1 : Nat) : ℝ)
  let works := fun (mixed : Bool) (k : Nat) (η : ℝ) =>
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
    let constants : Finset (Fin m → Fin p) := Finset.univ.image (fun j : Fin p => fun _ : Fin m => j)
    ∃ B : Finset (Fin m → Fin p), Disjoint B constants ∧ B.card ≤ budget n ∧
      (mixed = true → ∃ s : Nat, 0 < s ∧ s < m ∧ ∀ w ∈ B, ∃ j : Fin p,
        ∀ i : Fin m, w i = (if i.val < s then Fin.ofNat p (j.val+1) else j)) ∧
      ∀ lost : Fin m → Fin p, ∀ x, admissible x →
        η ≤ ‖fun w : Fin m → Fin p =>
          if w ∈ constants ∪ B ∧ w ≠ lost then reading x w else 0‖
  let stable := fun mixed => ∃ η : ℝ, 0 < η ∧ ∃ N : Nat, ∀ k ≥ N, works mixed k η
  let dense := ∃ D : Nat, 0 < D ∧ ∃ N : Nat, ∀ n ≥ N, 2*n ≤ D*budget n
  ∀ a : ℝ, 0 < a → Filter.Tendsto load Filter.atTop (nhds a) →
    (stable false → dense) ∧ (dense → stable true)) := by
  exact PEqualNP.Outside.L_lib_2585.main_wrapped

