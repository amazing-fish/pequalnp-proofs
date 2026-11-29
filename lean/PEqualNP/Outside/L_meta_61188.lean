import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic

namespace PEqualNP.Outside.L_meta_61188

def med (a b d : ℕ) : ℕ := max (min a b) (min (max a b) d)

def sm {c : ℕ} (a b d : Fin c → ℕ) (j : Fin c) : ℕ := med (a j) (b j) (d j)

def wm {k : ℕ} (a b d : Fin k → Bool) (i : Fin k) : Bool :=
  (a i && b i) || (a i && d i) || (b i && d i)

def good {c k : ℕ} (F : (Fin c → ℕ) → (Fin k → Bool) → Prop) : Prop :=
  (∀ s x y, F s x → F s y → x = y) ∧
  ∀ a b d x y z, F a x → F b y → F d z → F (sm a b d) (wm x y z)

open Classical in
noncomputable def size {c k : ℕ} (F : (Fin c → ℕ) → (Fin k → Bool) → Prop) : ℕ :=
  (Finset.univ.filter (fun x : Fin k → Bool => ∃ s : Fin c → ℕ, F s x)).card

def bound (c k : ℕ) : ℕ :=
  ∏ j : Fin c, (1 + k / c + (if j.val < k % c then 1 else 0))

private lemma med_between_dist (a b d : ℕ) :
    Nat.dist a (med a b d) + Nat.dist (med a b d) b = Nat.dist a b := by
  unfold med Nat.dist
  omega

private lemma med_eq_left_of_lt {a b d : ℕ} (hab : a < b) (h : med a b d = a) : d ≤ a := by
  unfold med at h
  omega

private lemma med_eq_right_of_lt {a b d : ℕ} (hab : a < b) (h : med a b d = b) : b ≤ d := by
  unfold med at h
  omega

private lemma med_gt_iff (T u v w : ℕ) :
    decide (T < med u v w) =
      ((decide (T < u) && decide (T < v)) ||
       (decide (T < u) && decide (T < w)) ||
       (decide (T < v) && decide (T < w))) := by
  unfold med
  by_cases h1 : T < u <;> by_cases h2 : T < v <;> by_cases h3 : T < w <;>
    simp [h1, h2, h3] <;> omega

private lemma wm_of_ne {k : ℕ} {x y z : Fin k → Bool} {i : Fin k} (hne : x i ≠ y i) :
    wm x y z i = z i := by
  unfold wm
  cases hx : x i <;> cases hy : y i <;> cases hz : z i <;> simp_all

private lemma bool_eq_or_eq_not (b a : Bool) : b = a ∨ b = !a := by
  cases a <;> cases b <;> simp

private def l1dist {c : ℕ} (a b : Fin c → ℕ) : ℕ :=
  ∑ j : Fin c, Nat.dist (a j) (b j)

private lemma l1dist_eq_zero_iff {c : ℕ} (a b : Fin c → ℕ) : l1dist a b = 0 ↔ a = b := by
  unfold l1dist
  constructor
  · intro h
    funext j
    have hj : Nat.dist (a j) (b j) = 0 :=
      (Finset.sum_eq_zero_iff.mp h) j (Finset.mem_univ j)
    unfold Nat.dist at hj
    omega
  · rintro rfl
    apply Finset.sum_eq_zero
    intro j _
    simp [Nat.dist_self]

private lemma l1dist_sm {c : ℕ} (a b s : Fin c → ℕ) :
    l1dist a (sm a b s) + l1dist (sm a b s) b = l1dist a b := by
  unfold l1dist sm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  exact med_between_dist (a j) (b j) (s j)

private lemma l1dist_comm {c : ℕ} (a b : Fin c → ℕ) : l1dist a b = l1dist b a := by
  unfold l1dist
  apply Finset.sum_congr rfl
  intro j _
  exact Nat.dist_comm _ _

private lemma exists_threshold_coord {c k : ℕ} (F : (Fin c → ℕ) → (Fin k → Bool) → Prop)
    (hF : good F) (i : Fin k) :
    ∃ (ax : Option (Fin c)) (ct : ℕ) (bs : Bool),
      ∀ s x, F s x →
        (ax = none → x i = bs) ∧
        (∀ j, ax = some j → x i = (if s j < ct then bs else !bs)) := by
  classical
  by_cases hvar : ∃ a b x y, F a x ∧ F b y ∧ x i ≠ y i
  ·
    have hex_d : ∃ d : ℕ, ∃ a b x y, F a x ∧ F b y ∧ x i ≠ y i ∧ l1dist a b = d := by
      obtain ⟨a, b, x, y, hax, hby, hne⟩ := hvar
      exact ⟨l1dist a b, a, b, x, y, hax, hby, hne, rfl⟩
    let d0 := Nat.find hex_d
    have hd0_spec := Nat.find_spec hex_d
    have hd0_min : ∀ a' b' x' y', F a' x' → F b' y' → x' i ≠ y' i → d0 ≤ l1dist a' b' := by
      intro a' b' x' y' ha' hb' hne'
      exact Nat.find_min' hex_d ⟨a', b', x', y', ha', hb', hne', rfl⟩
    obtain ⟨a0, b0, x0, y0, ha0, hb0, hne0, hdist0⟩ := hd0_spec
    have hab_ne : a0 ≠ b0 := by
      intro heq
      subst heq
      exact hne0 (congrArg (fun w => w i) (hF.1 a0 x0 y0 ha0 hb0))
    have hex_j : ∃ j : Fin c, a0 j ≠ b0 j := by
      by_contra hall
      push Not at hall
      exact hab_ne (funext hall)
    obtain ⟨j0, hj0⟩ := hex_j

    have horient : ∃ a b x y, F a x ∧ F b y ∧ x i ≠ y i ∧ l1dist a b = d0 ∧ a j0 < b j0 := by
      rcases lt_or_gt_of_ne hj0 with hlt | hgt
      · exact ⟨a0, b0, x0, y0, ha0, hb0, hne0, hdist0, hlt⟩
      · exact ⟨b0, a0, y0, x0, hb0, ha0, hne0.symm, by rw [l1dist_comm, hdist0], hgt⟩
    obtain ⟨a, b, x, y, hax, hby, hne, hdist, hlt⟩ := horient
    have hy_eq : y i = !x i := by
      rcases bool_eq_or_eq_not (y i) (x i) with h | h
      · exact False.elim (hne h.symm)
      · exact h
    refine ⟨some j0, b j0, x i, ?_⟩
    intro s z hsz
    refine ⟨(fun h => nomatch h), ?_⟩
    intro j hj
    have hj_eq : j = j0 := (Option.some.inj hj).symm
    rw [hj_eq]
    let m := sm a b s
    have hmF : F m (wm x y z) := hF.2 a b s x y z hax hby hsz
    have hwm_i : wm x y z i = z i := wm_of_ne hne
    have hsplit : l1dist a m + l1dist m b = d0 := by
      rw [← hdist]
      exact l1dist_sm a b s
    rcases bool_eq_or_eq_not (z i) (x i) with hzx | hzy
    ·
      have hmb_ne : wm x y z i ≠ y i := by rw [hwm_i, hzx]; exact hne
      have hmin : d0 ≤ l1dist m b := hd0_min m b (wm x y z) y hmF hby hmb_ne
      have ham0 : l1dist a m = 0 := by omega
      have hma : a = m := (l1dist_eq_zero_iff a m).mp ham0
      have hmed : med (a j0) (b j0) (s j0) = a j0 := (congrFun hma j0).symm
      have hsle : s j0 ≤ a j0 := med_eq_left_of_lt hlt hmed
      have hslt : s j0 < b j0 := by omega
      simp [hslt, hzx]
    ·
      have ham_ne : x i ≠ wm x y z i := by rw [hwm_i, hzy, ← hy_eq]; exact hne
      have hmin : d0 ≤ l1dist a m := hd0_min a m x (wm x y z) hax hmF ham_ne
      have hmb0 : l1dist m b = 0 := by omega
      have hmb : m = b := (l1dist_eq_zero_iff m b).mp hmb0
      have hmed : med (a j0) (b j0) (s j0) = b j0 := congrFun hmb j0
      have hsge : b j0 ≤ s j0 := med_eq_right_of_lt hlt hmed
      have hnotlt : ¬ (s j0 < b j0) := by omega
      simp [hnotlt, hzy]
  ·
    by_cases hne : ∃ a x, F a x
    · obtain ⟨a0, x0, h0⟩ := hne
      refine ⟨none, 0, x0 i, ?_⟩
      intro s x hsx
      refine ⟨fun _ => ?_, fun _ h => nomatch h⟩
      by_contra hdiff
      exact hvar ⟨s, a0, x, x0, hsx, h0, hdiff⟩
    · refine ⟨none, 0, false, ?_⟩
      intro s x hsx
      exact False.elim (hne ⟨s, x, hsx⟩)

private lemma exists_threshold_rep {c k : ℕ} (F : (Fin c → ℕ) → (Fin k → Bool) → Prop)
    (hF : good F) :
    ∃ (axis : Fin k → Option (Fin c)) (cut : Fin k → ℕ) (base : Fin k → Bool),
      ∀ s x, F s x → ∀ i,
        (axis i = none → x i = base i) ∧
        (∀ j, axis i = some j → x i = (if s j < cut i then base i else !(base i))) := by
  have h := fun i => exists_threshold_coord F hF i
  choose axis cut base hrep using h
  exact ⟨axis, cut, base, fun s x hsx i => hrep i s x hsx⟩

open Classical in
private lemma pattern_count_le {k : ℕ} (I : Finset (Fin k)) (cut : Fin k → ℕ) :
    let P : Finset (Finset (Fin k)) :=
      I.powerset.filter (fun A => ∃ v : ℕ, A = I.filter (fun i => v < cut i))
    P.card ≤ I.card + 1 := by
  classical
  dsimp only
  set P : Finset (Finset (Fin k)) :=
    I.powerset.filter (fun A => ∃ v : ℕ, A = I.filter (fun i => v < cut i))
  have hle : P.card ≤ (Finset.range (I.card + 1)).card := by
    refine Finset.card_le_card_of_injOn Finset.card ?_ ?_
    · intro A hA
      have hsub : A ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card hsub))
    · intro A1 hA1 A2 hA2 hcard
      obtain ⟨v1, rfl⟩ := (Finset.mem_filter.mp hA1).2
      obtain ⟨v2, rfl⟩ := (Finset.mem_filter.mp hA2).2
      rcases le_total v1 v2 with h12 | h21
      · have hsub : I.filter (fun i => v2 < cut i) ⊆ I.filter (fun i => v1 < cut i) := by
          intro i hi
          have h := Finset.mem_filter.mp hi
          exact Finset.mem_filter.mpr ⟨h.1, lt_of_le_of_lt h12 h.2⟩
        exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard)).symm
      · have hsub : I.filter (fun i => v1 < cut i) ⊆ I.filter (fun i => v2 < cut i) := by
          intro i hi
          have h := Finset.mem_filter.mp hi
          exact Finset.mem_filter.mpr ⟨h.1, lt_of_le_of_lt h21 h.2⟩
        exact Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  simpa [Finset.card_range] using hle

private lemma prod_succ_le_bound_of_sum_eq {c k : ℕ} (hc : 0 < c) :
    ∀ (r : Fin c → ℕ), (∑ j : Fin c, r j) = k →
      (∏ j : Fin c, (r j + 1)) ≤ bound c k := by
  classical
  have hstrong : ∀ (E : ℕ) (r : Fin c → ℕ),
      (∑ j : Fin c, r j) = k → (∑ j : Fin c, r j * r j) = E →
      (∏ j : Fin c, (r j + 1)) ≤ bound c k := by
    intro E
    induction E using Nat.strong_induction_on with
    | ind E ih =>
      intro r hsum hE
      by_cases hunbal : ∃ j1 j2 : Fin c, r j1 + 2 ≤ r j2
      · obtain ⟨j1, j2, h12⟩ := hunbal
        have hne : j1 ≠ j2 := by intro h; subst h; omega
        let r' : Fin c → ℕ := Function.update (Function.update r j1 (r j1 + 1)) j2 (r j2 - 1)
        have hr'1 : r' j1 = r j1 + 1 := by
          dsimp only [r']
          rw [Function.update_of_ne hne, Function.update_self]
        have hr'2 : r' j2 = r j2 - 1 := by
          dsimp only [r']
          rw [Function.update_self]
        have hr'_other : ∀ j : Fin c, j ≠ j1 → j ≠ j2 → r' j = r j := by
          intro j h1 h2
          dsimp only [r']
          rw [Function.update_of_ne h2, Function.update_of_ne h1]

        set rest : Finset (Fin c) := (Finset.univ.erase j2).erase j1
        have hj1_mem : j1 ∈ Finset.univ.erase j2 := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j1⟩
        have hsum_split : ∀ f : Fin c → ℕ, ∑ j : Fin c, f j = f j1 + f j2 + ∑ j ∈ rest, f j := by
          intro f
          rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ j2),
              ← Finset.add_sum_erase (Finset.univ.erase j2) f hj1_mem]
          ring
        have hprod_split : ∀ f : Fin c → ℕ, ∏ j : Fin c, f j = f j1 * f j2 * ∏ j ∈ rest, f j := by
          intro f
          rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j2),
              ← Finset.mul_prod_erase (Finset.univ.erase j2) f hj1_mem]
          ring
        have hrest_eq_sum : ∑ j ∈ rest, r' j = ∑ j ∈ rest, r j := by
          apply Finset.sum_congr rfl
          intro j hj
          have h1 := (Finset.mem_erase.mp hj).1
          have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          exact hr'_other j h1 h2
        have hrest_eq_sq : ∑ j ∈ rest, r' j * r' j = ∑ j ∈ rest, r j * r j := by
          apply Finset.sum_congr rfl
          intro j hj
          have h1 := (Finset.mem_erase.mp hj).1
          have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          rw [hr'_other j h1 h2]
        have hrest_eq_prod : ∏ j ∈ rest, (r' j + 1) = ∏ j ∈ rest, (r j + 1) := by
          apply Finset.prod_congr rfl
          intro j hj
          have h1 := (Finset.mem_erase.mp hj).1
          have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          rw [hr'_other j h1 h2]
        have hsum' : (∑ j : Fin c, r' j) = k := by
          rw [hsum_split r', hr'1, hr'2, hrest_eq_sum]
          have hs := hsum_split r
          omega
        have hE_lt : (∑ j : Fin c, r' j * r' j) < E := by
          rw [← hE, hsum_split (fun j => r' j * r' j), hsum_split (fun j => r j * r j),
              hr'1, hr'2, hrest_eq_sq]
          have hsq_lt : (r j1 + 1) * (r j1 + 1) + (r j2 - 1) * (r j2 - 1) <
              r j1 * r j1 + r j2 * r j2 := by
            have hr2 : r j2 = (r j2 - 1) + 1 := by omega
            set b := r j2 - 1
            have hab : r j1 + 1 ≤ b := by omega
            nlinarith
          omega
        have hprod_le : (∏ j : Fin c, (r j + 1)) ≤ ∏ j : Fin c, (r' j + 1) := by
          rw [hprod_split (fun j => r j + 1), hprod_split (fun j => r' j + 1),
              hr'1, hr'2, hrest_eq_prod]
          apply Nat.mul_le_mul_right
          have hr2 : r j2 - 1 + 1 = r j2 := by omega
          rw [hr2]
          nlinarith
        exact le_trans hprod_le (ih _ hE_lt r' hsum' rfl)
      ·
        push Not at hunbal
        have hbal : ∀ j1 j2 : Fin c, r j2 ≤ r j1 + 1 := fun j1 j2 => by
          have := hunbal j1 j2; omega
        set q := k / c
        set rem := k % c
        have hdiv : c * q + rem = k := by
          have := Nat.div_add_mod k c; omega
        have hrem_lt : rem < c := Nat.mod_lt k hc

        have hrange : ∀ j : Fin c, r j = q ∨ r j = q + 1 := by
          intro j
          by_contra hnot
          push Not at hnot
          rcases lt_or_gt_of_ne hnot.1 with hlt | hgt
          ·
            have hall_le : ∀ j' : Fin c, r j' ≤ q := fun j' => by
              have := hbal j j'; omega
            have hsum_lt : (∑ j' : Fin c, r j') < c * q := by
              have h1 : ∑ j' ∈ Finset.univ.erase j, r j' ≤ ∑ _j' ∈ Finset.univ.erase j, q :=
                Finset.sum_le_sum (fun j' _ => hall_le j')
              have h2 : ∑ j' : Fin c, r j' = r j + ∑ j' ∈ Finset.univ.erase j, r j' :=
                (Finset.add_sum_erase Finset.univ r (Finset.mem_univ j)).symm
              have h3 : ∑ _j' ∈ Finset.univ.erase j, q = (c - 1) * q := by
                simp [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j)]
              have h4 : (c - 1) * q + q = c * q := by
                cases c with
                | zero => omega
                | succ t => simp [Nat.add_mul]
              omega
            omega
          ·
            have hj2 : q + 2 ≤ r j := by omega
            have hall_ge : ∀ j' : Fin c, q + 1 ≤ r j' := fun j' => by
              have := hbal j' j; omega
            have hsum_gt : c * (q + 1) ≤ ∑ j' : Fin c, r j' := by
              calc c * (q + 1) = ∑ _j' : Fin c, (q + 1) := by
                    simp [Finset.sum_const]
                _ ≤ ∑ j' : Fin c, r j' := Finset.sum_le_sum (fun j' _ => hall_ge j')
            have : c * (q + 1) = c * q + c := by ring
            omega

        set B := Finset.univ.filter (fun j : Fin c => r j = q + 1)
        have hBcard : B.card = rem := by
          have hsum_B : ∑ j : Fin c, r j = c * q + B.card := by
            have h1 : ∀ j : Fin c, r j = q + (if j ∈ B then 1 else 0) := by
              intro j
              simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
              rcases hrange j with hq | hq1
              · simp [hq]
              · simp [hq1]
            simp_rw [h1, Finset.sum_add_distrib]
            simp [Finset.sum_const]
          omega
        have hprod_r : ∏ j : Fin c, (r j + 1) = (q + 2) ^ B.card * (q + 1) ^ (c - B.card) := by
          have h1 : ∏ j : Fin c, (r j + 1) =
              (∏ j ∈ B, (r j + 1)) * (∏ j ∈ Finset.univ \ B, (r j + 1)) := by
            rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ B)]
          rw [h1]
          have hp1 : ∏ j ∈ B, (r j + 1) = (q + 2) ^ B.card := by
            have : ∏ j ∈ B, (r j + 1) = ∏ _j ∈ B, (q + 2) := by
              apply Finset.prod_congr rfl
              intro j hj
              have := (Finset.mem_filter.mp hj).2
              omega
            rw [this, Finset.prod_const]
          have hp2 : ∏ j ∈ Finset.univ \ B, (r j + 1) = (q + 1) ^ (c - B.card) := by
            have : ∏ j ∈ Finset.univ \ B, (r j + 1) = ∏ _j ∈ Finset.univ \ B, (q + 1) := by
              apply Finset.prod_congr rfl
              intro j hj
              have hnotB : r j ≠ q + 1 := by
                have h2 := (Finset.mem_sdiff.mp hj).2
                simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at h2
                exact h2
              rcases hrange j with h0 | h1
              · omega
              · exact False.elim (hnotB h1)
            rw [this, Finset.prod_const, Finset.card_sdiff, Finset.inter_univ,
                Finset.card_univ, Fintype.card_fin]
          rw [hp1, hp2]
        set B0 := Finset.univ.filter (fun j : Fin c => j.val < rem)
        have hB0card : B0.card = rem := by
          rw [← Finset.card_range rem]
          refine Finset.card_bij (fun (j : Fin c) _ => j.val) ?_ ?_ ?_
          · intro j hj
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
          · intro j1 _ j2 _ hEq; exact Fin.ext hEq
          · intro t ht
            have ht' : t < rem := Finset.mem_range.mp ht
            exact ⟨⟨t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'⟩, rfl⟩
        have hprod_b : bound c k = (q + 2) ^ B0.card * (q + 1) ^ (c - B0.card) := by
          unfold bound
          have h1 : ∏ j : Fin c, (1 + q + (if j.val < rem then 1 else 0)) =
              (∏ j ∈ B0, (1 + q + (if j.val < rem then 1 else 0))) *
              (∏ j ∈ Finset.univ \ B0, (1 + q + (if j.val < rem then 1 else 0))) := by
            rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ B0)]
          change ∏ j : Fin c, (1 + q + (if j.val < rem then 1 else 0)) = _
          rw [h1]
          have hp1 : ∏ j ∈ B0, (1 + q + (if j.val < rem then 1 else 0)) = (q + 2) ^ B0.card := by
            have : ∏ j ∈ B0, (1 + q + (if j.val < rem then 1 else 0)) = ∏ _j ∈ B0, (q + 2) := by
              apply Finset.prod_congr rfl
              intro j hj
              have hlt : j.val < rem := (Finset.mem_filter.mp hj).2
              simp [hlt]; omega
            rw [this, Finset.prod_const]
          have hp2 : ∏ j ∈ Finset.univ \ B0, (1 + q + (if j.val < rem then 1 else 0)) = (q + 1) ^ (c - B0.card) := by
            have : ∏ j ∈ Finset.univ \ B0, (1 + q + (if j.val < rem then 1 else 0)) = ∏ _j ∈ Finset.univ \ B0, (q + 1) := by
              apply Finset.prod_congr rfl
              intro j hj
              have hnot : ¬ j.val < rem := by
                have h2 := (Finset.mem_sdiff.mp hj).2
                simp only [B0, Finset.mem_filter, Finset.mem_univ, true_and] at h2
                exact h2
              simp [hnot]; omega
            rw [this, Finset.prod_const, Finset.card_sdiff, Finset.inter_univ,
                Finset.card_univ, Fintype.card_fin]
          rw [hp1, hp2]
        rw [hprod_r, hprod_b, hBcard, hB0card]
  intro r hsum
  exact hstrong (∑ j : Fin c, r j * r j) r hsum rfl

private lemma prod_succ_le_bound {c k : ℕ} (r : Fin c → ℕ) (hsum : (∑ j : Fin c, r j) ≤ k) :
    (∏ j : Fin c, (r j + 1)) ≤ bound c k := by
  classical
  cases c with
  | zero =>
    unfold bound
    simp
  | succ c' =>
    let j0 : Fin (c' + 1) := ⟨0, Nat.succ_pos c'⟩
    let d := k - ∑ j : Fin (c' + 1), r j
    let r' : Fin (c' + 1) → ℕ := Function.update r j0 (r j0 + d)
    have hr'_ge : ∀ j, r j ≤ r' j := by
      intro j
      by_cases h : j = j0
      · subst h; simp [r']
      · simp [r', Function.update_of_ne h]
    have hsum' : (∑ j : Fin (c' + 1), r' j) = k := by
      rw [← Finset.add_sum_erase Finset.univ r' (Finset.mem_univ j0)]
      have hrest : ∑ j ∈ Finset.univ.erase j0, r' j = ∑ j ∈ Finset.univ.erase j0, r j := by
        apply Finset.sum_congr rfl
        intro j hj
        exact Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
      have hr0 : r' j0 = r j0 + d := Function.update_self j0 (r j0 + d) r
      have hs0 := Finset.add_sum_erase Finset.univ r (Finset.mem_univ j0)
      rw [hr0, hrest]
      dsimp only [d]
      omega
    have hle : (∏ j : Fin (c' + 1), (r j + 1)) ≤ ∏ j : Fin (c' + 1), (r' j + 1) :=
      Finset.prod_le_prod' (fun j _ => Nat.add_le_add_right (hr'_ge j) 1)
    exact le_trans hle (prod_succ_le_bound_of_sum_eq (Nat.succ_pos c') r' hsum')

private lemma size_le_bound {c k : ℕ} (F : (Fin c → ℕ) → (Fin k → Bool) → Prop) (hF : good F) :
    size F ≤ bound c k := by
  classical
  obtain ⟨axis, cut, base, hrep⟩ := exists_threshold_rep F hF
  let Ij : Fin c → Finset (Fin k) := fun j => Finset.univ.filter (fun i => axis i = some j)
  let Pj : Fin c → Finset (Finset (Fin k)) :=
    fun j => (Ij j).powerset.filter (fun A => ∃ v : ℕ, A = (Ij j).filter (fun i => v < cut i))
  set Im := Finset.univ.filter (fun x : Fin k → Bool => ∃ s : Fin c → ℕ, F s x)
  let wit : (Fin k → Bool) → (Fin c → ℕ) :=
    fun x => if h : ∃ s, F s x then Classical.choose h else fun _ => 0
  have hwit : ∀ x ∈ Im, F (wit x) x := by
    intro x hx
    have hex : ∃ s, F s x := (Finset.mem_filter.mp hx).2
    dsimp only [wit]
    simp only [hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  let phi : (Fin k → Bool) → (Fin c → Finset (Fin k)) :=
    fun x j => (Ij j).filter (fun i => wit x j < cut i)
  have him_le : Im.card ≤ (Fintype.piFinset Pj).card := by
    refine Finset.card_le_card_of_injOn phi ?_ ?_
    · intro x _
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro j
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), wit x j, rfl⟩
    · intro x1 hx1 x2 hx2 hEq
      have h1 := hrep (wit x1) x1 (hwit x1 hx1)
      have h2 := hrep (wit x2) x2 (hwit x2 hx2)
      funext i
      cases hax : axis i with
      | none =>
        rw [(h1 i).1 hax, (h2 i).1 hax]
      | some j =>
        rw [(h1 i).2 j hax, (h2 i).2 j hax]
        have hjEq : phi x1 j = phi x2 j := congrFun hEq j
        have hiI : i ∈ Ij j := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hax⟩
        have hiff : wit x1 j < cut i ↔ wit x2 j < cut i := by
          have := Finset.ext_iff.mp hjEq i
          simp only [phi, Finset.mem_filter, hiI, true_and] at this
          exact this
        simp [hiff]
  have hsum_r : (∑ j : Fin c, (Ij j).card) ≤ k := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin c)) Ij := by
      intro j1 _ j2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro i h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      exact hne (Option.some.inj (e1.symm.trans e2))
    calc ∑ j : Fin c, (Ij j).card
        = (Finset.univ.biUnion Ij).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = k := by simp
  calc size F
      = Im.card := rfl
    _ ≤ (Fintype.piFinset Pj).card := him_le
    _ = ∏ j : Fin c, (Pj j).card := Fintype.card_piFinset Pj
    _ ≤ ∏ j : Fin c, ((Ij j).card + 1) :=
        Finset.prod_le_prod' (fun j _ => pattern_count_le (Ij j) cut)
    _ ≤ bound c k := prod_succ_le_bound (fun j => (Ij j).card) hsum_r

private lemma exists_good_size_eq_bound (c k : ℕ) :
    ∃ F : (Fin c → ℕ) → (Fin k → Bool) → Prop, good F ∧ size F = bound c k := by
  classical
  cases c with
  | zero =>
    refine ⟨fun _ x => x = fun _ => false, ?_, ?_⟩
    · refine ⟨fun _ _ _ h1 h2 => h1.trans h2.symm, ?_⟩
      intro _ _ _ _ _ _ hx hy hz
      subst hx hy hz
      funext i; rfl
    · unfold size bound
      have hcard : (Finset.univ.filter (fun x : Fin k → Bool => ∃ _ : Fin 0 → ℕ, x = fun _ => false)).card = 1 := by
        refine (Finset.card_eq_one.mpr ⟨fun _ => false, ?_⟩)
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨Fin.elim0, h⟩⟩
      simpa using hcard
  | succ c' =>
    set c := c' + 1
    have hc : 0 < c := Nat.succ_pos c'
    let f : (Fin c → ℕ) → (Fin k → Bool) :=
      fun s i => decide (i.val / c < s ⟨i.val % c, Nat.mod_lt _ hc⟩)
    refine ⟨fun s x => x = f s, ?_, ?_⟩
    · refine ⟨fun _ _ _ h1 h2 => h1.trans h2.symm, ?_⟩
      intro a b d x y z hx hy hz
      subst hx hy hz
      funext i
      dsimp only [f, sm, wm]
      exact (med_gt_iff (i.val / c) (a ⟨i.val % c, Nat.mod_lt _ hc⟩)
        (b ⟨i.val % c, Nat.mod_lt _ hc⟩) (d ⟨i.val % c, Nat.mod_lt _ hc⟩)).symm
    · unfold size bound
      let dj : Fin c → ℕ := fun j => k / c + (if j.val < k % c then 1 else 0)
      let box : Finset (Fin c → ℕ) := Fintype.piFinset (fun j : Fin c => Finset.range (1 + dj j))
      have hdiv_lt : ∀ i : Fin k, i.val / c < dj ⟨i.val % c, Nat.mod_lt _ hc⟩ := by
        intro i
        dsimp only [dj]
        have hi := i.isLt
        have h1 := Nat.div_add_mod i.val c
        have h2 := Nat.div_add_mod k c
        have h3 : i.val % c < c := Nat.mod_lt _ hc
        have h4 : k % c < c := Nat.mod_lt _ hc
        split_ifs with hlt
        · by_contra hge
          have : c * (k / c + 1) ≤ c * (i.val / c) := Nat.mul_le_mul_left c (by omega)
          have : c * (k / c + 1) = c * (k / c) + c := by ring
          omega
        · by_contra hge
          have h5 : k / c ≤ i.val / c := by omega
          rcases eq_or_lt_of_le h5 with heq | hgt
          · rw [heq] at h2; omega
          · have : c * (k / c + 1) ≤ c * (i.val / c) := Nat.mul_le_mul_left c (by omega)
            have : c * (k / c + 1) = c * (k / c) + c := by ring
            omega
      have hcard_eq : (Finset.univ.filter (fun x : Fin k → Bool => ∃ s : Fin c → ℕ, x = f s)).card =
          box.card := by
        symm
        refine Finset.card_bij (fun s _ => f s) ?_ ?_ ?_
        · intro s _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, rfl⟩
        · intro s1 hs1 s2 hs2 hEq
          have hb1 : ∀ j : Fin c, s1 j ≤ dj j := fun j => by
            have := Finset.mem_range.mp ((Fintype.mem_piFinset.mp hs1) j)
            omega
          have hb2 : ∀ j : Fin c, s2 j ≤ dj j := fun j => by
            have := Finset.mem_range.mp ((Fintype.mem_piFinset.mp hs2) j)
            omega
          funext j
          by_contra hne
          have hsep : ∀ u v : Fin c → ℕ, f u = f v → u j < v j → v j ≤ dj j → False := by
            intro u v huv huvj hvj
            have hidx_lt : c * u j + j.val < k := by
              have h2 := Nat.div_add_mod k c
              have hlt_dj : u j < dj j := lt_of_lt_of_le huvj hvj
              dsimp only [dj] at hlt_dj
              split_ifs at hlt_dj with hrem
              · have : u j ≤ k / c := by omega
                have : c * u j ≤ c * (k / c) := Nat.mul_le_mul_left c this
                omega
              · have : u j + 1 ≤ k / c := by omega
                have : c * (u j + 1) ≤ c * (k / c) := Nat.mul_le_mul_left c this
                have : c * (u j + 1) = c * u j + c := by ring
                have := j.isLt
                omega
            let idx : Fin k := ⟨c * u j + j.val, hidx_lt⟩
            have hmod : idx.val % c = j.val := by
              show (c * u j + j.val) % c = j.val
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
            have hdiv : idx.val / c = u j := by
              show (c * u j + j.val) / c = u j
              rw [Nat.mul_add_div hc, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
            have hfi := congrFun huv idx
            dsimp only [f] at hfi
            have hfin : (⟨idx.val % c, Nat.mod_lt _ hc⟩ : Fin c) = j := Fin.ext hmod
            rw [hdiv, hfin] at hfi
            have hL : decide (u j < u j) = false := by simp
            have hR : decide (u j < v j) = true := by simp [huvj]
            rw [hL, hR] at hfi
            exact Bool.false_ne_true hfi
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hsep s1 s2 hEq hlt (hb2 j)
          · exact hsep s2 s1 hEq.symm hgt (hb1 j)
        · intro x hx
          obtain ⟨s, rfl⟩ := (Finset.mem_filter.mp hx).2
          let s' : Fin c → ℕ := fun j => min (s j) (dj j)
          refine ⟨s', ?_, ?_⟩
          · rw [Fintype.mem_piFinset]
            intro j
            exact Finset.mem_range.mpr (by dsimp only [s']; omega)
          · funext i
            dsimp only [f, s']
            have hlt := hdiv_lt i
            have hiff : i.val / c < min (s ⟨i.val % c, Nat.mod_lt _ hc⟩) (dj ⟨i.val % c, Nat.mod_lt _ hc⟩) ↔
                i.val / c < s ⟨i.val % c, Nat.mod_lt _ hc⟩ := by omega
            simp [hiff]
      rw [hcard_eq, Fintype.card_piFinset]
      apply Finset.prod_congr rfl
      intro j _
      rw [Finset.card_range]
      dsimp only [dj]
      omega

private lemma main_core (c k : ℕ) :
    (∀ F : (Fin c → ℕ) → (Fin k → Bool) → Prop, good F →
      (∃ (axis : Fin k → Option (Fin c)) (cut : Fin k → ℕ) (base : Fin k → Bool),
        ∀ s x, F s x → ∀ i,
          (axis i = none → x i = base i) ∧
          (∀ j, axis i = some j → x i = (if s j < cut i then base i else !(base i)))) ∧
      size F ≤ bound c k) ∧
    ∃ F : (Fin c → ℕ) → (Fin k → Bool) → Prop, good F ∧ size F = bound c k :=
  ⟨fun F hF => ⟨exists_threshold_rep F hF, size_le_bound F hF⟩,
   exists_good_size_eq_bound c k⟩

lemma main_wrapped :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    ∀ c k : ℕ,
      let C := Fin c
      let I := Fin k
      let S := C → ℕ
      let W := I → Bool
      let med' := fun a b d : ℕ => max (min a b) (min (max a b) d)
      let sm' := fun (a b d : S) j => med' (a j) (b j) (d j)
      let wm' := fun (a b d : W) i => (a i && b i) || (a i && d i) || (b i && d i)
      let good' := fun (F : S → W → Prop) =>
        (∀ s x y, F s x → F s y → x = y) ∧
        ∀ a b d x y z, F a x → F b y → F d z → F (sm' a b d) (wm' x y z)
      let size' := fun (F : S → W → Prop) => (Finset.univ.filter (fun x => ∃ s, F s x)).card
      let bound' := ∏ j : C, (1 + k / c + (if j.val < k % c then 1 else 0))
      (∀ F, good' F →
        (∃ (axis : I → Option C) (cut : I → ℕ) (base : I → Bool),
          ∀ s x, F s x → ∀ i,
            (axis i = none → x i = base i) ∧
            (∀ j, axis i = some j → x i = (if s j < cut i then base i else !(base i)))) ∧
        size' F ≤ bound') ∧
      ∃ F, good' F ∧ size' F = bound' := by
  intro c k
  have hcore := main_core c k
  have hft : @Pi.instFintype (Fin k) (fun _ => Bool) (fun a b => Classical.propDecidable (a = b)) _ _ =
      @Pi.instFintype (Fin k) (fun _ => Bool) inferInstance _ _ :=
    Subsingleton.elim _ _
  dsimp only [good, size, bound, sm, wm, med] at hcore ⊢
  rw [hft]
  convert hcore <;> rfl

end PEqualNP.Outside.L_meta_61188

theorem PEqualNP.Outside.L_meta_61188 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ c k : Nat, let C := Fin c
  let I := Fin k
  let S := C → Nat
  let W := I → Bool
  let med := fun a b d : Nat => max (min a b) (min (max a b) d)
  let sm := fun (a b d : S) j => med (a j) (b j) (d j)
  let wm := fun (a b d : W) i => (a i && b i) || (a i && d i) || (b i && d i)
  let good := fun (F : S → W → Prop) =>
    (∀ s x y, F s x → F s y → x = y) ∧
    ∀ a b d x y z, F a x → F b y → F d z → F (sm a b d) (wm x y z)
  let size := fun (F : S → W → Prop) => (Finset.univ.filter (fun x => ∃ s, F s x)).card
  let bound := ∏ j : C, (1 + k / c + (if j.val < k % c then 1 else 0))
  (∀ F, good F →
    (∃ (axis : I → Option C) (cut : I → Nat) (base : I → Bool),
      ∀ s x, F s x → ∀ i,
        (axis i = none → x i = base i) ∧
        (∀ j, axis i = some j → x i = (if s j < cut i then base i else !(base i)))) ∧
    size F ≤ bound) ∧
  ∃ F, good F ∧ size F = bound) := by
  exact PEqualNP.Outside.L_meta_61188.main_wrapped
