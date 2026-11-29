import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic

namespace PEqualNP.Outside.L_pcx_663

def grid (n : ℕ) (x y : Fin n × Fin n) : Prop :=
  Nat.dist x.1.val y.1.val + Nat.dist x.2.val y.2.val = 1

def dist2 (n : ℕ) (x y : Fin n × Fin n) : Prop :=
  2 ≤ Nat.dist x.1.val y.1.val + Nat.dist x.2.val y.2.val

private lemma grid_symm {n : ℕ} {x y : Fin n × Fin n} (h : grid n x y) : grid n y x := by
  unfold grid at h ⊢
  rw [Nat.dist_comm, Nat.dist_comm y.2.val]
  exact h

private lemma grid_ne {n : ℕ} {x y : Fin n × Fin n} (h : grid n x y) : x ≠ y := by
  intro hxy
  subst hxy
  unfold grid at h
  simp [Nat.dist_self] at h

private lemma dist2_symm {n : ℕ} {x y : Fin n × Fin n} (h : dist2 n x y) : dist2 n y x := by
  unfold dist2 at h ⊢
  rw [Nat.dist_comm, Nat.dist_comm y.2.val]
  exact h

private lemma dist2_ne {n : ℕ} {x y : Fin n × Fin n} (h : dist2 n x y) : x ≠ y := by
  intro hxy
  subst hxy
  unfold dist2 at h
  simp [Nat.dist_self] at h

private lemma dist2_not_grid {n : ℕ} {x y : Fin n × Fin n} (h : dist2 n x y) : ¬ grid n x y := by
  unfold dist2 grid at *
  omega

open Classical in
noncomputable def gridEdges (n : ℕ) (A : Finset (Fin n × Fin n)) : ℕ :=
  ((A.powersetCard 2).filter (fun e => ∃ x ∈ e, ∃ y ∈ e, grid n x y)).card

private lemma nat_tri_choose (m : ℕ) : m + m.choose 2 = m * (m + 1) / 2 := by
  rw [Nat.choose_two_right]
  cases m with
  | zero => simp
  | succ k =>
    have h1 : (k + 1) * (k + 1 - 1) = (k + 1) * k := rfl
    rw [h1]
    have h2 : (k + 1) * (k + 1 + 1) = 2 * (k + 1) + (k + 1) * k := by ring
    rw [h2, Nat.mul_add_div (by omega : 0 < 2)]

private lemma gridEdges_union_dist2 {n : ℕ} (A B : Finset (Fin n × Fin n))
    (hdist : ∀ x ∈ A, ∀ y ∈ B, dist2 n x y) :
    gridEdges n (A ∪ B) = gridEdges n A + gridEdges n B := by
  classical
  unfold gridEdges
  set FA := (A.powersetCard 2).filter (fun e => ∃ x ∈ e, ∃ y ∈ e, grid n x y)
  set FB := (B.powersetCard 2).filter (fun e => ∃ x ∈ e, ∃ y ∈ e, grid n x y)
  set FAB := ((A ∪ B).powersetCard 2).filter (fun e => ∃ x ∈ e, ∃ y ∈ e, grid n x y)
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    exact dist2_ne (hdist x hxA x hxB) rfl
  have hdisjF : Disjoint FA FB := by
    rw [Finset.disjoint_left]
    intro e heA heB
    have h1 := Finset.mem_powersetCard.mp (Finset.mem_filter.mp heA).1
    have h2 := Finset.mem_powersetCard.mp (Finset.mem_filter.mp heB).1
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
    exact Finset.disjoint_left.mp hdisjAB (h1.1 hx) (h2.1 hx)
  have hEq : FAB = FA ∪ FB := by
    ext e
    simp only [FAB, FA, FB, Finset.mem_union, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hsub, hcard⟩, ⟨x, hxe, y, hye, hxy⟩⟩
      have hxy_ne : x ≠ y := grid_ne hxy
      have he_eq : e = {x, y} := by
        have hsub2 : ({x, y} : Finset (Fin n × Fin n)) ⊆ e := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hcard2 : ({x, y} : Finset (Fin n × Fin n)).card = 2 := Finset.card_pair hxy_ne
        exact (Finset.eq_of_subset_of_card_le hsub2 (by omega)).symm
      rcases Finset.mem_union.mp (hsub hxe) with hxA | hxB
      · rcases Finset.mem_union.mp (hsub hye) with hyA | hyB
        · left
          refine ⟨⟨?_, hcard⟩, x, hxe, y, hye, hxy⟩
          rw [he_eq]
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        · exact False.elim (dist2_not_grid (hdist x hxA y hyB) hxy)
      · rcases Finset.mem_union.mp (hsub hye) with hyA | hyB
        · exact False.elim (dist2_not_grid (dist2_symm (hdist y hyA x hxB)) hxy)
        · right
          refine ⟨⟨?_, hcard⟩, x, hxe, y, hye, hxy⟩
          rw [he_eq]
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
    · rintro (⟨⟨hsub, hcard⟩, hgrid⟩ | ⟨⟨hsub, hcard⟩, hgrid⟩)
      · exact ⟨⟨hsub.trans Finset.subset_union_left, hcard⟩, hgrid⟩
      · exact ⟨⟨hsub.trans Finset.subset_union_right, hcard⟩, hgrid⟩
  rw [hEq, Finset.card_union_of_disjoint hdisjF]

private lemma gridEdges_empty (n : ℕ) : gridEdges n ∅ = 0 := by
  classical
  unfold gridEdges
  simp

private lemma gridEdges_singleton {n : ℕ} (x : Fin n × Fin n) : gridEdges n {x} = 0 := by
  classical
  unfold gridEdges
  have h : ({x} : Finset (Fin n × Fin n)).powersetCard 2 = ∅ := by
    rw [Finset.powersetCard_eq_empty]
    simp
  rw [h]
  simp

private lemma gridEdges_pair_of_grid {n : ℕ} {x y : Fin n × Fin n} (h : grid n x y) :
    gridEdges n {x, y} = 1 := by
  classical
  unfold gridEdges
  have hne : x ≠ y := grid_ne h
  have hpc : ({x, y} : Finset (Fin n × Fin n)).powersetCard 2 = {{x, y}} := by
    ext e
    simp only [Finset.mem_powersetCard, Finset.mem_singleton]
    constructor
    · rintro ⟨hsub, hcard⟩
      exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne]; omega)
    · rintro rfl
      exact ⟨Finset.Subset.refl _, Finset.card_pair hne⟩
  have hmem : ∃ u ∈ ({x, y} : Finset (Fin n × Fin n)), ∃ v ∈ ({x, y} : Finset (Fin n × Fin n)), grid n u v :=
    ⟨x, Finset.mem_insert_self _ _, y, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), h⟩
  rw [hpc, Finset.filter_true_of_mem (by intro e he; rw [Finset.mem_singleton.mp he]; exact hmem),
      Finset.card_singleton]

private lemma exists_adj_switch {n : ℕ} (P : Fin n → Prop)
    (hP : ∃ i : Fin n, P i) (hQ : ∃ j : Fin n, ¬ P j) :
    ∃ u v : Fin n, Nat.dist u.val v.val = 1 ∧ P u ∧ ¬ P v := by
  classical
  obtain ⟨i, hi⟩ := hP
  obtain ⟨j, hj⟩ := hQ
  have hmain : ∀ d : ℕ, ∀ a b : Fin n, Nat.dist a.val b.val = d → P a → ¬ P b →
      ∃ u v : Fin n, Nat.dist u.val v.val = 1 ∧ P u ∧ ¬ P v := by
    intro d
    induction d with
    | zero =>
      intro a b hdist ha hb
      have hab : a.val = b.val := by unfold Nat.dist at hdist; omega
      exact False.elim (hb (Fin.ext hab ▸ ha))
    | succ d ih =>
      intro a b hdist ha hb
      by_cases hd : d = 0
      · subst hd
        exact ⟨a, b, hdist, ha, hb⟩
      · by_cases hab : a.val < b.val
        · have hlt : a.val + 1 < n := by omega
          let m : Fin n := ⟨a.val + 1, hlt⟩
          have hmval : m.val = a.val + 1 := rfl
          by_cases hm : P m
          · refine ih m b ?_ hm hb
            have h1 : Nat.dist a.val b.val = b.val - a.val := Nat.dist_eq_sub_of_le (le_of_lt hab)
            have h2 : Nat.dist m.val b.val = b.val - (a.val + 1) := by
              rw [hmval]; exact Nat.dist_eq_sub_of_le (by omega)
            omega
          · refine ⟨a, m, ?_, ha, hm⟩
            rw [Nat.dist_eq_sub_of_le (by omega : a.val ≤ m.val), hmval]
            omega
        · have hba : b.val < a.val := by
            have : a.val ≠ b.val := by intro h; exact hb (Fin.ext h ▸ ha)
            omega
          have hlt : b.val + 1 < n := by omega
          let m : Fin n := ⟨b.val + 1, hlt⟩
          have hmval : m.val = b.val + 1 := rfl
          by_cases hm : P m
          · refine ⟨m, b, ?_, hm, hb⟩
            rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (by omega : b.val ≤ m.val), hmval]
            omega
          · refine ih a m ?_ ha hm
            have h1 : Nat.dist a.val b.val = a.val - b.val := by
              rw [Nat.dist_comm]; exact Nat.dist_eq_sub_of_le (le_of_lt hba)
            have h2 : Nat.dist a.val m.val = a.val - (b.val + 1) := by
              rw [Nat.dist_comm, hmval]; exact Nat.dist_eq_sub_of_le (by omega)
            omega
  exact hmain (Nat.dist i.val j.val) i j rfl hi hj

private lemma exists_pairs_and_box {n : ℕ} (hn : 96 ≤ n) (S : Finset (Fin n × Fin n))
    (hSlo : n * n ≤ 3 * S.card) (hShi : 3 * S.card ≤ 2 * n * n) :
    let k := n / 12
    let Q := 4 * (n / 16 + 1)
    ∃ (a b : Fin k → Fin n × Fin n) (ox oy : ℕ),
      ox + Q ≤ n ∧ oy + Q ≤ n ∧
      (∀ i : Fin k, a i ∈ S ∧ b i ∉ S ∧ grid n (a i) (b i)) ∧
      (∀ i j : Fin k, i ≠ j →
        dist2 n (a i) (a j) ∧ dist2 n (a i) (b j) ∧
        dist2 n (b i) (a j) ∧ dist2 n (b i) (b j)) ∧
      (∀ i : Fin k, ∀ p : Fin n × Fin n,
        ox ≤ p.1.val → p.1.val < ox + Q → oy ≤ p.2.val → p.2.val < oy + Q →
        dist2 n (a i) p ∧ dist2 n (b i) p) := by
  classical
  intro k Q
  set H := n / 2
  have hQ_le_H : Q ≤ H - 1 := by dsimp only [Q, H]; omega
  have hH_add_Q : H + Q ≤ n := by dsimp only [Q, H]; omega
  have hQ_le_n : Q ≤ n := by dsimp only [Q]; omega
  set rowMixed : Finset (Fin n) :=
    Finset.univ.filter (fun y => (∃ x : Fin n, (x, y) ∈ S) ∧ (∃ x : Fin n, (x, y) ∉ S))
  set rowAllS : Finset (Fin n) :=
    Finset.univ.filter (fun y => ∀ x : Fin n, (x, y) ∈ S)
  set rowAllT : Finset (Fin n) :=
    Finset.univ.filter (fun y => ∀ x : Fin n, (x, y) ∉ S)
  by_cases hM : n ≤ 3 * rowMixed.card
  ·
    have h4k : 4 * k ≤ rowMixed.card := by dsimp only [k]; omega
    set Mbot := rowMixed.filter (fun y : Fin n => y.val < H - 1)
    set Mtop := rowMixed.filter (fun y : Fin n => H + 1 ≤ y.val)
    have hsplit : rowMixed.card ≤ Mbot.card + Mtop.card + 2 := by
      set Mmid := rowMixed.filter (fun y : Fin n => H - 1 ≤ y.val ∧ y.val < H + 1)
      have hmid_le : Mmid.card ≤ 2 := by
        have hsub : Mmid ⊆ ({⟨H - 1, by omega⟩, ⟨H, by omega⟩} : Finset (Fin n)) := by
          intro y hy
          have h := (Finset.mem_filter.mp hy).2
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_cases h1 : y.val = H - 1
          · left; exact Fin.ext h1
          · right; exact Fin.ext (show y.val = H by omega)
        calc Mmid.card ≤ ({⟨H - 1, by omega⟩, ⟨H, by omega⟩} : Finset (Fin n)).card := Finset.card_le_card hsub
          _ ≤ 2 := Finset.card_le_two
      have hcov : rowMixed ⊆ Mbot ∪ Mtop ∪ Mmid := by
        intro y hy
        simp only [Mbot, Mtop, Mmid, Finset.mem_union, Finset.mem_filter]
        by_cases h1 : y.val < H - 1
        · left; left; exact ⟨hy, h1⟩
        · by_cases h2 : H + 1 ≤ y.val
          · left; right; exact ⟨hy, h2⟩
          · right; exact ⟨hy, by omega, by omega⟩
      calc rowMixed.card ≤ (Mbot ∪ Mtop ∪ Mmid).card := Finset.card_le_card hcov
        _ ≤ (Mbot ∪ Mtop).card + Mmid.card := Finset.card_union_le _ _
        _ ≤ Mbot.card + Mtop.card + Mmid.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ Mbot.card + Mtop.card + 2 := Nat.add_le_add_left hmid_le _

    have pick_same_parity : ∀ (A : Finset (Fin n)), 2 * k - 1 ≤ A.card →
        ∃ (ys : Fin k → Fin n), (∀ i, ys i ∈ A) ∧
          (∀ i j, i ≠ j → 2 ≤ Nat.dist (ys i).val (ys j).val) := by
      intro A hA
      set A0 := A.filter (fun y : Fin n => y.val % 2 = 0)
      set A1 := A.filter (fun y : Fin n => y.val % 2 = 1)
      have hcov : A ⊆ A0 ∪ A1 := by
        intro y hy
        simp only [A0, A1, Finset.mem_union, Finset.mem_filter]
        rcases Nat.mod_two_eq_zero_or_one y.val with h0 | h1
        · left; exact ⟨hy, h0⟩
        · right; exact ⟨hy, h1⟩
      have hsum : A.card ≤ A0.card + A1.card :=
        le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
      have hex : ∃ (B : Finset (Fin n)), B ⊆ A ∧ k ≤ B.card ∧
          ∀ u ∈ B, ∀ v ∈ B, u ≠ v → 2 ≤ Nat.dist u.val v.val := by
        by_cases h0 : k ≤ A0.card
        · refine ⟨A0, Finset.filter_subset _ _, h0, ?_⟩
          intro u hu v hv huv
          have hu0 := (Finset.mem_filter.mp hu).2
          have hv0 := (Finset.mem_filter.mp hv).2
          have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [Nat.dist_eq_sub_of_le (le_of_lt hlt)]; omega
          · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (le_of_lt hgt)]; omega
        · refine ⟨A1, Finset.filter_subset _ _, by omega, ?_⟩
          intro u hu v hv huv
          have hu1 := (Finset.mem_filter.mp hu).2
          have hv1 := (Finset.mem_filter.mp hv).2
          have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [Nat.dist_eq_sub_of_le (le_of_lt hlt)]; omega
          · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (le_of_lt hgt)]; omega
      obtain ⟨B, hBA, hBk, hBsep⟩ := hex
      obtain ⟨B', hB'B, hB'card⟩ := Finset.exists_subset_card_eq hBk
      let e : Fin k ≃ B' := (Fintype.equivOfCardEq (by simp [hB'card])).symm
      refine ⟨fun i => (e i).val, fun i => hBA (hB'B (e i).property), ?_⟩
      intro i j hij
      have hne : (e i).val ≠ (e j).val := fun h => hij (e.injective (Subtype.ext h))
      exact hBsep _ (hB'B (e i).property) _ (hB'B (e j).property) hne
    by_cases hbot : 2 * k - 1 ≤ Mbot.card
    · obtain ⟨ys, hys_mem, hys_sep⟩ := pick_same_parity Mbot hbot
      have hpair : ∀ i : Fin k, ∃ u v : Fin n, Nat.dist u.val v.val = 1 ∧ (u, ys i) ∈ S ∧ (v, ys i) ∉ S := by
        intro i
        have hm := (Finset.mem_filter.mp (Finset.mem_filter.mp (hys_mem i)).1).2
        exact exists_adj_switch (fun x : Fin n => (x, ys i) ∈ S) hm.1 hm.2
      choose u v huv huS hvT using hpair
      refine ⟨fun i => (u i, ys i), fun i => (v i, ys i), 0, H, by omega, hH_add_Q, ?_, ?_, ?_⟩
      · intro i
        refine ⟨huS i, hvT i, ?_⟩
        unfold grid
        simp [huv i, Nat.dist_self]
      · intro i j hij
        have hsep := hys_sep i j hij
        refine ⟨?_, ?_, ?_, ?_⟩ <;> (unfold dist2; dsimp only; omega)
      · intro i p _ _ hpoy _
        have hyi : (ys i).val < H - 1 := (Finset.mem_filter.mp (hys_mem i)).2
        have hdy : 2 ≤ Nat.dist (ys i).val p.2.val := by
          rw [Nat.dist_eq_sub_of_le (by omega : (ys i).val ≤ p.2.val)]; omega
        refine ⟨?_, ?_⟩ <;> (unfold dist2; dsimp only; omega)
    · have htop : 2 * k - 1 ≤ Mtop.card := by omega
      obtain ⟨ys, hys_mem, hys_sep⟩ := pick_same_parity Mtop htop
      have hpair : ∀ i : Fin k, ∃ u v : Fin n, Nat.dist u.val v.val = 1 ∧ (u, ys i) ∈ S ∧ (v, ys i) ∉ S := by
        intro i
        have hm := (Finset.mem_filter.mp (Finset.mem_filter.mp (hys_mem i)).1).2
        exact exists_adj_switch (fun x : Fin n => (x, ys i) ∈ S) hm.1 hm.2
      choose u v huv huS hvT using hpair
      refine ⟨fun i => (u i, ys i), fun i => (v i, ys i), 0, 0, by omega, by omega, ?_, ?_, ?_⟩
      · intro i
        refine ⟨huS i, hvT i, ?_⟩
        unfold grid
        simp [huv i, Nat.dist_self]
      · intro i j hij
        have hsep := hys_sep i j hij
        refine ⟨?_, ?_, ?_, ?_⟩ <;> (unfold dist2; dsimp only; omega)
      · intro i p _ _ _ hpoy
        have hyi : H + 1 ≤ (ys i).val := (Finset.mem_filter.mp (hys_mem i)).2
        have hdy : 2 ≤ Nat.dist (ys i).val p.2.val := by
          rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (by omega : p.2.val ≤ (ys i).val)]; omega
        refine ⟨?_, ?_⟩ <;> (unfold dist2; dsimp only; omega)
  ·
    have hMlt : 3 * rowMixed.card < n := Nat.lt_of_not_ge hM
    have hS_le : S.card ≤ (rowAllS.card + rowMixed.card) * n := by
      have hsub : S ⊆ (Finset.univ : Finset (Fin n)) ×ˢ (rowAllS ∪ rowMixed) := by
        intro p hp
        simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_union,
          rowAllS, rowMixed, Finset.mem_filter]
        by_cases hall : ∀ x : Fin n, (x, p.2) ∈ S
        · left; exact hall
        · right
          push Not at hall
          exact ⟨⟨p.1, hp⟩, hall⟩
      calc S.card ≤ ((Finset.univ : Finset (Fin n)) ×ˢ (rowAllS ∪ rowMixed)).card :=
            Finset.card_le_card hsub
        _ = n * (rowAllS ∪ rowMixed).card := by
            rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
        _ = (rowAllS ∪ rowMixed).card * n := Nat.mul_comm _ _
        _ ≤ (rowAllS.card + rowMixed.card) * n := Nat.mul_le_mul_right n (Finset.card_union_le _ _)
    have hT_le : (Finset.univ \ S).card ≤ (rowAllT.card + rowMixed.card) * n := by
      have hsub : (Finset.univ \ S) ⊆ (Finset.univ : Finset (Fin n)) ×ˢ (rowAllT ∪ rowMixed) := by
        intro p hp
        have hpT : p ∉ S := (Finset.mem_sdiff.mp hp).2
        simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_union,
          rowAllT, rowMixed, Finset.mem_filter]
        by_cases hall : ∀ x : Fin n, (x, p.2) ∉ S
        · left; exact hall
        · right
          push Not at hall
          exact ⟨hall, ⟨p.1, hpT⟩⟩
      calc (Finset.univ \ S).card ≤ ((Finset.univ : Finset (Fin n)) ×ˢ (rowAllT ∪ rowMixed)).card :=
            Finset.card_le_card hsub
        _ = n * (rowAllT ∪ rowMixed).card := by
            rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
        _ = (rowAllT ∪ rowMixed).card * n := Nat.mul_comm _ _
        _ ≤ (rowAllT.card + rowMixed.card) * n := Nat.mul_le_mul_right n (Finset.card_union_le _ _)
    have hTcard : (Finset.univ \ S).card = n * n - S.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    have hposS : 0 < rowAllS.card := by
      by_contra h0
      have h0' : rowAllS.card = 0 := by omega
      rw [h0', zero_add] at hS_le
      have h1 : n * n ≤ 3 * (rowMixed.card * n) := le_trans hSlo (Nat.mul_le_mul_left 3 hS_le)
      have h2 : n * n ≤ (3 * rowMixed.card) * n := by linarith
      have h3 : n ≤ 3 * rowMixed.card := Nat.le_of_mul_le_mul_right h2 (by omega)
      omega
    have hposT : 0 < rowAllT.card := by
      by_contra h0
      have h0' : rowAllT.card = 0 := by omega
      rw [h0', zero_add, hTcard] at hT_le
      have hShi' : 3 * S.card ≤ 2 * (n * n) := by linarith
      have hTlo : n * n ≤ 3 * (n * n - S.card) := by omega
      have h1 : n * n ≤ 3 * (rowMixed.card * n) := le_trans hTlo (Nat.mul_le_mul_left 3 hT_le)
      have h2 : n * n ≤ (3 * rowMixed.card) * n := by linarith
      have h3 : n ≤ 3 * rowMixed.card := Nat.le_of_mul_le_mul_right h2 (by omega)
      omega
    obtain ⟨yS, hyS⟩ := Finset.card_pos.mp hposS
    obtain ⟨yT, hyT⟩ := Finset.card_pos.mp hposT
    have hyS_all : ∀ x : Fin n, (x, yS) ∈ S := (Finset.mem_filter.mp hyS).2
    have hyT_all : ∀ x : Fin n, (x, yT) ∉ S := (Finset.mem_filter.mp hyT).2
    let xs : Fin k → Fin n := fun i => ⟨2 * i.val, by have := i.isLt; dsimp only [k] at *; omega⟩
    have hpair : ∀ i : Fin k, ∃ u v : Fin n, Nat.dist u.val v.val = 1 ∧ (xs i, u) ∈ S ∧ (xs i, v) ∉ S := by
      intro i
      exact exists_adj_switch (fun y : Fin n => (xs i, y) ∈ S) ⟨yS, hyS_all (xs i)⟩ ⟨yT, hyT_all (xs i)⟩
    choose u v huv huS hvT using hpair
    refine ⟨fun i => (xs i, u i), fun i => (xs i, v i), H, 0, hH_add_Q, by omega, ?_, ?_, ?_⟩
    · intro i
      refine ⟨huS i, hvT i, ?_⟩
      unfold grid
      simp [huv i, Nat.dist_self]
    · intro i j hij
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hdx : 2 ≤ Nat.dist (xs i).val (xs j).val := by
        dsimp only [xs]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [Nat.dist_eq_sub_of_le (by omega : 2 * i.val ≤ 2 * j.val)]; omega
        · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (by omega : 2 * j.val ≤ 2 * i.val)]; omega
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (unfold dist2; dsimp only; omega)
    · intro i p hpox _ _ _
      have hxi : (xs i).val + 2 ≤ H := by
        have := i.isLt; dsimp only [xs, k, H] at *; omega
      have hdx : 2 ≤ Nat.dist (xs i).val p.1.val := by
        rw [Nat.dist_eq_sub_of_le (by omega : (xs i).val ≤ p.1.val)]; omega
      refine ⟨?_, ?_⟩ <;> (unfold dist2; dsimp only; omega)

private def gadB : Finset (Fin 3 × Fin 3) := Finset.univ
private def gadSq : Finset (Fin 3 × Fin 3) := {(0, 0), (0, 1), (1, 0), (1, 1)}
private def gadP4 : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 0), (2, 0), (2, 1)}
private def gadP3 : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 0), (2, 0)}
private def gadP2 : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 0)}
private def gadI : Finset (Fin 3 × Fin 3) := {(0, 0)}

private def gadEdges3 (G : Finset (Fin 3 × Fin 3)) : ℕ :=
  ((G.powersetCard 2).filter (fun e => ∃ x ∈ e, ∃ y ∈ e, Nat.dist x.1.val y.1.val + Nat.dist x.2.val y.2.val = 1)).card

private lemma gadB_counts : gadB.card = 9 ∧ gadEdges3 gadB = 12 := by decide
private lemma gadSq_counts : gadSq.card = 4 ∧ gadEdges3 gadSq = 4 := by decide
private lemma gadP4_counts : gadP4.card = 4 ∧ gadEdges3 gadP4 = 3 := by decide
private lemma gadP3_counts : gadP3.card = 3 ∧ gadEdges3 gadP3 = 2 := by decide
private lemma gadP2_counts : gadP2.card = 2 ∧ gadEdges3 gadP2 = 1 := by decide
private lemma gadI_counts : gadI.card = 1 ∧ gadEdges3 gadI = 0 := by decide

private def embedGad {n : ℕ} (bx by_ : ℕ) (hbx : bx + 3 ≤ n) (hby : by_ + 3 ≤ n)
    (G : Finset (Fin 3 × Fin 3)) : Finset (Fin n × Fin n) :=
  G.image (fun p => (⟨bx + p.1.val, by have := p.1.isLt; omega⟩, ⟨by_ + p.2.val, by have := p.2.isLt; omega⟩))

private lemma embedGad_card {n : ℕ} (bx by_ : ℕ) (hbx : bx + 3 ≤ n) (hby : by_ + 3 ≤ n)
    (G : Finset (Fin 3 × Fin 3)) :
    (embedGad bx by_ hbx hby G).card = G.card := by
  unfold embedGad
  apply Finset.card_image_of_injective
  intro p q hpq
  simp only [Prod.mk.injEq, Fin.ext_iff] at hpq
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private lemma embedGad_gridEdges {n : ℕ} (bx by_ : ℕ) (hbx : bx + 3 ≤ n) (hby : by_ + 3 ≤ n)
    (G : Finset (Fin 3 × Fin 3)) :
    gridEdges n (embedGad bx by_ hbx hby G) = gadEdges3 G := by
  classical
  let f : Fin 3 × Fin 3 → Fin n × Fin n :=
    fun p => (⟨bx + p.1.val, by have := p.1.isLt; omega⟩, ⟨by_ + p.2.val, by have := p.2.isLt; omega⟩)
  have hf_inj : Function.Injective f := by
    intro p q hpq
    simp only [f, Prod.mk.injEq, Fin.ext_iff] at hpq
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hf_dist : ∀ p q : Fin 3 × Fin 3,
      Nat.dist (f p).1.val (f q).1.val + Nat.dist (f p).2.val (f q).2.val =
      Nat.dist p.1.val q.1.val + Nat.dist p.2.val q.2.val := by
    intro p q
    unfold Nat.dist; dsimp only [f]; omega
  unfold gridEdges gadEdges3 embedGad
  refine Finset.card_bij (fun e _ => e.preimage f (hf_inj.injOn)) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at he ⊢
    rcases he with ⟨⟨hsub, hcard⟩, ⟨x, hxe, y, hye, hxy⟩⟩
    have hpre_img : (e.preimage f (hf_inj.injOn)).image f = e := by
      ext z
      simp only [Finset.mem_image, Finset.mem_preimage]
      constructor
      · rintro ⟨w, hwe, rfl⟩; exact hwe
      · intro hze
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp (hsub hze)
        exact ⟨w, hze, rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro p hp
      have hfp : f p ∈ G.image f := hsub (Finset.mem_preimage.mp hp)
      obtain ⟨q, hqG, hfq⟩ := Finset.mem_image.mp hfp
      exact hf_inj hfq ▸ hqG
    · have h1 := Finset.card_image_of_injective (e.preimage f (hf_inj.injOn)) hf_inj
      rw [hpre_img] at h1
      omega
    · obtain ⟨px, _, rfl⟩ := Finset.mem_image.mp (hsub hxe)
      obtain ⟨py, _, rfl⟩ := Finset.mem_image.mp (hsub hye)
      refine ⟨px, Finset.mem_preimage.mpr hxe, py, Finset.mem_preimage.mpr hye, ?_⟩
      unfold grid at hxy
      rw [hf_dist] at hxy
      exact hxy
  · intro e1 he1 e2 he2 hEq
    have hsub1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he1).1).1
    have hsub2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he2).1).1
    have h1 : (e1.preimage f (hf_inj.injOn)).image f = e1 := by
      ext z; simp only [Finset.mem_image, Finset.mem_preimage]
      constructor
      · rintro ⟨w, hw, rfl⟩; exact hw
      · intro hz; obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp (hsub1 hz); exact ⟨w, hz, rfl⟩
    have h2 : (e2.preimage f (hf_inj.injOn)).image f = e2 := by
      ext z; simp only [Finset.mem_image, Finset.mem_preimage]
      constructor
      · rintro ⟨w, hw, rfl⟩; exact hw
      · intro hz; obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp (hsub2 hz); exact ⟨w, hz, rfl⟩
    rw [← h1, ← h2, hEq]
  · intro e' he'
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at he'
    rcases he' with ⟨⟨hsub', hcard'⟩, ⟨px, hpx, py, hpy, hpxy⟩⟩
    refine ⟨e'.image f, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.image_subset_image hsub', ?_⟩, f px, Finset.mem_image_of_mem f hpx,
        f py, Finset.mem_image_of_mem f hpy, ?_⟩
      · rw [Finset.card_image_of_injective _ hf_inj, hcard']
      · unfold grid; rw [hf_dist]; exact hpxy
    · ext p
      simp only [Finset.mem_preimage, Finset.mem_image]
      constructor
      · rintro ⟨q, hq, hfq⟩; exact hf_inj hfq ▸ hq
      · intro hp; exact ⟨p, hp, rfl⟩

private lemma exists_far_corner_set {n s v r h ox oy : ℕ}
    (hs : 32 ≤ s) (hsn : s ≤ (n / 16) ^ 2)
    (hv : v = s ∨ v = s + 1) (hr : r ≤ s / 16) (hh : h ≤ s)
    (hox : ox + 4 * (n / 16 + 1) ≤ n) (hoy : oy + 4 * (n / 16 + 1) ≤ n) :
    ∃ F : Finset (Fin n × Fin n),
      F.card = v - 2 * r ∧
      gridEdges n F = h ∧
      ∀ p ∈ F, ox ≤ p.1.val ∧ p.1.val < ox + 4 * (n / 16 + 1) ∧
               oy ≤ p.2.val ∧ p.2.val < oy + 4 * (n / 16 + 1) := by
  classical
  set C := n / 16 + 1
  set N := v - 2 * r
  set a := h / 12
  set rem := h % 12
  set c := rem / 4
  set d := rem % 4
  set used := 9 * a + 4 * c + (if d = 0 then 0 else d + 1)
  have hused_le : used ≤ N := by
    have h4u : 4 * used ≤ 3 * h + 15 := by
      dsimp only [used, a, c, d, rem]
      split_ifs <;> omega
    have h4N : 3 * s + 16 ≤ 4 * N := by
      dsimp only [N]
      rcases hv with rfl | rfl <;> omega
    omega
  set u := N - used

  let dList : List (Finset (Fin 3 × Fin 3)) :=
    if d = 1 then [gadP2] else if d = 2 then [gadP3] else if d = 3 then [gadP4] else []
  let gList : List (Finset (Fin 3 × Fin 3)) :=
    List.replicate a gadB ++ List.replicate c gadSq ++ dList ++ List.replicate u gadI
  have hlen_le : gList.length ≤ C * C := by
    have hd4 : d < 4 := Nat.mod_lt _ (by omega)
    have hdl : dList.length = if d = 0 then 0 else 1 := by
      dsimp only [dList]
      split_ifs <;> (try simp) <;> omega
    have hgl : gList.length = a + c + (if d = 0 then 0 else 1) + u := by
      dsimp only [gList]
      simp [hdl]
      omega
    have hleN : gList.length ≤ N := by
      rw [hgl]; dsimp only [u, used]; split_ifs <;> omega
    have hN_le : N ≤ s + 1 := by dsimp only [N]; rcases hv with rfl | rfl <;> omega
    have hm6 : 6 ≤ n / 16 := by
      by_contra hlt
      have h5 : n / 16 ≤ 5 := by omega
      have hsq : (n / 16) ^ 2 ≤ 5 * 5 := by rw [sq]; exact Nat.mul_le_mul h5 h5
      omega
    have hCC : s + 1 ≤ C * C := by
      dsimp only [C]
      have hsq : (n / 16) ^ 2 = (n / 16) * (n / 16) := sq (n / 16)
      nlinarith
    omega
  have hsum_card : (gList.map Finset.card).sum = N := by
    have hdc : (dList.map Finset.card).sum = if d = 0 then 0 else d + 1 := by
      dsimp only [dList, d, rem]
      have : h % 12 % 4 < 4 := Nat.mod_lt _ (by omega)
      split_ifs <;> simp [gadP2_counts.1, gadP3_counts.1, gadP4_counts.1] <;> omega
    dsimp only [gList]
    simp [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
      gadB_counts.1, gadSq_counts.1, gadI_counts.1, hdc]
    dsimp only [u, used]
    omega
  have hsum_edges : (gList.map gadEdges3).sum = h := by
    have hde : (dList.map gadEdges3).sum = d := by
      dsimp only [dList, d, rem]
      have : h % 12 % 4 < 4 := Nat.mod_lt _ (by omega)
      split_ifs <;> simp [gadP2_counts.2, gadP3_counts.2, gadP4_counts.2] <;> omega
    dsimp only [gList]
    simp [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
      gadB_counts.2, gadSq_counts.2, gadI_counts.2, hde]
    dsimp only [a, c, d, rem]
    omega

  have hCpos : 0 < C := by dsimp only [C]; omega
  let cellBx : ℕ → ℕ := fun t => ox + 4 * (t / C)
  let cellBy : ℕ → ℕ := fun t => oy + 4 * (t % C)
  have hcell_bound : ∀ t < C * C,
      cellBx t + 3 ≤ n ∧ cellBy t + 3 ≤ n ∧
      cellBx t + 3 ≤ ox + 4 * C ∧ cellBy t + 3 ≤ oy + 4 * C := by
    intro t ht
    have hq : t / C < C := Nat.div_lt_of_lt_mul ht
    have hr' : t % C < C := Nat.mod_lt t hCpos
    dsimp only [cellBx, cellBy]
    refine ⟨by omega, by omega, by omega, by omega⟩
  let place : (t : ℕ) → t < C * C → Finset (Fin 3 × Fin 3) → Finset (Fin n × Fin n) :=
    fun t ht G => embedGad (cellBx t) (cellBy t) (hcell_bound t ht).1 (hcell_bound t ht).2.1 G
  have hplace_box : ∀ (t : ℕ) (ht : t < C * C) (G : Finset (Fin 3 × Fin 3)) (p : Fin n × Fin n),
      p ∈ place t ht G →
      cellBx t ≤ p.1.val ∧ p.1.val < cellBx t + 3 ∧
      cellBy t ≤ p.2.val ∧ p.2.val < cellBy t + 3 := by
    intro t ht G p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    have hq1 := q.1.isLt; have hq2 := q.2.isLt
    dsimp only
    exact ⟨by omega, by omega, by omega, by omega⟩
  have hplace_dist2 : ∀ (t1 t2 : ℕ) (ht1 : t1 < C * C) (ht2 : t2 < C * C)
      (G1 G2 : Finset (Fin 3 × Fin 3)), t1 ≠ t2 →
      ∀ p ∈ place t1 ht1 G1, ∀ q ∈ place t2 ht2 G2, dist2 n p q := by
    intro t1 t2 ht1 ht2 G1 G2 hne p hp q hq
    have hpB := hplace_box t1 ht1 G1 p hp
    have hqB := hplace_box t2 ht2 G2 q hq
    by_cases hdiv : t1 / C = t2 / C
    · have hmod : t1 % C ≠ t2 % C := by
        intro hm
        apply hne
        have h1 := Nat.div_add_mod t1 C
        have h2 := Nat.div_add_mod t2 C
        rw [hdiv, hm] at h1
        omega
      have hdy : 2 ≤ Nat.dist p.2.val q.2.val := by
        dsimp only [cellBy] at hpB hqB
        rcases lt_or_gt_of_ne hmod with hlt | hgt
        · rw [Nat.dist_eq_sub_of_le (by omega : p.2.val ≤ q.2.val)]; omega
        · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (by omega : q.2.val ≤ p.2.val)]; omega
      unfold dist2; omega
    · have hdx : 2 ≤ Nat.dist p.1.val q.1.val := by
        dsimp only [cellBx] at hpB hqB
        rcases lt_or_gt_of_ne hdiv with hlt | hgt
        · rw [Nat.dist_eq_sub_of_le (by omega : p.1.val ≤ q.1.val)]; omega
        · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (by omega : q.1.val ≤ p.1.val)]; omega
      unfold dist2; omega

  have build_aux : ∀ (L : List (Finset (Fin 3 × Fin 3))) (start : ℕ),
      start + L.length ≤ C * C →
      ∃ F : Finset (Fin n × Fin n),
        F.card = (L.map Finset.card).sum ∧
        gridEdges n F = (L.map gadEdges3).sum ∧
        (∀ p ∈ F, ∃ t, start ≤ t ∧ t < start + L.length ∧
          ∃ (ht : t < C * C) (G : Finset (Fin 3 × Fin 3)), p ∈ place t ht G) := by
    intro L
    induction L with
    | nil =>
      intro start _
      refine ⟨∅, by simp, gridEdges_empty n, ?_⟩
      intro p hp; simp at hp
    | cons G rest ih =>
      intro start hlen
      have hst : start < C * C := by simp at hlen; omega
      have hrest : (start + 1) + rest.length ≤ C * C := by simp at hlen; omega
      obtain ⟨Frest, hFc, hFe, hFmem⟩ := ih (start + 1) hrest
      let F0 := place start hst G
      have hdist : ∀ p ∈ F0, ∀ q ∈ Frest, dist2 n p q := by
        intro p hp q hq
        obtain ⟨t, hts, _, htC, Gt, hqt⟩ := hFmem q hq
        exact hplace_dist2 start t hst htC G Gt (by omega) p hp q hqt
      have hdisj : Disjoint F0 Frest := by
        rw [Finset.disjoint_left]
        intro p hp0 hpr
        exact dist2_ne (hdist p hp0 p hpr) rfl
      refine ⟨F0 ∪ Frest, ?_, ?_, ?_⟩
      · rw [Finset.card_union_of_disjoint hdisj, embedGad_card, hFc]
        simp
      · rw [gridEdges_union_dist2 F0 Frest hdist, embedGad_gridEdges, hFe]
        simp
      · intro p hp
        rcases Finset.mem_union.mp hp with hp0 | hpr
        · exact ⟨start, le_rfl, by simp, hst, G, hp0⟩
        · obtain ⟨t, hts, hte, htC, Gt, hpt⟩ := hFmem p hpr
          exact ⟨t, by omega, by simp at hte ⊢; omega, htC, Gt, hpt⟩
  obtain ⟨F, hFc, hFe, hFmem⟩ := build_aux gList 0 (by simpa using hlen_le)
  refine ⟨F, by rw [hFc, hsum_card], by rw [hFe, hsum_edges], ?_⟩
  intro p hp
  obtain ⟨t, _, _, htC, Gt, hpt⟩ := hFmem p hp
  have hb := hplace_box t htC Gt p hpt
  have hcb := hcell_bound t htC
  dsimp only [cellBx, cellBy] at hb hcb
  exact ⟨by omega, by omega, by omega, by omega⟩

private lemma union_pairs_card_and_edges {n k : ℕ}
    (a b : Fin k → Fin n × Fin n) (F : Finset (Fin n × Fin n))
    (hgrid : ∀ i : Fin k, grid n (a i) (b i))
    (hsep : ∀ i j : Fin k, i ≠ j →
      dist2 n (a i) (a j) ∧ dist2 n (a i) (b j) ∧
      dist2 n (b i) (a j) ∧ dist2 n (b i) (b j))
    (hFsep : ∀ i : Fin k, ∀ p ∈ F, dist2 n (a i) p ∧ dist2 n (b i) p)
    (U W : Finset (Fin k)) :
    (F ∪ U.image a ∪ W.image b).card = F.card + U.card + W.card ∧
    gridEdges n (F ∪ U.image a ∪ W.image b) = gridEdges n F + (U ∩ W).card := by
  classical
  have ha_inj : Function.Injective a := by
    intro i j hij
    by_contra hne
    exact dist2_ne (hsep i j hne).1 hij
  have hb_inj : Function.Injective b := by
    intro i j hij
    by_contra hne
    exact dist2_ne (hsep i j hne).2.2.2 hij
  have hab_disj : ∀ i j : Fin k, a i ≠ b j := by
    intro i j
    by_cases h : i = j
    · subst h; exact grid_ne (hgrid i)
    · exact dist2_ne (hsep i j h).2.1

  let slice (i : Fin k) : Finset (Fin n × Fin n) :=
    (if i ∈ U then {a i} else ∅) ∪ (if i ∈ W then {b i} else ∅)
  have hslice_sub : ∀ i : Fin k, ∀ p ∈ slice i, p = a i ∨ p = b i := by
    intro i p hp
    simp only [slice, Finset.mem_union] at hp
    rcases hp with h1 | h2
    · split_ifs at h1 <;> simp_all
    · split_ifs at h2 <;> simp_all
  have hslice_card : ∀ i : Fin k, (slice i).card = (if i ∈ U then 1 else 0) + (if i ∈ W then 1 else 0) := by
    intro i
    dsimp only [slice]
    by_cases hU : i ∈ U <;> by_cases hW : i ∈ W <;> simp [hU, hW, hab_disj i i]
  have hslice_edges : ∀ i : Fin k, gridEdges n (slice i) = if i ∈ U ∩ W then 1 else 0 := by
    intro i
    dsimp only [slice]
    by_cases hU : i ∈ U <;> by_cases hW : i ∈ W
    · simp only [hU, hW, Finset.mem_inter, and_self, ↓reduceIte]
      have hEq : ({a i} : Finset (Fin n × Fin n)) ∪ {b i} = {a i, b i} := by ext x; simp
      rw [hEq]
      exact gridEdges_pair_of_grid (hgrid i)
    · simp only [hU, hW, Finset.mem_inter, and_false, ↓reduceIte, Finset.union_empty]
      exact gridEdges_singleton (a i)
    · simp only [hU, hW, Finset.mem_inter, false_and, ↓reduceIte, Finset.empty_union]
      exact gridEdges_singleton (b i)
    · simp only [hU, hW, Finset.mem_inter, and_self, ↓reduceIte, Finset.union_empty]
      exact gridEdges_empty n
  have hslice_dist2 : ∀ i j : Fin k, i ≠ j → ∀ p ∈ slice i, ∀ q ∈ slice j, dist2 n p q := by
    intro i j hij p hp q hq
    rcases hslice_sub i p hp with rfl | rfl <;> rcases hslice_sub j q hq with rfl | rfl
    · exact (hsep i j hij).1
    · exact (hsep i j hij).2.1
    · exact (hsep i j hij).2.2.1
    · exact (hsep i j hij).2.2.2
  have hbi_eq : Finset.univ.biUnion slice = U.image a ∪ W.image b := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image, slice]
    constructor
    · rintro ⟨i, h1 | h2⟩
      · split_ifs at h1 with hi
        · left; exact ⟨i, hi, (Finset.mem_singleton.mp h1).symm⟩
        · simp at h1
      · split_ifs at h2 with hi
        · right; exact ⟨i, hi, (Finset.mem_singleton.mp h2).symm⟩
        · simp at h2
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact ⟨i, Or.inl (by simp [hi])⟩
      · exact ⟨i, Or.inr (by simp [hi])⟩
  have hbi_props : ∀ T : Finset (Fin k),
      (T.biUnion slice).card = ∑ i ∈ T, (slice i).card ∧
      gridEdges n (T.biUnion slice) = ∑ i ∈ T, gridEdges n (slice i) := by
    intro T
    induction T using Finset.induction with
    | empty =>
      simp [gridEdges_empty]
    | insert i T hiT ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hiT, Finset.sum_insert hiT]
      have hdist : ∀ p ∈ slice i, ∀ q ∈ T.biUnion slice, dist2 n p q := by
        intro p hp q hq
        obtain ⟨j, hjT, hqj⟩ := Finset.mem_biUnion.mp hq
        exact hslice_dist2 i j (fun h => hiT (h ▸ hjT)) p hp q hqj
      have hdisj : Disjoint (slice i) (T.biUnion slice) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact dist2_ne (hdist p hp1 p hp2) rfl
      rw [Finset.card_union_of_disjoint hdisj, gridEdges_union_dist2 _ _ hdist, ih.1, ih.2]
      exact ⟨rfl, rfl⟩
  have hFdist : ∀ p ∈ F, ∀ q ∈ Finset.univ.biUnion slice, dist2 n p q := by
    intro p hp q hq
    obtain ⟨i, _, hqi⟩ := Finset.mem_biUnion.mp hq
    rcases hslice_sub i q hqi with rfl | rfl
    · exact dist2_symm (hFsep i p hp).1
    · exact dist2_symm (hFsep i p hp).2
  have hFdisj : Disjoint F (Finset.univ.biUnion slice) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact dist2_ne (hFdist p hp1 p hp2) rfl
  have hU_eq : F ∪ U.image a ∪ W.image b = F ∪ Finset.univ.biUnion slice := by
    rw [Finset.union_assoc, hbi_eq]
  rw [hU_eq, Finset.card_union_of_disjoint hFdisj, gridEdges_union_dist2 _ _ hFdist,
      (hbi_props Finset.univ).1, (hbi_props Finset.univ).2]
  have hsum_c : ∑ i : Fin k, (slice i).card = U.card + W.card := by
    simp_rw [hslice_card, Finset.sum_add_distrib]
    simp only [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hsum_e : ∑ i : Fin k, gridEdges n (slice i) = (U ∩ W).card := by
    simp_rw [hslice_edges]
    simp only [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hsum_c, hsum_e, Nat.add_assoc]
  exact ⟨rfl, rfl⟩

private lemma exchange_ball_card_le {k r g : ℕ} (hr : r ≤ k)
    (C : Finset (Finset (Fin k)))
    (hCsub : ∀ W ∈ C, W.card = r)
    (U0 : Finset (Fin k)) (hU0 : U0.card = r)
    (hclose : ∀ W ∈ C, r - (U0 ∩ W).card < g) :
    C.card ≤ (Finset.range g).sum (fun j => r.choose j * (k - r).choose j) := by
  classical
  let B : Finset (Finset (Fin k) × Finset (Fin k)) :=
    (Finset.range g).biUnion (fun j => U0.powersetCard j ×ˢ (Finset.univ \ U0).powersetCard j)
  have hC_le_B : C.card ≤ B.card := by
    refine Finset.card_le_card_of_injOn (fun W => (U0 \ W, W \ U0)) ?_ ?_
    · intro W hW
      have hWcard : W.card = r := hCsub W hW
      have hsd1 : (U0 \ W).card = r - (U0 ∩ W).card := by
        have := Finset.card_sdiff_add_card_inter U0 W
        omega
      have hsd2 : (W \ U0).card = r - (U0 ∩ W).card := by
        have := Finset.card_sdiff_add_card_inter W U0
        rw [Finset.inter_comm] at this
        omega
      set j := r - (U0 ∩ W).card
      have hj : j < g := hclose W hW
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, hsd1⟩
      · refine Finset.mem_powersetCard.mpr ⟨?_, hsd2⟩
        intro x hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
    · intro W1 _ W2 _ hEq
      have h1 : U0 \ W1 = U0 \ W2 := congrArg Prod.fst hEq
      have h2 : W1 \ U0 = W2 \ U0 := congrArg Prod.snd hEq
      ext x
      by_cases hx : x ∈ U0
      · have h1x := Finset.ext_iff.mp h1 x
        simp only [Finset.mem_sdiff, hx, true_and] at h1x
        tauto
      · have h2x := Finset.ext_iff.mp h2 x
        simp only [Finset.mem_sdiff, hx, not_false_eq_true, and_true] at h2x
        exact h2x
  have hB_le : B.card ≤ (Finset.range g).sum (fun j => r.choose j * (k - r).choose j) := by
    calc B.card
        ≤ (Finset.range g).sum (fun j => (U0.powersetCard j ×ˢ (Finset.univ \ U0).powersetCard j).card) :=
          Finset.card_biUnion_le
      _ = (Finset.range g).sum (fun j => r.choose j * (k - r).choose j) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
              Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hU0]
  exact le_trans hC_le_B hB_le

lemma main_proof (n s b g : ℕ) (hs : 32 ≤ s) (hsn : s ≤ (n / 16) ^ 2)
    (hblo : s * (s - 1) / 2 < b) (hbhi : b ≤ s * (s + 1) / 2) (hg : 0 < g)
    (price : Finset (Fin n × Fin n) → ℕ)
    (hprice : ∀ A : Finset (Fin n × Fin n), price A + gridEdges n A = 1 + A.card * (A.card + 1) / 2)
    (S : Finset (Fin n × Fin n)) (hSlo : n * n ≤ 3 * S.card) (hShi : 3 * S.card ≤ 2 * n * n)
    (M : ℕ) (L R : Fin M → Finset (Fin n × Fin n) → Prop)
    (hrect : ∀ X Y : Finset (Fin n × Fin n), X ⊆ S → Disjoint S Y →
      (price (X ∪ Y) ≤ b → ∃ i, L i X ∧ R i Y) ∧
      (b + g ≤ price (X ∪ Y) → ¬ ∃ i, L i X ∧ R i Y)) :
    (n / 12).choose (min (s / 16) ((n / 12) / 2)) ≤
      M * ((Finset.range g).sum (fun j =>
        (min (s / 16) ((n / 12) / 2)).choose j *
        ((n / 12) - min (s / 16) ((n / 12) / 2)).choose j)) := by
  classical
  set k := n / 12
  set r := min (s / 16) (k / 2)
  have hm6 : 6 ≤ n / 16 := by
    by_contra hlt
    have h5 : n / 16 ≤ 5 := by omega
    have hsq : (n / 16) ^ 2 ≤ 5 * 5 := by rw [sq]; exact Nat.mul_le_mul h5 h5
    omega
  have hn96 : 96 ≤ n := by omega
  have hr_le_s : r ≤ s / 16 := min_le_left _ _
  have hr_le_k2 : r ≤ k / 2 := min_le_right _ _
  have hr_le_k : r ≤ k := by omega

  let Ts := s * (s + 1) / 2
  let v : ℕ := if r ≤ 1 + Ts - b then s else s + 1
  have hv_cases : v = s ∨ v = s + 1 := by dsimp only [v]; split_ifs <;> simp
  let Tv := v * (v + 1) / 2
  have hTs_diff : s * (s - 1) / 2 + s = Ts := by
    dsimp only [Ts]
    have h1 : s * (s + 1) = s * (s - 1) + 2 * s := by
      cases s with
      | zero => simp
      | succ t =>
        have ht : (t + 1) - 1 = t := Nat.add_sub_cancel t 1
        rw [ht]; ring
    rw [h1, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
  have hTsucc : (s + 1) * (s + 1 + 1) / 2 = Ts + s + 1 := by
    dsimp only [Ts]
    have h1 : (s + 1) * (s + 1 + 1) = s * (s + 1) + 2 * (s + 1) := by ring
    rw [h1, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
    omega
  let h : ℕ := 1 + Tv - b - r
  have hh_le_s : h ≤ s := by
    dsimp only [h, Tv, v]
    split_ifs with hc
    · dsimp only [Ts] at *; omega
    · rw [hTsucc]; omega
  have hTv_eq : 1 + Tv = h + b + r := by
    dsimp only [h, Tv, v]
    split_ifs with hc
    · dsimp only [Ts] at *; omega
    · rw [hTsucc]; omega

  obtain ⟨a, b', ox, oy, hox, hoy, hpair, hsep, hbox⟩ :=
    exists_pairs_and_box hn96 S hSlo hShi

  obtain ⟨F, hFcard, hFedges, hFbox⟩ :=
    exists_far_corner_set hs hsn hv_cases hr_le_s hh_le_s hox hoy
  have hFsep : ∀ i : Fin k, ∀ p ∈ F, dist2 n (a i) p ∧ dist2 n (b' i) p := by
    intro i p hp
    have hbF := hFbox p hp
    exact hbox i p hbF.1 hbF.2.1 hbF.2.2.1 hbF.2.2.2

  let F_inS := F ∩ S
  let F_outS := F \ S
  let X : Finset (Fin k) → Finset (Fin n × Fin n) := fun U => F_inS ∪ U.image a
  let Y : Finset (Fin k) → Finset (Fin n × Fin n) := fun W => F_outS ∪ W.image b'
  have hXsub : ∀ U : Finset (Fin k), X U ⊆ S := by
    intro U p hp
    rcases Finset.mem_union.mp hp with hpF | hpU
    · exact (Finset.mem_inter.mp hpF).2
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hpU
      exact (hpair i).1
  have hYdisj : ∀ W : Finset (Fin k), Disjoint S (Y W) := by
    intro W
    rw [Finset.disjoint_left]
    intro p hpS hpY
    rcases Finset.mem_union.mp hpY with hpF | hpW
    · exact (Finset.mem_sdiff.mp hpF).2 hpS
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hpW
      exact (hpair i).2.1 hpS
  have hXY_eq : ∀ U W : Finset (Fin k), X U ∪ Y W = F ∪ U.image a ∪ W.image b' := by
    intro U W
    ext p
    simp only [X, Y, F_inS, F_outS, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hprice_UW : ∀ U W : Finset (Fin k), U.card = r → W.card = r →
      price (X U ∪ Y W) = b + r - (U ∩ W).card := by
    intro U W hUc hWc
    have hce := union_pairs_card_and_edges a b' F (fun i => (hpair i).2.2) hsep hFsep U W
    have h2r_le_v : 2 * r ≤ v := by rcases hv_cases with hvs | hvs <;> rw [hvs] <;> omega
    have hcard_eq : (X U ∪ Y W).card = v := by
      rw [hXY_eq U W, hce.1, hFcard, hUc, hWc]; omega
    have hedges_eq : gridEdges n (X U ∪ Y W) = h + (U ∩ W).card := by
      rw [hXY_eq U W, hce.2, hFedges]
    have hpr := hprice (X U ∪ Y W)
    rw [hcard_eq, hedges_eq] at hpr
    have hinter_le : (U ∩ W).card ≤ r := by
      calc (U ∩ W).card ≤ U.card := Finset.card_le_card Finset.inter_subset_left
        _ = r := hUc
    have hpr' : price (X U ∪ Y W) + (h + (U ∩ W).card) = 1 + Tv := hpr
    omega

  let allR : Finset (Finset (Fin k)) := (Finset.univ : Finset (Fin k)).powersetCard r
  let Ci : Fin M → Finset (Finset (Fin k)) :=
    fun i => allR.filter (fun U => L i (X U) ∧ R i (Y U))
  have hcov : allR ⊆ Finset.univ.biUnion Ci := by
    intro U hU
    have hUc : U.card = r := (Finset.mem_powersetCard.mp hU).2
    have hpr : price (X U ∪ Y U) ≤ b := by
      rw [hprice_UW U U hUc hUc, Finset.inter_self, hUc]
      omega
    obtain ⟨i, hiL, hiR⟩ := (hrect (X U) (Y U) (hXsub U) (hYdisj U)).1 hpr
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hU, hiL, hiR⟩⟩
  have hCi_le : ∀ i : Fin M,
      (Ci i).card ≤ (Finset.range g).sum (fun j => r.choose j * (k - r).choose j) := by
    intro i
    by_cases hne : (Ci i).Nonempty
    · obtain ⟨U0, hU0⟩ := hne
      have hU0m := Finset.mem_filter.mp hU0
      have hU0c : U0.card = r := (Finset.mem_powersetCard.mp hU0m.1).2
      refine exchange_ball_card_le hr_le_k (Ci i) ?_ U0 hU0c ?_
      · intro W hW
        exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hW).1).2
      · intro W hW
        have hWm := Finset.mem_filter.mp hW
        have hWc : W.card = r := (Finset.mem_powersetCard.mp hWm.1).2
        have hnot := (hrect (X U0) (Y W) (hXsub U0) (hYdisj W)).2
        have hlt : price (X U0 ∪ Y W) < b + g := by
          by_contra hge
          push Not at hge
          exact hnot hge ⟨i, hU0m.2.1, hWm.2.2⟩
        rw [hprice_UW U0 W hU0c hWc] at hlt
        have hinter_le : (U0 ∩ W).card ≤ r := by
          calc (U0 ∩ W).card ≤ U0.card := Finset.card_le_card Finset.inter_subset_left
            _ = r := hU0c
        omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  have hallR_card : allR.card = k.choose r := by
    simp [allR, Finset.card_powersetCard]
  calc k.choose r
      = allR.card := hallR_card.symm
    _ ≤ (Finset.univ.biUnion Ci).card := Finset.card_le_card hcov
    _ ≤ ∑ i : Fin M, (Ci i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin M, (Finset.range g).sum (fun j => r.choose j * (k - r).choose j) :=
        Finset.sum_le_sum (fun i _ => hCi_le i)
    _ = M * (Finset.range g).sum (fun j => r.choose j * (k - r).choose j) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

open Classical in
private lemma price_add_gridEdges_core (n : ℕ) (A : Finset (Fin n × Fin n)) :
    let V := Fin n × Fin n
    let grid' := fun x y : V => Nat.dist x.1.val y.1.val + Nat.dist x.2.val y.2.val = 1
    let E := (Finset.univ : Finset (Finset V)).filter
      (fun e => e.card = 2 ∧ ∀ x ∈ e, ∀ y ∈ e, ¬ grid' x y)
    1 + A.card + (E.filter (fun e => e ⊆ A)).card + gridEdges n A =
      1 + A.card * (A.card + 1) / 2 := by
  dsimp only
  set grid' : Fin n × Fin n → Fin n × Fin n → Prop :=
    fun x y => Nat.dist x.1.val y.1.val + Nat.dist x.2.val y.2.val = 1
  set E : Finset (Finset (Fin n × Fin n)) := (Finset.univ : Finset (Finset (Fin n × Fin n))).filter
    (fun e => e.card = 2 ∧ ∀ x ∈ e, ∀ y ∈ e, ¬ grid' x y)
  have hE_eq : E.filter (fun e => e ⊆ A) =
      (A.powersetCard 2).filter (fun e => ∀ x ∈ e, ∀ y ∈ e, ¬ grid n x y) := by
    ext e
    constructor
    · intro he
      have h1 := Finset.mem_filter.mp he
      have h2 := Finset.mem_filter.mp h1.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨h1.2, h2.2.1⟩, h2.2.2⟩
    · intro he
      have h1 := Finset.mem_filter.mp he
      have h2 := Finset.mem_powersetCard.mp h1.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ e, h2.2, h1.2⟩, h2.1⟩
  have hG_eq : ((A.powersetCard 2).filter (fun e => ∃ x ∈ e, ∃ y ∈ e, grid n x y)) =
      (A.powersetCard 2).filter (fun e => ¬ (∀ x ∈ e, ∀ y ∈ e, ¬ grid n x y)) := by
    ext e
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨he, x, hx, y, hy, hxy⟩
      exact ⟨he, fun hall => hall x hx y hy hxy⟩
    · rintro ⟨he, hnot⟩
      refine ⟨he, ?_⟩
      by_contra hno
      apply hnot
      intro x hx y hy hxy
      exact hno ⟨x, hx, y, hy, hxy⟩
  have hsum : (E.filter (fun e => e ⊆ A)).card + gridEdges n A = A.card.choose 2 := by
    unfold gridEdges
    rw [hE_eq, hG_eq, Finset.card_filter_add_card_filter_not, Finset.card_powersetCard]
  have htri := nat_tri_choose A.card
  omega

lemma price_add_gridEdges :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    ∀ (n : ℕ) (A : Finset (Fin n × Fin n)),
      let V := Fin n × Fin n
      let grid' := fun x y : V => Nat.dist x.1.val y.1.val + Nat.dist x.2.val y.2.val = 1
      let E := (Finset.univ : Finset (Finset V)).filter
        (fun e => e.card = 2 ∧ ∀ x ∈ e, ∀ y ∈ e, ¬ grid' x y)
      let price := fun B : Finset V => 1 + B.card + (E.filter (fun e => e ⊆ B)).card
      price A + gridEdges n A = 1 + A.card * (A.card + 1) / 2 := by
  intro n A
  have h := price_add_gridEdges_core n A
  dsimp only at h ⊢
  convert h

end PEqualNP.Outside.L_pcx_663

theorem PEqualNP.Outside.L_pcx_663 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ n s b g : ℕ, 32 ≤ s → s ≤ (n / 16)^2 →
  s*(s-1)/2 < b → b ≤ s*(s+1)/2 → 0 < g →
  let V := Fin n × Fin n
  let k := n/12
  let r := min (s/16) (k/2)
  let grid := fun x y : V => Nat.dist x.1.val y.1.val + Nat.dist x.2.val y.2.val = 1
  let E := (Finset.univ : Finset (Finset V)).filter
    (fun e => e.card = 2 ∧ ∀ x ∈ e, ∀ y ∈ e, ¬ grid x y)
  let price := fun A : Finset V => 1 + A.card + (E.filter (fun e => e ⊆ A)).card
  ∀ S : Finset V, n*n ≤ 3*S.card → 3*S.card ≤ 2*n*n →
    ∀ M : ℕ, ∀ L R : Fin M → Finset V → Prop,
      (∀ X Y : Finset V, X ⊆ S → Disjoint S Y →
        (price (X ∪ Y) ≤ b → ∃ i, L i X ∧ R i Y) ∧
        (b+g ≤ price (X ∪ Y) → ¬ ∃ i, L i X ∧ R i Y)) →
      k.choose r ≤ M * ((Finset.range g).sum (fun j => r.choose j * (k-r).choose j))) := by
  intro n s b g hs hsn hblo hbhi hg V k r grid' E price S hSlo hShi M L R hrect
  refine PEqualNP.Outside.L_pcx_663.main_proof n s b g hs hsn hblo hbhi hg price
    (PEqualNP.Outside.L_pcx_663.price_add_gridEdges n) S hSlo hShi M L R ?_
  intro X Y hX hY
  convert hrect X Y hX hY
