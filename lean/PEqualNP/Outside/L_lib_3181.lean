import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3181

private lemma arith_good4 {n a b e g : ℕ} (hn : 33 ≤ n) (he : 2 * e = n * (n - 1))
    (ha : e ≤ 4 * a) (hb : e ≤ 4 * b) (hg : 4 * a * (b - (2 * n - 4)) ≤ g) :
    n * (n - 1) * (n - 2) * (n - 3) ≤ 32 * g := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hsub_n1 : 33 + m - 1 = 32 + m := by omega
  have hsub_n2 : 33 + m - 2 = 31 + m := by omega
  have hsub_n3 : 33 + m - 3 = 30 + m := by omega
  have hsub_2n : 2 * (33 + m) - 4 = 62 + 2 * m := by omega
  rw [hsub_n1] at he ⊢
  rw [hsub_n2, hsub_n3]
  rw [hsub_2n] at hg
  have hb_ge : 62 + 2 * m ≤ b := by nlinarith
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le hb_ge
  have hsub_b : 62 + 2 * m + b' - (62 + 2 * m) = b' := by omega
  rw [hsub_b] at hg
  have h8b' : 560 + 49 * m + m * m ≤ 8 * b' := by nlinarith
  have hstep1 : (31 + m) * (30 + m) ≤ 2 * (8 * b') := by nlinarith
  have hstep2 : (33 + m) * (32 + m) * ((31 + m) * (30 + m)) ≤
      (33 + m) * (32 + m) * (2 * (8 * b')) := Nat.mul_le_mul_left _ hstep1
  have hprod1 : (33 + m) * (32 + m) * (31 + m) * (30 + m) ≤ 2 * (2 * e) * (8 * b') := by
    nlinarith
  have hprod2 : 2 * (2 * e) * (8 * b') ≤ 32 * (4 * a * b') := by
    have h2e : 2 * e ≤ 8 * a := by omega
    have hmul := Nat.mul_le_mul_right (8 * b') (Nat.mul_le_mul_left 2 h2e)
    nlinarith
  have hprod3 : 32 * (4 * a * b') ≤ 32 * g := Nat.mul_le_mul_left 32 hg
  exact le_trans hprod1 (le_trans hprod2 hprod3)

open Classical in
private lemma exists_aligned_perm {n k : ℕ} (hn : 33 ≤ n) (hk : 0 < k) (hnk : 12 * k + 5 ≤ n)
    (A : Finset (Finset (Fin n)))
    (hAE : A ⊆ (Finset.univ : Finset (Finset (Fin n))).filter (fun a => a.card = 2))
    (hA : ((Finset.univ : Finset (Finset (Fin n))).filter (fun a => a.card = 2)).card ≤ 4 * A.card)
    (hB : ((Finset.univ : Finset (Finset (Fin n))).filter (fun a => a.card = 2)).card ≤
      4 * (((Finset.univ : Finset (Finset (Fin n))).filter (fun a => a.card = 2)) \ A).card) :
    ∃ π : Equiv.Perm (Fin n),
      (k * k + 31) / 32 ≤
        (Finset.univ.filter (fun ij : Fin k × Fin k =>
          ({π ⟨ij.1.val, by omega⟩, π ⟨2 * k + ij.2.val, by omega⟩} : Finset (Fin n)) ∈ A ∧
          ({π ⟨k + ij.1.val, by omega⟩, π ⟨3 * k + ij.2.val, by omega⟩} : Finset (Fin n)) ∈
            ((Finset.univ : Finset (Finset (Fin n))).filter (fun a => a.card = 2)) \ A)).card := by
  let E : Finset (Finset (Fin n)) := Finset.univ.filter (fun a => a.card = 2)
  let B : Finset (Finset (Fin n)) := E \ A
  have hE_card : E.card = n.choose 2 := by
    have hEq : E = (Finset.univ : Finset (Fin n)).powersetCard 2 := by
      ext s; simp [E, Finset.mem_powersetCard]
    rw [hEq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hE_twice : 2 * E.card = n * (n - 1) := by
    rw [hE_card, Nat.choose_two_right]
    have hdiv : 2 ∣ n * (n - 1) := by
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (m + m - 1), by ring⟩
      · exact ⟨(2 * m + 1) * m, by rw [Nat.add_sub_cancel]; ring⟩
    exact Nat.mul_div_cancel' hdiv
  let Q4 : Type := Fin n × Fin n × Fin n × Fin n
  let Good4 : Finset Q4 := Finset.univ.filter (fun q : Q4 =>
    q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
    q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2 ∧
    ({q.1, q.2.1} : Finset (Fin n)) ∈ A ∧
    ({q.2.2.1, q.2.2.2} : Finset (Fin n)) ∈ B)

  have hGood4_ge : 4 * A.card * (B.card - (2 * n - 4)) ≤ Good4.card := by
    let OrdA : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ ({p.1, p.2} : Finset (Fin n)) ∈ A)
    have hOrdA : OrdA.card = 2 * A.card := by
      have hfib : OrdA.card = ∑ e ∈ A, (OrdA.filter (fun p => ({p.1, p.2} : Finset (Fin n)) = e)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_filter, OrdA, Finset.mem_univ, true_and]
          constructor
          · intro hp; exact ⟨{p.1, p.2}, hp.2, hp, rfl⟩
          · rintro ⟨e, _, hp, _⟩; exact hp
        · intro e1 _ e2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rw [Finset.mem_filter] at hp1 hp2
          exact hne (hp1.2.symm.trans hp2.2)
      rw [hfib]
      have hterm : ∀ e ∈ A, (OrdA.filter (fun p => ({p.1, p.2} : Finset (Fin n)) = e)).card = 2 := by
        intro e he
        have he2 : e.card = 2 := (Finset.mem_filter.mp (hAE he)).2
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he2
        have hset : OrdA.filter (fun p => ({p.1, p.2} : Finset (Fin n)) = {u, v}) = {(u, v), (v, u)} := by
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, OrdA, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hxy, _⟩, hpair⟩
            have hx : x ∈ ({u, v} : Finset (Fin n)) := by rw [← hpair]; simp
            have hy : y ∈ ({u, v} : Finset (Fin n)) := by rw [← hpair]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact (hxy rfl).elim
            · left; exact ⟨rfl, rfl⟩
            · right; exact ⟨rfl, rfl⟩
            · exact (hxy rfl).elim
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨huv, he⟩, rfl⟩
            · refine ⟨⟨huv.symm, ?_⟩, Finset.pair_comm _ _⟩
              rwa [Finset.pair_comm]
        rw [hset, Finset.card_pair (fun h => huv (congrArg Prod.fst h))]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    have hGood4_sum : Good4.card = ∑ p ∈ OrdA,
        (Finset.univ.filter (fun r : Fin n × Fin n =>
          r.1 ≠ r.2 ∧ r.1 ≠ p.1 ∧ r.1 ≠ p.2 ∧ r.2 ≠ p.1 ∧ r.2 ≠ p.2 ∧
          ({r.1, r.2} : Finset (Fin n)) ∈ B)).card := by
      have hbi : Good4 = OrdA.biUnion (fun p =>
          (Finset.univ.filter (fun r : Fin n × Fin n =>
            r.1 ≠ r.2 ∧ r.1 ≠ p.1 ∧ r.1 ≠ p.2 ∧ r.2 ≠ p.1 ∧ r.2 ≠ p.2 ∧
            ({r.1, r.2} : Finset (Fin n)) ∈ B)).image (fun r => (p.1, p.2, r.1, r.2))) := by
        ext ⟨x1, x2, y1, y2⟩
        simp only [Good4, OrdA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_image]
        constructor
        · rintro ⟨h12, h13, h14, h23, h24, h34, hA12, hB34⟩
          exact ⟨(x1, x2), ⟨h12, hA12⟩, (y1, y2), ⟨h34, h13.symm, h23.symm, h14.symm, h24.symm, hB34⟩, rfl⟩
        · rintro ⟨⟨a, b⟩, ⟨hab, hAab⟩, ⟨c, d⟩, ⟨hcd, hca, hcb, hda, hdb, hBcd⟩, hEq⟩
          rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩
          rcases Prod.mk.inj hEq2 with ⟨rfl, hEq3⟩
          rcases Prod.mk.inj hEq3 with ⟨rfl, rfl⟩
          exact ⟨hab, hca.symm, hda.symm, hcb.symm, hdb.symm, hcd, hAab, hBcd⟩
      rw [hbi, Finset.card_biUnion]
      · apply Finset.sum_congr rfl; intro p _
        rw [Finset.card_image_of_injective]
        intro r1 r2 h; exact Prod.ext (congrArg (fun q => q.2.2.1) h) (congrArg (fun q => q.2.2.2) h)
      · intro p1 _ p2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        rw [Finset.mem_image] at hq1 hq2
        rcases hq1 with ⟨r1, _, rfl⟩
        rcases hq2 with ⟨r2, _, hEq⟩
        exact hne (Prod.ext (congrArg (fun z => z.1) hEq.symm) (congrArg (fun z => z.2.1) hEq.symm))
    have hinner : ∀ p ∈ OrdA, 2 * (B.card - (2 * n - 4)) ≤
        (Finset.univ.filter (fun r : Fin n × Fin n =>
          r.1 ≠ r.2 ∧ r.1 ≠ p.1 ∧ r.1 ≠ p.2 ∧ r.2 ≠ p.1 ∧ r.2 ≠ p.2 ∧
          ({r.1, r.2} : Finset (Fin n)) ∈ B)).card := by
      intro p hp
      have hpne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2.1
      have hpA : ({p.1, p.2} : Finset (Fin n)) ∈ A := (Finset.mem_filter.mp hp).2.2
      let Bdisj : Finset (Finset (Fin n)) := B.filter (fun e => p.1 ∉ e ∧ p.2 ∉ e)
      let Bhit : Finset (Finset (Fin n)) := B.filter (fun e => ¬(p.1 ∉ e ∧ p.2 ∉ e))
      have hBsplit : Bdisj.card + Bhit.card = B.card := by
        have h := Finset.sum_filter_add_sum_filter_not (s := B) (p := fun e => p.1 ∉ e ∧ p.2 ∉ e) (f := fun _ => (1 : ℕ))
        simpa only [Finset.sum_const, smul_eq_mul, mul_one] using h
      have hBhit_le : Bhit.card ≤ 2 * n - 4 := by
        let S1 := (Finset.univ.filter (fun x : Fin n => x ≠ p.1 ∧ x ≠ p.2)).image (fun x => ({p.1, x} : Finset (Fin n)))
        let S2 := (Finset.univ.filter (fun x : Fin n => x ≠ p.1 ∧ x ≠ p.2)).image (fun x => ({p.2, x} : Finset (Fin n)))
        have hsub : Bhit ⊆ S1 ∪ S2 := by
          intro e he
          rw [Finset.mem_filter] at he
          have heE : e ∈ E := (Finset.mem_sdiff.mp he.1).1
          have henotA : e ∉ A := (Finset.mem_sdiff.mp he.1).2
          have he2 : e.card = 2 := (Finset.mem_filter.mp heE).2
          obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he2
          rw [Finset.mem_union]
          have hmem : p.1 ∈ ({u, v} : Finset (Fin n)) ∨ p.2 ∈ ({u, v} : Finset (Fin n)) := by
            by_contra hno; push_neg at hno; exact he.2 hno
          rcases hmem with h1 | h2
          · left
            rw [Finset.mem_insert, Finset.mem_singleton] at h1
            rcases h1 with rfl | rfl
            · have hv2 : v ≠ p.2 := fun hv => henotA (by rw [hv]; exact hpA)
              exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm, hv2⟩, rfl⟩
            · have hu2 : u ≠ p.2 := fun hu => henotA (by rw [hu, Finset.pair_comm]; exact hpA)
              exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hu2⟩, Finset.pair_comm _ _⟩
          · right
            rw [Finset.mem_insert, Finset.mem_singleton] at h2
            rcases h2 with rfl | rfl
            · have hv1 : v ≠ p.1 := fun hv => henotA (by rw [hv, Finset.pair_comm]; exact hpA)
              exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1, huv.symm⟩, rfl⟩
            · have hu1 : u ≠ p.1 := fun hu => henotA (by rw [hu]; exact hpA)
              exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1, huv⟩, Finset.pair_comm _ _⟩
        have hFcard : (Finset.univ.filter (fun x : Fin n => x ≠ p.1 ∧ x ≠ p.2)).card = n - 2 := by
          have hcomp : Finset.univ.filter (fun x : Fin n => x ≠ p.1 ∧ x ≠ p.2) =
              (Finset.univ : Finset (Fin n)) \ ({p.1, p.2} : Finset (Fin n)) := by
            ext x; simp [not_or]
          rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
              Finset.card_pair hpne]
        calc Bhit.card ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
          _ ≤ S1.card + S2.card := Finset.card_union_le _ _
          _ ≤ (n - 2) + (n - 2) := Nat.add_le_add (Finset.card_image_le.trans (le_of_eq hFcard))
                (Finset.card_image_le.trans (le_of_eq hFcard))
          _ = 2 * n - 4 := by omega
      have hBdisj_ge : B.card - (2 * n - 4) ≤ Bdisj.card := by omega
      let OrdB : Finset (Fin n × Fin n) := Finset.univ.filter (fun r : Fin n × Fin n =>
        r.1 ≠ r.2 ∧ r.1 ≠ p.1 ∧ r.1 ≠ p.2 ∧ r.2 ≠ p.1 ∧ r.2 ≠ p.2 ∧
        ({r.1, r.2} : Finset (Fin n)) ∈ B)
      have hOrdB : OrdB.card = 2 * Bdisj.card := by
        have hfib : OrdB.card = ∑ e ∈ Bdisj, (OrdB.filter (fun r => ({r.1, r.2} : Finset (Fin n)) = e)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext r; simp only [Finset.mem_biUnion, Finset.mem_filter, OrdB, Bdisj, Finset.mem_univ, true_and]
            constructor
            · intro hr
              refine ⟨{r.1, r.2}, ⟨hr.2.2.2.2.2, ?_, ?_⟩, hr, rfl⟩
              · simp [hr.2.1.symm, hr.2.2.2.1.symm]
              · simp [hr.2.2.1.symm, hr.2.2.2.2.1.symm]
            · rintro ⟨e, _, hr, _⟩; exact hr
          · intro e1 _ e2 _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro r hr1 hr2
            rw [Finset.mem_filter] at hr1 hr2
            exact hne (hr1.2.symm.trans hr2.2)
        rw [hfib]
        have hterm : ∀ e ∈ Bdisj, (OrdB.filter (fun r => ({r.1, r.2} : Finset (Fin n)) = e)).card = 2 := by
          intro e he
          have heB : e ∈ B := (Finset.mem_filter.mp he).1
          have he1 : p.1 ∉ e := (Finset.mem_filter.mp he).2.1
          have he2' : p.2 ∉ e := (Finset.mem_filter.mp he).2.2
          have he2 : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp heB).1).2
          obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he2
          have hu1 : u ≠ p.1 := fun h => he1 (by rw [h]; simp)
          have hu2 : u ≠ p.2 := fun h => he2' (by rw [h]; simp)
          have hv1 : v ≠ p.1 := fun h => he1 (by rw [h]; simp)
          have hv2 : v ≠ p.2 := fun h => he2' (by rw [h]; simp)
          have hset : OrdB.filter (fun r => ({r.1, r.2} : Finset (Fin n)) = {u, v}) = {(u, v), (v, u)} := by
            ext ⟨x, y⟩
            simp only [Finset.mem_filter, OrdB, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Prod.mk.injEq]
            constructor
            · rintro ⟨⟨hxy, _⟩, hpair⟩
              have hx : x ∈ ({u, v} : Finset (Fin n)) := by rw [← hpair]; simp
              have hy : y ∈ ({u, v} : Finset (Fin n)) := by rw [← hpair]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
              rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
              · exact (hxy rfl).elim
              · left; exact ⟨rfl, rfl⟩
              · right; exact ⟨rfl, rfl⟩
              · exact (hxy rfl).elim
            · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact ⟨⟨huv, hu1, hu2, hv1, hv2, heB⟩, rfl⟩
              · refine ⟨⟨huv.symm, hv1, hv2, hu1, hu2, ?_⟩, Finset.pair_comm _ _⟩
                rwa [Finset.pair_comm]
          rw [hset, Finset.card_pair (fun h => huv (congrArg Prod.fst h))]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
      have hge := Nat.mul_le_mul_left 2 hBdisj_ge
      change 2 * (B.card - (2 * n - 4)) ≤ OrdB.card
      omega
    rw [hGood4_sum]
    calc 4 * A.card * (B.card - (2 * n - 4))
        = (2 * A.card) * (2 * (B.card - (2 * n - 4))) := by ring
      _ = OrdA.card * (2 * (B.card - (2 * n - 4))) := by rw [hOrdA]
      _ = ∑ _p ∈ OrdA, (2 * (B.card - (2 * n - 4))) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hinner

  have h32_Good4 : n * (n - 1) * (n - 2) * (n - 3) ≤ 32 * Good4.card :=
    arith_good4 hn hE_twice hA hB hGood4_ge

  have hfiber : ∀ (a0 b0 c0 d0 : Fin n),
      a0 ≠ b0 → a0 ≠ c0 → a0 ≠ d0 → b0 ≠ c0 → b0 ≠ d0 → c0 ≠ d0 →
      ∀ q ∈ Good4,
        (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
          (π a0, π b0, π c0, π d0) = q)).card = (n - 4).factorial := by
    intro a0 b0 c0 d0 hab hac had hbc hbd hcd ⟨x1, x2, y1, y2⟩ hq
    have hqd := (Finset.mem_filter.mp hq).2
    let S0 : Finset (Fin n) := {a0, b0, c0, d0}
    let S1 : Finset (Fin n) := {x1, x2, y1, y2}
    have hS0 : S0.card = 4 := by
      dsimp only [S0]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hcd]
      · simp [hbc, hbd]
      · simp [hab, hac, had]
    have hS1 : S1.card = 4 := by
      dsimp only [S1]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hqd.2.2.2.2.2.1]
      · simp [hqd.2.2.2.1, hqd.2.2.2.2.1]
      · simp [hqd.1, hqd.2.1, hqd.2.2.1]
    have hcard_compl : Fintype.card {v : Fin n // v ∉ S0} = Fintype.card {v : Fin n // v ∉ S1} := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_fin,
          Fintype.card_coe, Fintype.card_coe, hS0, hS1]
    have hcard_c0 : Fintype.card {v : Fin n // v ∉ S0} = n - 4 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hS0]
    let eC : {v : Fin n // v ∉ S0} ≃ {v : Fin n // v ∉ S1} := Fintype.equivOfCardEq hcard_compl

    let f0 : Fin n → Fin n := fun v =>
      if h1 : v = a0 then x1
      else if h2 : v = b0 then x2
      else if h3 : v = c0 then y1
      else if h4 : v = d0 then y2
      else (eC ⟨v, by simp [S0, h1, h2, h3, h4]⟩).val
    have hf0_inj : Function.Injective f0 := by
      intro u v huv
      dsimp only [f0] at huv
      split_ifs at huv with hu1 hu2 hu3 hu4 hv1 hv2 hv3 hv4
      all_goals try (subst_vars; rfl)
      all_goals try exact absurd huv hqd.1
      all_goals try exact absurd huv hqd.1.symm
      all_goals try exact absurd huv hqd.2.1
      all_goals try exact absurd huv hqd.2.1.symm
      all_goals try exact absurd huv hqd.2.2.1
      all_goals try exact absurd huv hqd.2.2.1.symm
      all_goals try exact absurd huv hqd.2.2.2.1
      all_goals try exact absurd huv hqd.2.2.2.1.symm
      all_goals try exact absurd huv hqd.2.2.2.2.1
      all_goals try exact absurd huv hqd.2.2.2.2.1.symm
      all_goals try exact absurd huv hqd.2.2.2.2.2.1
      all_goals try exact absurd huv hqd.2.2.2.2.2.1.symm
      all_goals try (have hsub : (eC ⟨u, by simp [S0, *]⟩) = (eC ⟨v, by simp [S0, *]⟩) := Subtype.ext huv; exact congrArg Subtype.val (eC.injective hsub))
      all_goals try (exfalso; have hp := (eC ⟨v, by simp [S0, *]⟩).property; rw [← huv] at hp; exact hp (by simp [S1]))
      all_goals try (exfalso; have hp := (eC ⟨u, by simp [S0, *]⟩).property; rw [huv] at hp; exact hp (by simp [S1]))
    let π0 : Equiv.Perm (Fin n) := Equiv.ofBijective f0 (Finite.injective_iff_bijective.mp hf0_inj)
    have hπ0_a : π0 a0 = x1 := by change f0 a0 = x1; simp [f0]
    have hπ0_b : π0 b0 = x2 := by change f0 b0 = x2; simp [f0, hab.symm]
    have hπ0_c : π0 c0 = y1 := by change f0 c0 = y1; simp [f0, hac.symm, hbc.symm]
    have hπ0_d : π0 d0 = y2 := by change f0 d0 = y2; simp [f0, had.symm, hbd.symm, hcd.symm]

    let toFib' : Equiv.Perm {v : Fin n // v ∉ S0} → Equiv.Perm (Fin n) := fun τ =>
      (Equiv.Perm.ofSubtype τ).trans π0
    have hmem_fib : ∀ τ, toFib' τ ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
        (π a0, π b0, π c0, π d0) = (x1, x2, y1, y2)) := by
      intro τ
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hfix : ∀ v ∈ S0, Equiv.Perm.ofSubtype τ v = v := fun v hv =>
        Equiv.Perm.ofSubtype_apply_of_not_mem τ (by simpa using hv)
      simp only [toFib', Equiv.trans_apply,
        hfix a0 (by simp [S0]), hfix b0 (by simp [S0]), hfix c0 (by simp [S0]), hfix d0 (by simp [S0]),
        hπ0_a, hπ0_b, hπ0_c, hπ0_d]
    have hinj : Function.Injective toFib' := by
      intro τ1 τ2 h
      have h1 : Equiv.Perm.ofSubtype τ1 = Equiv.Perm.ofSubtype τ2 := by
        apply Equiv.ext; intro v; exact π0.injective (Equiv.congr_fun h v)
      exact Equiv.Perm.ofSubtype_injective h1
    have hsurj : ∀ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
        (π a0, π b0, π c0, π d0) = (x1, x2, y1, y2)), ∃ τ, toFib' τ = π := by
      intro π hπ
      have hπq := (Finset.mem_filter.mp hπ).2
      have hpa : π a0 = x1 := congrArg (fun z => z.1) hπq
      have hpb : π b0 = x2 := congrArg (fun z => z.2.1) hπq
      have hpc : π c0 = y1 := congrArg (fun z => z.2.2.1) hπq
      have hpd : π d0 = y2 := congrArg (fun z => z.2.2.2) hπq
      let σ : Equiv.Perm (Fin n) := π.trans π0.symm
      have hfix : ∀ v ∈ S0, σ v = v := by
        intro v hv
        simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · simp [σ, hpa, ← hπ0_a]
        · simp [σ, hpb, ← hπ0_b]
        · simp [σ, hpc, ← hπ0_c]
        · simp [σ, hpd, ← hπ0_d]
      have hpres : ∀ v : Fin n, σ v ∉ S0 ↔ v ∉ S0 := by
        intro v
        constructor
        · intro hσ hv; exact hσ (by rw [hfix v hv]; exact hv)
        · intro hv hmem; exact hv (by rw [← σ.injective (hfix (σ v) hmem)]; exact hmem)
      refine ⟨Equiv.Perm.subtypePerm σ hpres, ?_⟩
      apply Equiv.ext; intro v
      dsimp only [toFib', Equiv.trans_apply]
      by_cases hv : v ∈ S0
      · have hnot : ¬(v ∉ S0) := not_not.mpr hv
        rw [Equiv.Perm.ofSubtype_apply_of_not_mem (Equiv.Perm.subtypePerm σ hpres) hnot]
        simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl <;> simp [hπ0_a, hπ0_b, hπ0_c, hπ0_d, hpa, hpb, hpc, hpd]
      · rw [Equiv.Perm.ofSubtype_apply_of_mem (Equiv.Perm.subtypePerm σ hpres) hv]
        simp [σ]
    have hbij : (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
        (π a0, π b0, π c0, π d0) = (x1, x2, y1, y2))).card =
        Fintype.card (Equiv.Perm {v : Fin n // v ∉ S0}) := by
      symm
      refine Finset.card_bij (fun τ _ => toFib' τ) (fun τ _ => hmem_fib τ)
        (fun τ1 _ τ2 _ h => hinj h) (fun π hπ => ?_)
      obtain ⟨τ, rfl⟩ := hsurj π hπ
      exact ⟨τ, Finset.mem_univ _, rfl⟩
    rw [hbij, Fintype.card_perm, hcard_c0]

  let good : Equiv.Perm (Fin n) → Finset (Fin k × Fin k) := fun π =>
    Finset.univ.filter (fun ij : Fin k × Fin k =>
      ({π ⟨ij.1.val, by omega⟩, π ⟨2 * k + ij.2.val, by omega⟩} : Finset (Fin n)) ∈ A ∧
      ({π ⟨k + ij.1.val, by omega⟩, π ⟨3 * k + ij.2.val, by omega⟩} : Finset (Fin n)) ∈ B)
  have hsum_eq : ∑ π : Equiv.Perm (Fin n), (good π).card = k * k * (Good4.card * (n - 4).factorial) := by
    calc ∑ π : Equiv.Perm (Fin n), (good π).card
        = ∑ π : Equiv.Perm (Fin n), ∑ ij : Fin k × Fin k, if ij ∈ good π then 1 else 0 := by
          apply Finset.sum_congr rfl; intro π _
          rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ ij : Fin k × Fin k, ∑ π : Equiv.Perm (Fin n), if ij ∈ good π then 1 else 0 := Finset.sum_comm
      _ = ∑ ij : Fin k × Fin k, (Good4.card * (n - 4).factorial) := by
          apply Finset.sum_congr rfl; intro ⟨i, j⟩ _
          rw [Finset.sum_boole, Nat.cast_id]
          let a0 : Fin n := ⟨i.val, by omega⟩
          let b0 : Fin n := ⟨2 * k + j.val, by omega⟩
          let c0 : Fin n := ⟨k + i.val, by omega⟩
          let d0 : Fin n := ⟨3 * k + j.val, by omega⟩
          have hab : a0 ≠ b0 := by intro h; have := congrArg Fin.val h; dsimp only [a0, b0] at this; omega
          have hac : a0 ≠ c0 := by intro h; have := congrArg Fin.val h; dsimp only [a0, c0] at this; omega
          have had : a0 ≠ d0 := by intro h; have := congrArg Fin.val h; dsimp only [a0, d0] at this; omega
          have hbc : b0 ≠ c0 := by intro h; have := congrArg Fin.val h; dsimp only [b0, c0] at this; omega
          have hbd : b0 ≠ d0 := by intro h; have := congrArg Fin.val h; dsimp only [b0, d0] at this; omega
          have hcd : c0 ≠ d0 := by intro h; have := congrArg Fin.val h; dsimp only [c0, d0] at this; omega
          have hpart : (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => (i, j) ∈ good π)).card =
              ∑ q ∈ Good4, (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
                (π a0, π b0, π c0, π d0) = q)).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext π
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, good, Good4]
              constructor
              · rintro ⟨hA', hB'⟩
                refine ⟨(π a0, π b0, π c0, π d0), ?_, rfl⟩
                exact ⟨π.injective.ne hab, π.injective.ne hac, π.injective.ne had,
                  π.injective.ne hbc, π.injective.ne hbd, π.injective.ne hcd, hA', hB'⟩
              · rintro ⟨q, hq, hEq⟩
                rw [← hEq] at hq
                exact ⟨hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2⟩
            · intro q1 _ q2 _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]; intro π h1 h2
              rw [Finset.mem_filter] at h1 h2
              exact hne (h1.2.symm.trans h2.2)
          rw [hpart]
          have hcon : ∀ q ∈ Good4, (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
              (π a0, π b0, π c0, π d0) = q)).card = (n - 4).factorial :=
            hfiber a0 b0 c0 d0 hab hac had hbc hbd hcd
          rw [Finset.sum_congr rfl hcon, Finset.sum_const, smul_eq_mul]
      _ = k * k * (Good4.card * (n - 4).factorial) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  have hfact : n.factorial = n * (n - 1) * (n - 2) * (n - 3) * (n - 4).factorial := by
    have h1 : n = (n - 1) + 1 := by omega
    have h2 : n - 1 = (n - 2) + 1 := by omega
    have h3 : n - 2 = (n - 3) + 1 := by omega
    have h4 : n - 3 = (n - 4) + 1 := by omega
    conv_lhs => rw [h1, Nat.factorial_succ, ← h1]
    conv_lhs => rw [h2, Nat.factorial_succ, ← h2]
    conv_lhs => rw [h3, Nat.factorial_succ, ← h3]
    conv_lhs => rw [h4, Nat.factorial_succ, ← h4]
    ring
  have hsum_ge : k * k * Fintype.card (Equiv.Perm (Fin n)) ≤ 32 * ∑ π : Equiv.Perm (Fin n), (good π).card := by
    rw [hsum_eq, Fintype.card_perm, Fintype.card_fin, hfact]
    calc k * k * (n * (n - 1) * (n - 2) * (n - 3) * (n - 4).factorial)
        = (n * (n - 1) * (n - 2) * (n - 3)) * (k * k * (n - 4).factorial) := by ring
      _ ≤ (32 * Good4.card) * (k * k * (n - 4).factorial) := Nat.mul_le_mul_right _ h32_Good4
      _ = 32 * (k * k * (Good4.card * (n - 4).factorial)) := by ring
  by_contra hno
  push_neg at hno
  have hlt : ∀ π : Equiv.Perm (Fin n), 32 * (good π).card < k * k := by
    intro π
    have hπ : (good π).card < (k * k + 31) / 32 := hno π
    omega
  have hne : (Finset.univ : Finset (Equiv.Perm (Fin n))).Nonempty := ⟨Equiv.refl _, Finset.mem_univ _⟩
  have hsum_lt : 32 * ∑ π : Equiv.Perm (Fin n), (good π).card < k * k * Fintype.card (Equiv.Perm (Fin n)) := by
    rw [Finset.mul_sum]
    calc ∑ π : Equiv.Perm (Fin n), 32 * (good π).card
        < ∑ _π : Equiv.Perm (Fin n), (k * k) := Finset.sum_lt_sum_of_nonempty hne (fun π _ => hlt π)
      _ = Fintype.card (Equiv.Perm (Fin n)) * (k * k) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = k * k * Fintype.card (Equiv.Perm (Fin n)) := mul_comm _ _
  omega

private def proper3 {n : ℕ} (G : Finset (Finset (Fin n))) : Prop :=
  ∃ c : Fin n → Fin 3, ∀ a ∈ G, ∀ u ∈ a, ∀ v ∈ a, u ≠ v → c u ≠ c v

private lemma fin3_ne_two (x : Fin 3) (h : x ≠ 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp_all

private lemma fin3_eq_of_ne (x a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxa : x ≠ a) (hxb : x ≠ b) : x = c := by
  fin_cases x <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

private lemma exists_chain_step {k : ℕ} (hk : 0 < k) (f : ℕ → Fin 3)
    (h0 : f 0 = 0) (hk1 : f k = 1) (h2 : ∀ t ≤ k, f t ≠ 2) :
    ∃ i : Fin k, f i.val = 0 ∧ f (i.val + 1) = 1 := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; exact ⟨⟨0, Nat.zero_lt_one⟩, h0, hk1⟩
    · have hm0 : 0 < m := Nat.pos_of_ne_zero hm
      have hfm2 : f m ≠ 2 := h2 m (Nat.le_succ m)
      have hfm : f m = 0 ∨ f m = 1 := fin3_ne_two (f m) hfm2
      rcases hfm with hfm0 | hfm1
      · exact ⟨⟨m, Nat.lt_succ_self m⟩, hfm0, hk1⟩
      · obtain ⟨i, hi0, hi1⟩ := ih hm0 hfm1 (fun t ht => h2 t (Nat.le_succ_of_le ht))
        exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi0, hi1⟩

private lemma exists_chain_step_rev {k : ℕ} (hk : 0 < k) (f : ℕ → Fin 3)
    (h0 : f 0 = 1) (hk1 : f k = 0) (h2 : ∀ t ≤ k, f t ≠ 2) :
    ∃ j : Fin k, f j.val = 1 ∧ f (j.val + 1) = 0 := by
  let swap01 : Fin 3 → Fin 3 := fun x => if x = 0 then 1 else if x = 1 then 0 else 2
  have hstep := exists_chain_step hk (fun t => swap01 (f t))
    (by simp [swap01, h0]) (by simp [swap01, hk1])
    (fun t ht => by
      have h := h2 t ht
      dsimp only [swap01]
      generalize hx : f t = x
      rw [hx] at h
      fin_cases x <;> simp_all)
  obtain ⟨j, hj0, hj1⟩ := hstep
  refine ⟨j, ?_, ?_⟩
  · dsimp only [swap01] at hj0
    generalize hx : f j.val = x
    rw [hx] at hj0
    fin_cases x <;> simp_all
  · dsimp only [swap01] at hj1
    generalize hx : f (j.val + 1) = x
    rw [hx] at hj1
    fin_cases x <;> simp_all

private lemma exists_fin3_perm (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ σ : Equiv.Perm (Fin 3), σ a = 0 ∧ σ b = 1 ∧ σ c = 2 := by
  fin_cases a <;> fin_cases b <;> fin_cases c
  all_goals try contradiction
  · exact ⟨Equiv.refl _, rfl, rfl, rfl⟩
  · exact ⟨Equiv.swap 1 2, by decide, by decide, by decide⟩
  · exact ⟨Equiv.swap 0 1, by decide, by decide, by decide⟩
  · exact ⟨(Equiv.swap 0 1).trans (Equiv.swap 1 2), by decide, by decide, by decide⟩
  · exact ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 1), by decide, by decide, by decide⟩
  · exact ⟨Equiv.swap 0 2, by decide, by decide, by decide⟩

private def colOfIdx (k i0 j0 idx : ℕ) : Fin 3 :=
  if idx < k then (if idx = i0 then 2 else 0)
  else if idx < 2 * k then (if idx - k = i0 then 2 else 0)
  else if idx < 3 * k then (if idx - 2 * k = j0 then 2 else 1)
  else if idx < 4 * k then (if idx - 3 * k = j0 then 2 else 1)
  else if idx = 4 * k then 0
  else if idx = 4 * k + 1 then 1
  else if idx = 4 * k + 2 then 2
  else if idx < 5 * k + 2 then (if idx - (4 * k + 2) ≤ i0 then 0 else 1)
  else if idx < 6 * k + 2 then (if idx - (5 * k + 2) ≤ i0 then 2 else 0)
  else if idx < 7 * k + 2 then
    (if idx - (6 * k + 2) < i0 then 1 else if idx - (6 * k + 2) = i0 then 0 else 2)
  else if idx < 8 * k + 1 then (if idx - (7 * k + 1) ≤ j0 then 1 else 0)
  else if idx < 9 * k + 1 then (if idx - (8 * k + 1) ≤ j0 then 2 else 1)
  else if idx < 10 * k + 1 then
    (if idx - (9 * k + 1) < j0 then 0 else if idx - (9 * k + 1) = j0 then 1 else 2)
  else 0

private lemma colOfIdx_uA {k i0 j0 i : ℕ} (hi : i < k) :
    colOfIdx k i0 j0 i = if i = i0 then 2 else 0 := by
  unfold colOfIdx; rw [if_pos hi]

private lemma colOfIdx_uB {k i0 j0 i : ℕ} (hi : i < k) :
    colOfIdx k i0 j0 (k + i) = if i = i0 then 2 else 0 := by
  unfold colOfIdx; rw [if_neg (by omega), if_pos (by omega), show k + i - k = i by omega]

private lemma colOfIdx_vA {k i0 j0 j : ℕ} (hj : j < k) :
    colOfIdx k i0 j0 (2 * k + j) = if j = j0 then 2 else 1 := by
  unfold colOfIdx
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show 2 * k + j - 2 * k = j by omega]

private lemma colOfIdx_vB {k i0 j0 j : ℕ} (hj : j < k) :
    colOfIdx k i0 j0 (3 * k + j) = if j = j0 then 2 else 1 := by
  unfold colOfIdx
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
      show 3 * k + j - 3 * k = j by omega]

private lemma colOfIdx_p0 {k i0 j0 : ℕ} : colOfIdx k i0 j0 (4 * k) = 0 := by
  unfold colOfIdx
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

private lemma colOfIdx_p1 {k i0 j0 : ℕ} : colOfIdx k i0 j0 (4 * k + 1) = 1 := by
  unfold colOfIdx
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos rfl]

private lemma colOfIdx_p2 {k i0 j0 : ℕ} : colOfIdx k i0 j0 (4 * k + 2) = 2 := by
  unfold colOfIdx
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos rfl]

private lemma colOfIdx_rNode {k i0 j0 t : ℕ} (h0 : t ≠ 0) (ht : t < k) :
    colOfIdx k i0 j0 (4 * k + 2 + t) = if t ≤ i0 then 0 else 1 := by
  unfold colOfIdx
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
      show 4 * k + 2 + t - (4 * k + 2) = t by omega]

private lemma colOfIdx_aNode {k i0 j0 i : ℕ} (hi : i < k) :
    colOfIdx k i0 j0 (5 * k + 2 + i) = if i ≤ i0 then 2 else 0 := by
  unfold colOfIdx
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (by omega), show 5 * k + 2 + i - (5 * k + 2) = i by omega]

private lemma colOfIdx_wNode {k i0 j0 i : ℕ} (hi : i < k) :
    colOfIdx k i0 j0 (6 * k + 2 + i) = if i < i0 then 1 else if i = i0 then 0 else 2 := by
  unfold colOfIdx
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos (by omega), show 6 * k + 2 + i - (6 * k + 2) = i by omega]

private lemma colOfIdx_cNode {k i0 j0 t : ℕ} (h0 : t ≠ 0) (ht : t < k) :
    colOfIdx k i0 j0 (7 * k + 1 + t) = if t ≤ j0 then 1 else 0 := by
  unfold colOfIdx
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos (by omega),
      show 7 * k + 1 + t - (7 * k + 1) = t by omega]

private lemma colOfIdx_bNode {k i0 j0 j : ℕ} (hj : j < k) :
    colOfIdx k i0 j0 (8 * k + 1 + j) = if j ≤ j0 then 2 else 1 := by
  unfold colOfIdx
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
      show 8 * k + 1 + j - (8 * k + 1) = j by omega]

private lemma colOfIdx_zNode {k i0 j0 j : ℕ} (hj : j < k) :
    colOfIdx k i0 j0 (9 * k + 1 + j) = if j < j0 then 0 else if j = j0 then 1 else 2 := by
  unfold colOfIdx
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (by omega), show 9 * k + 1 + j - (9 * k + 1) = j by omega]

open Classical in
private lemma exists_intersection_embedding {n k : ℕ} (hn : 33 ≤ n) (hk : 0 < k) (hnk : 12 * k + 5 ≤ n)
    (A : Finset (Finset (Fin n)))
    (hAE : A ⊆ (Finset.univ : Finset (Finset (Fin n))).filter (fun a => a.card = 2))
    (hA : ((Finset.univ : Finset (Finset (Fin n))).filter (fun a => a.card = 2)).card ≤ 4 * A.card)
    (hB : ((Finset.univ : Finset (Finset (Fin n))).filter (fun a => a.card = 2)).card ≤
      4 * (((Finset.univ : Finset (Finset (Fin n))).filter (fun a => a.card = 2)) \ A).card) :
    let d := (k * k + 31) / 32
    ∃ (gA gB : (Fin d → Bool) ↪ Finset (Finset (Fin n))),
      (∀ x, gA x ⊆ A) ∧
      (∀ y, gB y ⊆ ((Finset.univ : Finset (Finset (Fin n))).filter (fun a => a.card = 2)) \ A) ∧
      (∀ x y, proper3 (gA x ∪ gB y) ↔ ∃ t : Fin d, x t = true ∧ y t = true) := by
  intro d
  let E : Finset (Finset (Fin n)) := Finset.univ.filter (fun a => a.card = 2)
  let B : Finset (Finset (Fin n)) := E \ A
  obtain ⟨π, hπ_ge⟩ := exists_aligned_perm hn hk hnk A hAE hA hB

  let uA : Fin k → Fin n := fun i => π ⟨i.val, by omega⟩
  let uB : Fin k → Fin n := fun i => π ⟨k + i.val, by omega⟩
  let vA : Fin k → Fin n := fun j => π ⟨2 * k + j.val, by omega⟩
  let vB : Fin k → Fin n := fun j => π ⟨3 * k + j.val, by omega⟩
  let p0 : Fin n := π ⟨4 * k, by omega⟩
  let p1 : Fin n := π ⟨4 * k + 1, by omega⟩
  let p2 : Fin n := π ⟨4 * k + 2, by omega⟩
  let rNode : ℕ → Fin n := fun t =>
    if h0 : t = 0 then p0
    else if hk' : t < k then π ⟨4 * k + 2 + t, by omega⟩
    else p1
  let aNode : Fin k → Fin n := fun i => π ⟨5 * k + 2 + i.val, by omega⟩
  let wNode : Fin k → Fin n := fun i => π ⟨6 * k + 2 + i.val, by omega⟩
  let cNode : ℕ → Fin n := fun t =>
    if h0 : t = 0 then p1
    else if hk' : t < k then π ⟨7 * k + 1 + t, by omega⟩
    else p0
  let bNode : Fin k → Fin n := fun j => π ⟨8 * k + 1 + j.val, by omega⟩
  let zNode : Fin k → Fin n := fun j => π ⟨9 * k + 1 + j.val, by omega⟩

  let goodSet : Finset (Fin k × Fin k) := Finset.univ.filter (fun ij : Fin k × Fin k =>
    ({uA ij.1, vA ij.2} : Finset (Fin n)) ∈ A ∧ ({uB ij.1, vB ij.2} : Finset (Fin n)) ∈ B)
  have hgood_ge : d ≤ goodSet.card := hπ_ge
  let eGood : Fin goodSet.card ≃ goodSet := (goodSet.equivFin).symm
  let cell : Fin d ↪ Fin k × Fin k :=
    { toFun := fun t => (eGood ⟨t.val, lt_of_lt_of_le t.isLt hgood_ge⟩).val
      inj' := fun t1 t2 h => by
        have h1 : eGood ⟨t1.val, lt_of_lt_of_le t1.isLt hgood_ge⟩ =
            eGood ⟨t2.val, lt_of_lt_of_le t2.isLt hgood_ge⟩ := Subtype.ext h
        have h2 := eGood.injective h1
        exact Fin.ext (congrArg (fun x : Fin goodSet.card => x.val) h2) }
  have hcell_A : ∀ t : Fin d, ({uA (cell t).1, vA (cell t).2} : Finset (Fin n)) ∈ A := fun t =>
    (Finset.mem_filter.mp (eGood ⟨t.val, lt_of_lt_of_le t.isLt hgood_ge⟩).property).2.1
  have hcell_B : ∀ t : Fin d, ({uB (cell t).1, vB (cell t).2} : Finset (Fin n)) ∈ B := fun t =>
    (Finset.mem_filter.mp (eGood ⟨t.val, lt_of_lt_of_le t.isLt hgood_ge⟩).property).2.2

  let mkE : Fin n → Fin n → Finset (Fin n) := fun x y => {x, y}
  let H_anc : Finset (Finset (Fin n)) := {mkE p0 p1, mkE p1 p2, mkE p0 p2}
  let H_row : Finset (Finset (Fin n)) :=
    (Finset.univ.image (fun i : Fin k => mkE (rNode i.val) p2)) ∪
    (Finset.univ.image (fun i : Fin k => mkE (aNode i) (rNode i.val))) ∪
    (Finset.univ.image (fun i : Fin k => mkE (aNode i) p1)) ∪
    (Finset.univ.image (fun i : Fin k => mkE (wNode i) (rNode (i.val + 1)))) ∪
    (Finset.univ.image (fun i : Fin k => mkE (wNode i) (aNode i))) ∪
    (Finset.univ.image (fun i : Fin k => mkE (uA i) (wNode i))) ∪
    (Finset.univ.image (fun i : Fin k => mkE (uA i) p1)) ∪
    (Finset.univ.image (fun i : Fin k => mkE (uB i) (wNode i))) ∪
    (Finset.univ.image (fun i : Fin k => mkE (uB i) p1))
  let H_col : Finset (Finset (Fin n)) :=
    (Finset.univ.image (fun j : Fin k => mkE (cNode j.val) p2)) ∪
    (Finset.univ.image (fun j : Fin k => mkE (bNode j) (cNode j.val))) ∪
    (Finset.univ.image (fun j : Fin k => mkE (bNode j) p0)) ∪
    (Finset.univ.image (fun j : Fin k => mkE (zNode j) (cNode (j.val + 1)))) ∪
    (Finset.univ.image (fun j : Fin k => mkE (zNode j) (bNode j))) ∪
    (Finset.univ.image (fun j : Fin k => mkE (vA j) (zNode j))) ∪
    (Finset.univ.image (fun j : Fin k => mkE (vA j) p0)) ∪
    (Finset.univ.image (fun j : Fin k => mkE (vB j) (zNode j))) ∪
    (Finset.univ.image (fun j : Fin k => mkE (vB j) p0))
  let activePairs : Finset (Fin k × Fin k) := Finset.univ.image cell
  let H_kill : Finset (Finset (Fin n)) :=
    (Finset.univ.filter (fun ij : Fin k × Fin k => ij ∉ activePairs)).image (fun ij => mkE (uA ij.1) (vA ij.2))
  let H0 : Finset (Finset (Fin n)) := H_anc ∪ H_row ∪ H_col ∪ H_kill

  have hpi_ne : ∀ {a b : ℕ} (ha : a < n) (hb : b < n), a ≠ b → π ⟨a, ha⟩ ≠ π ⟨b, hb⟩ := by
    intro a b ha hb hne hEq
    exact hne (congrArg Fin.val (π.injective hEq))
  have hmkE_card : ∀ {x y : Fin n}, x ≠ y → mkE x y ∈ E := fun hxy =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hxy⟩

  have hH0_sub_E : H0 ⊆ E := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · rcases Finset.mem_union.mp he with he | he
      · rcases Finset.mem_union.mp he with he | he
        · simp only [H_anc, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl
          · exact hmkE_card (hpi_ne _ _ (by omega))
          · exact hmkE_card (hpi_ne _ _ (by omega))
          · exact hmkE_card (hpi_ne _ _ (by omega))
        · simp only [H_row, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at he
          rcases he with (((((((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩
          · apply hmkE_card; dsimp only [rNode]; split_ifs <;> exact hpi_ne _ _ (by omega)
          · apply hmkE_card; dsimp only [rNode]; split_ifs <;> exact hpi_ne _ _ (by omega)
          · exact hmkE_card (hpi_ne _ _ (by omega))
          · apply hmkE_card; dsimp only [rNode]; split_ifs <;> exact hpi_ne _ _ (by omega)
          · exact hmkE_card (hpi_ne _ _ (by omega))
          · exact hmkE_card (hpi_ne _ _ (by omega))
          · exact hmkE_card (hpi_ne _ _ (by omega))
          · exact hmkE_card (hpi_ne _ _ (by omega))
          · exact hmkE_card (hpi_ne _ _ (by omega))
      · simp only [H_col, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at he
        rcases he with (((((((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
        · apply hmkE_card; dsimp only [cNode]; split_ifs <;> exact hpi_ne _ _ (by omega)
        · apply hmkE_card; dsimp only [cNode]; split_ifs <;> exact hpi_ne _ _ (by omega)
        · exact hmkE_card (hpi_ne _ _ (by omega))
        · apply hmkE_card; dsimp only [cNode]; split_ifs <;> exact hpi_ne _ _ (by omega)
        · exact hmkE_card (hpi_ne _ _ (by omega))
        · exact hmkE_card (hpi_ne _ _ (by omega))
        · exact hmkE_card (hpi_ne _ _ (by omega))
        · exact hmkE_card (hpi_ne _ _ (by omega))
        · exact hmkE_card (hpi_ne _ _ (by omega))
    · simp only [H_kill, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases he with ⟨⟨i, j⟩, _, rfl⟩
      exact hmkE_card (hpi_ne _ _ (by omega))

  have hpi_idx_lt : ∀ x y : Fin n, ∀ a b : ℕ, (ha : a < n) → (hb : b < n) →
      mkE (π ⟨a, ha⟩) (π ⟨b, hb⟩) = mkE x y →
      (x = π ⟨a, ha⟩ ∧ y = π ⟨b, hb⟩) ∨ (x = π ⟨b, hb⟩ ∧ y = π ⟨a, ha⟩) := by
    intro x y a b ha hb hEq
    dsimp only [mkE] at hEq
    have hx : x ∈ ({π ⟨a, ha⟩, π ⟨b, hb⟩} : Finset (Fin n)) := by rw [hEq]; simp
    have hy : y ∈ ({π ⟨a, ha⟩, π ⟨b, hb⟩} : Finset (Fin n)) := by rw [hEq]; simp
    have ha_in : π ⟨a, ha⟩ ∈ ({x, y} : Finset (Fin n)) := by rw [← hEq]; simp
    have hb_in : π ⟨b, hb⟩ ∈ ({x, y} : Finset (Fin n)) := by rw [← hEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ha_in hb_in
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rcases hb_in with h | h <;> exact Or.inl ⟨rfl, h.symm⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · rcases ha_in with h | h <;> exact Or.inl ⟨h.symm, rfl⟩
  have hpair_eq_iff : ∀ {a1 b1 a2 b2 : ℕ} (ha1 : a1 < n) (hb1 : b1 < n) (ha2 : a2 < n) (hb2 : b2 < n),
      mkE (π ⟨a1, ha1⟩) (π ⟨b1, hb1⟩) = mkE (π ⟨a2, ha2⟩) (π ⟨b2, hb2⟩) →
      (a1 = a2 ∧ b1 = b2) ∨ (a1 = b2 ∧ b1 = a2) := by
    intro a1 b1 a2 b2 ha1 hb1 ha2 hb2 hEq
    rcases hpi_idx_lt _ _ a1 b1 ha1 hb1 hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨congrArg Fin.val (π.injective h1.symm), congrArg Fin.val (π.injective h2.symm)⟩
    · right; exact ⟨congrArg Fin.val (π.injective h2.symm), congrArg Fin.val (π.injective h1.symm)⟩
  have heA_not_H0 : ∀ t : Fin d, mkE (uA (cell t).1) (vA (cell t).2) ∉ H0 := by
    intro t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · rcases Finset.mem_union.mp ht with ht | ht
      · rcases Finset.mem_union.mp ht with ht | ht
        · simp only [H_anc, Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with ht | ht | ht
          · have := hpair_eq_iff _ _ _ _ ht; omega
          · have := hpair_eq_iff _ _ _ _ ht; omega
          · have := hpair_eq_iff _ _ _ _ ht; omega
        · simp only [H_row, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at ht
          rcases ht with (((((((⟨i, ht⟩ | ⟨i, ht⟩) | ⟨i, ht⟩) | ⟨i, ht⟩) | ⟨i, ht⟩) | ⟨i, ht⟩) | ⟨i, ht⟩) | ⟨i, ht⟩) | ⟨i, ht⟩
          · dsimp only [rNode] at ht; split_ifs at ht <;> (have := hpair_eq_iff _ _ _ _ ht; omega)
          · dsimp only [rNode] at ht; split_ifs at ht <;> (have := hpair_eq_iff _ _ _ _ ht; omega)
          · have := hpair_eq_iff _ _ _ _ ht; omega
          · dsimp only [rNode] at ht; split_ifs at ht <;> (have := hpair_eq_iff _ _ _ _ ht; omega)
          · have := hpair_eq_iff _ _ _ _ ht; omega
          · have := hpair_eq_iff _ _ _ _ ht; omega
          · have := hpair_eq_iff _ _ _ _ ht; omega
          · have := hpair_eq_iff _ _ _ _ ht; omega
          · have := hpair_eq_iff _ _ _ _ ht; omega
      · simp only [H_col, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at ht
        rcases ht with (((((((⟨j, ht⟩ | ⟨j, ht⟩) | ⟨j, ht⟩) | ⟨j, ht⟩) | ⟨j, ht⟩) | ⟨j, ht⟩) | ⟨j, ht⟩) | ⟨j, ht⟩) | ⟨j, ht⟩
        · dsimp only [cNode] at ht; split_ifs at ht <;> (have := hpair_eq_iff _ _ _ _ ht; omega)
        · dsimp only [cNode] at ht; split_ifs at ht <;> (have := hpair_eq_iff _ _ _ _ ht; omega)
        · have := hpair_eq_iff _ _ _ _ ht; omega
        · dsimp only [cNode] at ht; split_ifs at ht <;> (have := hpair_eq_iff _ _ _ _ ht; omega)
        · have := hpair_eq_iff _ _ _ _ ht; omega
        · have := hpair_eq_iff _ _ _ _ ht; omega
        · have := hpair_eq_iff _ _ _ _ ht; omega
        · have := hpair_eq_iff _ _ _ _ ht; omega
        · have := hpair_eq_iff _ _ _ _ ht; omega
    · simp only [H_kill, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rcases ht with ⟨⟨i, j⟩, hij, ht⟩
      dsimp only at ht
      have h := hpair_eq_iff _ _ _ _ ht
      have h1 : i = (cell t).1 ∧ j = (cell t).2 := by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨Fin.ext h1, Fin.ext (by omega)⟩
        · omega
      exact hij (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, Prod.ext h1.1.symm h1.2.symm⟩)
  have heB_not_H0 : ∀ t : Fin d, mkE (uB (cell t).1) (vB (cell t).2) ∉ H0 := by
    intro t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · rcases Finset.mem_union.mp ht with ht | ht
      · rcases Finset.mem_union.mp ht with ht | ht
        · simp only [H_anc, Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with ht | ht | ht
          · have := hpair_eq_iff _ _ _ _ ht; omega
          · have := hpair_eq_iff _ _ _ _ ht; omega
          · have := hpair_eq_iff _ _ _ _ ht; omega
        · simp only [H_row, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at ht
          rcases ht with (((((((⟨i, ht⟩ | ⟨i, ht⟩) | ⟨i, ht⟩) | ⟨i, ht⟩) | ⟨i, ht⟩) | ⟨i, ht⟩) | ⟨i, ht⟩) | ⟨i, ht⟩) | ⟨i, ht⟩
          · dsimp only [rNode] at ht; split_ifs at ht <;> (have := hpair_eq_iff _ _ _ _ ht; omega)
          · dsimp only [rNode] at ht; split_ifs at ht <;> (have := hpair_eq_iff _ _ _ _ ht; omega)
          · have := hpair_eq_iff _ _ _ _ ht; omega
          · dsimp only [rNode] at ht; split_ifs at ht <;> (have := hpair_eq_iff _ _ _ _ ht; omega)
          · have := hpair_eq_iff _ _ _ _ ht; omega
          · have := hpair_eq_iff _ _ _ _ ht; omega
          · have := hpair_eq_iff _ _ _ _ ht; omega
          · have := hpair_eq_iff _ _ _ _ ht; omega
          · have := hpair_eq_iff _ _ _ _ ht; omega
      · simp only [H_col, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at ht
        rcases ht with (((((((⟨j, ht⟩ | ⟨j, ht⟩) | ⟨j, ht⟩) | ⟨j, ht⟩) | ⟨j, ht⟩) | ⟨j, ht⟩) | ⟨j, ht⟩) | ⟨j, ht⟩) | ⟨j, ht⟩
        · dsimp only [cNode] at ht; split_ifs at ht <;> (have := hpair_eq_iff _ _ _ _ ht; omega)
        · dsimp only [cNode] at ht; split_ifs at ht <;> (have := hpair_eq_iff _ _ _ _ ht; omega)
        · have := hpair_eq_iff _ _ _ _ ht; omega
        · dsimp only [cNode] at ht; split_ifs at ht <;> (have := hpair_eq_iff _ _ _ _ ht; omega)
        · have := hpair_eq_iff _ _ _ _ ht; omega
        · have := hpair_eq_iff _ _ _ _ ht; omega
        · have := hpair_eq_iff _ _ _ _ ht; omega
        · have := hpair_eq_iff _ _ _ _ ht; omega
        · have := hpair_eq_iff _ _ _ _ ht; omega
    · simp only [H_kill, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rcases ht with ⟨⟨i, j⟩, _, ht⟩
      have := hpair_eq_iff _ _ _ _ ht; omega
  have heA_inj : Function.Injective (fun t : Fin d => mkE (uA (cell t).1) (vA (cell t).2)) := by
    intro t1 t2 h
    have h1 := hpair_eq_iff _ _ _ _ h
    rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact cell.injective (Prod.ext (Fin.ext ha) (Fin.ext (by omega)))
    · omega
  have heB_inj : Function.Injective (fun t : Fin d => mkE (uB (cell t).1) (vB (cell t).2)) := by
    intro t1 t2 h
    have h1 := hpair_eq_iff _ _ _ _ h
    rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact cell.injective (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    · omega

  let H0_A : Finset (Finset (Fin n)) := H0 ∩ A
  let H0_B : Finset (Finset (Fin n)) := H0 ∩ B
  have hH0_union : H0_A ∪ H0_B = H0 := by
    ext e
    simp only [H0_A, H0_B, B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h
    · intro h
      by_cases hA' : e ∈ A
      · left; exact ⟨h, hA'⟩
      · right; exact ⟨h, hH0_sub_E h, hA'⟩
  let gA_fn : (Fin d → Bool) → Finset (Finset (Fin n)) := fun x =>
    H0_A ∪ (Finset.univ.filter (fun t : Fin d => x t = false)).image (fun t => mkE (uA (cell t).1) (vA (cell t).2))
  let gB_fn : (Fin d → Bool) → Finset (Finset (Fin n)) := fun y =>
    H0_B ∪ (Finset.univ.filter (fun t : Fin d => y t = false)).image (fun t => mkE (uB (cell t).1) (vB (cell t).2))
  have hgA_inj : Function.Injective gA_fn := by
    intro x1 x2 hEq
    funext t
    have hmem : ∀ x : Fin d → Bool, mkE (uA (cell t).1) (vA (cell t).2) ∈ gA_fn x ↔ x t = false := by
      intro x
      simp only [gA_fn, H0_A, Finset.mem_union, Finset.mem_inter, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro (⟨hH, _⟩ | ⟨t', ht', hE'⟩)
        · exact (heA_not_H0 t hH).elim
        · rw [heA_inj hE'] at ht'; exact ht'
      · intro hx; right; exact ⟨t, hx, rfl⟩
    have hiff : x1 t = false ↔ x2 t = false := by rw [← hmem x1, ← hmem x2, hEq]
    cases hx1 : x1 t <;> cases hx2 : x2 t <;> simp_all
  have hgB_inj : Function.Injective gB_fn := by
    intro y1 y2 hEq
    funext t
    have hmem : ∀ y : Fin d → Bool, mkE (uB (cell t).1) (vB (cell t).2) ∈ gB_fn y ↔ y t = false := by
      intro y
      simp only [gB_fn, H0_B, Finset.mem_union, Finset.mem_inter, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro (⟨hH, _⟩ | ⟨t', ht', hE'⟩)
        · exact (heB_not_H0 t hH).elim
        · rw [heB_inj hE'] at ht'; exact ht'
      · intro hy; right; exact ⟨t, hy, rfl⟩
    have hiff : y1 t = false ↔ y2 t = false := by rw [← hmem y1, ← hmem y2, hEq]
    cases hy1 : y1 t <;> cases hy2 : y2 t <;> simp_all
  refine ⟨⟨gA_fn, hgA_inj⟩, ⟨gB_fn, hgB_inj⟩, ?_, ?_, ?_⟩
  · intro x e he
    dsimp only [Function.Embedding.coeFn_mk] at he
    simp only [gA_fn, H0_A, Finset.mem_union, Finset.mem_inter, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at he
    rcases he with ⟨_, h⟩ | ⟨t, _, rfl⟩
    · exact h
    · exact hcell_A t
  · intro y e he
    dsimp only [Function.Embedding.coeFn_mk] at he
    simp only [gB_fn, H0_B, Finset.mem_union, Finset.mem_inter, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at he
    rcases he with ⟨_, h⟩ | ⟨t, _, rfl⟩
    · exact h
    · exact hcell_B t
  · intro x y
    dsimp only [Function.Embedding.coeFn_mk]
    constructor
    ·
      rintro ⟨f, hf⟩
      have hedge : ∀ e ∈ H0, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → f u ≠ f v := by
        intro e he u hu v hv huv
        apply hf e _ u hu v hv huv
        rw [← hH0_union] at he
        rcases Finset.mem_union.mp he with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ h2)
      have hne_pair : ∀ x y : Fin n, mkE x y ∈ H0 → x ≠ y → f x ≠ f y := fun a b hab hne =>
        hedge (mkE a b) hab a (by simp [mkE]) b (by simp [mkE]) hne
      have hp01 : f p0 ≠ f p1 := hne_pair p0 p1 (by simp [H0, H_anc]) (hpi_ne _ _ (by omega))
      have hp12 : f p1 ≠ f p2 := hne_pair p1 p2 (by simp [H0, H_anc]) (hpi_ne _ _ (by omega))
      have hp02 : f p0 ≠ f p2 := hne_pair p0 p2 (by simp [H0, H_anc]) (hpi_ne _ _ (by omega))
      obtain ⟨σ, hσ0, hσ1, hσ2⟩ := exists_fin3_perm (f p0) (f p1) (f p2) hp01 hp02 hp12
      let g : Fin n → Fin 3 := fun v => σ (f v)
      have hg_ne : ∀ a b : Fin n, mkE a b ∈ H0 → a ≠ b → g a ≠ g b := fun a b hab hne hEq =>
        hne_pair a b hab hne (σ.injective hEq)
      have gp0 : g p0 = 0 := hσ0
      have gp1 : g p1 = 1 := hσ1
      have gp2 : g p2 = 2 := hσ2

      have hr2 : ∀ t ≤ k, g (rNode t) ≠ 2 := by
        intro t ht
        by_cases htk : t < k
        · rw [← gp2]
          apply hg_ne (rNode t) p2
          · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
            simp only [H_row, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
            left; left; left; left; left; left; left; left; exact ⟨⟨t, htk⟩, rfl⟩
          · dsimp only [rNode]; split_ifs <;> exact hpi_ne _ _ (by omega)
        · have hteq : t = k := by omega
          rw [hteq]
          have hrk : rNode k = p1 := by dsimp only [rNode]; rw [dif_neg (by omega), dif_neg (by omega)]
          rw [hrk, gp1]; decide
      have hr0 : g (rNode 0) = 0 := by dsimp only [rNode]; rw [dif_pos rfl]; exact gp0
      have hrk : g (rNode k) = 1 := by dsimp only [rNode]; rw [dif_neg (by omega), dif_neg (by omega)]; exact gp1
      obtain ⟨i, hi0, hi1⟩ := exists_chain_step hk (fun t => g (rNode t)) hr0 hrk hr2
      have hga : g (aNode i) = 2 := by
        have h1 : g (aNode i) ≠ 0 := by
          rw [← hi0]; apply hg_ne _ _ _ (by dsimp only [rNode]; split_ifs <;> exact hpi_ne _ _ (by omega))
          refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
          simp only [H_row, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          left; left; left; left; left; left; left; right; exact ⟨i, rfl⟩
        have h2 : g (aNode i) ≠ 1 := by
          rw [← gp1]; apply hg_ne _ _ _ (hpi_ne _ _ (by omega))
          refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
          simp only [H_row, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          left; left; left; left; left; left; right; exact ⟨i, rfl⟩
        exact fin3_eq_of_ne _ 0 1 2 (by decide) (by decide) (by decide) h1 h2
      have hgw : g (wNode i) = 0 := by
        have h1 : g (wNode i) ≠ 1 := by
          rw [← hi1]; apply hg_ne _ _ _ (by dsimp only [rNode]; split_ifs <;> exact hpi_ne _ _ (by omega))
          refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
          simp only [H_row, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          left; left; left; left; left; right; exact ⟨i, rfl⟩
        have h2 : g (wNode i) ≠ 2 := by
          rw [← hga]; apply hg_ne _ _ _ (hpi_ne _ _ (by omega))
          refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
          simp only [H_row, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          left; left; left; left; right; exact ⟨i, rfl⟩
        exact fin3_eq_of_ne _ 1 2 0 (by decide) (by decide) (by decide) h1 h2
      have hguA : g (uA i) = 2 := by
        have h1 : g (uA i) ≠ 0 := by
          rw [← hgw]; apply hg_ne _ _ _ (hpi_ne _ _ (by omega))
          refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
          simp only [H_row, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          left; left; left; right; exact ⟨i, rfl⟩
        have h2 : g (uA i) ≠ 1 := by
          rw [← gp1]; apply hg_ne _ _ _ (hpi_ne _ _ (by omega))
          refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
          simp only [H_row, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          left; left; right; exact ⟨i, rfl⟩
        exact fin3_eq_of_ne _ 0 1 2 (by decide) (by decide) (by decide) h1 h2
      have hguB : g (uB i) = 2 := by
        have h1 : g (uB i) ≠ 0 := by
          rw [← hgw]; apply hg_ne _ _ _ (hpi_ne _ _ (by omega))
          refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
          simp only [H_row, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          left; right; exact ⟨i, rfl⟩
        have h2 : g (uB i) ≠ 1 := by
          rw [← gp1]; apply hg_ne _ _ _ (hpi_ne _ _ (by omega))
          refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
          simp only [H_row, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          right; exact ⟨i, rfl⟩
        exact fin3_eq_of_ne _ 0 1 2 (by decide) (by decide) (by decide) h1 h2

      have hc2 : ∀ t ≤ k, g (cNode t) ≠ 2 := by
        intro t ht
        by_cases htk : t < k
        · rw [← gp2]
          apply hg_ne (cNode t) p2
          · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
            simp only [H_col, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
            left; left; left; left; left; left; left; left; exact ⟨⟨t, htk⟩, rfl⟩
          · dsimp only [cNode]; split_ifs <;> exact hpi_ne _ _ (by omega)
        · have hteq : t = k := by omega
          rw [hteq]
          have hck : cNode k = p0 := by dsimp only [cNode]; rw [dif_neg (by omega), dif_neg (by omega)]
          rw [hck, gp0]; decide
      have hc0 : g (cNode 0) = 1 := by dsimp only [cNode]; rw [dif_pos rfl]; exact gp1
      have hck : g (cNode k) = 0 := by dsimp only [cNode]; rw [dif_neg (by omega), dif_neg (by omega)]; exact gp0
      obtain ⟨j, hj1, hj0⟩ := exists_chain_step_rev hk (fun t => g (cNode t)) hc0 hck hc2
      have hgb : g (bNode j) = 2 := by
        have h1 : g (bNode j) ≠ 1 := by
          rw [← hj1]; apply hg_ne _ _ _ (by dsimp only [cNode]; split_ifs <;> exact hpi_ne _ _ (by omega))
          refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          simp only [H_col, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          left; left; left; left; left; left; left; right; exact ⟨j, rfl⟩
        have h2 : g (bNode j) ≠ 0 := by
          rw [← gp0]; apply hg_ne _ _ _ (hpi_ne _ _ (by omega))
          refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          simp only [H_col, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          left; left; left; left; left; left; right; exact ⟨j, rfl⟩
        exact fin3_eq_of_ne _ 1 0 2 (by decide) (by decide) (by decide) h1 h2
      have hgz : g (zNode j) = 1 := by
        have h1 : g (zNode j) ≠ 0 := by
          rw [← hj0]; apply hg_ne _ _ _ (by dsimp only [cNode]; split_ifs <;> exact hpi_ne _ _ (by omega))
          refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          simp only [H_col, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          left; left; left; left; left; right; exact ⟨j, rfl⟩
        have h2 : g (zNode j) ≠ 2 := by
          rw [← hgb]; apply hg_ne _ _ _ (hpi_ne _ _ (by omega))
          refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          simp only [H_col, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          left; left; left; left; right; exact ⟨j, rfl⟩
        exact fin3_eq_of_ne _ 0 2 1 (by decide) (by decide) (by decide) h1 h2
      have hgvA : g (vA j) = 2 := by
        have h1 : g (vA j) ≠ 1 := by
          rw [← hgz]; apply hg_ne _ _ _ (hpi_ne _ _ (by omega))
          refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          simp only [H_col, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          left; left; left; right; exact ⟨j, rfl⟩
        have h2 : g (vA j) ≠ 0 := by
          rw [← gp0]; apply hg_ne _ _ _ (hpi_ne _ _ (by omega))
          refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          simp only [H_col, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          left; left; right; exact ⟨j, rfl⟩
        exact fin3_eq_of_ne _ 1 0 2 (by decide) (by decide) (by decide) h1 h2
      have hgvB : g (vB j) = 2 := by
        have h1 : g (vB j) ≠ 1 := by
          rw [← hgz]; apply hg_ne _ _ _ (hpi_ne _ _ (by omega))
          refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          simp only [H_col, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          left; right; exact ⟨j, rfl⟩
        have h2 : g (vB j) ≠ 0 := by
          rw [← gp0]; apply hg_ne _ _ _ (hpi_ne _ _ (by omega))
          refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          simp only [H_col, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          right; exact ⟨j, rfl⟩
        exact fin3_eq_of_ne _ 1 0 2 (by decide) (by decide) (by decide) h1 h2

      have hij_act : (i, j) ∈ activePairs := by
        by_contra hnot
        have hkill : mkE (uA i) (vA j) ∈ H0 := by
          refine Finset.mem_union_right _ ?_
          exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩, rfl⟩
        exact hg_ne (uA i) (vA j) hkill (hpi_ne _ _ (by omega)) (hguA.trans hgvA.symm)
      obtain ⟨t, _, ht_eq⟩ := Finset.mem_image.mp hij_act
      have hti : (cell t).1 = i := congrArg Prod.fst ht_eq
      have htj : (cell t).2 = j := congrArg Prod.snd ht_eq
      refine ⟨t, ?_, ?_⟩
      · by_contra hx
        have hxf : x t = false := by cases h : x t <;> simp_all
        have hmem : mkE (uA i) (vA j) ∈ gA_fn x ∪ gB_fn y := by
          refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxf⟩, by rw [hti, htj]⟩
        have hne := hf _ hmem (uA i) (by simp [mkE]) (vA j) (by simp [mkE]) (hpi_ne _ _ (by omega))
        exact hne (σ.injective (hguA.trans hgvA.symm))
      · by_contra hy
        have hyf : y t = false := by cases h : y t <;> simp_all
        have hmem : mkE (uB i) (vB j) ∈ gA_fn x ∪ gB_fn y := by
          refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
          exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyf⟩, by rw [hti, htj]⟩
        have hne := hf _ hmem (uB i) (by simp [mkE]) (vB j) (by simp [mkE]) (hpi_ne _ _ (by omega))
        exact hne (σ.injective (hguB.trans hgvB.symm))
    ·
      rintro ⟨t0, hxt0, hyt0⟩
      let i0 : Fin k := (cell t0).1
      let j0 : Fin k := (cell t0).2
      let col : Fin n → Fin 3 := fun v => colOfIdx k i0.val j0.val (π.symm v).val
      have hcol_pi : ∀ (a : ℕ) (ha : a < n), col (π ⟨a, ha⟩) = colOfIdx k i0.val j0.val a := fun a ha => by
        dsimp only [col]; rw [Equiv.symm_apply_apply]
      have hpair_ok : ∀ {u v : Fin n}, col u ≠ col v →
          ∀ x ∈ mkE u v, ∀ y ∈ mkE u v, x ≠ y → col x ≠ col y := by
        intro u v huv a ha b hb hab
        simp only [mkE, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact huv
        · exact huv.symm
        · exact (hab rfl).elim
      have hcol_uA : ∀ i : Fin k, col (uA i) = if i.val = i0.val then 2 else 0 := fun i => by
        rw [hcol_pi]; exact colOfIdx_uA i.isLt
      have hcol_uB : ∀ i : Fin k, col (uB i) = if i.val = i0.val then 2 else 0 := fun i => by
        rw [hcol_pi]; exact colOfIdx_uB i.isLt
      have hcol_vA : ∀ j : Fin k, col (vA j) = if j.val = j0.val then 2 else 1 := fun j => by
        rw [hcol_pi]; exact colOfIdx_vA j.isLt
      have hcol_vB : ∀ j : Fin k, col (vB j) = if j.val = j0.val then 2 else 1 := fun j => by
        rw [hcol_pi]; exact colOfIdx_vB j.isLt
      have hcol_p0 : col p0 = 0 := by rw [hcol_pi]; exact colOfIdx_p0
      have hcol_p1 : col p1 = 1 := by rw [hcol_pi]; exact colOfIdx_p1
      have hcol_p2 : col p2 = 2 := by rw [hcol_pi]; exact colOfIdx_p2
      have hcol_rNode : ∀ t ≤ k, col (rNode t) = if t ≤ i0.val then 0 else 1 := by
        intro t ht
        dsimp only [rNode]
        by_cases h0 : t = 0
        · rw [dif_pos h0, h0, hcol_p0, if_pos (Nat.zero_le _)]
        · rw [dif_neg h0]
          by_cases htk : t < k
          · rw [dif_pos htk, hcol_pi]; exact colOfIdx_rNode h0 htk
          · rw [dif_neg htk, hcol_p1]
            have hteq : t = k := by omega
            rw [hteq, if_neg (by omega)]
      have hcol_aNode : ∀ i : Fin k, col (aNode i) = if i.val ≤ i0.val then 2 else 0 := fun i => by
        rw [hcol_pi]; exact colOfIdx_aNode i.isLt
      have hcol_wNode : ∀ i : Fin k, col (wNode i) =
          if i.val < i0.val then 1 else if i.val = i0.val then 0 else 2 := fun i => by
        rw [hcol_pi]; exact colOfIdx_wNode i.isLt
      have hcol_cNode : ∀ t ≤ k, col (cNode t) = if t ≤ j0.val then 1 else 0 := by
        intro t ht
        dsimp only [cNode]
        by_cases h0 : t = 0
        · rw [dif_pos h0, h0, hcol_p1, if_pos (Nat.zero_le _)]
        · rw [dif_neg h0]
          by_cases htk : t < k
          · rw [dif_pos htk, hcol_pi]; exact colOfIdx_cNode h0 htk
          · rw [dif_neg htk, hcol_p0]
            have hteq : t = k := by omega
            rw [hteq, if_neg (by omega)]
      have hcol_bNode : ∀ j : Fin k, col (bNode j) = if j.val ≤ j0.val then 2 else 1 := fun j => by
        rw [hcol_pi]; exact colOfIdx_bNode j.isLt
      have hcol_zNode : ∀ j : Fin k, col (zNode j) =
          if j.val < j0.val then 0 else if j.val = j0.val then 1 else 2 := fun j => by
        rw [hcol_pi]; exact colOfIdx_zNode j.isLt
      have hgrid_ne : ∀ (i j : Fin k), (i, j) ≠ (i0, j0) →
          col (uA i) ≠ col (vA j) ∧ col (uB i) ≠ col (vB j) := by
        intro i j hne
        rw [hcol_uA, hcol_vA, hcol_uB, hcol_vB]
        by_cases hi : i.val = i0.val <;> by_cases hj : j.val = j0.val
        · exact (hne (Prod.ext (Fin.ext hi) (Fin.ext hj))).elim
        · simp [hi, hj]
        · simp [hi, hj]
        · simp [hi, hj]
      refine ⟨col, fun e he => ?_⟩

      have he_cases : e ∈ H0 ∨
          (∃ t : Fin d, x t = false ∧ e = mkE (uA (cell t).1) (vA (cell t).2)) ∨
          (∃ t : Fin d, y t = false ∧ e = mkE (uB (cell t).1) (vB (cell t).2)) := by
        simp only [gA_fn, gB_fn, H0_A, H0_B, Finset.mem_union, Finset.mem_inter, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and] at he
        rcases he with (⟨h1, _⟩ | ⟨t, ht, rfl⟩) | (⟨h1, _⟩ | ⟨t, ht, rfl⟩)
        · left; exact h1
        · right; left; exact ⟨t, ht, rfl⟩
        · left; exact h1
        · right; right; exact ⟨t, ht, rfl⟩
      rcases he_cases with hH | ⟨t, hxt, rfl⟩ | ⟨t, hyt, rfl⟩
      · rcases Finset.mem_union.mp hH with hH | hH
        · rcases Finset.mem_union.mp hH with hH | hH
          · rcases Finset.mem_union.mp hH with hH | hH
            · simp only [H_anc, Finset.mem_insert, Finset.mem_singleton] at hH
              rcases hH with rfl | rfl | rfl
              · exact hpair_ok (by rw [hcol_p0, hcol_p1]; decide)
              · exact hpair_ok (by rw [hcol_p1, hcol_p2]; decide)
              · exact hpair_ok (by rw [hcol_p0, hcol_p2]; decide)
            · simp only [H_row, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hH
              rcases hH with (((((((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩
              · exact hpair_ok (by rw [hcol_rNode i.val (by omega), hcol_p2]; split_ifs <;> decide)
              · exact hpair_ok (by rw [hcol_aNode, hcol_rNode i.val (by omega)]; split_ifs <;> decide)
              · exact hpair_ok (by rw [hcol_aNode, hcol_p1]; split_ifs <;> decide)
              · exact hpair_ok (by rw [hcol_wNode, hcol_rNode (i.val + 1) (by omega)]; split_ifs <;> first | decide | omega)
              · exact hpair_ok (by rw [hcol_wNode, hcol_aNode]; split_ifs <;> first | decide | omega)
              · exact hpair_ok (by rw [hcol_uA, hcol_wNode]; split_ifs <;> first | decide | omega)
              · exact hpair_ok (by rw [hcol_uA, hcol_p1]; split_ifs <;> decide)
              · exact hpair_ok (by rw [hcol_uB, hcol_wNode]; split_ifs <;> first | decide | omega)
              · exact hpair_ok (by rw [hcol_uB, hcol_p1]; split_ifs <;> decide)
          · simp only [H_col, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hH
            rcases hH with (((((((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
            · exact hpair_ok (by rw [hcol_cNode j.val (by omega), hcol_p2]; split_ifs <;> decide)
            · exact hpair_ok (by rw [hcol_bNode, hcol_cNode j.val (by omega)]; split_ifs <;> decide)
            · exact hpair_ok (by rw [hcol_bNode, hcol_p0]; split_ifs <;> decide)
            · exact hpair_ok (by rw [hcol_zNode, hcol_cNode (j.val + 1) (by omega)]; split_ifs <;> first | decide | omega)
            · exact hpair_ok (by rw [hcol_zNode, hcol_bNode]; split_ifs <;> first | decide | omega)
            · exact hpair_ok (by rw [hcol_vA, hcol_zNode]; split_ifs <;> first | decide | omega)
            · exact hpair_ok (by rw [hcol_vA, hcol_p0]; split_ifs <;> decide)
            · exact hpair_ok (by rw [hcol_vB, hcol_zNode]; split_ifs <;> first | decide | omega)
            · exact hpair_ok (by rw [hcol_vB, hcol_p0]; split_ifs <;> decide)
        · simp only [H_kill, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hH
          rcases hH with ⟨⟨i, j⟩, hij, rfl⟩
          apply hpair_ok
          have hne : (i, j) ≠ (i0, j0) := fun h => hij (by rw [h]; exact Finset.mem_image.mpr ⟨t0, Finset.mem_univ _, rfl⟩)
          exact (hgrid_ne i j hne).1
      · apply hpair_ok
        have hne : cell t ≠ (i0, j0) := fun h => by
          have ht : t = t0 := cell.injective h
          rw [ht, hxt0] at hxt; cases hxt
        exact (hgrid_ne _ _ hne).1
      · apply hpair_ok
        have hne : cell t ≠ (i0, j0) := fun h => by
          have ht : t = t0 := cell.injective h
          rw [ht, hyt0] at hyt; cases hyt
        exact (hgrid_ne _ _ hne).2

private lemma choose_mod_zmod {p e : ℕ} [Fact p.Prime] (a r : ℕ) (hr : r < p ^ e) :
    ((a.choose r : ℕ) : ZMod p) = (((a % p ^ e).choose r : ℕ) : ZMod p) := by
  let Q := p ^ e
  have hQpos : 0 < Q := pow_pos (Fact.out : p.Prime).pos e
  have hdiv : a = Q * (a / Q) + a % Q := (Nat.div_add_mod a Q).symm
  let P1 : Polynomial (ZMod p) := (1 + Polynomial.X) ^ a
  have hcoeff : ∀ m : ℕ, ((1 + Polynomial.X : Polynomial (ZMod p)) ^ m).coeff r = ((m.choose r : ℕ) : ZMod p) := by
    intro m
    rw [add_comm, add_pow, ← Polynomial.lcoeff_apply, map_sum]
    simp only [one_pow, mul_one, Polynomial.lcoeff_apply, Polynomial.coeff_mul_natCast,
      Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single r]
    · by_cases hrm : r ≤ m
      · simp
      · have hnot : r ∉ Finset.range (m + 1) := by rw [Finset.mem_range]; omega
        simp [Nat.choose_eq_zero_of_lt (by omega : m < r)]
    · intro b _ hbr; rw [if_neg hbr.symm, zero_mul]
    · intro hnot
      have hlt : m < r := by rw [Finset.mem_range] at hnot; omega
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
  rw [← hcoeff a, ← hcoeff (a % Q)]
  have hpow : (1 + Polynomial.X : Polynomial (ZMod p)) ^ a =
      ((1 + Polynomial.X ^ Q) ^ (a / Q)) * ((1 + Polynomial.X) ^ (a % Q)) := by
    conv_lhs => rw [hdiv, pow_add, pow_mul]
    congr 2
    have hch := add_pow_char_pow (1 : Polynomial (ZMod p)) Polynomial.X p e
    simpa only [one_pow] using hch
  rw [hpow, Polynomial.coeff_mul]
  have hcoeff_Q : ∀ k : ℕ, k ≤ r →
      ((1 + Polynomial.X ^ Q : Polynomial (ZMod p)) ^ (a / Q)).coeff k = if k = 0 then 1 else 0 := by
    intro k hk
    rw [add_comm, add_pow, ← Polynomial.lcoeff_apply, map_sum]
    simp only [one_pow, mul_one, Polynomial.lcoeff_apply, Polynomial.coeff_mul_natCast,
      ← pow_mul, Polynomial.coeff_X_pow]
    by_cases hk0 : k = 0
    · subst hk0
      rw [if_pos rfl, Finset.sum_eq_single 0]
      · simp
      · intro b _ hb0
        have : Q * b ≠ 0 := Nat.mul_ne_zero (ne_of_gt hQpos) hb0
        rw [if_neg this.symm, zero_mul]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
    · rw [if_neg hk0]
      apply Finset.sum_eq_zero; intro b _
      have hne : k ≠ Q * b := by
        intro hEq
        cases b with
        | zero => simp at hEq; exact hk0 hEq
        | succ b' =>
          have : Q ≤ Q * (b' + 1) := Nat.le_mul_of_pos_right Q (Nat.succ_pos _)
          omega
      rw [if_neg hne, zero_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun x y => ((1 + Polynomial.X ^ Q : Polynomial (ZMod p)) ^ (a / Q)).coeff x *
      ((1 + Polynomial.X : Polynomial (ZMod p)) ^ (a % Q)).coeff y),
    Finset.sum_range_succ']
  have hzero : ∑ u ∈ Finset.range r,
      ((1 + Polynomial.X ^ Q : Polynomial (ZMod p)) ^ (a / Q)).coeff (u + 1) *
      ((1 + Polynomial.X : Polynomial (ZMod p)) ^ (a % Q)).coeff (r - (u + 1)) = 0 := by
    apply Finset.sum_eq_zero; intro u hu
    have hur : u + 1 ≤ r := Nat.succ_le_of_lt (Finset.mem_range.mp hu)
    rw [hcoeff_Q (u + 1) hur, if_neg (Nat.succ_ne_zero u), zero_mul]
  rw [hzero, zero_add, hcoeff_Q 0 (Nat.zero_le _), if_pos rfl, one_mul, Nat.sub_zero]

private lemma choose_basis_1d {p Q : ℕ} [Fact p.Prime] (f : Fin Q → ZMod p) :
    ∃ c : Fin Q → ZMod p, ∀ a : Fin Q, f a = ∑ r : Fin Q, c r * ((a.val.choose r.val : ℕ) : ZMod p) := by
  let M : Matrix (Fin Q) (Fin Q) (ZMod p) := fun a r => ((a.val.choose r.val : ℕ) : ZMod p)
  have hlower : M.BlockTriangular OrderDual.toDual := by
    intro a r har
    have hlt : a.val < r.val := har
    dsimp only [M]
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
  have hdet : M.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular M hlower]
    apply Finset.prod_eq_one; intro a _
    dsimp only [M]; rw [Nat.choose_self, Nat.cast_one]
  have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (by rw [hdet]; exact isUnit_one)
  let c : Fin Q → ZMod p := M⁻¹.mulVec f
  refine ⟨c, fun a => ?_⟩
  have hmul : M.mulVec c = f := by
    dsimp only [c]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (by rw [hdet]; exact isUnit_one), Matrix.one_mulVec]
  have h := congrFun hmul a
  dsimp only [Matrix.mulVec, dotProduct, M] at h
  rw [← h]
  apply Finset.sum_congr rfl; intro r _; ring

private lemma choose_basis_prod {p h : ℕ} [Fact p.Prime] (Q : Fin h → ℕ)
    (g : (∀ i : Fin h, Fin (Q i)) → ZMod p) :
    ∃ c : (∀ i : Fin h, Fin (Q i)) → ZMod p, ∀ v : ∀ i : Fin h, Fin (Q i),
      g v = ∑ r : (∀ i : Fin h, Fin (Q i)),
        c r * ∏ i : Fin h, (((v i).val.choose (r i).val : ℕ) : ZMod p) := by

  have h1d : ∀ (i : Fin h) (u : Fin (Q i)),
      ∃ c1 : Fin (Q i) → ZMod p, ∀ a : Fin (Q i),
        (if a = u then (1 : ZMod p) else 0) = ∑ r : Fin (Q i), c1 r * ((a.val.choose r.val : ℕ) : ZMod p) :=
    fun i u => choose_basis_1d (fun a => if a = u then 1 else 0)
  choose c1 hc1 using h1d
  let c : (∀ i : Fin h, Fin (Q i)) → ZMod p := fun r =>
    ∑ u : (∀ i : Fin h, Fin (Q i)), g u * ∏ i : Fin h, c1 i (u i) (r i)
  refine ⟨c, fun v => ?_⟩
  have hind : g v = ∑ u : (∀ i : Fin h, Fin (Q i)),
      g u * ∏ i : Fin h, (if v i = u i then (1 : ZMod p) else 0) := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro u _ huv
      have hne : ∃ i, v i ≠ u i := by
        by_contra hall; push_neg at hall; exact huv (funext hall).symm
      obtain ⟨i, hi⟩ := hne
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ v) hnot
  rw [hind]
  have hstep : ∀ u : (∀ i : Fin h, Fin (Q i)),
      ∏ i : Fin h, (if v i = u i then (1 : ZMod p) else 0) =
      ∑ r : (∀ i : Fin h, Fin (Q i)),
        (∏ i : Fin h, c1 i (u i) (r i)) * (∏ i : Fin h, (((v i).val.choose (r i).val : ℕ) : ZMod p)) := by
    intro u
    simp_rw [hc1 _ (u _) (v _)]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl; intro r _
    rw [← Finset.prod_mul_distrib]
  simp_rw [hstep, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r _
  dsimp only [c]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro u _; ring

private lemma vandermonde_subset_expansion {m : ℕ} (w : Fin m → ℕ) (s : Finset (Fin m)) (r : ℕ) :
    ∃ C : Finset (Fin m) → ℕ,
      ∀ (lVec rVec : Fin m → Bool),
        ((s.filter (fun j => lVec j = true ∧ rVec j = true)).sum w).choose r =
          ∑ T ∈ s.powerset.filter (fun T => T.card ≤ r),
            C T * (if ∀ j ∈ T, lVec j = true then 1 else 0) * (if ∀ j ∈ T, rVec j = true then 1 else 0) := by
  induction s using Finset.induction_on generalizing r with
  | empty =>
    refine ⟨fun _ => if r = 0 then 1 else 0, fun lVec rVec => ?_⟩
    simp only [Finset.filter_empty, Finset.sum_empty, Finset.powerset_empty]
    have hfilt : ({∅} : Finset (Finset (Fin m))).filter (fun T => T.card ≤ r) = {∅} := by
      ext T; simp; rintro rfl; simp
    rw [hfilt, Finset.sum_singleton]
    cases r <;> simp
  | @insert a s ha ih =>
    have hsub_ih : ∀ u : ℕ, ∃ Cu : Finset (Fin m) → ℕ,
        ∀ (lVec rVec : Fin m → Bool),
          ((s.filter (fun j => lVec j = true ∧ rVec j = true)).sum w).choose u =
            ∑ T ∈ s.powerset.filter (fun T => T.card ≤ u),
              Cu T * (if ∀ j ∈ T, lVec j = true then 1 else 0) * (if ∀ j ∈ T, rVec j = true then 1 else 0) :=
      fun u => ih u
    choose Cu hCu using hsub_ih
    let C : Finset (Fin m) → ℕ := fun T =>
      if a ∈ T then
        ∑ u ∈ Finset.range r, if T.card - 1 ≤ r - (u + 1) then (w a).choose (u + 1) * Cu (r - (u + 1)) (T.erase a) else 0
      else
        Cu r T
    refine ⟨C, fun lVec rVec => ?_⟩
    let S_s := (s.filter (fun j => lVec j = true ∧ rVec j = true)).sum w
    let va := if lVec a = true ∧ rVec a = true then w a else 0
    have hsum_ins : ((insert a s).filter (fun j => lVec j = true ∧ rVec j = true)).sum w = va + S_s := by
      rw [Finset.filter_insert]
      by_cases hcond : lVec a = true ∧ rVec a = true
      · rw [if_pos hcond, Finset.sum_insert (fun h => ha (Finset.mem_filter.mp h).1)]
        simp [va, hcond, S_s]
      · rw [if_neg hcond]; simp [va, hcond, S_s]
    rw [hsum_ins, Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => va.choose x * S_s.choose y),
      Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero]
    rw [add_comm]
    let P_all := (insert a s).powerset.filter (fun T => T.card ≤ r)
    let P_no := P_all.filter (fun T => a ∉ T)
    let P_yes := P_all.filter (fun T => a ∈ T)
    have hsplit : ∑ T ∈ P_all, C T * (if ∀ j ∈ T, lVec j = true then 1 else 0) * (if ∀ j ∈ T, rVec j = true then 1 else 0) =
        (∑ T ∈ P_no, C T * (if ∀ j ∈ T, lVec j = true then 1 else 0) * (if ∀ j ∈ T, rVec j = true then 1 else 0)) +
        (∑ T ∈ P_yes, C T * (if ∀ j ∈ T, lVec j = true then 1 else 0) * (if ∀ j ∈ T, rVec j = true then 1 else 0)) := by
      have h := (Finset.sum_filter_add_sum_filter_not (s := P_all) (p := fun T => a ∉ T)
        (f := fun T => C T * (if ∀ j ∈ T, lVec j = true then 1 else 0) * (if ∀ j ∈ T, rVec j = true then 1 else 0))).symm
      rw [h]; congr 2; ext T; simp [P_yes]
    rw [hsplit]
    congr 1
    · have hPno : P_no = s.powerset.filter (fun T => T.card ≤ r) := by
        ext T
        simp only [P_no, P_all, Finset.mem_filter, Finset.mem_powerset]
        constructor
        · rintro ⟨⟨hsub, hcard⟩, hna⟩
          refine ⟨fun x hx => ?_, hcard⟩
          rcases Finset.mem_insert.mp (hsub hx) with rfl | hxs
          · exact (hna hx).elim
          · exact hxs
        · rintro ⟨hsub, hcard⟩
          exact ⟨⟨fun x hx => Finset.mem_insert_of_mem (hsub hx), hcard⟩, fun h => ha (hsub h)⟩
      rw [hPno, hCu r lVec rVec]
      apply Finset.sum_congr rfl; intro T hT
      have hna : a ∉ T := fun h => ha ((Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) h)
      simp only [C, if_neg hna]
    · have hva_pos : ∀ u : ℕ, va.choose (u + 1) =
          (w a).choose (u + 1) * (if lVec a = true then 1 else 0) * (if rVec a = true then 1 else 0) := by
        intro u; dsimp only [va]; cases hl : lVec a <;> cases hr' : rVec a <;> simp
      have hPyes : P_yes = (s.powerset.filter (fun T' => T'.card + 1 ≤ r)).image (insert a) := by
        ext T
        simp only [P_yes, P_all, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
        constructor
        · rintro ⟨⟨hsub, hcard⟩, haT⟩
          refine ⟨T.erase a, ⟨?_, ?_⟩, Finset.insert_erase haT⟩
          · intro x hx
            have hne := (Finset.mem_erase.mp hx).1
            have hxT := (Finset.mem_erase.mp hx).2
            rcases Finset.mem_insert.mp (hsub hxT) with rfl | hxs
            · exact (hne rfl).elim
            · exact hxs
          · have h1 := Finset.card_erase_add_one haT; omega
        · rintro ⟨T', ⟨hsub, hcard⟩, rfl⟩
          have hna : a ∉ T' := fun h => ha (hsub h)
          refine ⟨⟨Finset.insert_subset_insert a hsub, ?_⟩, Finset.mem_insert_self a T'⟩
          rw [Finset.card_insert_of_notMem hna]; exact hcard
      rw [hPyes, Finset.sum_image (fun T1 h1 T2 h2 hEq => by
        have h1' : a ∉ T1 := fun h => ha ((Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1) h)
        have h2' : a ∉ T2 := fun h => ha ((Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1) h)
        have := congrArg (fun Z => Z.erase a) hEq
        rwa [Finset.erase_insert h1', Finset.erase_insert h2'] at this)]
      have hterm_yes : ∀ T' ∈ s.powerset.filter (fun T' => T'.card + 1 ≤ r),
          C (insert a T') * (if ∀ j ∈ insert a T', lVec j = true then 1 else 0) *
            (if ∀ j ∈ insert a T', rVec j = true then 1 else 0) =
          ∑ u ∈ Finset.range r,
            if T'.card ≤ r - (u + 1) then
              (w a).choose (u + 1) * (if lVec a = true then 1 else 0) * (if rVec a = true then 1 else 0) *
              (Cu (r - (u + 1)) T' * (if ∀ j ∈ T', lVec j = true then 1 else 0) *
                (if ∀ j ∈ T', rVec j = true then 1 else 0))
            else 0 := by
        intro T' hT'
        have hna : a ∉ T' := fun h => ha ((Finset.mem_powerset.mp (Finset.mem_filter.mp hT').1) h)
        have hcard_ins : (insert a T').card - 1 = T'.card := by
          rw [Finset.card_insert_of_notMem hna]; omega
        have hl_ins : (if ∀ j ∈ insert a T', lVec j = true then 1 else 0) =
            (if lVec a = true then 1 else 0) * (if ∀ j ∈ T', lVec j = true then 1 else 0) := by
          by_cases h1 : lVec a = true <;> by_cases h2 : ∀ j ∈ T', lVec j = true <;> simp [h1, h2]
        have hr_ins : (if ∀ j ∈ insert a T', rVec j = true then 1 else 0) =
            (if rVec a = true then 1 else 0) * (if ∀ j ∈ T', rVec j = true then 1 else 0) := by
          by_cases h1 : rVec a = true <;> by_cases h2 : ∀ j ∈ T', rVec j = true <;> simp [h1, h2]
        dsimp only [C]
        rw [if_pos (Finset.mem_insert_self a T'), hcard_ins, Finset.erase_insert hna, hl_ins, hr_ins,
            Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro u _
        by_cases hle : T'.card ≤ r - (u + 1)
        · rw [if_pos hle, if_pos hle]; ring
        · rw [if_neg hle, if_neg hle]; simp
      rw [Finset.sum_congr rfl hterm_yes, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u hu
      rw [hva_pos u, hCu (r - (u + 1)) lVec rVec, Finset.mul_sum]
      rw [← Finset.sum_filter]
      congr 1
      ext T'
      simp only [Finset.mem_filter, Finset.mem_powerset]
      have hur : u < r := Finset.mem_range.mp hu
      constructor
      · rintro ⟨hsub, hle⟩; exact ⟨⟨hsub, by omega⟩, hle⟩
      · rintro ⟨⟨hsub, _⟩, hle⟩; exact ⟨hsub, hle⟩

private lemma card_subsets_lt (m Q : ℕ) :
    ((Finset.univ : Finset (Fin m)).powerset.filter (fun T => T.card < Q)).card =
      ∑ j ∈ Finset.range Q, m.choose j := by
  have hbi : (Finset.univ : Finset (Fin m)).powerset.filter (fun T => T.card < Q) =
      (Finset.range Q).biUnion (fun j => (Finset.univ : Finset (Fin m)).powersetCard j) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · intro h; exact ⟨T.card, h, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact hj
  rw [hbi, Finset.card_biUnion]
  · apply Finset.sum_congr rfl; intro j _
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro j1 _ j2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro T h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)

open Classical in
private lemma predicted_rank_le {d p h : ℕ} [Fact p.Prime]
    (e m : Fin h → ℕ) (he : ∀ i, 0 < e i)
    (L R : ∀ i : Fin h, Fin (m i) → (Fin d → Bool) → Bool)
    (w : ∀ i : Fin h, Fin (m i) → ℕ)
    (decode : (Fin h → ℕ) → Bool) :
    let Q := fun i => p ^ e i
    let B := Finset.univ.prod (fun i => (Finset.range (Q i)).sum (fun j => (m i).choose j))
    let P : Matrix (Fin d → Bool) (Fin d → Bool) (ZMod p) := fun x y =>
      if decode (fun i =>
        ((Finset.univ.filter (fun j => L i j x = true ∧ R i j y = true)).sum (w i)) % Q i) = false
      then 1 else 0
    P.rank ≤ B := by
  intro Q B P
  have hQpos : ∀ i : Fin h, 0 < Q i := fun i => pow_pos (Fact.out : p.Prime).pos (e i)
  let g : (∀ i : Fin h, Fin (Q i)) → ZMod p := fun v =>
    if decode (fun i => (v i).val) = false then 1 else 0
  obtain ⟨c_prod, hc_prod⟩ := choose_basis_prod (p := p) Q g

  have hexp : ∀ (i : Fin h) (r : Fin (Q i)),
      ∃ C : Finset (Fin (m i)) → ℕ,
        ∀ (x y : Fin d → Bool),
          ((Finset.univ.filter (fun j => L i j x = true ∧ R i j y = true)).sum (w i)).choose r.val =
            ∑ T ∈ (Finset.univ : Finset (Fin (m i))).powerset.filter (fun T => T.card < Q i),
              C T * (if ∀ j ∈ T, L i j x = true then 1 else 0) * (if ∀ j ∈ T, R i j y = true then 1 else 0) := by
    intro i r
    obtain ⟨C0, hC0⟩ := vandermonde_subset_expansion (w i) Finset.univ r.val
    refine ⟨fun T => if T.card ≤ r.val then C0 T else 0, fun x y => ?_⟩
    rw [hC0 (fun j => L i j x) (fun j => R i j y)]
    symm
    have hsub : (Finset.univ : Finset (Fin (m i))).powerset.filter (fun T => T.card ≤ r.val) ⊆
        (Finset.univ : Finset (Fin (m i))).powerset.filter (fun T => T.card < Q i) := by
      intro T hT
      rw [Finset.mem_filter] at hT ⊢
      exact ⟨hT.1, lt_of_le_of_lt hT.2 r.isLt⟩
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl; intro T hT
      dsimp only
      rw [if_pos (Finset.mem_filter.mp hT).2]
    · intro T _ hnot
      have hgt : ¬ (T.card ≤ r.val) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), h⟩)
      simp [hgt]
  choose C_exp hC_exp using hexp
  let S_idx (i : Fin h) : Type := { T : Finset (Fin (m i)) // T.card < Q i }
  let β : Type := ∀ i : Fin h, S_idx i
  have hcard_S : ∀ i : Fin h, Fintype.card (S_idx i) = ∑ j ∈ Finset.range (Q i), (m i).choose j := by
    intro i
    rw [← card_subsets_lt (m i) (Q i), Fintype.card_subtype]
    exact congrArg Finset.card (by ext T; simp)
  have hcard_β : Fintype.card β = B := by
    dsimp only [β, B]
    rw [Fintype.card_pi]
    exact Finset.prod_congr rfl fun i _ => hcard_S i
  let coeff : β → ZMod p := fun T =>
    ∑ r : (∀ i : Fin h, Fin (Q i)), c_prod r * ∏ i : Fin h, ((C_exp i (r i) (T i).val : ℕ) : ZMod p)
  let U_mat : Matrix (Fin d → Bool) β (ZMod p) := fun x T =>
    coeff T * ∏ i : Fin h, (if ∀ j ∈ (T i).val, L i j x = true then (1 : ZMod p) else 0)
  let V_mat : Matrix β (Fin d → Bool) (ZMod p) := fun T y =>
    ∏ i : Fin h, (if ∀ j ∈ (T i).val, R i j y = true then (1 : ZMod p) else 0)
  have hP_eq : P = U_mat * V_mat := by
    ext x y
    let v : ∀ i : Fin h, Fin (Q i) := fun i =>
      ⟨((Finset.univ.filter (fun j => L i j x = true ∧ R i j y = true)).sum (w i)) % Q i,
        Nat.mod_lt _ (hQpos i)⟩
    have hP_g : P x y = g v := rfl
    rw [hP_g, hc_prod v]
    have hchoose_eq : ∀ r : (∀ i : Fin h, Fin (Q i)),
        ∏ i : Fin h, (((v i).val.choose (r i).val : ℕ) : ZMod p) =
        ∑ T : β, (∏ i : Fin h, ((C_exp i (r i) (T i).val : ℕ) : ZMod p)) *
          (∏ i : Fin h, (if ∀ j ∈ (T i).val, L i j x = true then (1 : ZMod p) else 0)) *
          (∏ i : Fin h, (if ∀ j ∈ (T i).val, R i j y = true then (1 : ZMod p) else 0)) := by
      intro r
      have hfactor : ∀ i : Fin h,
          (((v i).val.choose (r i).val : ℕ) : ZMod p) =
          ∑ T : S_idx i, ((C_exp i (r i) T.val : ℕ) : ZMod p) *
            (if ∀ j ∈ T.val, L i j x = true then (1 : ZMod p) else 0) *
            (if ∀ j ∈ T.val, R i j y = true then (1 : ZMod p) else 0) := by
        intro i
        dsimp only [v]
        rw [← choose_mod_zmod (p := p) (e := e i) _ (r i).val (r i).isLt]
        rw [hC_exp i (r i) x y, Nat.cast_sum]
        symm
        refine Finset.sum_bij (fun (T : S_idx i) _ => T.val)
          (fun T _ => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), T.property⟩)
          (fun T1 _ T2 _ h => Subtype.ext h)
          (fun T hT => ⟨⟨T, (Finset.mem_filter.mp hT).2⟩, Finset.mem_univ _, rfl⟩)
          (fun T _ => by push_cast; split_ifs <;> simp)
      simp_rw [hfactor]
      rw [Fintype.prod_sum]
      apply Finset.sum_congr rfl; intro T _
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    simp_rw [hchoose_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Matrix.mul_apply]
    dsimp only [U_mat, V_mat, coeff]
    apply Finset.sum_congr rfl; intro T _
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro r _; ring
  rw [hP_eq]
  calc (U_mat * V_mat).rank ≤ U_mat.rank := Matrix.rank_mul_le_left U_mat V_mat
    _ ≤ Fintype.card β := Matrix.rank_le_card_width U_mat
    _ = B := hcard_β

private lemma disjointness_matrix_rank {d p : ℕ} [Fact p.Prime] :
    let F : Matrix (Fin d → Bool) (Fin d → Bool) (ZMod p) := fun x y =>
      if ∀ t : Fin d, ¬(x t = true ∧ y t = true) then 1 else 0
    F.rank = 2 ^ d := by
  intro F
  let d1 : Bool → Bool → ZMod p := fun a b => if a = true ∧ b = true then 0 else 1
  let d1_inv : Bool → Bool → ZMod p := fun a b =>
    match a, b with
    | false, false => 0
    | false, true => 1
    | true, false => 1
    | true, true => -1
  let F_inv : Matrix (Fin d → Bool) (Fin d → Bool) (ZMod p) := fun y z =>
    ∏ t : Fin d, d1_inv (y t) (z t)
  have hF_prod : ∀ x y, F x y = ∏ t : Fin d, d1 (x t) (y t) := by
    intro x y
    dsimp only [F, d1]
    by_cases h : ∀ t : Fin d, ¬(x t = true ∧ y t = true)
    · rw [if_pos h]
      symm; apply Finset.prod_eq_one; intro t _; rw [if_neg (h t)]
    · rw [if_neg h]
      push_neg at h
      obtain ⟨t, ht⟩ := h
      symm; exact Finset.prod_eq_zero (Finset.mem_univ t) (if_pos ht)
  have hmul : F * F_inv = 1 := by
    ext x z
    rw [Matrix.mul_apply, Matrix.one_apply]
    dsimp only [F_inv]
    simp_rw [hF_prod x]
    have hprod_mul : ∀ y : Fin d → Bool,
        (∏ t : Fin d, d1 (x t) (y t)) * (∏ t : Fin d, d1_inv (y t) (z t)) =
        ∏ t : Fin d, (d1 (x t) (y t) * d1_inv (y t) (z t)) := fun y => by
      rw [← Finset.prod_mul_distrib]
    simp_rw [hprod_mul]
    rw [← Fintype.prod_sum (fun t b => d1 (x t) b * d1_inv b (z t))]
    have h1 : ∀ t : Fin d, ∑ b : Bool, d1 (x t) b * d1_inv b (z t) = if x t = z t then 1 else 0 := by
      intro t
      rw [Fintype.sum_bool]
      cases hx : x t <;> cases hz : z t <;> simp [d1, d1_inv]
    simp_rw [h1]
    by_cases hxz : x = z
    · subst hxz; simp
    · rw [if_neg hxz]
      have hne : ∃ t, x t ≠ z t := by by_contra hall; push_neg at hall; exact hxz (funext hall)
      obtain ⟨t, ht⟩ := hne
      exact Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)
  have hsurj : Function.Surjective F.mulVecLin := fun v =>
    ⟨F_inv.mulVec v, by change F.mulVec (F_inv.mulVec v) = v; rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]⟩
  have hrange : LinearMap.range F.mulVecLin = ⊤ := LinearMap.range_eq_top.mpr hsurj
  dsimp only [Matrix.rank]
  rw [hrange, finrank_top, Module.finrank_pi_fintype]
  simp [Module.finrank_self, Fintype.card_bool, Fintype.card_fin]

private lemma matrix_rank_add_le {α β K : Type*} [Fintype α] [Fintype β] [Field K]
    (A B : Matrix α β K) : (A + B).rank ≤ A.rank + B.rank := by
  dsimp only [Matrix.rank]
  have hle : LinearMap.range (A + B).mulVecLin ≤ LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro v ⟨x, rfl⟩
    have hadd : (A + B).mulVecLin x = A.mulVecLin x + B.mulVecLin x := by
      change (A + B).mulVec x = A.mulVec x + B.mulVec x
      exact Matrix.add_mulVec A B x
    rw [hadd]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ x) (LinearMap.mem_range_self _ x)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  have hmono := Submodule.finrank_mono hle
  omega

open Classical in
private lemma exists_linearIndependent_cols {α β K : Type*} [Fintype α] [Fintype β] [Field K]
    (M : Matrix α β K) {D : ℕ} (hD : D ≤ M.rank) :
    ∃ c : Fin D ↪ β, LinearIndependent K (fun t : Fin D => M.col (c t)) := by
  have hspan : Submodule.span K (Set.range M.col) = LinearMap.range M.mulVecLin := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro v ⟨j, rfl⟩
      refine ⟨Pi.single j 1, ?_⟩
      ext i; simp [Matrix.mulVec, dotProduct, Matrix.col, Pi.single_apply]
    · rintro v ⟨x, rfl⟩
      have hdecomp : M.mulVecLin x = ∑ j : β, x j • M.col j := by
        ext i; simp [Matrix.mulVec, dotProduct, Matrix.col, mul_comm]
      rw [hdecomp]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent K (Set.range M.col)
  have hb_fin : b.Finite := (Set.finite_range M.col).subset hb_sub
  let : Fintype b := hb_fin.fintype
  have hcard_b : Fintype.card b = M.rank := by
    dsimp only [Matrix.rank]
    rw [← hspan, ← hb_span]
    have h1 := finrank_span_eq_card hb_li
    rw [Subtype.range_coe] at h1
    exact h1.symm
  have hDb : D ≤ Fintype.card b := hcard_b ▸ hD
  let eB : Fin (Fintype.card b) ≃ b := (Fintype.equivFin b).symm
  have hpick : ∀ t : Fin D, ∃ j : β, M.col j = (eB ⟨t.val, lt_of_lt_of_le t.isLt hDb⟩).val := fun t =>
    hb_sub (eB ⟨t.val, lt_of_lt_of_le t.isLt hDb⟩).property
  choose c_fn hc_fn using hpick
  have hc_inj : Function.Injective c_fn := by
    intro t1 t2 hEq
    have h1 : (eB ⟨t1.val, lt_of_lt_of_le t1.isLt hDb⟩) = (eB ⟨t2.val, lt_of_lt_of_le t2.isLt hDb⟩) :=
      Subtype.ext (by rw [← hc_fn t1, ← hc_fn t2, hEq])
    exact Fin.ext (congrArg (fun x : Fin (Fintype.card b) => x.val) (eB.injective h1))
  refine ⟨⟨c_fn, hc_inj⟩, ?_⟩
  have hcomp : (fun t : Fin D => M.col (c_fn t)) =
      (Subtype.val : b → (α → K)) ∘ (fun t : Fin D => eB ⟨t.val, lt_of_lt_of_le t.isLt hDb⟩) := by
    funext t; exact hc_fn t
  dsimp only [Function.Embedding.coeFn_mk]
  rw [hcomp]
  apply hb_li.comp
  intro t1 t2 h
  exact Fin.ext (congrArg (fun x : Fin (Fintype.card b) => x.val) (eB.injective h))

open Classical in
private lemma rank_ge_imp_matching {α K : Type*} [Fintype α] [Field K]
    (M : Matrix α α K) {D : ℕ} (hD : D ≤ M.rank) :
    ∃ r c : Fin D ↪ α, ∀ t : Fin D, M (r t) (c t) ≠ 0 := by
  obtain ⟨c, hc_li⟩ := exists_linearIndependent_cols M hD
  let N : Matrix α (Fin D) K := fun i t => M i (c t)
  have hN_inj : Function.Injective N.mulVecLin := by
    intro x y hxy
    have h0 : N.mulVecLin (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hsum : ∑ t : Fin D, (x t - y t) • M.col (c t) = 0 := by
      ext i
      have hi := congrFun h0 i
      change (N.mulVec (x - y)) i = 0 at hi
      simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.col_apply, N] at hi ⊢
      rw [Pi.zero_apply]
      simpa only [mul_comm] using hi
    have hzero := (Fintype.linearIndependent_iff.mp hc_li) (fun t => x t - y t) hsum
    ext t; exact sub_eq_zero.mp (hzero t)
  have hN_rank : N.rank = D := by
    dsimp only [Matrix.rank]
    rw [LinearMap.finrank_range_of_inj hN_inj, Module.finrank_pi_fintype]
    simp [Module.finrank_self]
  have hNT_rank : D ≤ N.transpose.rank := by
    rw [Matrix.rank_transpose, hN_rank]
  obtain ⟨r0, hr0_li⟩ := exists_linearIndependent_cols N.transpose hNT_rank
  let M' : Matrix (Fin D) (Fin D) K := fun a b => M (r0 a) (c b)
  have hM'_row : LinearIndependent K M'.row := by
    convert hr0_li using 1
    funext a b; rfl
  have hunit : IsUnit M' := (Matrix.linearIndependent_row_iff_isUnit (A := M')).mp hM'_row
  have hdet_ne : M'.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det M').mp hunit |>.ne_zero
  rw [Matrix.det_apply] at hdet_ne
  have hex : ∃ σ : Equiv.Perm (Fin D), Equiv.Perm.sign σ • ∏ t : Fin D, M' (σ t) t ≠ 0 := by
    by_contra hall; push_neg at hall
    exact hdet_ne (Finset.sum_eq_zero fun σ _ => hall σ)
  obtain ⟨σ, hσ⟩ := hex
  have hprod_ne : ∏ t : Fin D, M' (σ t) t ≠ 0 := fun h0 => hσ (by rw [h0, smul_zero])
  have hentry_ne : ∀ t : Fin D, M' (σ t) t ≠ 0 := fun t h0 =>
    hprod_ne (Finset.prod_eq_zero (Finset.mem_univ t) h0)
  exact ⟨σ.toEmbedding.trans r0, c, hentry_ne⟩

open Classical in
private lemma main_core {n k : ℕ} (hn : 33 ≤ n) (hk : 0 < k) (hnk : 12 * k + 5 ≤ n)
    (A : Finset (Finset (Fin n)))
    (hAE : A ⊆ (Finset.univ : Finset (Finset (Fin n))).filter (fun a => a.card = 2))
    (hA : ((Finset.univ : Finset (Finset (Fin n))).filter (fun a => a.card = 2)).card ≤ 4 * A.card)
    (hB : ((Finset.univ : Finset (Finset (Fin n))).filter (fun a => a.card = 2)).card ≤
      4 * (((Finset.univ : Finset (Finset (Fin n))).filter (fun a => a.card = 2)) \ A).card)
    (p h : ℕ) (e m : Fin h → ℕ) (hp : p.Prime) (he : ∀ i, 0 < e i)
    (L R : ∀ i, Fin (m i) → Finset (Finset (Fin n)) → Prop)
    (w : ∀ i, Fin (m i) → ℕ) (decode : (Fin h → ℕ) → Bool) :
    let Q := fun i => p ^ e i
    let B := Finset.univ.prod (fun i => (Finset.range (Q i)).sum (fun j => (m i).choose j))
    let D := 2 ^ ((k * k + 31) / 32) - B
    ∃ X Y : Fin D ↪ Finset (Finset (Fin n)), ∀ t,
      X t ⊆ A ∧
      Y t ⊆ ((Finset.univ : Finset (Finset (Fin n))).filter (fun a => a.card = 2)) \ A ∧
      ∀ (G : Finset (Finset (Fin n))), G = X t ∪ Y t →
        ∀ (dec_f : ∀ i, DecidablePred (fun j => L i j (X t) ∧ R i j (Y t)))
          (dec_p : Decidable (proper3 G)),
          decode (fun i =>
            ((@Finset.filter _ (fun j => L i j (X t) ∧ R i j (Y t)) (dec_f i) Finset.univ).sum (w i)) % Q i) ≠
            @decide (proper3 G) dec_p := by
  intro Q B D
  have : Fact p.Prime := ⟨hp⟩
  let d := (k * k + 31) / 32
  obtain ⟨gA, gB, hgA, hgB, hprop⟩ := exists_intersection_embedding hn hk hnk A hAE hA hB
  let L' : ∀ i : Fin h, Fin (m i) → (Fin d → Bool) → Bool := fun i j x => decide (L i j (gA x))
  let R' : ∀ i : Fin h, Fin (m i) → (Fin d → Bool) → Bool := fun i j y => decide (R i j (gB y))
  let F : Matrix (Fin d → Bool) (Fin d → Bool) (ZMod p) := fun x y =>
    if ∀ t : Fin d, ¬(x t = true ∧ y t = true) then 1 else 0
  let P : Matrix (Fin d → Bool) (Fin d → Bool) (ZMod p) := fun x y =>
    if decode (fun i =>
      ((Finset.univ.filter (fun j => L' i j x = true ∧ R' i j y = true)).sum (w i)) % Q i) = false
    then 1 else 0
  have hF_rank : F.rank = 2 ^ d := disjointness_matrix_rank
  have hP_rank : P.rank ≤ B := predicted_rank_le e m he L' R' w decode
  have hD_le : D ≤ (F - P).rank := by
    have hadd : (F - P) + P = F := sub_add_cancel F P
    have hle := matrix_rank_add_le (F - P) P
    rw [hadd, hF_rank] at hle
    exact Nat.sub_le_of_le_add (hle.trans (Nat.add_le_add_left hP_rank _))
  obtain ⟨r, c, hrc⟩ := rank_ge_imp_matching (F - P) hD_le
  refine ⟨r.trans gA, c.trans gB, fun t => ⟨hgA (r t), hgB (c t), ?_⟩⟩
  rintro G rfl dec_f dec_p hEq
  have hne := hrc t
  rw [Matrix.sub_apply] at hne
  dsimp only [F, P] at hne
  have hfilt : ∀ i : Fin h,
      @Finset.filter _ (fun j => L i j ((r.trans gA) t) ∧ R i j ((c.trans gB) t)) (dec_f i) Finset.univ =
      Finset.univ.filter (fun j => L' i j (r t) = true ∧ R' i j (c t) = true) := by
    intro i; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
      L', R', decide_eq_true_eq]
  simp_rw [hfilt] at hEq
  apply hne
  have hprop_iff : proper3 (gA (r t) ∪ gB (c t)) ↔ ∃ s : Fin d, r t s = true ∧ c t s = true :=
    hprop (r t) (c t)
  by_cases hpr : ∃ s : Fin d, r t s = true ∧ c t s = true
  · have hdec_t : @decide (proper3 ((r.trans gA) t ∪ (c.trans gB) t)) dec_p = true :=
      @decide_eq_true _ dec_p (hprop_iff.mpr hpr)
    rw [hdec_t] at hEq
    have hnot : ¬ (∀ s : Fin d, ¬(r t s = true ∧ c t s = true)) := by
      push_neg; exact hpr
    rw [if_neg hnot, hEq]; simp
  · have hdec_f : @decide (proper3 ((r.trans gA) t ∪ (c.trans gB) t)) dec_p = false :=
      @decide_eq_false _ dec_p (fun hp' => hpr (hprop_iff.mp hp'))
    rw [hdec_f] at hEq
    have hall : ∀ s : Fin d, ¬(r t s = true ∧ c t s = true) := by
      intro s hs; exact hpr ⟨s, hs⟩
    rw [if_pos hall, hEq]; simp

end PEqualNP.Outside.L_lib_3181

theorem PEqualNP.Outside.L_lib_3181 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n k : Nat, 33 ≤ n → 0 < k → 12*k+5 ≤ n →
  let U := Finset (Finset (Fin n))
  let E := (Finset.univ : U).filter (fun a => a.card = 2)
  let proper := fun G : U =>
    ∃ c : Fin n → Fin 3, ∀ a ∈ G, ∀ u ∈ a, ∀ v ∈ a, u ≠ v → c u ≠ c v
  ∀ A ⊆ E, E.card ≤ 4*A.card → E.card ≤ 4*(E \ A).card →
    ∀ (p h : Nat) (e m : Fin h → Nat), p.Prime → (∀ i, 0 < e i) →
      let Q := fun i => p ^ e i
      let B := Finset.univ.prod (fun i => (Finset.range (Q i)).sum (fun j => (m i).choose j))
      let D := 2^((k*k+31)/32) - B
      ∀ (L R : ∀ i, Fin (m i) → U → Prop) (w : ∀ i, Fin (m i) → Nat)
        (decode : (Fin h → Nat) → Bool),
        ∃ X Y : Fin D ↪ U, ∀ t,
          X t ⊆ A ∧ Y t ⊆ E \ A ∧
          decode (fun i =>
            ((Finset.univ.filter (fun j => L i j (X t) ∧ R i j (Y t))).sum (w i)) % Q i) ≠
            decide (proper (X t ∪ Y t))) := by
  intro n k hn hk hnk U E proper A hAE hA hB p h e m hp he Q B D L R w decode
  have hE_eq : E = (Finset.univ : Finset (Finset (Fin n))).filter (fun a => a.card = 2) := by
    ext a; simp [E]
  have hEA_eq : @sdiff _ (@Finset.instSDiff _ (fun a b => Classical.propDecidable (a = b))) E A =
      ((Finset.univ : Finset (Finset (Fin n))).filter (fun a => a.card = 2)) \ A := by
    ext a; simp only [Finset.mem_sdiff, hE_eq]
  have hAE' : A ⊆ (Finset.univ : Finset (Finset (Fin n))).filter (fun a => a.card = 2) :=
    hE_eq ▸ hAE
  have hA' : ((Finset.univ : Finset (Finset (Fin n))).filter (fun a => a.card = 2)).card ≤ 4 * A.card := by
    rw [← hE_eq]; exact hA
  have hB' : ((Finset.univ : Finset (Finset (Fin n))).filter (fun a => a.card = 2)).card ≤
      4 * (((Finset.univ : Finset (Finset (Fin n))).filter (fun a => a.card = 2)) \ A).card := by
    rw [← hEA_eq, ← hE_eq]; exact hB
  obtain ⟨X, Y, hXY⟩ := PEqualNP.Outside.L_lib_3181.main_core hn hk hnk A hAE' hA' hB' p h e m hp he L R w decode
  refine ⟨X, Y, fun t => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hXY t
  refine ⟨h1, by rwa [hEA_eq], h3 _ ?_ _ _⟩
  ext a
  rw [@Finset.mem_union _ (fun a b => Classical.propDecidable (a = b)), Finset.mem_union]

