import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3260

section TwoPathEmbedding

open Classical

lemma exists_equiv_pair {n : ℕ} (hn : 2 ≤ n) (a b : Fin n) (hab : a ≠ b) :
    ∃ e : Fin n ≃ Fin n, e ⟨0, by omega⟩ = a ∧ e ⟨1, by omega⟩ = b := by
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  have hz01 : z0 ≠ z1 := by intro h; have := congrArg Fin.val h; simp [z0, z1] at this
  let e1 : Fin n ≃ Fin n := Equiv.swap z0 a
  let b1 : Fin n := e1.symm b
  have hb1 : b1 ≠ z0 := by
    intro h
    apply hab
    have h1 : e1 b1 = e1 z0 := congrArg e1 h
    simp [b1, e1] at h1
    exact h1.symm
  let e2 : Fin n ≃ Fin n := Equiv.swap z1 b1
  refine ⟨e2.trans e1, ?_, ?_⟩
  · simp only [Equiv.trans_apply]
    have h2 : e2 z0 = z0 := Equiv.swap_apply_of_ne_of_ne hz01 hb1.symm
    rw [h2]
    simp [e1]
  · simp only [Equiv.trans_apply]
    have h2 : e2 z1 = b1 := Equiv.swap_apply_left z1 b1
    rw [h2]
    simp [b1]

lemma exists_equiv_last_pair {n : ℕ} (hn : 2 ≤ n) (a b : Fin n) (hab : a ≠ b) :
    ∃ e : Fin n ≃ Fin n, e ⟨n - 2, by omega⟩ = a ∧ e ⟨n - 1, by omega⟩ = b := by
  obtain ⟨e0, h0, h1⟩ := exists_equiv_pair hn a b hab
  let shift : Fin n ≃ Fin n :=
    { toFun := fun x => ⟨(x.val + 2) % n, Nat.mod_lt _ (by omega)⟩
      invFun := fun x => ⟨(x.val + (n - 2)) % n, Nat.mod_lt _ (by omega)⟩
      left_inv := fun x => Fin.ext (by
        have hx := x.isLt
        have h1 : ((x.val + 2) % n + (n - 2)) % n = (x.val + 2 + (n - 2)) % n :=
          (Nat.mod_modEq _ _).add_right _
        have h2 : x.val + 2 + (n - 2) = x.val + n := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hx] at h1
        exact h1)
      right_inv := fun x => Fin.ext (by
        have hx := x.isLt
        have h1 : ((x.val + (n - 2)) % n + 2) % n = (x.val + (n - 2) + 2) % n :=
          (Nat.mod_modEq _ _).add_right _
        have h2 : x.val + (n - 2) + 2 = x.val + n := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hx] at h1
        exact h1) }
  refine ⟨shift.trans e0, ?_, ?_⟩
  · simp only [Equiv.trans_apply]
    have hs : shift ⟨n - 2, by omega⟩ = ⟨0, by omega⟩ := by
      apply Fin.ext; dsimp [shift]
      have : n - 2 + 2 = n := by omega
      rw [this, Nat.mod_self]
    rw [hs, h0]
  · simp only [Equiv.trans_apply]
    have hs : shift ⟨n - 1, by omega⟩ = ⟨1, by omega⟩ := by
      apply Fin.ext; dsimp [shift]
      have : n - 1 + 2 = 1 + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hs, h1]

def fin3Other (c p : Fin 3) : Fin 3 :=
  if c = 0 then (if p = 1 then 2 else 1)
  else if c = 1 then (if p = 0 then 2 else 0)
  else (if p = 0 then 1 else 0)

lemma fin3_dichotomy {c p x : Fin 3} (hcp : c ≠ p) (hxc : x ≠ c) :
    x = p ∨ x = fin3Other c p := by
  fin_cases c <;> fin_cases p <;> fin_cases x <;> simp_all [fin3Other]

lemma fin3Other_ne {c p : Fin 3} (hcp : c ≠ p) :
    fin3Other c p ≠ c ∧ fin3Other c p ≠ p := by
  fin_cases c <;> fin_cases p <;> simp_all [fin3Other]

lemma good_iff_end_r {m : ℕ} (s l t r : Fin (2 * m + 2)) (hsl : s ≠ l) (htr : t ≠ r)
    (D : Finset (Fin (2 * m + 2) × Fin (2 * m + 2)))
    (hcard : D.card = 2 * (2 * m + 1))
    (f : (Fin 2 × Fin (2 * m + 2)) ≃ (Fin (2 * m + 2) ⊕ Fin (2 * m + 2)))
    (hs : f (0, 0) = Sum.inl s) (hl : f (1, 0) = Sum.inl l)
    (hend : (f (0, Fin.last (2 * m + 1)) = Sum.inr t ∧ f (1, Fin.last (2 * m + 1)) = Sum.inr r) ∨
            (f (0, Fin.last (2 * m + 1)) = Sum.inr r ∧ f (1, Fin.last (2 * m + 1)) = Sum.inr t))
    (hedges : ∀ (j : Fin 2) (i : Fin (2 * m + 1)), ∃ e ∈ D,
      (f (j, i.castSucc) = Sum.inl e.1 ∧ f (j, i.succ) = Sum.inr e.2) ∨
      (f (j, i.castSucc) = Sum.inr e.2 ∧ f (j, i.succ) = Sum.inl e.1)) :
    (∃ (c p : Fin 3) (left right : Fin (2 * m + 2) → Fin 3),
      c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
      (∀ i, left i ≠ c ∧ right i ≠ c) ∧ ∀ e ∈ D, left e.1 ≠ right e.2) ↔
    f (0, Fin.last (2 * m + 1)) = Sum.inr r := by
  let len := 2 * m + 1
  constructor
  · rintro ⟨c, p, left, right, hcp, hls, hrt, hnc, hD⟩
    rcases hend with ⟨ht0, _⟩ | ⟨hr0, _⟩
    · exfalso
      let q := fin3Other c p
      have hqp : q ≠ p := (fin3Other_ne hcp).2
      let colOf : Fin (2 * m + 2) ⊕ Fin (2 * m + 2) → Fin 3
        | Sum.inl u => left u
        | Sum.inr v => right v
      have hcol_step : ∀ (i : Fin len), colOf (f (0, i.castSucc)) ≠ colOf (f (0, i.succ)) := by
        intro i
        obtain ⟨e, heD, h1 | h2⟩ := hedges 0 i
        · rw [h1.1, h1.2]; exact hD e heD
        · rw [h2.1, h2.2]; exact (hD e heD).symm
      have hcol_ne_c : ∀ (i : Fin (len + 1)), colOf (f (0, i)) ≠ c := by
        intro i
        cases hf : f (0, i) with
        | inl u => exact (hnc u).1
        | inr v => exact (hnc v).2
      have hpar : ∀ k : ℕ, ∀ hk : k < len + 1,
          colOf (f (0, ⟨k, hk⟩)) = if k % 2 = 0 then q else p := by
        intro k
        induction k with
        | zero =>
          intro hk
          have h0 : (⟨0, hk⟩ : Fin (len + 1)) = 0 := rfl
          rw [h0, hs]
          simp only [colOf, Nat.zero_mod, ↓reduceIte]
          rcases fin3_dichotomy hcp (hnc s).1 with h1 | h2
          · exact absurd h1 hls
          · exact h2
        | succ k ih =>
          intro hk
          have hk' : k < len := by omega
          have hprev := ih (by omega)
          have hstep := hcol_step ⟨k, hk'⟩
          have hcast : (⟨k, hk'⟩ : Fin len).castSucc = ⟨k, by omega⟩ := rfl
          have hsucc : (⟨k, hk'⟩ : Fin len).succ = ⟨k + 1, hk⟩ := rfl
          rw [hcast, hsucc, hprev] at hstep
          have hne_c := hcol_ne_c ⟨k + 1, hk⟩
          rcases fin3_dichotomy hcp hne_c with hp | hq
          · rw [hp] at hstep ⊢
            by_cases hev : k % 2 = 0
            · have hodd : (k + 1) % 2 ≠ 0 := by omega
              simp [hodd]
            · simp only [hev, ↓reduceIte] at hstep
              exact absurd rfl hstep
          · rw [hq] at hstep ⊢
            by_cases hev : k % 2 = 0
            · simp only [hev, ↓reduceIte] at hstep
              exact absurd rfl hstep
            · have hev1 : (k + 1) % 2 = 0 := by omega
              simp [hev1, q]
      have hlast := hpar len (by omega)
      have hlast_fin : (⟨len, by omega⟩ : Fin (len + 1)) = Fin.last len := rfl
      rw [hlast_fin, ht0] at hlast
      have hodd : len % 2 ≠ 0 := by omega
      simp only [colOf, hodd, ↓reduceIte] at hlast
      exact hrt hlast
    · exact hr0
  · intro hr0
    have ht1 : f (1, Fin.last len) = Sum.inr t := by
      rcases hend with ⟨ht0, _⟩ | ⟨_, ht1⟩
      · exfalso
        have : (Sum.inr t : Fin (2 * m + 2) ⊕ Fin (2 * m + 2)) = Sum.inr r := ht0.symm.trans hr0
        exact htr (Sum.inr.inj this)
      · exact ht1
    let gEdge : Fin 2 × Fin len → Fin (2 * m + 2) × Fin (2 * m + 2) := fun ji =>
      (hedges ji.1 ji.2).choose
    have hg_mem : ∀ ji, gEdge ji ∈ D := fun ji => (hedges ji.1 ji.2).choose_spec.1
    have hg_end : ∀ ji,
        (f (ji.1, ji.2.castSucc) = Sum.inl (gEdge ji).1 ∧ f (ji.1, ji.2.succ) = Sum.inr (gEdge ji).2) ∨
        (f (ji.1, ji.2.castSucc) = Sum.inr (gEdge ji).2 ∧ f (ji.1, ji.2.succ) = Sum.inl (gEdge ji).1) :=
      fun ji => (hedges ji.1 ji.2).choose_spec.2
    have hg_inj : Function.Injective gEdge := by
      intro p1 p2 heq
      have h1 := hg_end p1
      have h2 := hg_end p2
      rw [heq] at h1
      rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
      · have hpair := f.injective (ha1.trans ha2.symm)
        exact Prod.ext (Prod.mk.inj hpair).1 (Fin.castSucc_inj.mp (Prod.mk.inj hpair).2)
      · have hp1 := f.injective (ha1.trans hb2.symm)
        have hp2 := f.injective (hb1.trans ha2.symm)
        have hv1 := congrArg (fun z => z.2.val) hp1
        have hv2 := congrArg (fun z => z.2.val) hp2
        simp at hv1 hv2; omega
      · have hp1 := f.injective (ha1.trans hb2.symm)
        have hp2 := f.injective (hb1.trans ha2.symm)
        have hv1 := congrArg (fun z => z.2.val) hp1
        have hv2 := congrArg (fun z => z.2.val) hp2
        simp at hv1 hv2; omega
      · have hpair := f.injective (ha1.trans ha2.symm)
        exact Prod.ext (Prod.mk.inj hpair).1 (Fin.castSucc_inj.mp (Prod.mk.inj hpair).2)
    have hD_eq : Finset.univ.image gEdge = D := by
      apply Finset.eq_of_subset_of_card_le
      · intro e he
        obtain ⟨ji, _, rfl⟩ := Finset.mem_image.mp he
        exact hg_mem ji
      · rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_prod,
            Fintype.card_fin, Fintype.card_fin, hcard]
    let colIdx : Fin 2 × Fin (len + 1) → Fin 3 := fun ji =>
      if (ji.1.val + ji.2.val) % 2 = 0 then 2 else 1
    let left : Fin (2 * m + 2) → Fin 3 := fun u => colIdx (f.symm (Sum.inl u))
    let right : Fin (2 * m + 2) → Fin 3 := fun v => colIdx (f.symm (Sum.inr v))
    refine ⟨0, 1, left, right, by decide, ?_, ?_, ?_, ?_⟩
    · have hfs : f.symm (Sum.inl s) = (0, 0) := by rw [← hs, Equiv.symm_apply_apply]
      simp [left, hfs, colIdx]
    · have hft : f.symm (Sum.inr t) = (1, Fin.last len) := by rw [← ht1, Equiv.symm_apply_apply]
      have hev : (1 + len) % 2 = 0 := by simp [len]; omega
      simp [right, hft, colIdx, hev]
    · intro i
      constructor <;> (simp only [left, right, colIdx]; split_ifs <;> decide)
    · intro e he
      rw [← hD_eq] at he
      obtain ⟨ji, _, rfl⟩ := Finset.mem_image.mp he
      rcases hg_end ji with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have h1 : f.symm (Sum.inl (gEdge ji).1) = (ji.1, ji.2.castSucc) := by
          rw [← ha, Equiv.symm_apply_apply]
        have h2 : f.symm (Sum.inr (gEdge ji).2) = (ji.1, ji.2.succ) := by
          rw [← hb, Equiv.symm_apply_apply]
        simp only [left, right, h1, h2, colIdx, Fin.val_castSucc, Fin.val_succ]
        by_cases hpar : (ji.1.val + ji.2.val) % 2 = 0
        · have hpar' : (ji.1.val + (ji.2.val + 1)) % 2 ≠ 0 := by omega
          simp [hpar, hpar']
        · have hpar' : (ji.1.val + (ji.2.val + 1)) % 2 = 0 := by omega
          simp [hpar, hpar']
      · have h1 : f.symm (Sum.inr (gEdge ji).2) = (ji.1, ji.2.castSucc) := by
          rw [← ha, Equiv.symm_apply_apply]
        have h2 : f.symm (Sum.inl (gEdge ji).1) = (ji.1, ji.2.succ) := by
          rw [← hb, Equiv.symm_apply_apply]
        simp only [left, right, h1, h2, colIdx, Fin.val_castSucc, Fin.val_succ]
        by_cases hpar : (ji.1.val + ji.2.val) % 2 = 0
        · have hpar' : (ji.1.val + (ji.2.val + 1)) % 2 ≠ 0 := by omega
          simp [hpar, hpar']
        · have hpar' : (ji.1.val + (ji.2.val + 1)) % 2 = 0 := by omega
          simp [hpar, hpar']

def rawXEdges (i : ℕ) (a : Bool) : List (ℕ × ℕ) :=
  if a then
    [(10*i+0, 10*i+0), (10*i+1, 10*i+1),
     (10*i+4, 10*i+4), (10*i+6, 10*i+4), (10*i+6, 10*i+5), (10*i+7, 10*i+5),
     (10*i+7, 10*i+6), (10*i+10, 10*i+6),
     (10*i+5, 10*i+7), (10*i+8, 10*i+7), (10*i+8, 10*i+8), (10*i+9, 10*i+8),
     (10*i+9, 10*i+9), (10*i+11, 10*i+9)]
  else
    [(10*i+0, 10*i+0), (10*i+4, 10*i+4), (10*i+5, 10*i+4), (10*i+10, 10*i+1),
     (10*i+1, 10*i+5), (10*i+6, 10*i+5), (10*i+6, 10*i+6), (10*i+7, 10*i+6),
     (10*i+7, 10*i+7), (10*i+8, 10*i+7), (10*i+8, 10*i+8), (10*i+9, 10*i+8),
     (10*i+9, 10*i+9), (10*i+11, 10*i+9)]

def rawYEdges (j : ℕ) (b : Bool) : List (ℕ × ℕ) :=
  if b then [(10*j+2, 10*j+3), (10*j+3, 10*j+2)]
  else [(10*j+2, 10*j+2), (10*j+3, 10*j+3)]

def rawCIfaceEdges (i p : ℕ) : List (ℕ × ℕ) :=
  [(10*p+2, 10*i+0), (10*p+3, 10*i+1), (10*i+4, 10*p+2), (10*i+5, 10*p+3)]

def rawTailEdges (k rem : ℕ) : List (ℕ × ℕ) :=
  ((List.range (rem + 1)).flatMap fun q => [(10*k+2*q, 10*k+2*q), (10*k+2*q+1, 10*k+2*q+1)]) ++
  ((List.range rem).flatMap fun q => [(10*k+2*q+2, 10*k+2*q), (10*k+2*q+3, 10*k+2*q+1)])

def gadgetDesc (a b tr : Bool) (q : Fin 10) : Bool × Bool × Fin 10 :=
  match a, tr, q.val with
  | false, false, 0 => (false, false, 0)
  | false, false, 1 => (true,  false, 0)
  | false, false, 2 => (false, true,  2)
  | false, false, 3 => (true,  true,  if b then 3 else 2)
  | false, false, 4 => (false, false, if b then 5 else 4)
  | false, false, 5 => (true,  false, 4)
  | false, false, 6 => (false, false, if b then 4 else 5)
  | false, false, 7 => (true,  true,  if b then 2 else 3)
  | false, false, 8 => (false, true,  3)
  | false, false, _ => (true,  false, 1)
  | false, true,  0 => (false, false, 1)
  | false, true,  1 => (true,  false, 5)
  | false, true,  2 => (false, false, 6)
  | false, true,  3 => (true,  false, 6)
  | false, true,  4 => (false, false, 7)
  | false, true,  5 => (true,  false, 7)
  | false, true,  6 => (false, false, 8)
  | false, true,  7 => (true,  false, 8)
  | false, true,  8 => (false, false, 9)
  | false, true,  _ => (true,  false, 9)
  | true,  false, 0 => (false, false, 0)
  | true,  false, 1 => (true,  false, 0)
  | true,  false, 2 => (false, true,  2)
  | true,  false, 3 => (true,  true,  if b then 3 else 2)
  | true,  false, 4 => (false, false, if b then 5 else 4)
  | true,  false, 5 => (true,  false, if b then 7 else 4)
  | true,  false, 6 => (false, false, if b then 8 else 6)
  | true,  false, 7 => (true,  false, if b then 8 else 5)
  | true,  false, 8 => (false, false, if b then 9 else 7)
  | true,  false, _ => (true,  false, if b then 9 else 6)
  | true,  true,  0 => (false, false, 1)
  | true,  true,  1 => (true,  false, 1)
  | true,  true,  2 => (false, true,  3)
  | true,  true,  3 => (true,  true,  if b then 2 else 3)
  | true,  true,  4 => (false, false, if b then 4 else 5)
  | true,  true,  5 => (true,  false, if b then 4 else 7)
  | true,  true,  6 => (false, false, if b then 6 else 8)
  | true,  true,  7 => (true,  false, if b then 5 else 8)
  | true,  true,  8 => (false, false, if b then 7 else 9)
  | true,  true,  _ => (true,  false, if b then 6 else 9)

def gadgetNodeRaw (i p : ℕ) (a b tr : Bool) (q : Fin 10) : ℕ ⊕ ℕ :=
  let d := gadgetDesc a b tr q
  let base := if d.2.1 then p else i
  if d.1 then Sum.inr (10 * base + d.2.2.val) else Sum.inl (10 * base + d.2.2.val)

lemma gadgetDesc_usesP_iff : ∀ (a b tr : Bool) (q : Fin 10),
    (gadgetDesc a b tr q).2.1 = true ↔
      ((gadgetDesc a b tr q).2.2.val = 2 ∨ (gadgetDesc a b tr q).2.2.val = 3) := by
  decide

lemma gadgetDesc_inj : ∀ (a b tr1 tr2 : Bool) (q1 q2 : Fin 10),
    gadgetDesc a b tr1 q1 = gadgetDesc a b tr2 q2 → tr1 = tr2 ∧ q1 = q2 := by
  decide

lemma gadgetNodeRaw_lt {i p k : ℕ} (hi : i < k) (hp : p < k) (a b tr : Bool) (q : Fin 10) :
    match gadgetNodeRaw i p a b tr q with
    | Sum.inl v => v < 10 * k
    | Sum.inr v => v < 10 * k := by
  unfold gadgetNodeRaw
  set d := gadgetDesc a b tr q
  have ho : d.2.2.val < 10 := d.2.2.isLt
  cases h1 : d.1 <;> cases h2 : d.2.1 <;> simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] <;> omega

lemma gadgetNodeRaw_div_mod (i p : ℕ) (a b tr : Bool) (q : Fin 10) :
    match gadgetNodeRaw i p a b tr q with
    | Sum.inl v => ((v % 10 = 2 ∨ v % 10 = 3) ∧ v / 10 = p) ∨ (¬(v % 10 = 2 ∨ v % 10 = 3) ∧ v / 10 = i)
    | Sum.inr v => ((v % 10 = 2 ∨ v % 10 = 3) ∧ v / 10 = p) ∨ (¬(v % 10 = 2 ∨ v % 10 = 3) ∧ v / 10 = i) := by
  unfold gadgetNodeRaw
  have hiff := gadgetDesc_usesP_iff a b tr q
  set d := gadgetDesc a b tr q
  have ho : d.2.2.val < 10 := d.2.2.isLt
  have hmod : ∀ b : ℕ, (10 * b + d.2.2.val) % 10 = d.2.2.val := fun b => by
    rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt ho
  have hdiv : ∀ b : ℕ, (10 * b + d.2.2.val) / 10 = b := fun b => by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt ho, Nat.add_zero]
  cases h1 : d.1 <;> cases h2 : d.2.1 <;> simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, hmod, hdiv]
  · simp [h2] at hiff; exact Or.inr ⟨fun h => h.elim hiff.1 hiff.2, by simp⟩
  · simp [h2] at hiff; exact Or.inl ⟨hiff, by simp⟩
  · simp [h2] at hiff; exact Or.inr ⟨fun h => h.elim hiff.1 hiff.2, by simp⟩
  · simp [h2] at hiff; exact Or.inl ⟨hiff, by simp⟩

lemma gadgetNodeRaw_inj_same (i p : ℕ) (a b tr1 tr2 : Bool) (q1 q2 : Fin 10)
    (heq : gadgetNodeRaw i p a b tr1 q1 = gadgetNodeRaw i p a b tr2 q2) :
    tr1 = tr2 ∧ q1 = q2 := by
  apply gadgetDesc_inj a b tr1 tr2 q1 q2
  unfold gadgetNodeRaw at heq
  have hiff1 := gadgetDesc_usesP_iff a b tr1 q1
  have hiff2 := gadgetDesc_usesP_iff a b tr2 q2
  set d1 := gadgetDesc a b tr1 q1
  set d2 := gadgetDesc a b tr2 q2
  dsimp only at heq
  have ho1 : d1.2.2.val < 10 := d1.2.2.isLt
  have ho2 : d2.2.2.val < 10 := d2.2.2.isLt
  have hd1 : d1.1 = d2.1 := by
    cases h1 : d1.1 <;> cases h2 : d2.1 <;> simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at heq
    · rfl
    · cases heq
    · cases heq
    · rfl
  have hval : (10 * (if d1.2.1 then p else i) + d1.2.2.val) =
      (10 * (if d2.2.1 then p else i) + d2.2.2.val) := by
    cases h1 : d1.1 <;> rw [h1] at hd1 <;> simp only [h1, ← hd1, Bool.false_eq_true, ↓reduceIte] at heq
    · exact Sum.inl.inj heq
    · exact Sum.inr.inj heq
  have hoff : d1.2.2 = d2.2.2 := Fin.ext (by omega)
  have hup : d1.2.1 = d2.2.1 := by
    apply Bool.eq_iff_iff.mpr
    rw [hiff1, hiff2, hoff]
  exact Prod.ext hd1 (Prod.ext hup hoff)

def stepEdgeCode (a b tr : Bool) (q : Fin 9) : Bool × Bool × Fin 10 × Bool × Fin 10 :=
  let d1 := gadgetDesc a b tr ⟨q.val, by omega⟩
  let d2 := gadgetDesc a b tr ⟨q.val + 1, by omega⟩
  if d1.1 then (true, d2.2.1, d2.2.2, d1.2.1, d1.2.2)
  else (false, d1.2.1, d1.2.2, d2.2.1, d2.2.2)

def allowedStepList (a b : Bool) : List (Bool × Fin 10 × Bool × Fin 10) :=
  (if a then
    [(false, 0, false, 0), (false, 1, false, 1),
     (false, 4, false, 4), (false, 6, false, 4), (false, 6, false, 5), (false, 7, false, 5),
     (false, 7, false, 6),
     (false, 5, false, 7), (false, 8, false, 7), (false, 8, false, 8), (false, 9, false, 8),
     (false, 9, false, 9)]
   else
    [(false, 0, false, 0), (false, 4, false, 4), (false, 5, false, 4),
     (false, 1, false, 5), (false, 6, false, 5), (false, 6, false, 6), (false, 7, false, 6),
     (false, 7, false, 7), (false, 8, false, 7), (false, 8, false, 8), (false, 9, false, 8),
     (false, 9, false, 9)]) ++
  (if b then [(true, 2, true, 3), (true, 3, true, 2)]
   else [(true, 2, true, 2), (true, 3, true, 3)]) ++
  [(true, 2, false, 0), (true, 3, false, 1), (false, 4, true, 2), (false, 5, true, 3)]

lemma gadgetDesc_step_bipartite : ∀ (a b tr : Bool) (q : Fin 9),
    (gadgetDesc a b tr ⟨q.val, by omega⟩).1 ≠ (gadgetDesc a b tr ⟨q.val + 1, by omega⟩).1 ∧
    (stepEdgeCode a b tr q).2 ∈ allowedStepList a b := by
  decide

lemma gadgetNodeRaw_step_mem (i p : ℕ) (a b tr : Bool) (q : Fin 9) :
    ∃ e ∈ rawXEdges i a ++ rawYEdges p b ++ rawCIfaceEdges i p,
      (gadgetNodeRaw i p a b tr ⟨q.val, by omega⟩ = Sum.inl e.1 ∧
       gadgetNodeRaw i p a b tr ⟨q.val + 1, by omega⟩ = Sum.inr e.2) ∨
      (gadgetNodeRaw i p a b tr ⟨q.val, by omega⟩ = Sum.inr e.2 ∧
       gadgetNodeRaw i p a b tr ⟨q.val + 1, by omega⟩ = Sum.inl e.1) := by
  have hchk := gadgetDesc_step_bipartite a b tr q
  set d1 := gadgetDesc a b tr ⟨q.val, by omega⟩
  set d2 := gadgetDesc a b tr ⟨q.val + 1, by omega⟩
  have hmem_code : (stepEdgeCode a b tr q).2 ∈ allowedStepList a b := hchk.2
  have hcode_mem : ∀ c ∈ allowedStepList a b,
      (10 * (if c.1 then p else i) + c.2.1.val, 10 * (if c.2.2.1 then p else i) + c.2.2.2.val) ∈
        rawXEdges i a ++ rawYEdges p b ++ rawCIfaceEdges i p := by
    intro c hc
    cases a <;> cases b <;>
      simp only [allowedStepList, rawXEdges, rawYEdges, rawCIfaceEdges, Bool.false_eq_true, ↓reduceIte,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢ <;>
      rcases hc with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
                      (rfl | rfl)) | (rfl | rfl | rfl | rfl) <;>
      simp
  let c := (stepEdgeCode a b tr q).2
  refine ⟨(10 * (if c.1 then p else i) + c.2.1.val, 10 * (if c.2.2.1 then p else i) + c.2.2.2.val),
    hcode_mem c hmem_code, ?_⟩
  unfold gadgetNodeRaw
  have hne : d1.1 ≠ d2.1 := hchk.1
  cases h1 : d1.1 <;> cases h2 : d2.1
  · exact absurd (h1.trans h2.symm) hne
  · left
    simp [c, stepEdgeCode, d1, d2, h1, h2]
  · right
    simp [c, stepEdgeCode, d1, d2, h1, h2]
  · exact absurd (h1.trans h2.symm) hne

lemma gadgetNodeRaw_exit_mem (i p : ℕ) (a b tr : Bool) :
    ∃ e ∈ rawXEdges i a,
      gadgetNodeRaw i p a b tr 9 = Sum.inr e.2 ∧
      Sum.inl (10 * (i + 1) + if Bool.xor tr (a && b) then 1 else 0) = (Sum.inl e.1 : ℕ ⊕ ℕ) := by
  cases a <;> cases b <;> cases tr <;>
    simp [gadgetNodeRaw, gadgetDesc, rawXEdges] <;> omega

def runPar {k : ℕ} (x y : Fin k → Bool) (π : Equiv.Perm (Fin k)) (r : ℕ) : Bool :=
  decide (((Finset.univ.filter (fun i : Fin k => i.val < r ∧ x i = true ∧ y (π i) = true)).card % 2) = 1)

lemma runPar_zero {k : ℕ} (x y : Fin k → Bool) (π : Equiv.Perm (Fin k)) :
    runPar x y π 0 = false := by
  simp [runPar]

lemma runPar_succ {k : ℕ} (x y : Fin k → Bool) (π : Equiv.Perm (Fin k)) (i : Fin k) :
    runPar x y π (i.val + 1) = Bool.xor (runPar x y π i.val) (x i && y (π i)) := by
  let S1 := Finset.univ.filter (fun t : Fin k => t.val < i.val ∧ x t = true ∧ y (π t) = true)
  let S2 := Finset.univ.filter (fun t : Fin k => t.val < i.val + 1 ∧ x t = true ∧ y (π t) = true)
  change decide (S2.card % 2 = 1) = Bool.xor (decide (S1.card % 2 = 1)) (x i && y (π i))
  by_cases hab : x i = true ∧ y (π i) = true
  · have hS2 : S2 = insert i S1 := by
      ext t; simp only [S2, S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro ⟨hlt, hx, hy⟩
        by_cases ht : t = i
        · exact Or.inl ht
        · right
          have hne : t.val ≠ i.val := fun h => ht (Fin.ext h)
          exact ⟨by omega, hx, hy⟩
      · rintro (rfl | ⟨hlt, hx, hy⟩)
        · exact ⟨by omega, hab.1, hab.2⟩
        · exact ⟨by omega, hx, hy⟩
    have hnot : i ∉ S1 := by simp [S1]
    rw [hS2, Finset.card_insert_of_notMem hnot, hab.1, hab.2]
    change decide ((S1.card + 1) % 2 = 1) = Bool.xor (decide (S1.card % 2 = 1)) true
    have : S1.card % 2 = 0 ∨ S1.card % 2 = 1 := by omega
    rcases this with h | h <;> simp [h, Nat.add_mod]
  · have hS2 : S2 = S1 := by
      ext t; simp only [S2, S1, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hlt, hx, hy⟩
        have ht : t ≠ i := fun h => hab (h ▸ ⟨hx, hy⟩)
        have hne : t.val ≠ i.val := fun h => ht (Fin.ext h)
        exact ⟨by omega, hx, hy⟩
      · intro ⟨hlt, hx, hy⟩; exact ⟨by omega, hx, hy⟩
    have hbf : (x i && y (π i)) = false := by
      cases hx : x i <;> cases hy : y (π i) <;> simp_all
    rw [hS2, hbf]; simp

lemma runPar_full {k : ℕ} (x y : Fin k → Bool) (π : Equiv.Perm (Fin k)) :
    runPar x y π k =
      decide (((Finset.univ.filter (fun i : Fin k => x i = true ∧ y (π i) = true)).card % 2) = 1) := by
  unfold runPar
  have hS : Finset.univ.filter (fun i : Fin k => i.val < k ∧ x i = true ∧ y (π i) = true) =
      Finset.univ.filter (fun i : Fin k => x i = true ∧ y (π i) = true) := by
    ext i; simp
  rw [hS]

lemma rawXEdges_bounds (i : ℕ) (a : Bool) (e : ℕ × ℕ) (he : e ∈ rawXEdges i a) :
    e.1 < 10 * (i + 1) + 2 ∧ e.2 < 10 * (i + 1) ∧
    ¬(e.1 % 10 = 2 ∨ e.1 % 10 = 3) ∧ ¬(e.2 % 10 = 2 ∨ e.2 % 10 = 3) ∧
    e.2 / 10 = i := by
  cases a <;>
    simp only [rawXEdges, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at he <;>
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩

lemma rawYEdges_bounds (j : ℕ) (b : Bool) (e : ℕ × ℕ) (he : e ∈ rawYEdges j b) :
    e.1 < 10 * (j + 1) ∧ e.2 < 10 * (j + 1) ∧
    (e.1 % 10 = 2 ∨ e.1 % 10 = 3) ∧ (e.2 % 10 = 2 ∨ e.2 % 10 = 3) ∧
    e.1 / 10 = j ∧ e.2 / 10 = j := by
  cases b <;>
    simp only [rawYEdges, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at he <;>
    rcases he with rfl | rfl <;>
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

lemma rawCIfaceEdges_bounds (i p : ℕ) (e : ℕ × ℕ) (he : e ∈ rawCIfaceEdges i p) :
    e.1 < 10 * (max i p + 1) ∧ e.2 < 10 * (max i p + 1) ∧
    (((e.1 % 10 = 2 ∨ e.1 % 10 = 3) ∧ ¬(e.2 % 10 = 2 ∨ e.2 % 10 = 3)) ∨
     (¬(e.1 % 10 = 2 ∨ e.1 % 10 = 3) ∧ (e.2 % 10 = 2 ∨ e.2 % 10 = 3))) := by
  simp only [rawCIfaceEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by omega, by omega, Or.inl ⟨by omega, by omega⟩⟩
  · exact ⟨by omega, by omega, Or.inl ⟨by omega, by omega⟩⟩
  · exact ⟨by omega, by omega, Or.inr ⟨by omega, by omega⟩⟩
  · exact ⟨by omega, by omega, Or.inr ⟨by omega, by omega⟩⟩

lemma rawTailEdges_bounds (k rem : ℕ) (e : ℕ × ℕ) (he : e ∈ rawTailEdges k rem) :
    10 * k ≤ e.2 ∧ e.1 < 10 * k + 2 * rem + 2 ∧ e.2 < 10 * k + 2 * rem + 2 := by
  simp only [rawTailEdges, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨q, hq, rfl | rfl⟩ | ⟨q, hq, rfl | rfl⟩ <;> omega

def pathRawFn {m k : ℕ} (x y : Fin k → Bool) (π : Equiv.Perm (Fin k)) :
    Fin 2 × Fin (2 * m + 2) → ℕ ⊕ ℕ := fun jt =>
  let j := jt.1
  let t := jt.2
  if ht : t.val < 10 * k then
    let i : Fin k := ⟨t.val / 10, by omega⟩
    let q : Fin 10 := ⟨t.val % 10, Nat.mod_lt _ (by omega)⟩
    let tr := Bool.xor (decide (j = 1)) (runPar x y π i.val)
    gadgetNodeRaw i.val (π i).val (x i) (y (π i)) tr q
  else
    let d := t.val - 10 * k
    let q := d / 2
    let tr := Bool.xor (decide (j = 1)) (runPar x y π k)
    if d % 2 = 0 then Sum.inl (10 * k + 2 * q + if tr then 1 else 0)
    else Sum.inr (10 * k + 2 * q + if tr then 1 else 0)

lemma pathRawFn_lt {m k : ℕ} (h10k : 10 * k + 2 ≤ 2 * m + 2)
    (x y : Fin k → Bool) (π : Equiv.Perm (Fin k)) (jt : Fin 2 × Fin (2 * m + 2)) :
    match pathRawFn x y π jt with
    | Sum.inl v => v < 2 * m + 2
    | Sum.inr v => v < 2 * m + 2 := by
  rcases jt with ⟨j, t⟩
  by_cases ht : t.val < 10 * k
  · simp only [pathRawFn, ht, ↓reduceDIte]
    have hg := gadgetNodeRaw_lt (show t.val / 10 < k by omega) (π ⟨t.val / 10, by omega⟩).isLt
      (x ⟨t.val / 10, by omega⟩) (y (π ⟨t.val / 10, by omega⟩))
      (Bool.xor (decide (j = 1)) (runPar x y π (t.val / 10))) ⟨t.val % 10, Nat.mod_lt _ (by omega)⟩
    cases hval : gadgetNodeRaw _ _ _ _ _ _ with
    | inl v => rw [hval] at hg; dsimp only at hg ⊢; omega
    | inr v => rw [hval] at hg; dsimp only at hg ⊢; omega
  · simp only [pathRawFn, ht, ↓reduceDIte]
    have htv := t.isLt
    split_ifs <;> dsimp only <;> omega

lemma pathRawFn_inj {m k : ℕ} (x y : Fin k → Bool) (π : Equiv.Perm (Fin k)) :
    Function.Injective (pathRawFn (m := m) x y π) := by
  rintro ⟨j1, t1⟩ ⟨j2, t2⟩ heq
  by_cases h1 : t1.val < 10 * k <;> by_cases h2 : t2.val < 10 * k
  · simp only [pathRawFn, h1, h2, ↓reduceDIte] at heq
    set i1 : Fin k := ⟨t1.val / 10, by omega⟩
    set i2 : Fin k := ⟨t2.val / 10, by omega⟩
    set q1 : Fin 10 := ⟨t1.val % 10, Nat.mod_lt _ (by omega)⟩
    set q2 : Fin 10 := ⟨t2.val % 10, Nat.mod_lt _ (by omega)⟩
    set tr1 := Bool.xor (decide (j1 = 1)) (runPar x y π i1.val)
    set tr2 := Bool.xor (decide (j2 = 1)) (runPar x y π i2.val)
    have hdm1 := gadgetNodeRaw_div_mod i1.val (π i1).val (x i1) (y (π i1)) tr1 q1
    have hdm2 := gadgetNodeRaw_div_mod i2.val (π i2).val (x i2) (y (π i2)) tr2 q2
    have hi_eq : i1 = i2 := by
      cases hv1 : gadgetNodeRaw i1.val (π i1).val (x i1) (y (π i1)) tr1 q1 with
      | inl v =>
        rw [hv1] at hdm1 heq; rw [← heq] at hdm2
        rcases hdm1 with ⟨hm1, hd1⟩ | ⟨hm1, hd1⟩ <;> rcases hdm2 with ⟨hm2, hd2⟩ | ⟨hm2, hd2⟩
        · exact π.injective (Fin.ext (hd1.symm.trans hd2))
        · exact absurd hm1 hm2
        · exact absurd hm2 hm1
        · exact Fin.ext (hd1.symm.trans hd2)
      | inr v =>
        rw [hv1] at hdm1 heq; rw [← heq] at hdm2
        rcases hdm1 with ⟨hm1, hd1⟩ | ⟨hm1, hd1⟩ <;> rcases hdm2 with ⟨hm2, hd2⟩ | ⟨hm2, hd2⟩
        · exact π.injective (Fin.ext (hd1.symm.trans hd2))
        · exact absurd hm1 hm2
        · exact absurd hm2 hm1
        · exact Fin.ext (hd1.symm.trans hd2)
    have hi12 : i1.val = i2.val := congrArg Fin.val hi_eq
    have heq' : gadgetNodeRaw i2.val (π i2).val (x i2) (y (π i2)) tr1 q1 =
        gadgetNodeRaw i2.val (π i2).val (x i2) (y (π i2)) tr2 q2 := by
      change gadgetNodeRaw i1.val (π i1).val (x i1) (y (π i1)) tr1 q1 = _ at heq
      rw [hi_eq] at heq
      exact heq
    obtain ⟨htr_eq, hq_eq⟩ := gadgetNodeRaw_inj_same i2.val (π i2).val (x i2) (y (π i2)) tr1 tr2 q1 q2 heq'
    have hj_eq : j1 = j2 := by
      have htr_eq' : Bool.xor (decide (j1 = 1)) (runPar x y π i2.val) =
          Bool.xor (decide (j2 = 1)) (runPar x y π i2.val) := by
        simpa only [tr1, tr2, hi12] using htr_eq
      fin_cases j1 <;> fin_cases j2 <;> cases runPar x y π i2.val <;> simp at htr_eq' <;> rfl
    have hqv : t1.val % 10 = t2.val % 10 := congrArg Fin.val hq_eq
    have hdv : t1.val / 10 = t2.val / 10 := hi12
    have ht_eq : t1 = t2 := Fin.ext (by omega)
    exact Prod.ext hj_eq ht_eq
  · exfalso
    simp only [pathRawFn, h1, h2, ↓reduceDIte] at heq
    have hg1 := gadgetNodeRaw_lt (show t1.val / 10 < k by omega) (π ⟨t1.val / 10, by omega⟩).isLt
      (x ⟨t1.val / 10, by omega⟩) (y (π ⟨t1.val / 10, by omega⟩))
      (Bool.xor (decide (j1 = 1)) (runPar x y π (t1.val / 10))) ⟨t1.val % 10, Nat.mod_lt _ (by omega)⟩
    cases hv1 : gadgetNodeRaw _ _ _ _ _ _ with
    | inl v =>
      rw [hv1] at hg1 heq
      by_cases hmod : (t2.val - 10 * k) % 2 = 0 <;> simp only [hmod, ↓reduceIte] at heq
      · have hv := Sum.inl.inj heq; dsimp only at hg1; split_ifs at hv <;> omega
      · cases heq
    | inr v =>
      rw [hv1] at hg1 heq
      by_cases hmod : (t2.val - 10 * k) % 2 = 0 <;> simp only [hmod, ↓reduceIte] at heq
      · cases heq
      · have hv := Sum.inr.inj heq; dsimp only at hg1; split_ifs at hv <;> omega
  · exfalso
    simp only [pathRawFn, h1, h2, ↓reduceDIte] at heq
    have hg2 := gadgetNodeRaw_lt (show t2.val / 10 < k by omega) (π ⟨t2.val / 10, by omega⟩).isLt
      (x ⟨t2.val / 10, by omega⟩) (y (π ⟨t2.val / 10, by omega⟩))
      (Bool.xor (decide (j2 = 1)) (runPar x y π (t2.val / 10))) ⟨t2.val % 10, Nat.mod_lt _ (by omega)⟩
    cases hv2 : gadgetNodeRaw _ _ _ _ _ _ with
    | inl v =>
      rw [hv2] at hg2 heq
      by_cases hmod : (t1.val - 10 * k) % 2 = 0 <;> simp only [hmod, ↓reduceIte] at heq
      · have hv := Sum.inl.inj heq; dsimp only at hg2; split_ifs at hv <;> omega
      · cases heq
    | inr v =>
      rw [hv2] at hg2 heq
      by_cases hmod : (t1.val - 10 * k) % 2 = 0 <;> simp only [hmod, ↓reduceIte] at heq
      · cases heq
      · have hv := Sum.inr.inj heq; dsimp only at hg2; split_ifs at hv <;> omega
  · simp only [pathRawFn, h1, h2, ↓reduceDIte] at heq
    by_cases hm1 : (t1.val - 10 * k) % 2 = 0 <;> by_cases hm2 : (t2.val - 10 * k) % 2 = 0 <;>
      simp only [hm1, hm2, ↓reduceIte] at heq
    · have hv := Sum.inl.inj heq
      have htr_eq : Bool.xor (decide (j1 = 1)) (runPar x y π k) =
          Bool.xor (decide (j2 = 1)) (runPar x y π k) := by
        cases htr1 : Bool.xor (decide (j1 = 1)) (runPar x y π k) <;>
          cases htr2 : Bool.xor (decide (j2 = 1)) (runPar x y π k) <;>
          rw [htr1, htr2] at hv <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv <;>
          first | rfl | (exfalso; omega)
      have hj_eq : j1 = j2 := by
        fin_cases j1 <;> fin_cases j2 <;> cases runPar x y π k <;> simp at htr_eq <;> rfl
      have hd_eq : (t1.val - 10 * k) / 2 = (t2.val - 10 * k) / 2 := by rw [htr_eq] at hv; omega
      have ht_eq : t1 = t2 := Fin.ext (by omega)
      exact Prod.ext hj_eq ht_eq
    · cases heq
    · cases heq
    · have hv := Sum.inr.inj heq
      have htr_eq : Bool.xor (decide (j1 = 1)) (runPar x y π k) =
          Bool.xor (decide (j2 = 1)) (runPar x y π k) := by
        cases htr1 : Bool.xor (decide (j1 = 1)) (runPar x y π k) <;>
          cases htr2 : Bool.xor (decide (j2 = 1)) (runPar x y π k) <;>
          rw [htr1, htr2] at hv <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv <;>
          first | rfl | (exfalso; omega)
      have hj_eq : j1 = j2 := by
        fin_cases j1 <;> fin_cases j2 <;> cases runPar x y π k <;> simp at htr_eq <;> rfl
      have hd_eq : (t1.val - 10 * k) / 2 = (t2.val - 10 * k) / 2 := by rw [htr_eq] at hv; omega
      have ht_eq : t1 = t2 := Fin.ext (by omega)
      exact Prod.ext hj_eq ht_eq

lemma exists_two_path_embedding {m k : ℕ} (s l t r : Fin (2 * m + 2)) (hsl : s ≠ l) (htr : t ≠ r)
    (hk : 2 ≤ k) (hkn : 24 * k + 16 ≤ 2 * m + 2) :
    let len := 2 * m + 1
    let n := len + 1
    let V := Fin n
    let E := V × V
    let I := Fin k
    let W := I → Bool
    let dot := fun (x y : W) => decide
      (((Finset.univ.filter (fun i : I => x i = true ∧ y i = true)).card % 2) = 1)
    ∃ (X Y : W → Finset E) (C : Equiv.Perm I → Finset E),
      Function.Injective X ∧ Function.Injective Y ∧
      (∀ x y π, Disjoint (X x) (Y y) ∧ Disjoint (X x) (C π) ∧ Disjoint (Y y) (C π)) ∧
      (∀ i j : I, let D := C (Equiv.swap i j)
                  (D \ C 1).card + (C 1 \ D).card ≤ 64) ∧
      (∀ π x y, let D := X x ∪ Y y ∪ C π
        (D.card = 2 * len ∧ ∃ f : (Fin 2 × Fin (len + 1)) ≃ (V ⊕ V),
          f (0, 0) = Sum.inl s ∧ f (1, 0) = Sum.inl l ∧
          ((f (0, Fin.last len) = Sum.inr t ∧ f (1, Fin.last len) = Sum.inr r) ∨
           (f (0, Fin.last len) = Sum.inr r ∧ f (1, Fin.last len) = Sum.inr t)) ∧
          ∀ (j : Fin 2) (i : Fin len), ∃ e ∈ D,
            (f (j, i.castSucc) = Sum.inl e.1 ∧ f (j, i.succ) = Sum.inr e.2) ∨
            (f (j, i.castSucc) = Sum.inr e.2 ∧ f (j, i.succ) = Sum.inl e.1)) ∧
        ((∃ (c p : Fin 3) (left right : V → Fin 3), c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
            (∀ i, left i ≠ c ∧ right i ≠ c) ∧ ∀ e ∈ D, left e.1 ≠ right e.2) ↔
          dot x (fun i => y (π i)) = true)) := by
  let len := 2 * m + 1
  let n := 2 * m + 2
  have hn2 : 2 ≤ n := by omega
  have h10k : 10 * k + 2 ≤ n := by omega
  let rem := m - 5 * k
  obtain ⟨αL, hαL0, hαL1⟩ := exists_equiv_pair hn2 s l hsl
  obtain ⟨αR, hαRt, hαRr⟩ := exists_equiv_last_pair hn2 t r htr
  let mkE : ℕ × ℕ → Fin n × Fin n := fun e =>
    (αL ⟨e.1 % n, Nat.mod_lt _ (by omega)⟩, αR ⟨e.2 % n, Nat.mod_lt _ (by omega)⟩)
  have hmkE_inj : ∀ e1 e2 : ℕ × ℕ, e1.1 < n → e1.2 < n → e2.1 < n → e2.2 < n →
      mkE e1 = mkE e2 → e1 = e2 := by
    intro e1 e2 h11 h12 h21 h22 heq
    have hL := congrArg Fin.val (αL.injective (congrArg Prod.fst heq))
    have hR := congrArg Fin.val (αR.injective (congrArg Prod.snd heq))
    simp only [Nat.mod_eq_of_lt h11, Nat.mod_eq_of_lt h12,
               Nat.mod_eq_of_lt h21, Nat.mod_eq_of_lt h22] at hL hR
    exact Prod.ext hL hR
  let Xraw : (Fin k → Bool) → Finset (ℕ × ℕ) := fun x =>
    Finset.univ.biUnion fun i : Fin k => (rawXEdges i.val (x i)).toFinset
  let Yraw : (Fin k → Bool) → Finset (ℕ × ℕ) := fun y =>
    Finset.univ.biUnion fun j : Fin k => (rawYEdges j.val (y j)).toFinset
  let CifaceRaw : Equiv.Perm (Fin k) → Finset (ℕ × ℕ) := fun π =>
    Finset.univ.biUnion fun i : Fin k => (rawCIfaceEdges i.val (π i).val).toFinset
  let CtailRaw : Finset (ℕ × ℕ) := (rawTailEdges k rem).toFinset
  let Craw : Equiv.Perm (Fin k) → Finset (ℕ × ℕ) := fun π => CifaceRaw π ∪ CtailRaw
  have hX_lt : ∀ x e, e ∈ Xraw x → e.1 < n ∧ e.2 < n := by
    intro x e he
    simp only [Xraw, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset] at he
    obtain ⟨i, hi⟩ := he
    have hb := rawXEdges_bounds i.val (x i) e hi
    have := i.isLt; omega
  have hY_lt : ∀ y e, e ∈ Yraw y → e.1 < n ∧ e.2 < n := by
    intro y e he
    simp only [Yraw, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset] at he
    obtain ⟨j, hj⟩ := he
    have hb := rawYEdges_bounds j.val (y j) e hj
    have := j.isLt; omega
  have hC_lt : ∀ π e, e ∈ Craw π → e.1 < n ∧ e.2 < n := by
    intro π e he
    simp only [Craw, CifaceRaw, CtailRaw, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_univ, true_and, List.mem_toFinset] at he
    rcases he with ⟨i, hi⟩ | ht
    · have hb := rawCIfaceEdges_bounds i.val (π i).val e hi
      have h1 := i.isLt; have h2 := (π i).isLt; omega
    · have hb := rawTailEdges_bounds k rem e ht; omega
  let X : (Fin k → Bool) → Finset (Fin n × Fin n) := fun x => (Xraw x).image mkE
  let Y : (Fin k → Bool) → Finset (Fin n × Fin n) := fun y => (Yraw y).image mkE
  let C : Equiv.Perm (Fin k) → Finset (Fin n × Fin n) := fun π => (Craw π).image mkE
  have hX_inj_raw : Function.Injective Xraw := by
    intro x1 x2 heq
    funext i
    have hmem : ∀ x : Fin k → Bool, (10 * i.val + 1, 10 * i.val + 1) ∈ Xraw x ↔ x i = true := by
      intro x
      simp only [Xraw, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
      constructor
      · rintro ⟨i', hi'⟩
        have hb := rawXEdges_bounds i'.val (x i') _ hi'
        have hii : i' = i := Fin.ext (by omega)
        subst hii
        cases hx : x i' <;> simp [rawXEdges, hx] at hi' <;> try omega
        rfl
      · intro hx
        exact ⟨i, by simp [rawXEdges, hx]⟩
    have h1 := hmem x1
    have h2 := hmem x2
    rw [heq] at h1
    exact Bool.eq_iff_iff.mpr (h1.symm.trans h2)
  have hY_inj_raw : Function.Injective Yraw := by
    intro y1 y2 heq
    funext j
    have hmem : ∀ y : Fin k → Bool, (10 * j.val + 2, 10 * j.val + 3) ∈ Yraw y ↔ y j = true := by
      intro y
      simp only [Yraw, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
      constructor
      · rintro ⟨j', hj'⟩
        have hb := rawYEdges_bounds j'.val (y j') _ hj'
        have hjj : j' = j := Fin.ext (by omega)
        subst hjj
        cases hy : y j' <;> simp [rawYEdges, hy] at hj' <;> try omega
        rfl
      · intro hy
        exact ⟨j, by simp [rawYEdges, hy]⟩
    have h1 := hmem y1
    have h2 := hmem y2
    rw [heq] at h1
    exact Bool.eq_iff_iff.mpr (h1.symm.trans h2)
  have hX_inj : Function.Injective X := by
    intro x1 x2 heq
    apply hX_inj_raw
    ext e
    constructor <;> intro he
    · have h1 : mkE e ∈ X x2 := heq ▸ Finset.mem_image_of_mem mkE he
      obtain ⟨e', he', hm⟩ := Finset.mem_image.mp h1
      have hlt1 := hX_lt x1 e he; have hlt2 := hX_lt x2 e' he'
      have := hmkE_inj e' e hlt2.1 hlt2.2 hlt1.1 hlt1.2 hm; rwa [← this]
    · have h1 : mkE e ∈ X x1 := heq.symm ▸ Finset.mem_image_of_mem mkE he
      obtain ⟨e', he', hm⟩ := Finset.mem_image.mp h1
      have hlt1 := hX_lt x2 e he; have hlt2 := hX_lt x1 e' he'
      have := hmkE_inj e' e hlt2.1 hlt2.2 hlt1.1 hlt1.2 hm; rwa [← this]
  have hY_inj : Function.Injective Y := by
    intro y1 y2 heq
    apply hY_inj_raw
    ext e
    constructor <;> intro he
    · have h1 : mkE e ∈ Y y2 := heq ▸ Finset.mem_image_of_mem mkE he
      obtain ⟨e', he', hm⟩ := Finset.mem_image.mp h1
      have hlt1 := hY_lt y1 e he; have hlt2 := hY_lt y2 e' he'
      have := hmkE_inj e' e hlt2.1 hlt2.2 hlt1.1 hlt1.2 hm; rwa [← this]
    · have h1 : mkE e ∈ Y y1 := heq.symm ▸ Finset.mem_image_of_mem mkE he
      obtain ⟨e', he', hm⟩ := Finset.mem_image.mp h1
      have hlt1 := hY_lt y2 e he; have hlt2 := hY_lt y1 e' he'
      have := hmkE_inj e' e hlt2.1 hlt2.2 hlt1.1 hlt1.2 hm; rwa [← this]
  have hdisj_raw : ∀ x y π,
      Disjoint (Xraw x) (Yraw y) ∧ Disjoint (Xraw x) (Craw π) ∧ Disjoint (Yraw y) (Craw π) := by
    intro x y π
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro e hx hy
      simp only [Xraw, Yraw, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset] at hx hy
      obtain ⟨i, hi⟩ := hx; obtain ⟨j, hj⟩ := hy
      exact (rawXEdges_bounds i.val (x i) e hi).2.2.1 (rawYEdges_bounds j.val (y j) e hj).2.2.1
    · rw [Finset.disjoint_left]
      intro e hx hc
      simp only [Xraw, Craw, CifaceRaw, CtailRaw, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_univ, true_and, List.mem_toFinset] at hx hc
      obtain ⟨i, hi⟩ := hx
      have hbx := rawXEdges_bounds i.val (x i) e hi
      rcases hc with ⟨i', hi'⟩ | ht
      · rcases (rawCIfaceEdges_bounds i'.val (π i').val e hi').2.2 with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hbx.2.2.1 h1
        · exact hbx.2.2.2.1 h2
      · have hbt := rawTailEdges_bounds k rem e ht; have := i.isLt; omega
    · rw [Finset.disjoint_left]
      intro e hy hc
      simp only [Yraw, Craw, CifaceRaw, CtailRaw, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_univ, true_and, List.mem_toFinset] at hy hc
      obtain ⟨j, hj⟩ := hy
      have hby := rawYEdges_bounds j.val (y j) e hj
      rcases hc with ⟨i', hi'⟩ | ht
      · rcases (rawCIfaceEdges_bounds i'.val (π i').val e hi').2.2 with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2 hby.2.2.2.1
        · exact h1 hby.2.2.1
      · have hbt := rawTailEdges_bounds k rem e ht; have := j.isLt; omega
  have hdisj : ∀ x y π, Disjoint (X x) (Y y) ∧ Disjoint (X x) (C π) ∧ Disjoint (Y y) (C π) := by
    intro x y π
    obtain ⟨hXY, hXC, hYC⟩ := hdisj_raw x y π
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]; intro z hz1 hz2
      obtain ⟨e1, he1, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨e2, he2, hm⟩ := Finset.mem_image.mp hz2
      have := hmkE_inj e2 e1 (hY_lt y e2 he2).1 (hY_lt y e2 he2).2 (hX_lt x e1 he1).1 (hX_lt x e1 he1).2 hm
      subst this; exact Finset.disjoint_left.mp hXY he1 he2
    · rw [Finset.disjoint_left]; intro z hz1 hz2
      obtain ⟨e1, he1, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨e2, he2, hm⟩ := Finset.mem_image.mp hz2
      have := hmkE_inj e2 e1 (hC_lt π e2 he2).1 (hC_lt π e2 he2).2 (hX_lt x e1 he1).1 (hX_lt x e1 he1).2 hm
      subst this; exact Finset.disjoint_left.mp hXC he1 he2
    · rw [Finset.disjoint_left]; intro z hz1 hz2
      obtain ⟨e1, he1, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨e2, he2, hm⟩ := Finset.mem_image.mp hz2
      have := hmkE_inj e2 e1 (hC_lt π e2 he2).1 (hC_lt π e2 he2).2 (hY_lt y e1 he1).1 (hY_lt y e1 he1).2 hm
      subst this; exact Finset.disjoint_left.mp hYC he1 he2
  have hswap : ∀ i j : Fin k, (C (Equiv.swap i j) \ C 1).card + (C 1 \ C (Equiv.swap i j)).card ≤ 64 := by
    intro i j
    have hdiff_le : ∀ π1 π2 : Equiv.Perm (Fin k),
        (∀ r, r ≠ i → r ≠ j → π1 r = π2 r) → (C π1 \ C π2).card ≤ 8 := by
      intro π1 π2 hagree
      have hsub : C π1 \ C π2 ⊆
          ((rawCIfaceEdges i.val (π1 i).val).toFinset ∪
           (rawCIfaceEdges j.val (π1 j).val).toFinset).image mkE := by
        intro z hz
        simp only [Finset.mem_sdiff, C, Finset.mem_image] at hz
        obtain ⟨⟨e, he1, rfl⟩, hnot2⟩ := hz
        have hnot2_raw : e ∉ Craw π2 := fun he2 => hnot2 ⟨e, he2, rfl⟩
        simp only [Craw, CifaceRaw, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
          true_and, List.mem_toFinset] at he1 hnot2_raw
        rcases he1 with ⟨r, hr⟩ | ht
        · by_cases hri : r = i
          · subst hri; exact Finset.mem_image_of_mem mkE (Finset.mem_union_left _ (List.mem_toFinset.mpr hr))
          · by_cases hrj : r = j
            · subst hrj; exact Finset.mem_image_of_mem mkE (Finset.mem_union_right _ (List.mem_toFinset.mpr hr))
            · exfalso; apply hnot2_raw; left; exact ⟨r, by rw [← hagree r hri hrj]; exact hr⟩
        · exfalso; exact hnot2_raw (Or.inr ht)
      calc (C π1 \ C π2).card
          ≤ (((rawCIfaceEdges i.val (π1 i).val).toFinset ∪
              (rawCIfaceEdges j.val (π1 j).val).toFinset).image mkE).card := Finset.card_le_card hsub
        _ ≤ ((rawCIfaceEdges i.val (π1 i).val).toFinset ∪
              (rawCIfaceEdges j.val (π1 j).val).toFinset).card := Finset.card_image_le
        _ ≤ (rawCIfaceEdges i.val (π1 i).val).toFinset.card +
              (rawCIfaceEdges j.val (π1 j).val).toFinset.card := Finset.card_union_le _ _
        _ ≤ (rawCIfaceEdges i.val (π1 i).val).length +
              (rawCIfaceEdges j.val (π1 j).val).length :=
            Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)
        _ = 8 := rfl
    have h1 := hdiff_le (Equiv.swap i j) 1 (fun r hri hrj => Equiv.swap_apply_of_ne_of_ne hri hrj)
    have h2 := hdiff_le 1 (Equiv.swap i j) (fun r hri hrj => (Equiv.swap_apply_of_ne_of_ne hri hrj).symm)
    omega
  refine ⟨X, Y, C, hX_inj, hY_inj, hdisj, hswap, ?_⟩
  intro π x y
  let Draw := Xraw x ∪ Yraw y ∪ Craw π
  let D := X x ∪ Y y ∪ C π
  have hD_eq : D = Draw.image mkE := by
    simp only [D, Draw, X, Y, C, Finset.image_union]
  let pathFn : Fin 2 × Fin (len + 1) → Fin n ⊕ Fin n := fun jt =>
    match h : pathRawFn (m := m) x y π jt with
    | Sum.inl v => Sum.inl (αL ⟨v, by have := pathRawFn_lt h10k x y π jt; rw [h] at this; exact this⟩)
    | Sum.inr v => Sum.inr (αR ⟨v, by have := pathRawFn_lt h10k x y π jt; rw [h] at this; exact this⟩)
  have hpathFn_inl : ∀ jt v (hv : v < n), pathRawFn (m := m) x y π jt = Sum.inl v →
      pathFn jt = Sum.inl (αL ⟨v, hv⟩) := by
    intro jt v hv h; dsimp only [pathFn]; split
    · rename_i v' h'; have := Sum.inl.inj (h'.symm.trans h); subst this; rfl
    · rename_i v' h'; cases h'.symm.trans h
  have hpathFn_inr : ∀ jt v (hv : v < n), pathRawFn (m := m) x y π jt = Sum.inr v →
      pathFn jt = Sum.inr (αR ⟨v, hv⟩) := by
    intro jt v hv h; dsimp only [pathFn]; split
    · rename_i v' h'; cases h'.symm.trans h
    · rename_i v' h'; have := Sum.inr.inj (h'.symm.trans h); subst this; rfl
  have hpathFn_inj : Function.Injective pathFn := by
    intro a b heq
    apply pathRawFn_inj (m := m) x y π
    cases ha : pathRawFn (m := m) x y π a with
    | inl va =>
      have hva : va < n := by have := pathRawFn_lt h10k x y π a; rw [ha] at this; exact this
      cases hb : pathRawFn (m := m) x y π b with
      | inl vb =>
        have hvb : vb < n := by have := pathRawFn_lt h10k x y π b; rw [hb] at this; exact this
        rw [hpathFn_inl a va hva ha, hpathFn_inl b vb hvb hb] at heq
        have hv := congrArg Fin.val (αL.injective (Sum.inl.inj heq))
        dsimp only at hv; rw [hv]
      | inr vb =>
        have hvb : vb < n := by have := pathRawFn_lt h10k x y π b; rw [hb] at this; exact this
        rw [hpathFn_inl a va hva ha, hpathFn_inr b vb hvb hb] at heq; cases heq
    | inr va =>
      have hva : va < n := by have := pathRawFn_lt h10k x y π a; rw [ha] at this; exact this
      cases hb : pathRawFn (m := m) x y π b with
      | inl vb =>
        have hvb : vb < n := by have := pathRawFn_lt h10k x y π b; rw [hb] at this; exact this
        rw [hpathFn_inr a va hva ha, hpathFn_inl b vb hvb hb] at heq; cases heq
      | inr vb =>
        have hvb : vb < n := by have := pathRawFn_lt h10k x y π b; rw [hb] at this; exact this
        rw [hpathFn_inr a va hva ha, hpathFn_inr b vb hvb hb] at heq
        have hv := congrArg Fin.val (αR.injective (Sum.inr.inj heq))
        dsimp only at hv; rw [hv]
  let f : (Fin 2 × Fin (len + 1)) ≃ (Fin n ⊕ Fin n) :=
    Equiv.ofBijective pathFn ((Fintype.bijective_iff_injective_and_card pathFn).mpr
      ⟨hpathFn_inj, by simp [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, len, n]; omega⟩)
  have hf_eq : ∀ jt, f jt = pathFn jt := fun _ => rfl
  have hf_00 : f (0, 0) = Sum.inl s := by
    have hlt0 : (0 : ℕ) < 10 * k := by omega
    have hraw : pathRawFn (m := m) x y π (0, 0) = Sum.inl 0 := by
      simp only [pathRawFn, Fin.val_zero, hlt0, ↓reduceDIte, Nat.zero_div, Nat.zero_mod, runPar_zero]
      cases x ⟨0, by omega⟩ <;> simp [gadgetNodeRaw, gadgetDesc]
    rw [hf_eq, hpathFn_inl (0, 0) 0 (by omega) hraw, hαL0]
  have hf_10 : f (1, 0) = Sum.inl l := by
    have hlt0 : (0 : ℕ) < 10 * k := by omega
    have hraw : pathRawFn (m := m) x y π (1, 0) = Sum.inl 1 := by
      simp only [pathRawFn, Fin.val_zero, hlt0, ↓reduceDIte, Nat.zero_div, Nat.zero_mod, runPar_zero]
      cases x ⟨0, by omega⟩ <;> simp [gadgetNodeRaw, gadgetDesc]
    rw [hf_eq, hpathFn_inl (1, 0) 1 (by omega) hraw, hαL1]
  have hf_last : ∀ j : Fin 2,
      f (j, Fin.last len) =
        Sum.inr (if Bool.xor (decide (j = 1)) (runPar x y π k) then r else t) := by
    intro j
    have hge : ¬ len < 10 * k := by simp [len]; omega
    have hodd : (len - 10 * k) % 2 ≠ 0 := by simp [len]; omega
    have hq : (len - 10 * k) / 2 = rem := by simp [len, rem]; omega
    have hraw : pathRawFn (m := m) x y π (j, Fin.last len) =
        Sum.inr (10 * k + 2 * rem + if Bool.xor (decide (j = 1)) (runPar x y π k) then 1 else 0) := by
      simp only [pathRawFn, Fin.val_last, hge, ↓reduceDIte, hodd, ↓reduceIte, hq]
    cases htr : Bool.xor (decide (j = 1)) (runPar x y π k)
    · simp only [htr, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hraw ⊢
      rw [hf_eq, hpathFn_inr (j, Fin.last len) (10 * k + 2 * rem) (by omega) hraw]
      have hfin : (⟨10 * k + 2 * rem, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hfin, hαRt]
    · simp only [htr, ↓reduceIte] at hraw ⊢
      rw [hf_eq, hpathFn_inr (j, Fin.last len) (10 * k + 2 * rem + 1) (by omega) hraw]
      have hfin : (⟨10 * k + 2 * rem + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hfin, hαRr]
  have hsteps_raw : ∀ (j : Fin 2) (t : Fin len), ∃ e ∈ Draw,
      (pathRawFn (m := m) x y π (j, t.castSucc) = Sum.inl e.1 ∧ pathRawFn (m := m) x y π (j, t.succ) = Sum.inr e.2) ∨
      (pathRawFn (m := m) x y π (j, t.castSucc) = Sum.inr e.2 ∧ pathRawFn (m := m) x y π (j, t.succ) = Sum.inl e.1) := by
    intro j t
    by_cases ht : t.val < 10 * k
    · set i : Fin k := ⟨t.val / 10, by omega⟩
      have hi_val : i.val = t.val / 10 := rfl
      set q := t.val % 10
      have hq_val : q = t.val % 10 := rfl
      set tr := Bool.xor (decide (j = 1)) (runPar x y π i.val)
      have hcur : pathRawFn (m := m) x y π (j, t.castSucc) =
          gadgetNodeRaw i.val (π i).val (x i) (y (π i)) tr ⟨q, by omega⟩ := by
        simp only [pathRawFn, Fin.val_castSucc, ht, ↓reduceDIte, i, q, tr]
      by_cases hq9 : q < 9
      · have ht1 : t.val + 1 < 10 * k := by omega
        have hdiv1 : (t.val + 1) / 10 = i.val := by omega
        have hmod1 : (t.val + 1) % 10 = q + 1 := by omega
        have hnxt : pathRawFn (m := m) x y π (j, t.succ) =
            gadgetNodeRaw i.val (π i).val (x i) (y (π i)) tr ⟨q + 1, by omega⟩ := by
          simp only [pathRawFn, Fin.val_succ, ht1, ↓reduceDIte, hdiv1, hmod1]
          rfl
        obtain ⟨e, he, hend⟩ := gadgetNodeRaw_step_mem i.val (π i).val (x i) (y (π i)) tr ⟨q, hq9⟩
        refine ⟨e, ?_, by rwa [hcur, hnxt]⟩
        simp only [List.mem_append] at he
        simp only [Draw, Xraw, Yraw, Craw, CifaceRaw, Finset.mem_union, Finset.mem_biUnion,
          Finset.mem_univ, true_and, List.mem_toFinset]
        rcases he with (he | he) | he
        · exact Or.inl (Or.inl ⟨i, he⟩)
        · exact Or.inl (Or.inr ⟨π i, he⟩)
        · exact Or.inr (Or.inl ⟨i, he⟩)
      · have hqeq : (⟨q, by omega⟩ : Fin 10) = 9 := Fin.ext (by dsimp only; omega)
        have htr_next : Bool.xor (decide (j = 1)) (runPar x y π (i.val + 1)) =
            Bool.xor tr (x i && y (π i)) := by
          simp only [tr, runPar_succ]
          cases decide (j = 1) <;> cases runPar x y π i.val <;> cases (x i && y (π i)) <;> rfl
        have hnxt : pathRawFn (m := m) x y π (j, t.succ) =
            Sum.inl (10 * (i.val + 1) + if Bool.xor tr (x i && y (π i)) then 1 else 0) := by
          by_cases ht1 : t.val + 1 < 10 * k
          · have hdiv1 : (t.val + 1) / 10 = i.val + 1 := by omega
            have hmod1 : (t.val + 1) % 10 = 0 := by omega
            simp only [pathRawFn, Fin.val_succ, ht1, ↓reduceDIte, hdiv1, hmod1, htr_next]
            cases x ⟨i.val + 1, by omega⟩ <;> cases Bool.xor tr (x i && y (π i)) <;>
              simp [gadgetNodeRaw, gadgetDesc]
          · have hik : i.val + 1 = k := by omega
            have hd0 : t.val + 1 - 10 * k = 0 := by omega
            simp only [pathRawFn, Fin.val_succ, ht1, ↓reduceDIte, hd0, Nat.zero_mod, ↓reduceIte,
              Nat.zero_div, Nat.mul_zero, Nat.add_zero]
            have hpk : runPar x y π k = runPar x y π (i.val + 1) := congrArg (runPar x y π) hik.symm
            rw [hpk, htr_next]
            congr 1; omega
        obtain ⟨e, he, h1, h2⟩ := gadgetNodeRaw_exit_mem i.val (π i).val (x i) (y (π i)) tr
        refine ⟨e, ?_, Or.inr ⟨by rwa [hcur, hqeq], by rw [hnxt]; exact h2⟩⟩
        simp only [Draw, Xraw, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
          List.mem_toFinset]
        exact Or.inl (Or.inl ⟨i, he⟩)
    · have ht1 : ¬ t.val + 1 < 10 * k := by omega
      set d := t.val - 10 * k
      set q := d / 2
      set tr := Bool.xor (decide (j = 1)) (runPar x y π k)
      have hd1 : t.val + 1 - 10 * k = d + 1 := by omega
      by_cases hev : d % 2 = 0
      · have hcur : pathRawFn (m := m) x y π (j, t.castSucc) = Sum.inl (10 * k + 2 * q + if tr then 1 else 0) := by
          simp only [pathRawFn, Fin.val_castSucc, ht, ↓reduceDIte, d, q, tr, hev, ↓reduceIte]
        have hodd1 : (d + 1) % 2 ≠ 0 := by omega
        have hq1 : (d + 1) / 2 = q := by omega
        have hnxt : pathRawFn (m := m) x y π (j, t.succ) = Sum.inr (10 * k + 2 * q + if tr then 1 else 0) := by
          simp only [pathRawFn, Fin.val_succ, ht1, ↓reduceDIte, hd1, hodd1, ↓reduceIte, hq1, tr]
        have hqle : q < rem + 1 := by have := t.isLt; simp [len] at this; omega
        refine ⟨(10 * k + 2 * q + if tr then 1 else 0, 10 * k + 2 * q + if tr then 1 else 0), ?_,
          Or.inl ⟨hcur, hnxt⟩⟩
        simp only [Draw, Craw, CtailRaw, Finset.mem_union, List.mem_toFinset, rawTailEdges,
          List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
        right; right; left; exact ⟨q, hqle, by cases tr <;> simp⟩
      · have hcur : pathRawFn (m := m) x y π (j, t.castSucc) = Sum.inr (10 * k + 2 * q + if tr then 1 else 0) := by
          simp only [pathRawFn, Fin.val_castSucc, ht, ↓reduceDIte, d, q, tr, hev, ↓reduceIte]
        have hev1 : (d + 1) % 2 = 0 := by omega
        have hq1 : (d + 1) / 2 = q + 1 := by omega
        have hnxt : pathRawFn (m := m) x y π (j, t.succ) = Sum.inl (10 * k + 2 * (q + 1) + if tr then 1 else 0) := by
          simp only [pathRawFn, Fin.val_succ, ht1, ↓reduceDIte, hd1, hev1, ↓reduceIte, hq1, tr]
        have hqlt : q < rem := by have := t.isLt; simp [len] at this; omega
        refine ⟨(10 * k + 2 * q + 2 + if tr then 1 else 0, 10 * k + 2 * q + if tr then 1 else 0), ?_,
          Or.inr ⟨hcur, by rw [hnxt]; dsimp only; exact congrArg Sum.inl (by omega)⟩⟩
        simp only [Draw, Craw, CtailRaw, Finset.mem_union, List.mem_toFinset, rawTailEdges,
          List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
        right; right; right
        refine ⟨q, hqlt, ?_⟩
        cases tr
        · left; simp
        · right; simp
  have hsteps : ∀ (j : Fin 2) (t : Fin len), ∃ e ∈ D,
      (f (j, t.castSucc) = Sum.inl e.1 ∧ f (j, t.succ) = Sum.inr e.2) ∨
      (f (j, t.castSucc) = Sum.inr e.2 ∧ f (j, t.succ) = Sum.inl e.1) := by
    intro j t
    obtain ⟨e, heDraw, hstep⟩ := hsteps_raw j t
    refine ⟨mkE e, hD_eq ▸ Finset.mem_image_of_mem mkE heDraw, ?_⟩
    have he_lt : e.1 < n ∧ e.2 < n := by
      simp only [Draw, Finset.mem_union] at heDraw
      rcases heDraw with (he | he) | he
      · exact hX_lt x e he
      · exact hY_lt y e he
      · exact hC_lt π e he
    rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      refine ⟨?_, ?_⟩
      · rw [hf_eq, hpathFn_inl _ e.1 he_lt.1 h1]; simp [mkE, Nat.mod_eq_of_lt he_lt.1]
      · rw [hf_eq, hpathFn_inr _ e.2 he_lt.2 h2]; simp [mkE, Nat.mod_eq_of_lt he_lt.2]
    · right
      refine ⟨?_, ?_⟩
      · rw [hf_eq, hpathFn_inr _ e.2 he_lt.2 h1]; simp [mkE, Nat.mod_eq_of_lt he_lt.2]
      · rw [hf_eq, hpathFn_inl _ e.1 he_lt.1 h2]; simp [mkE, Nat.mod_eq_of_lt he_lt.1]
  have hD_card : D.card = 2 * len := by
    have hDraw_card : Draw.card ≤ 2 * len := by
      have hX_card : (Xraw x).card ≤ 14 * k := by
        calc (Xraw x).card ≤ ∑ i : Fin k, (rawXEdges i.val (x i)).toFinset.card := Finset.card_biUnion_le
          _ ≤ ∑ i : Fin k, (rawXEdges i.val (x i)).length := Finset.sum_le_sum fun i _ => List.toFinset_card_le _
          _ = ∑ _i : Fin k, 14 := Finset.sum_congr rfl fun i _ => by cases x i <;> rfl
          _ = 14 * k := by simp [Nat.mul_comm]
      have hY_card : (Yraw y).card ≤ 2 * k := by
        calc (Yraw y).card ≤ ∑ j : Fin k, (rawYEdges j.val (y j)).toFinset.card := Finset.card_biUnion_le
          _ ≤ ∑ j : Fin k, (rawYEdges j.val (y j)).length := Finset.sum_le_sum fun j _ => List.toFinset_card_le _
          _ = ∑ _j : Fin k, 2 := Finset.sum_congr rfl fun j _ => by cases y j <;> rfl
          _ = 2 * k := by simp [Nat.mul_comm]
      have hCi_card : (CifaceRaw π).card ≤ 4 * k := by
        calc (CifaceRaw π).card ≤ ∑ i : Fin k, (rawCIfaceEdges i.val (π i).val).toFinset.card := Finset.card_biUnion_le
          _ ≤ ∑ i : Fin k, (rawCIfaceEdges i.val (π i).val).length := Finset.sum_le_sum fun i _ => List.toFinset_card_le _
          _ = ∑ _i : Fin k, 4 := Finset.sum_congr rfl fun _ _ => rfl
          _ = 4 * k := by simp [Nat.mul_comm]
      have hCt_card : CtailRaw.card ≤ 4 * rem + 2 := by
        calc CtailRaw.card ≤ (rawTailEdges k rem).length := List.toFinset_card_le _
          _ = 4 * rem + 2 := by
            simp only [rawTailEdges, List.length_append, List.length_flatMap, List.length_cons,
              List.length_nil, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
            omega
      calc Draw.card ≤ (Xraw x ∪ Yraw y).card + (Craw π).card := Finset.card_union_le _ _
        _ ≤ (Xraw x).card + (Yraw y).card + ((CifaceRaw π).card + CtailRaw.card) :=
            Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
        _ ≤ 14 * k + 2 * k + (4 * k + (4 * rem + 2)) := by omega
        _ = 2 * len := by simp [len, rem]; omega
    have hD_le : D.card ≤ 2 * len := by
      rw [hD_eq]; exact le_trans Finset.card_image_le hDraw_card
    let gEdge : Fin 2 × Fin len → Fin n × Fin n := fun ji => (hsteps ji.1 ji.2).choose
    have hg_inj : Function.Injective gEdge := by
      intro p1 p2 heq
      have h1 := (hsteps p1.1 p1.2).choose_spec.2
      have h2 := (hsteps p2.1 p2.2).choose_spec.2
      change (f (p1.1, p1.2.castSucc) = Sum.inl (gEdge p1).1 ∧ f (p1.1, p1.2.succ) = Sum.inr (gEdge p1).2) ∨
        (f (p1.1, p1.2.castSucc) = Sum.inr (gEdge p1).2 ∧ f (p1.1, p1.2.succ) = Sum.inl (gEdge p1).1) at h1
      change (f (p2.1, p2.2.castSucc) = Sum.inl (gEdge p2).1 ∧ f (p2.1, p2.2.succ) = Sum.inr (gEdge p2).2) ∨
        (f (p2.1, p2.2.castSucc) = Sum.inr (gEdge p2).2 ∧ f (p2.1, p2.2.succ) = Sum.inl (gEdge p2).1) at h2
      rw [heq] at h1
      rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
      · have hp := f.injective (ha1.trans ha2.symm)
        exact Prod.ext (Prod.mk.inj hp).1 (Fin.castSucc_inj.mp (Prod.mk.inj hp).2)
      · have hp1 := f.injective (ha1.trans hb2.symm)
        have hp2 := f.injective (hb1.trans ha2.symm)
        have hv1 := congrArg (fun z => z.2.val) hp1
        have hv2 := congrArg (fun z => z.2.val) hp2
        simp at hv1 hv2; omega
      · have hp1 := f.injective (ha1.trans hb2.symm)
        have hp2 := f.injective (hb1.trans ha2.symm)
        have hv1 := congrArg (fun z => z.2.val) hp1
        have hv2 := congrArg (fun z => z.2.val) hp2
        simp at hv1 hv2; omega
      · have hp := f.injective (ha1.trans ha2.symm)
        exact Prod.ext (Prod.mk.inj hp).1 (Fin.castSucc_inj.mp (Prod.mk.inj hp).2)
    have hD_ge : 2 * len ≤ D.card := by
      have hsub : Finset.univ.image gEdge ⊆ D := by
        intro e he; obtain ⟨ji, _, rfl⟩ := Finset.mem_image.mp he; exact (hsteps ji.1 ji.2).choose_spec.1
      calc 2 * len = (Finset.univ.image gEdge).card := by
            rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_prod,
                Fintype.card_fin, Fintype.card_fin]
        _ ≤ D.card := Finset.card_le_card hsub
    exact le_antisymm hD_le hD_ge
  have hend : (f (0, Fin.last len) = Sum.inr t ∧ f (1, Fin.last len) = Sum.inr r) ∨
      (f (0, Fin.last len) = Sum.inr r ∧ f (1, Fin.last len) = Sum.inr t) := by
    have h0 := hf_last 0
    have h1 := hf_last 1
    cases hpk : runPar x y π k <;> simp [hpk] at h0 h1
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr ⟨h0, h1⟩
  refine ⟨⟨hD_card, f, hf_00, hf_10, hend, hsteps⟩, ?_⟩
  rw [good_iff_end_r s l t r hsl htr D hD_card f hf_00 hf_10 hend hsteps]
  have h0 := hf_last 0
  rw [runPar_full] at h0
  cases hd : decide (((Finset.univ.filter (fun i : Fin k => x i = true ∧ y (π i) = true)).card % 2) = 1)
  · simp only [hd, Bool.false_eq_true, iff_false] at h0 ⊢
    simp only [show decide ((0 : Fin 2) = 1) = false from rfl, Bool.false_xor, Bool.false_eq_true, ↓reduceIte] at h0
    rw [h0]
    intro heq; exact htr (Sum.inr.inj heq)
  · simp only [hd, iff_true] at h0 ⊢
    simpa using h0

end TwoPathEmbedding

section WalshAndBounds

open Classical

def signVal (v : Bool) : ℝ := if v then 1 else -1

def signBool (v : Bool) : ℝ := if v then -1 else 1

lemma signVal_sq (v : Bool) : signVal v ^ 2 = 1 := by
  cases v <;> norm_num [signVal]

lemma signVal_xor (a b : Bool) : signVal (Bool.xor a b) = -(signVal a * signVal b) := by
  cases a <;> cases b <;> norm_num [signVal]

lemma signVal_eq_iff (a b : Bool) : signVal (decide (a = b)) = signVal a * signVal b := by
  cases a <;> cases b <;> norm_num [signVal]

lemma signVal_eq_signBool_xor (a b : Bool) : signVal (decide (a = b)) = signBool (Bool.xor a b) := by
  cases a <;> cases b <;> norm_num [signVal, signBool]

lemma signBool_xor (a b : Bool) : signBool (Bool.xor a b) = signBool a * signBool b := by
  cases a <;> cases b <;> norm_num [signBool]

lemma signBool_sq (a : Bool) : signBool a * signBool a = 1 := by
  cases a <;> norm_num [signBool]

def dotBool {k : ℕ} (x y : Fin k → Bool) : Bool :=
  decide (((Finset.univ.filter (fun i : Fin k => x i = true ∧ y i = true)).card % 2) = 1)

def walshMat {k : ℕ} (x y : Fin k → Bool) : ℝ := signVal (dotBool x y)

lemma walshMat_symm {k : ℕ} (x y : Fin k → Bool) : walshMat x y = walshMat y x := by
  unfold walshMat dotBool
  have hS : Finset.univ.filter (fun i : Fin k => x i = true ∧ y i = true) =
      Finset.univ.filter (fun i : Fin k => y i = true ∧ x i = true) := by
    ext i; simp [and_comm]
  rw [hS]

lemma walshMat_eq_neg_prod {k : ℕ} (x y : Fin k → Bool) :
    walshMat x y = - ∏ i : Fin k, signBool (x i && y i) := by
  let S := Finset.univ.filter (fun i : Fin k => x i = true ∧ y i = true)
  have hprod : ∏ i : Fin k, signBool (x i && y i) = (-1 : ℝ) ^ S.card := by
    have h1 : ∏ i : Fin k, signBool (x i && y i) = ∏ i : Fin k, if i ∈ S then (-1 : ℝ) else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      cases x i <;> cases y i <;> simp [signBool]
    rw [h1, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hfilt : Finset.univ.filter (fun i : Fin k => i ∈ S) = S := by ext i; simp
    rw [hfilt]
  rw [hprod]
  change (if decide (S.card % 2 = 1) = true then (1 : ℝ) else -1) = -((-1 : ℝ) ^ S.card)
  have hmod : S.card % 2 = 0 ∨ S.card % 2 = 1 := by omega
  rcases hmod with h | h
  · rw [(Nat.even_iff.mpr h).neg_one_pow]
    simp [h]
  · rw [(Nat.odd_iff.mpr h).neg_one_pow]
    simp [h]

lemma walshMat_orth {k : ℕ} (x1 x2 : Fin k → Bool) :
    (∑ y : Fin k → Bool, walshMat x1 y * walshMat x2 y) = if x1 = x2 then ((2 ^ k : ℕ) : ℝ) else 0 := by
  have hterm : ∀ y : Fin k → Bool,
      walshMat x1 y * walshMat x2 y = ∏ i : Fin k, signBool (Bool.xor (x1 i) (x2 i) && y i) := by
    intro y
    rw [walshMat_eq_neg_prod, walshMat_eq_neg_prod, neg_mul_neg, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    cases x1 i <;> cases x2 i <;> cases y i <;> norm_num [signBool]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun i (b : Bool) => signBool (Bool.xor (x1 i) (x2 i) && b))]
  by_cases heq : x1 = x2
  · subst heq
    rw [ite_eq_left_iff.mpr fun h => absurd rfl h]
    have h2 : ∀ i : Fin k, (∑ b : Bool, signBool (Bool.xor (x1 i) (x1 i) && b)) = 2 := by
      intro i; simp [signBool]
    simp_rw [h2]
    simp
  · rw [ite_eq_right_iff.mpr fun h => absurd h heq]
    have hex : ∃ i : Fin k, x1 i ≠ x2 i := by
      by_contra hall; apply heq; funext i; by_contra hne; exact hall ⟨i, hne⟩
    obtain ⟨i0, hi0⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ i0)
    cases hx1 : x1 i0 <;> cases hx2 : x2 i0 <;> simp_all [signBool]

lemma walshMat_parseval {k : ℕ} (u : (Fin k → Bool) → ℝ) :
    (∑ y : Fin k → Bool, (∑ x : Fin k → Bool, walshMat x y * u x) ^ 2) =
      ((2 ^ k : ℕ) : ℝ) * ∑ x : Fin k → Bool, u x ^ 2 := by
  have hexp : ∀ y : Fin k → Bool,
      (∑ x : Fin k → Bool, walshMat x y * u x) ^ 2 =
        ∑ x1 : Fin k → Bool, ∑ x2 : Fin k → Bool, (walshMat x1 y * walshMat x2 y) * (u x1 * u x2) := by
    intro y
    rw [sq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x1 _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x2 _
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap : ∀ x1 : Fin k → Bool,
      (∑ y : Fin k → Bool, ∑ x2 : Fin k → Bool, (walshMat x1 y * walshMat x2 y) * (u x1 * u x2)) =
      ∑ x2 : Fin k → Bool, (∑ y : Fin k → Bool, walshMat x1 y * walshMat x2 y) * (u x1 * u x2) := by
    intro x1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x2 _
    rw [← Finset.sum_mul]
  simp_rw [hswap, walshMat_orth]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

lemma single_seed_score_bound {k c : ℕ}
    (u v : Fin (2 ^ c) → (Fin k → Bool) → ℝ)
    (hpart : ∀ x y : Fin k → Bool, (∑ j : Fin (2 ^ c), u j x ^ 2 * v j y ^ 2) = 1) :
    let N : ℕ := 2 ^ k
    let budget : ℕ := 2 ^ c
    let M : (Fin k → Bool) → (Fin k → Bool) → ℝ := fun x y => ∑ j : Fin budget, u j x * v j y
    (∑ x : Fin k → Bool, ∑ y : Fin k → Bool, M x y * walshMat x y) ≤
      (N : ℝ) ^ 2 * Real.sqrt ((budget : ℝ) / (N : ℝ)) := by
  intro N budget M
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hBpos : (0 : ℝ) < (budget : ℝ) := by positivity
  let T : Fin budget → ℝ := fun j => ∑ y : Fin k → Bool, (∑ x : Fin k → Bool, walshMat x y * u j x) * v j y
  have hscore_eq : (∑ x : Fin k → Bool, ∑ y : Fin k → Bool, M x y * walshMat x y) = ∑ j : Fin budget, T j := by
    have h1 : ∀ x y : Fin k → Bool,
        M x y * walshMat x y = ∑ j : Fin budget, (walshMat x y * u j x) * v j y := by
      intro x y; dsimp only [M]; rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _; ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    trans (∑ y : Fin k → Bool, ∑ j : Fin budget, (∑ x : Fin k → Bool, walshMat x y * u j x) * v j y)
    · apply Finset.sum_congr rfl; intro y _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.sum_mul]
    · rw [Finset.sum_comm]
  have hTj_sq : ∀ j : Fin budget,
      T j ^ 2 ≤ (N : ℝ) * (∑ x : Fin k → Bool, u j x ^ 2) * (∑ y : Fin k → Bool, v j y ^ 2) := by
    intro j
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun y : Fin k → Bool => ∑ x : Fin k → Bool, walshMat x y * u j x)
      (fun y : Fin k → Bool => v j y)
    rw [walshMat_parseval] at hcs
    simpa [T, N, mul_assoc] using hcs
  have hsum_norm : (∑ j : Fin budget, (∑ x : Fin k → Bool, u j x ^ 2) * (∑ y : Fin k → Bool, v j y ^ 2)) =
      (N : ℝ) ^ 2 := by
    have h1 : ∀ j : Fin budget,
        (∑ x : Fin k → Bool, u j x ^ 2) * (∑ y : Fin k → Bool, v j y ^ 2) =
          ∑ x : Fin k → Bool, ∑ y : Fin k → Bool, u j x ^ 2 * v j y ^ 2 := by
      intro j; rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro x _; rw [Finset.mul_sum]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ x : Fin k → Bool,
        (∑ j : Fin budget, ∑ y : Fin k → Bool, u j x ^ 2 * v j y ^ 2) =
        ∑ y : Fin k → Bool, ∑ j : Fin budget, u j x ^ 2 * v j y ^ 2 := fun _ => Finset.sum_comm
    simp_rw [h2]
    simp_rw [show ∀ x y : Fin k → Bool, (∑ j : Fin budget, u j x ^ 2 * v j y ^ 2) = 1 from hpart]
    simp [N, sq, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hsq : (∑ j : Fin budget, T j) ^ 2 ≤ ((N : ℝ) ^ 2 * Real.sqrt ((budget : ℝ) / (N : ℝ))) ^ 2 := by
    have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin budget)) (fun _ => (1 : ℝ)) T
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at hcs2
    have hsum_le : ∑ j : Fin budget, T j ^ 2 ≤ (N : ℝ) ^ 3 := by
      calc ∑ j : Fin budget, T j ^ 2
          ≤ ∑ j : Fin budget, (N : ℝ) * (∑ x : Fin k → Bool, u j x ^ 2) * (∑ y : Fin k → Bool, v j y ^ 2) :=
            Finset.sum_le_sum fun j _ => hTj_sq j
        _ = (N : ℝ) * ∑ j : Fin budget, (∑ x : Fin k → Bool, u j x ^ 2) * (∑ y : Fin k → Bool, v j y ^ 2) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        _ = (N : ℝ) ^ 3 := by rw [hsum_norm]; ring
    have hrhs : ((N : ℝ) ^ 2 * Real.sqrt ((budget : ℝ) / (N : ℝ))) ^ 2 = (budget : ℝ) * (N : ℝ) ^ 3 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hNpos.ne']
    rw [hrhs]
    calc (∑ j : Fin budget, T j) ^ 2 ≤ (budget : ℝ) * ∑ j : Fin budget, T j ^ 2 := hcs2
      _ ≤ (budget : ℝ) * (N : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hsum_le (by positivity)
  rw [hscore_eq]
  have hnonneg : 0 ≤ (N : ℝ) ^ 2 * Real.sqrt ((budget : ℝ) / (N : ℝ)) := by positivity
  nlinarith [sq_nonneg ((∑ j : Fin budget, T j) - (N : ℝ) ^ 2 * Real.sqrt ((budget : ℝ) / (N : ℝ)))]

lemma finrank_span_range_le {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]
    (g : ι → V) : Module.finrank ℝ (Submodule.span ℝ (Set.range g)) ≤ Fintype.card ι := by
  let S : Finset V := Finset.univ.image g
  have hsp : Set.range g = (S : Set V) := by
    ext v; simp [S]
  rw [hsp]
  have h1 : Module.finrank ℝ (Submodule.span ℝ (S : Set V)) ≤ S.card := by
    have h := finrank_span_le_card (R := ℝ) (s := (S : Set V))
    have hto : (S : Set V).toFinset = S := by ext v; simp
    rwa [hto] at h
  exact le_trans h1 (le_trans Finset.card_image_le (by simp))

lemma equality_seed_structure {k c : ℕ}
    (u v : Fin (2 ^ c) → (Fin k → Bool) → ℝ)
    (hM_pm1 : ∀ x y : Fin k → Bool, (∑ j : Fin (2 ^ c), u j x * v j y) ^ 2 = 1)
    (hscore_eq : (∑ x : Fin k → Bool, ∑ y : Fin k → Bool,
        (∑ j : Fin (2 ^ c), u j x * v j y) * walshMat x y) =
      ((2 ^ k : ℕ) : ℝ) ^ 2 * Real.sqrt (((2 ^ c : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ))) :
    let N : ℕ := 2 ^ k
    let budget : ℕ := 2 ^ c
    let τ := Real.sqrt ((budget : ℝ) / (N : ℝ))
    let M : (Fin k → Bool) → (Fin k → Bool) → ℝ := fun x y => ∑ j : Fin budget, u j x * v j y
    (∀ x1 x2 : Fin k → Bool,
      (∑ y : Fin k → Bool, M x1 y * M x2 y) = (1 / τ) * (∑ y : Fin k → Bool, M x1 y * walshMat x2 y)) ∧
    (∀ x0 : Fin k → Bool,
      (∑ y : Fin k → Bool, (∑ x : Fin k → Bool, M x y * M x x0) ^ 2) =
        ((N : ℝ) ^ 2 / (budget : ℝ)) * (∑ x : Fin k → Bool, M x x0 ^ 2)) := by
  intro N budget τ M
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hBpos : (0 : ℝ) < (budget : ℝ) := by positivity
  have hτpos : 0 < τ := Real.sqrt_pos.mpr (by positivity)
  have hτsq : τ ^ 2 = (budget : ℝ) / (N : ℝ) := Real.sq_sqrt (by positivity)
  let W := Fin k → Bool
  let E := EuclideanSpace ℝ W
  let toE : (W → ℝ) → E := fun f => WithLp.toLp 2 f
  let Usub : Submodule ℝ E := Submodule.span ℝ (Set.range fun j : Fin budget => toE (u j))
  let d := Module.finrank ℝ Usub
  have hd_le : d ≤ budget := by
    simpa [d, Usub] using finrank_span_range_le (fun j : Fin budget => toE (u j))
  let b : OrthonormalBasis (Fin d) ℝ Usub := stdOrthonormalBasis ℝ Usub
  let bf : Fin d → W → ℝ := fun r x => (b r : E).ofLp x
  have hbf_orth : ∀ r1 r2 : Fin d, (∑ x : W, bf r1 x * bf r2 x) = if r1 = r2 then 1 else 0 := by
    intro r1 r2
    by_cases heq : r1 = r2
    · subst heq
      rw [ite_eq_left_iff.mpr fun h => absurd rfl h]
      have h1 : ‖(b r1 : E)‖ = 1 := b.orthonormal.1 r1
      have h2 : ‖(b r1 : E)‖ ^ 2 = 1 := by rw [h1]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at h2
      have h3 : (∑ x : W, bf r1 x * bf r1 x) = ∑ x : W, ‖(b r1 : E).ofLp x‖ ^ 2 := by
        apply Finset.sum_congr rfl; intro x _
        rw [Real.norm_eq_abs, sq_abs, sq]
      rw [h3, h2]
    · rw [ite_eq_right_iff.mpr fun h => absurd h heq]
      have h0 : @inner ℝ E _ (b r1 : E) (b r2 : E) = 0 := b.orthonormal.2 heq
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
      have h3 : (∑ x : W, bf r1 x * bf r2 x) = dotProduct (b r2 : E).ofLp (star (b r1 : E).ofLp) := by
        unfold dotProduct; apply Finset.sum_congr rfl; intro x _
        simp [bf, mul_comm]
      rw [h3, h0]
  let proj : W → W → ℝ := fun x1 x2 => ∑ r : Fin d, bf r x1 * bf r x2
  have hproj_symm : ∀ x1 x2, proj x1 x2 = proj x2 x1 := fun x1 x2 => by
    apply Finset.sum_congr rfl; intro r _; ring
  have hproj_idem : ∀ x1 x2, (∑ z : W, proj x1 z * proj z x2) = proj x1 x2 := by
    intro x1 x2
    have h1 : ∀ z : W, proj x1 z * proj z x2 =
        ∑ r1 : Fin d, ∑ r2 : Fin d, (bf r1 x1 * bf r2 x2) * (bf r1 z * bf r2 z) := by
      intro z; dsimp only [proj]; rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro r1 _; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro r2 _; ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    trans (∑ r1 : Fin d, ∑ r2 : Fin d, (bf r1 x1 * bf r2 x2) * (∑ z : W, bf r1 z * bf r2 z))
    · apply Finset.sum_congr rfl; intro r1 _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r2 _
      rw [← Finset.mul_sum]
    · simp_rw [hbf_orth]
      simp [proj]
  have hproj_fix_u : ∀ j : Fin budget, ∀ x1 : W, (∑ z : W, proj x1 z * u j z) = u j x1 := by
    intro j x1
    have hmem : toE (u j) ∈ Usub := Submodule.subset_span ⟨j, rfl⟩
    let w : Usub := ⟨toE (u j), hmem⟩
    have hrepr := b.sum_repr w
    have hval : (w : E).ofLp x1 = (∑ r : Fin d, b.repr w r • (b r : E)).ofLp x1 := by
      have := congrArg (fun q : Usub => (q : E).ofLp x1) hrepr
      simpa using this.symm
    have hcoeff : ∀ r : Fin d, b.repr w r = ∑ z : W, bf r z * u j z := by
      intro r
      rw [b.repr_apply_apply]
      change @inner ℝ E _ (b r : E) (toE (u j)) = _
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      unfold dotProduct; apply Finset.sum_congr rfl; intro z _
      simp [bf, toE, mul_comm]
    have hsum_eq : ∀ s : Finset (Fin d), (∑ r ∈ s, b.repr w r • (b r : E)).ofLp x1 =
        ∑ r ∈ s, b.repr w r * bf r x1 := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        change (b.repr w a • (b a : E)).ofLp x1 + (∑ r ∈ s, b.repr w r • (b r : E)).ofLp x1 = _
        rw [ih]; rfl
    have heq1 : u j x1 = ∑ r : Fin d, (∑ z : W, bf r z * u j z) * bf r x1 := by
      change (w : E).ofLp x1 = _
      rw [hval, hsum_eq Finset.univ]
      apply Finset.sum_congr rfl; intro r _; rw [hcoeff r]
    rw [heq1]
    simp only [proj, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    apply Finset.sum_congr rfl; intro z _; ring
  have hproj_fix_M : ∀ x1 y : W, (∑ z : W, proj x1 z * M z y) = M x1 y := by
    intro x1 y
    simp only [M, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    calc (∑ z : W, proj x1 z * (u j z * v j y))
        = (∑ z : W, proj x1 z * u j z) * v j y := by rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro z _; ring
      _ = u j x1 * v j y := by rw [hproj_fix_u j x1]
  let Q : W → W → ℝ := fun x y => ∑ z : W, proj x z * walshMat z y
  have hQ_frob : (∑ x : W, ∑ y : W, Q x y ^ 2) = (N : ℝ) * (d : ℝ) := by
    have hQ_exp : ∀ x y : W, Q x y = ∑ r : Fin d, bf r x * (∑ z : W, walshMat z y * bf r z) := by
      intro x y; dsimp only [Q, proj]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro z _; ring
    have hsq_x : ∀ y : W, (∑ x : W, Q x y ^ 2) = ∑ r : Fin d, (∑ z : W, walshMat z y * bf r z) ^ 2 := by
      intro y
      simp_rw [hQ_exp]
      have h1 : ∀ x : W, (∑ r : Fin d, bf r x * (∑ z : W, walshMat z y * bf r z)) ^ 2 =
          ∑ r1 : Fin d, ∑ r2 : Fin d, (bf r1 x * bf r2 x) *
            ((∑ z : W, walshMat z y * bf r1 z) * (∑ z : W, walshMat z y * bf r2 z)) := by
        intro x; rw [sq, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro r1 _; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r2 _; ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      trans (∑ r1 : Fin d, ∑ r2 : Fin d, (∑ x : W, bf r1 x * bf r2 x) *
          ((∑ z : W, walshMat z y * bf r1 z) * (∑ z : W, walshMat z y * bf r2 z)))
      · apply Finset.sum_congr rfl; intro r1 _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro r2 _
        rw [← Finset.sum_mul]
      · simp_rw [hbf_orth]
        simp [sq]
    rw [Finset.sum_comm]
    simp_rw [hsq_x]
    rw [Finset.sum_comm]
    simp_rw [show ∀ r : Fin d, (∑ y : W, (∑ z : W, walshMat z y * bf r z) ^ 2) =
      (N : ℝ) * ∑ z : W, bf r z ^ 2 from fun r => walshMat_parseval (bf r)]
    have hnorm1 : ∀ r : Fin d, (∑ x : W, bf r x ^ 2) = 1 := by
      intro r; simpa [sq] using hbf_orth r r
    simp_rw [hnorm1]
    simp [N, mul_comm]
  have hMQ : (∑ x : W, ∑ y : W, M x y * Q x y) = (N : ℝ) ^ 2 * τ := by
    have h1 : ∀ y : W, (∑ x : W, M x y * Q x y) = ∑ z : W, M z y * walshMat z y := by
      intro y
      simp only [Q, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro z _
      calc (∑ x : W, M x y * (proj x z * walshMat z y))
          = (∑ x : W, proj z x * M x y) * walshMat z y := by
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x _; rw [hproj_symm z x]; ring
        _ = M z y * walshMat z y := by rw [hproj_fix_M z y]
    rw [Finset.sum_comm]
    simp_rw [h1]
    rw [Finset.sum_comm]
    exact hscore_eq
  have hM_frob : (∑ x : W, ∑ y : W, M x y ^ 2) = (N : ℝ) ^ 2 := by
    simp_rw [show ∀ x y : W, M x y ^ 2 = 1 from hM_pm1]
    simp [W, N, sq, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hdiff_zero : (∑ x : W, ∑ y : W, (M x y - (1 / τ) * Q x y) ^ 2) = 0 := by
    have hge : 0 ≤ ∑ x : W, ∑ y : W, (M x y - (1 / τ) * Q x y) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : (∑ x : W, ∑ y : W, (M x y - (1 / τ) * Q x y) ^ 2) =
        (∑ x : W, ∑ y : W, M x y ^ 2) - (2 / τ) * (∑ x : W, ∑ y : W, M x y * Q x y) +
          (1 / τ ^ 2) * (∑ x : W, ∑ y : W, Q x y ^ 2) := by
      have hpt : ∀ x y : W, (M x y - (1 / τ) * Q x y) ^ 2 =
          M x y ^ 2 - (2 / τ) * (M x y * Q x y) + (1 / τ ^ 2) * Q x y ^ 2 := fun x y => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hle : (∑ x : W, ∑ y : W, (M x y - (1 / τ) * Q x y) ^ 2) ≤ 0 := by
      rw [hexp, hM_frob, hMQ, hQ_frob, hτsq]
      have hd_cast : (d : ℝ) ≤ (budget : ℝ) := Nat.cast_le.mpr hd_le
      have hterm1 : (2 / τ) * ((N : ℝ) ^ 2 * τ) = 2 * (N : ℝ) ^ 2 := by field_simp [hτpos.ne']
      have hterm2 : 1 / ((budget : ℝ) / (N : ℝ)) * ((N : ℝ) * (d : ℝ)) ≤ (N : ℝ) ^ 2 := by
        have h1 : 1 / ((budget : ℝ) / (N : ℝ)) * ((N : ℝ) * (d : ℝ)) = (N : ℝ) ^ 2 * ((d : ℝ) / (budget : ℝ)) := by
          field_simp [hNpos.ne', hBpos.ne']
        rw [h1]
        have hdb : (d : ℝ) / (budget : ℝ) ≤ 1 := (div_le_one hBpos).mpr hd_cast
        nlinarith
      linarith
    exact le_antisymm hle hge
  have hM_eq_Q : ∀ x y : W, M x y = (1 / τ) * Q x y := by
    intro x y
    have hrow0 : (∑ y' : W, (M x y' - (1 / τ) * Q x y') ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x' _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).mp
        hdiff_zero x (Finset.mem_univ x)
    have hpt0 : (M x y - (1 / τ) * Q x y) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hrow0 y (Finset.mem_univ y)
    linarith [sq_eq_zero_iff.mp hpt0]
  have hMMt : ∀ x1 x2 : W, (∑ y : W, M x1 y * M x2 y) = ((N : ℝ) ^ 2 / (budget : ℝ)) * proj x1 x2 := by
    intro x1 x2
    simp_rw [hM_eq_Q]
    have h1 : (∑ y : W, (1 / τ * Q x1 y) * (1 / τ * Q x2 y)) =
        (1 / τ ^ 2) * ∑ y : W, Q x1 y * Q x2 y := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
    rw [h1]
    have hQQ : (∑ y : W, Q x1 y * Q x2 y) = (N : ℝ) * proj x1 x2 := by
      have he : ∀ y : W, Q x1 y * Q x2 y =
          ∑ z1 : W, ∑ z2 : W, (proj x1 z1 * proj x2 z2) * (walshMat z1 y * walshMat z2 y) := by
        intro y; dsimp only [Q]; rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro z1 _; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro z2 _; ring
      simp_rw [he]
      rw [Finset.sum_comm]
      trans (∑ z1 : W, ∑ z2 : W, (proj x1 z1 * proj x2 z2) * (∑ y : W, walshMat z1 y * walshMat z2 y))
      · apply Finset.sum_congr rfl; intro z1 _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro z2 _
        rw [← Finset.mul_sum]
      · simp_rw [show ∀ z1 z2 : W, (∑ y : W, walshMat z1 y * walshMat z2 y) =
          if z1 = z2 then (N : ℝ) else 0 from walshMat_orth]
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [← Finset.sum_mul]
        have hsym : (∑ z1 : W, proj x1 z1 * proj x2 z1) = proj x1 x2 := by
          trans (∑ z1 : W, proj x1 z1 * proj z1 x2)
          · apply Finset.sum_congr rfl; intro z1 _; rw [hproj_symm x2 z1]
          · exact hproj_idem x1 x2
        rw [hsym, mul_comm]
    rw [hQQ, hτsq]
    field_simp [hNpos.ne', hBpos.ne']
  have hMH : ∀ x1 x2 : W, (∑ y : W, M x1 y * walshMat x2 y) = ((N : ℝ) / τ) * proj x1 x2 := by
    intro x1 x2
    simp_rw [hM_eq_Q]
    have h1 : (∑ y : W, (1 / τ * Q x1 y) * walshMat x2 y) = (1 / τ) * ∑ y : W, Q x1 y * walshMat x2 y := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
    rw [h1]
    have hQH : (∑ y : W, Q x1 y * walshMat x2 y) = (N : ℝ) * proj x1 x2 := by
      simp only [Q, Finset.sum_mul]
      rw [Finset.sum_comm]
      trans (∑ z : W, proj x1 z * (∑ y : W, walshMat z y * walshMat x2 y))
      · apply Finset.sum_congr rfl; intro z _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
      · simp_rw [show ∀ z : W, (∑ y : W, walshMat z y * walshMat x2 y) =
          if z = x2 then (N : ℝ) else 0 from fun z => walshMat_orth z x2]
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
    rw [hQH]; ring
  constructor
  · intro x1 x2
    rw [hMMt x1 x2, hMH x1 x2]
    have hcoeff : (N : ℝ) ^ 2 / (budget : ℝ) = (1 / τ) * ((N : ℝ) / τ) := by
      have : (1 / τ) * ((N : ℝ) / τ) = (N : ℝ) / τ ^ 2 := by ring
      rw [this, hτsq]; field_simp [hNpos.ne', hBpos.ne']
    rw [hcoeff, mul_assoc]
  · intro x0
    have hexp : (∑ y : W, (∑ x : W, M x y * M x x0) ^ 2) =
        ∑ x1 : W, ∑ x2 : W, (∑ y : W, M x1 y * M x2 y) * (M x1 x0 * M x2 x0) := by
      have h1 : ∀ y : W, (∑ x : W, M x y * M x x0) ^ 2 =
          ∑ x1 : W, ∑ x2 : W, (M x1 y * M x2 y) * (M x1 x0 * M x2 x0) := by
        intro y; rw [sq, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro x1 _; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x2 _; ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x1 _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x2 _
      rw [← Finset.sum_mul]
    rw [hexp]
    simp_rw [hMMt]
    trans (((N : ℝ) ^ 2 / (budget : ℝ)) * ∑ x1 : W, M x1 x0 * (∑ x2 : W, proj x1 x2 * M x2 x0))
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x1 _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x2 _; ring
    · simp_rw [hproj_fix_M]
      congr 1; apply Finset.sum_congr rfl; intro x1 _; ring

lemma lower_bound_part {k c K : ℕ} (hck : c ≤ k)
    (mass : Fin K → ℝ)
    (u v : Fin K → Fin (2 ^ c) → (Fin k → Bool) → ℝ)
    (hmass_pos : ∀ s, 0 < mass s)
    (hmass_sum : (∑ s : Fin K, mass s) = 1)
    (hpart_sq : ∀ s x y, (∑ j : Fin (2 ^ c), u s j x ^ 2 * v s j y ^ 2) = 1)
    (hM_pm1 : ∀ s x y, (∑ j : Fin (2 ^ c), u s j x * v s j y) ^ 2 = 1)
    (hit : Fin K → (Fin k → Bool) → (Fin k → Bool) → Bool)
    (hhit_eq : ∀ s x y, signVal (hit s x y) = (∑ j : Fin (2 ^ c), u s j x * v s j y) * walshMat x y)
    (b : ℝ) (hb0 : 0 ≤ b)
    (hbias : ∀ x y : Fin k → Bool, b ≤ ∑ s : Fin K, mass s * signVal (hit s x y)) :
    let N : ℕ := 2 ^ k
    let budget : ℕ := 2 ^ c
    let τ := Real.sqrt ((budget : ℝ) / (N : ℝ))
    (∃ h : ℕ, h ≤ N * N ∧ b ≤ (2 * (h : ℝ) - (N : ℝ) ^ 2) / (N : ℝ) ^ 2 ∧
      (2 * (h : ℝ) - (N : ℝ) ^ 2) / (N : ℝ) ^ 2 ≤ τ) ∧
    (b = τ → N ≤ K * budget ∧ ∀ s : Fin K, mass s ≤ (budget : ℝ) / (N : ℝ)) := by
  intro N budget τ
  let W := Fin k → Bool
  have hWcard : Fintype.card W = N := by simp [W, N]
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hBpos : (0 : ℝ) < (budget : ℝ) := by positivity
  have hτpos : 0 < τ := Real.sqrt_pos.mpr (by positivity)
  let M : Fin K → W → W → ℝ := fun s x y => ∑ j : Fin budget, u s j x * v s j y
  let score : Fin K → ℝ := fun s => ∑ x : W, ∑ y : W, signVal (hit s x y)
  have hscore_le : ∀ s : Fin K, score s ≤ (N : ℝ) ^ 2 * τ := by
    intro s
    have h1 : score s = ∑ x : W, ∑ y : W, M s x y * walshMat x y := by
      simp only [score, M, hhit_eq]; rfl
    rw [h1]
    exact single_seed_score_bound (u s) (v s) (hpart_sq s)
  have havg : b * (N : ℝ) ^ 2 ≤ ∑ s : Fin K, mass s * score s := by
    have h1 : ∑ x : W, ∑ y : W, b ≤ ∑ x : W, ∑ y : W, ∑ s : Fin K, mass s * signVal (hit s x y) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hbias x y
    have hL : (∑ _x : W, ∑ _y : W, b) = b * (N : ℝ) ^ 2 := by
      simp [hWcard, sq]; ring
    have hR : (∑ x : W, ∑ y : W, ∑ s : Fin K, mass s * signVal (hit s x y)) =
        ∑ s : Fin K, mass s * score s := by
      rw [Finset.sum_comm]
      trans (∑ y : W, ∑ s : Fin K, ∑ x : W, mass s * signVal (hit s x y))
      · apply Finset.sum_congr rfl; intro y _; exact Finset.sum_comm
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro s _
        rw [Finset.sum_comm]
        simp only [score, Finset.mul_sum]
    linarith
  have hKpos : 0 < K := by
    by_contra h0
    have hK0 : K = 0 := by omega
    subst hK0; simp at hmass_sum
  constructor
  · have hex_s : ∃ s0 : Fin K, b * (N : ℝ) ^ 2 ≤ score s0 := by
      by_contra hall
      push Not at hall
      have hlt : ∑ s : Fin K, mass s * score s < ∑ s : Fin K, mass s * (b * (N : ℝ) ^ 2) := by
        apply Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hKpos))
        intro s _
        exact mul_lt_mul_of_pos_left (hall s) (hmass_pos s)
      rw [← Finset.sum_mul, hmass_sum, one_mul] at hlt
      linarith
    obtain ⟨s0, hs0⟩ := hex_s
    let h := (Finset.univ.filter (fun p : W × W => hit s0 p.1 p.2 = true)).card
    have hh_le : h ≤ N * N := by
      calc h ≤ (Finset.univ : Finset (W × W)).card := Finset.card_filter_le _ _
        _ = N * N := by simp [Fintype.card_prod, hWcard]
    have hscore_h : score s0 = 2 * (h : ℝ) - (N : ℝ) ^ 2 := by
      have h1 : score s0 = ∑ p : W × W, signVal (hit s0 p.1 p.2) := by
        simp only [score, Fintype.sum_prod_type]
      rw [h1]
      have hsplit : (∑ p : W × W, signVal (hit s0 p.1 p.2)) =
          (∑ p ∈ Finset.univ.filter (fun p : W × W => hit s0 p.1 p.2 = true), (1 : ℝ)) +
          (∑ p ∈ Finset.univ.filter (fun p : W × W => hit s0 p.1 p.2 ≠ true), (-1 : ℝ)) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : W × W => hit s0 p.1 p.2 = true)]
        congr 1
        · apply Finset.sum_congr rfl; intro p hp
          simp only [Finset.mem_filter] at hp; simp [signVal, hp.2]
        · apply Finset.sum_congr rfl; intro p hp
          simp only [Finset.mem_filter] at hp
          have hf : hit s0 p.1 p.2 = false := Bool.eq_false_iff.mpr hp.2
          simp [signVal, hf]
      rw [hsplit]
      have hcomp : (Finset.univ.filter (fun p : W × W => hit s0 p.1 p.2 ≠ true)).card + h = N * N := by
        have hdisj : Disjoint (Finset.univ.filter (fun p : W × W => hit s0 p.1 p.2 = true))
            (Finset.univ.filter (fun p : W × W => hit s0 p.1 p.2 ≠ true)) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          simp only [Finset.mem_filter] at h1 h2; exact h2.2 h1.2
        have hun : Finset.univ.filter (fun p : W × W => hit s0 p.1 p.2 = true) ∪
            Finset.univ.filter (fun p : W × W => hit s0 p.1 p.2 ≠ true) = Finset.univ := by
          ext p; simp [Classical.em]
        have htot : (Finset.univ : Finset (W × W)).card = N * N := by simp [Fintype.card_prod, hWcard]
        have hadd := Finset.card_union_of_disjoint hdisj
        rw [hun, htot] at hadd
        omega
      have hcompR : ((Finset.univ.filter (fun p : W × W => hit s0 p.1 p.2 ≠ true)).card : ℝ) =
          (N : ℝ) ^ 2 - (h : ℝ) := by
        have : ((Finset.univ.filter (fun p : W × W => hit s0 p.1 p.2 ≠ true)).card : ℝ) + (h : ℝ) =
            (N : ℝ) * (N : ℝ) := by exact_mod_cast hcomp
        linarith
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg]
      linarith
    refine ⟨h, hh_le, ?_, ?_⟩
    · rw [← hscore_h]
      exact (le_div_iff₀ (by positivity)).mpr hs0
    · rw [← hscore_h]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith [hscore_le s0])
  · intro hb_eq
    subst hb_eq
    have hsum_eq : ∑ s : Fin K, mass s * score s = τ * (N : ℝ) ^ 2 := by
      apply le_antisymm _ havg
      calc ∑ s : Fin K, mass s * score s
          ≤ ∑ s : Fin K, mass s * ((N : ℝ) ^ 2 * τ) :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hscore_le s) (le_of_lt (hmass_pos s))
        _ = (∑ s : Fin K, mass s) * ((N : ℝ) ^ 2 * τ) := (Finset.sum_mul _ _ _).symm
        _ = τ * (N : ℝ) ^ 2 := by rw [hmass_sum]; ring
    have hall_score : ∀ s : Fin K, score s = (N : ℝ) ^ 2 * τ := by
      intro s
      by_contra hne
      have hlt : score s < (N : ℝ) ^ 2 * τ := lt_of_le_of_ne (hscore_le s) hne
      have hsum_lt : ∑ s' : Fin K, mass s' * score s' < ∑ s' : Fin K, mass s' * ((N : ℝ) ^ 2 * τ) := by
        apply Finset.sum_lt_sum
        · intro s' _; exact mul_le_mul_of_nonneg_left (hscore_le s') (le_of_lt (hmass_pos s'))
        · exact ⟨s, Finset.mem_univ s, mul_lt_mul_of_pos_left hlt (hmass_pos s)⟩
      rw [← Finset.sum_mul, hmass_sum, one_mul] at hsum_lt
      linarith
    have hall_xy : ∀ x y : W, ∑ s : Fin K, mass s * signVal (hit s x y) = τ := by
      intro x y
      by_contra hne
      have hgt : τ < ∑ s : Fin K, mass s * signVal (hit s x y) := lt_of_le_of_ne (hbias x y) (Ne.symm hne)
      have hsum_gt : ∑ x' : W, ∑ y' : W, τ <
          ∑ x' : W, ∑ y' : W, ∑ s : Fin K, mass s * signVal (hit s x' y') := by
        apply Finset.sum_lt_sum
        · intro x' _; exact Finset.sum_le_sum fun y' _ => hbias x' y'
        · refine ⟨x, Finset.mem_univ x, ?_⟩
          apply Finset.sum_lt_sum
          · intro y' _; exact hbias x y'
          · exact ⟨y, Finset.mem_univ y, hgt⟩
      have hL : (∑ _x' : W, ∑ _y' : W, τ) = τ * (N : ℝ) ^ 2 := by simp [hWcard, sq]; ring
      have hR : (∑ x' : W, ∑ y' : W, ∑ s : Fin K, mass s * signVal (hit s x' y')) =
          ∑ s : Fin K, mass s * score s := by
        rw [Finset.sum_comm]
        trans (∑ y' : W, ∑ s : Fin K, ∑ x' : W, mass s * signVal (hit s x' y'))
        · apply Finset.sum_congr rfl; intro y' _; exact Finset.sum_comm
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro s _
          rw [Finset.sum_comm]
          simp only [score, Finset.mul_sum]
      linarith
    have hP_eq : ∀ x y : W, (∑ s : Fin K, mass s * M s x y) = τ * walshMat x y := by
      intro x y
      have h1 := hall_xy x y
      have h2 : ∑ s : Fin K, mass s * (M s x y * walshMat x y) = τ := by
        simpa only [hhit_eq, M] using h1
      have h3 : (∑ s : Fin K, mass s * M s x y) * walshMat x y = τ := by
        rw [Finset.sum_mul, ← h2]
        apply Finset.sum_congr rfl; intro s _; ring
      have hsq : walshMat x y * walshMat x y = 1 := by
        unfold walshMat; simpa [sq] using signVal_sq (dotBool x y)
      calc (∑ s : Fin K, mass s * M s x y)
          = ((∑ s : Fin K, mass s * M s x y) * walshMat x y) * walshMat x y := by rw [mul_assoc, hsq, mul_one]
        _ = τ * walshMat x y := by rw [h3]
    have hrank : N ≤ K * budget := by
      let Vsp := W → ℝ
      let gen : Fin K × Fin budget → Vsp := fun sj x => u sj.1 sj.2 x
      let Sspan : Submodule ℝ Vsp := Submodule.span ℝ (Set.range gen)
      have htop : Sspan = ⊤ := by
        rw [eq_top_iff]
        intro f _
        have hf_walsh : f = ∑ y : W, ((1 / ((N : ℝ) * τ)) * ∑ z : W, walshMat z y * f z) •
            (fun x => τ * walshMat x y) := by
          funext x
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          trans ((1 / (N : ℝ)) * ∑ z : W, (∑ y : W, walshMat x y * walshMat z y) * f z)
          · simp_rw [show ∀ z : W, (∑ y : W, walshMat x y * walshMat z y) =
              if x = z then (N : ℝ) else 0 from fun z => walshMat_orth x z]
            have hite : (∑ z : W, (if x = z then (N : ℝ) else 0) * f z) = (N : ℝ) * f x := by
              simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            rw [hite]; field_simp [hNpos.ne']
          · have h1 : (∑ z : W, (∑ y : W, walshMat x y * walshMat z y) * f z) =
                ∑ y : W, ∑ z : W, (walshMat x y * walshMat z y) * f z := by
              simp_rw [Finset.sum_mul]; exact Finset.sum_comm
            rw [h1, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro y _
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro z _
            field_simp [hNpos.ne', hτpos.ne']
        rw [hf_walsh]
        apply Submodule.sum_mem
        intro y _
        apply Submodule.smul_mem
        have hcol : (fun x => τ * walshMat x y) =
            ∑ sj : Fin K × Fin budget, (mass sj.1 * v sj.1 sj.2 y) • gen sj := by
          funext x
          rw [← hP_eq x y]
          rw [Fintype.sum_prod_type]
          simp only [M, Finset.mul_sum]
          rw [Finset.sum_apply]
          apply Finset.sum_congr rfl; intro s _
          rw [Finset.sum_apply]
          apply Finset.sum_congr rfl; intro j _
          change mass s * (u s j x * v s j y) = (mass s * v s j y) * u s j x; ring
        rw [hcol]
        apply Submodule.sum_mem
        intro sj _
        apply Submodule.smul_mem
        exact Submodule.subset_span ⟨sj, rfl⟩
      have hfin_top : Module.finrank ℝ Sspan = N := by
        rw [htop, finrank_top, Module.finrank_pi_fintype]
        simp [hWcard]
      have hfin_le : Module.finrank ℝ Sspan ≤ K * budget := by
        simpa [Sspan, Fintype.card_prod] using finrank_span_range_le gen
      omega
    refine ⟨hrank, ?_⟩
    have hstruct : ∀ s : Fin K,
        (∀ x1 x2 : W, (∑ y : W, M s x1 y * M s x2 y) = (1 / τ) * (∑ y : W, M s x1 y * walshMat x2 y)) ∧
        (∀ x0 : W, (∑ y : W, (∑ x : W, M s x y * M s x x0) ^ 2) =
          ((N : ℝ) ^ 2 / (budget : ℝ)) * (∑ x : W, M s x x0 ^ 2)) := by
      intro s
      have hs_eq : (∑ x : W, ∑ y : W, M s x y * walshMat x y) = (N : ℝ) ^ 2 * τ := by
        simpa only [score, M, hhit_eq] using hall_score s
      exact equality_seed_structure (u s) (v s) (hM_pm1 s) hs_eq
    have hsum_MMt : ∀ x1 x2 : W,
        (∑ s : Fin K, mass s * (∑ y : W, M s x1 y * M s x2 y)) = if x1 = x2 then (N : ℝ) else 0 := by
      intro x1 x2
      have h1 : ∀ s : Fin K, mass s * (∑ y : W, M s x1 y * M s x2 y) =
          (1 / τ) * (∑ y : W, (mass s * M s x1 y) * walshMat x2 y) := by
        intro s
        rw [(hstruct s).1 x1 x2]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y _; ring
      simp_rw [h1]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have h2 : ∀ y : W, (∑ s : Fin K, (mass s * M s x1 y) * walshMat x2 y) =
          τ * (walshMat x1 y * walshMat x2 y) := by
        intro y; rw [← Finset.sum_mul, hP_eq x1 y]; ring
      simp_rw [h2]
      rw [← Finset.mul_sum, walshMat_orth]
      split_ifs with heq
      · simp only [N]; field_simp [hτpos.ne']
      · ring
    intro s0
    let x0 : W := fun _ => false
    let w : W → ℝ := fun x => M s0 x x0
    have hw_norm : (∑ x : W, w x ^ 2) = (N : ℝ) := by
      simp_rw [show ∀ x : W, w x ^ 2 = 1 from fun x => hM_pm1 s0 x x0]; simp [hWcard]
    have hquad : (∑ s : Fin K, mass s * (∑ y : W, (∑ x : W, M s x y * w x) ^ 2)) = (N : ℝ) * (∑ x : W, w x ^ 2) := by
      have hexp : ∀ s : Fin K, (∑ y : W, (∑ x : W, M s x y * w x) ^ 2) =
          ∑ x1 : W, ∑ x2 : W, (∑ y : W, M s x1 y * M s x2 y) * (w x1 * w x2) := by
        intro s
        have h1 : ∀ y : W, (∑ x : W, M s x y * w x) ^ 2 =
            ∑ x1 : W, ∑ x2 : W, (M s x1 y * M s x2 y) * (w x1 * w x2) := by
          intro y; rw [sq, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro x1 _; rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro x2 _; ring
        simp_rw [h1]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro x1 _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro x2 _
        rw [← Finset.sum_mul]
      simp_rw [hexp, Finset.mul_sum]
      rw [Finset.sum_comm]
      trans (∑ x1 : W, ∑ x2 : W, (∑ s : Fin K, mass s * (∑ y : W, M s x1 y * M s x2 y)) * (w x1 * w x2))
      · apply Finset.sum_congr rfl; intro x1 _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro x2 _
        rw [Finset.sum_mul (Finset.univ : Finset (Fin K))]
        apply Finset.sum_congr rfl; intro s _; ring
      · simp_rw [hsum_MMt]
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        apply Finset.sum_congr rfl; intro x _; ring
    have hsingle : mass s0 * (∑ y : W, (∑ x : W, M s0 x y * w x) ^ 2) ≤
        ∑ s : Fin K, mass s * (∑ y : W, (∑ x : W, M s x y * w x) ^ 2) := by
      apply Finset.single_le_sum (f := fun s : Fin K => mass s * (∑ y : W, (∑ x : W, M s x y * w x) ^ 2))
      · intro s _; exact mul_nonneg (le_of_lt (hmass_pos s)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      · exact Finset.mem_univ s0
    rw [hquad, (hstruct s0).2 x0, hw_norm] at hsingle
    have hmul : mass s0 * ((N : ℝ) ^ 2 / (budget : ℝ)) ≤ (N : ℝ) := by
      nlinarith
    have hres : mass s0 ≤ (budget : ℝ) / (N : ℝ) := by
      rw [le_div_iff₀ hNpos]
      have : (mass s0 * ((N : ℝ) ^ 2 / (budget : ℝ))) * (budget : ℝ) ≤ (N : ℝ) * (budget : ℝ) :=
        mul_le_mul_of_nonneg_right hmul (le_of_lt hBpos)
      have hsimp : (mass s0 * ((N : ℝ) ^ 2 / (budget : ℝ))) * (budget : ℝ) = (mass s0 * (N : ℝ)) * (N : ℝ) := by
        field_simp [hBpos.ne']
      rw [hsimp] at this
      nlinarith
    exact hres

end WalshAndBounds

section BentAttainment

open Classical

def bentFn {h : ℕ} (a : Fin (2 * h) → Bool) : Bool :=
  decide (((Finset.univ.filter (fun r : Fin h =>
    a ⟨2 * r.val, by omega⟩ = true ∧ a ⟨2 * r.val + 1, by omega⟩ = true)).card % 2) = 1)

lemma signBool_bentFn {h : ℕ} (a : Fin (2 * h) → Bool) :
    signBool (bentFn a) = ∏ r : Fin h, signBool (a ⟨2 * r.val, by omega⟩ && a ⟨2 * r.val + 1, by omega⟩) := by
  let S := Finset.univ.filter (fun r : Fin h =>
    a ⟨2 * r.val, by omega⟩ = true ∧ a ⟨2 * r.val + 1, by omega⟩ = true)
  have hprod : (∏ r : Fin h, signBool (a ⟨2 * r.val, by omega⟩ && a ⟨2 * r.val + 1, by omega⟩)) =
      (-1 : ℝ) ^ S.card := by
    have h1 : (∏ r : Fin h, signBool (a ⟨2 * r.val, by omega⟩ && a ⟨2 * r.val + 1, by omega⟩)) =
        ∏ r : Fin h, if r ∈ S then (-1 : ℝ) else 1 := by
      apply Finset.prod_congr rfl; intro r _
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, signBool, Bool.and_eq_true]
    rw [h1, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hfilt : Finset.univ.filter (fun r : Fin h => r ∈ S) = S := by ext r; simp
    rw [hfilt]
  rw [hprod]
  change (if decide (S.card % 2 = 1) = true then (-1 : ℝ) else 1) = (-1 : ℝ) ^ S.card
  have hmod : S.card % 2 = 0 ∨ S.card % 2 = 1 := by omega
  rcases hmod with hm | hm
  · rw [(Nat.even_iff.mpr hm).neg_one_pow]; simp [hm]
  · rw [(Nat.odd_iff.mpr hm).neg_one_pow]; simp [hm]

lemma signBool_dotBool {k : ℕ} (x y : Fin k → Bool) :
    signBool (dotBool x y) = ∏ i : Fin k, signBool (x i && y i) := by
  have hneg : ∀ b : Bool, signBool b = -signVal b := fun b => by cases b <;> norm_num [signBool, signVal]
  rw [hneg (dotBool x y)]
  change -walshMat x y = _
  rw [walshMat_eq_neg_prod, neg_neg]

lemma pair_walsh_sum (v0 v1 : Bool) :
    (∑ ab : Bool × Bool, signBool (Bool.xor (ab.1 && ab.2) (Bool.xor (ab.1 && v0) (ab.2 && v1)))) =
      2 * signBool (v0 && v1) := by
  cases v0 <;> cases v1 <;> simp [Fintype.sum_prod_type, signBool] <;> norm_num

lemma bent_walsh_transform (h : ℕ) (v : Fin (2 * h) → Bool) :
    (∑ w : Fin (2 * h) → Bool, signBool (Bool.xor (bentFn w) (dotBool w v))) =
      ((2 ^ h : ℕ) : ℝ) * signBool (bentFn v) := by
  let e : (Fin h → Bool × Bool) ≃ (Fin (2 * h) → Bool) :=
    { toFun := fun f t => if t.val % 2 = 0 then (f ⟨t.val / 2, by omega⟩).1 else (f ⟨t.val / 2, by omega⟩).2
      invFun := fun w r => (w ⟨2 * r.val, by omega⟩, w ⟨2 * r.val + 1, by omega⟩)
      left_inv := fun f => by
        funext r
        apply Prod.ext
        · simp [Nat.mul_mod_right, Nat.mul_div_right _ (by omega : 0 < 2)]
        · have h1 : (2 * r.val + 1) % 2 ≠ 0 := by omega
          have h2 : (2 * r.val + 1) / 2 = r.val := by omega
          simp [h1, h2]
      right_inv := fun w => by
        funext t
        by_cases hm : t.val % 2 = 0
        · simp only [hm, ↓reduceIte]; congr 1; apply Fin.ext; dsimp only; omega
        · simp only [hm, ↓reduceIte]; congr 1; apply Fin.ext; dsimp only; omega }
  rw [← Equiv.sum_comp e]
  have hterm : ∀ f : Fin h → Bool × Bool,
      signBool (Bool.xor (bentFn (e f)) (dotBool (e f) v)) =
        ∏ r : Fin h, signBool (Bool.xor ((f r).1 && (f r).2)
          (Bool.xor ((f r).1 && v ⟨2 * r.val, by omega⟩) ((f r).2 && v ⟨2 * r.val + 1, by omega⟩))) := by
    intro f
    rw [signBool_xor, signBool_bentFn, signBool_dotBool]
    have hdot_pair : (∏ i : Fin (2 * h), signBool (e f i && v i)) =
        ∏ r : Fin h, (signBool ((f r).1 && v ⟨2 * r.val, by omega⟩) *
          signBool ((f r).2 && v ⟨2 * r.val + 1, by omega⟩)) := by
      let eIdx : Fin h × Fin 2 ≃ Fin (2 * h) :=
        { toFun := fun rj => ⟨2 * rj.1.val + rj.2.val, by have := rj.1.isLt; have := rj.2.isLt; omega⟩
          invFun := fun i => (⟨i.val / 2, by omega⟩, ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩)
          left_inv := fun ⟨r, j⟩ => by
            apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> (have := j.isLt; omega)
          right_inv := fun i => Fin.ext (by dsimp only; omega) }
      rw [← Equiv.prod_comp eIdx, Fintype.prod_prod_type]
      apply Finset.prod_congr rfl; intro r _
      rw [Fin.prod_univ_two]
      have h0 : e f (eIdx (r, 0)) = (f r).1 := by
        simp [e, eIdx, Nat.mul_mod_right, Nat.mul_div_right _ (by omega : 0 < 2)]
      have h1 : e f (eIdx (r, 1)) = (f r).2 := by
        have hm : (2 * r.val + 1) % 2 ≠ 0 := by omega
        have hd : (2 * r.val + 1) / 2 = r.val := by omega
        simp [e, eIdx, hm, hd]
      have hi0 : eIdx (r, 0) = ⟨2 * r.val, by omega⟩ := Fin.ext (by simp [eIdx])
      have hi1 : eIdx (r, 1) = ⟨2 * r.val + 1, by omega⟩ := Fin.ext (by simp [eIdx])
      rw [h0, h1, hi0, hi1]
    have hbent_e : ∀ r : Fin h,
        e f ⟨2 * r.val, by omega⟩ = (f r).1 ∧ e f ⟨2 * r.val + 1, by omega⟩ = (f r).2 := by
      intro r; constructor
      · simp [e, Nat.mul_mod_right, Nat.mul_div_right _ (by omega : 0 < 2)]
      · have hm : (2 * r.val + 1) % 2 ≠ 0 := by omega
        have hd : (2 * r.val + 1) / 2 = r.val := by omega
        simp [e, hm, hd]
    rw [hdot_pair, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro r _
    rw [(hbent_e r).1, (hbent_e r).2, signBool_xor, signBool_xor]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (r : Fin h) (ab : Bool × Bool) =>
    signBool (Bool.xor (ab.1 && ab.2)
      (Bool.xor (ab.1 && v ⟨2 * r.val, by omega⟩) (ab.2 && v ⟨2 * r.val + 1, by omega⟩))))]
  simp_rw [pair_walsh_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [signBool_bentFn]
  simp

lemma dotBool_split {k c h : ℕ} (hch : c + 2 * h = k) (x y : Fin k → Bool) :
    dotBool x y = Bool.xor
      (dotBool (fun i : Fin c => x ⟨i.val, by omega⟩) (fun i : Fin c => y ⟨i.val, by omega⟩))
      (dotBool (fun t : Fin (2 * h) => x ⟨c + t.val, by omega⟩) (fun t : Fin (2 * h) => y ⟨c + t.val, by omega⟩)) := by
  have hsb : signBool (dotBool x y) =
      signBool (Bool.xor
        (dotBool (fun i : Fin c => x ⟨i.val, by omega⟩) (fun i : Fin c => y ⟨i.val, by omega⟩))
        (dotBool (fun t : Fin (2 * h) => x ⟨c + t.val, by omega⟩) (fun t : Fin (2 * h) => y ⟨c + t.val, by omega⟩))) := by
    rw [signBool_xor, signBool_dotBool, signBool_dotBool, signBool_dotBool]
    let eSum : Fin c ⊕ Fin (2 * h) ≃ Fin k :=
      { toFun := fun
          | Sum.inl i => ⟨i.val, by omega⟩
          | Sum.inr t => ⟨c + t.val, by omega⟩
        invFun := fun i =>
          if hi : i.val < c then Sum.inl ⟨i.val, hi⟩
          else Sum.inr ⟨i.val - c, by omega⟩
        left_inv := fun
          | Sum.inl i => by simp [i.isLt]
          | Sum.inr t => by
            have hge : ¬ (c + t.val < c) := by omega
            simp [hge]
        right_inv := fun i => by
          by_cases hi : i.val < c
          · simp [hi]
          · simp only [hi, ↓reduceDIte]; apply Fin.ext; dsimp only; omega }
    rw [← Equiv.prod_comp eSum, Fintype.prod_sum_type]
    rfl
  cases h1 : dotBool x y <;> cases h2 : Bool.xor _ _ <;> simp [h1, h2, signBool] at hsb <;> try rfl
  · linarith
  · linarith

lemma dotBool_xor_left {m : ℕ} (u z v : Fin m → Bool) :
    dotBool (fun t => Bool.xor (u t) (z t)) v = Bool.xor (dotBool u v) (dotBool z v) := by
  have hsb : signBool (dotBool (fun t => Bool.xor (u t) (z t)) v) =
      signBool (Bool.xor (dotBool u v) (dotBool z v)) := by
    rw [signBool_xor, signBool_dotBool, signBool_dotBool, signBool_dotBool, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro t _
    cases u t <;> cases z t <;> cases v t <;> norm_num [signBool]
  cases h1 : dotBool (fun t => Bool.xor (u t) (z t)) v <;> cases h2 : Bool.xor (dotBool u v) (dotBool z v) <;>
    simp [h1, h2, signBool] at hsb <;> try rfl
  · linarith
  · linarith

lemma attainment_part {E : Type*} {k c h : ℕ} (hch : c + 2 * h = k)
    (X Y : (Fin k → Bool) → Finset E)
    (hX_inj : Function.Injective X) (hY_inj : Function.Injective Y) :
    ∃ (send : Finset E → (Fin c → Bool))
      (p : Fin (4 ^ h) → Finset E → Bool)
      (q : Equiv.Perm (Fin k) → Fin (4 ^ h) → Finset E → (Fin c → Bool) → Bool),
      ∀ (π : Equiv.Perm (Fin k)) (x y : Fin k → Bool),
        (∑ z : Fin (4 ^ h),
          signVal (decide (Bool.xor (p z (X x)) (q π z (Y y) (send (X x))) = dotBool x (fun i => y (π i))))) =
        ((2 ^ h : ℕ) : ℝ) := by
  have hcard4 : Fintype.card (Fin (2 * h) → Bool) = 4 ^ h := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_mul]
    norm_num
  let eZ : Fin (4 ^ h) ≃ (Fin (2 * h) → Bool) :=
    (Fintype.equivFinOfCardEq hcard4).symm
  let invX : Finset E → (Fin k → Bool) := Function.invFun X
  let invY : Finset E → (Fin k → Bool) := Function.invFun Y
  have hinvX : ∀ x, invX (X x) = x := Function.leftInverse_invFun hX_inj
  have hinvY : ∀ y, invY (Y y) = y := Function.leftInverse_invFun hY_inj
  let headOf : (Fin k → Bool) → (Fin c → Bool) := fun w i => w ⟨i.val, by omega⟩
  let tailOf : (Fin k → Bool) → (Fin (2 * h) → Bool) := fun w t => w ⟨c + t.val, by omega⟩
  let send : Finset E → (Fin c → Bool) := fun A => headOf (invX A)
  let p : Fin (4 ^ h) → Finset E → Bool := fun z A =>
    bentFn (fun t => Bool.xor (tailOf (invX A) t) (eZ z t))
  let q : Equiv.Perm (Fin k) → Fin (4 ^ h) → Finset E → (Fin c → Bool) → Bool := fun π z B msg =>
    let y' : Fin k → Bool := fun i => invY B (π i)
    Bool.xor (Bool.xor (dotBool msg (headOf y')) (dotBool (eZ z) (tailOf y'))) (bentFn (tailOf y'))
  refine ⟨send, p, q, fun π x y => ?_⟩
  let y' : Fin k → Bool := fun i => y (π i)
  let u := tailOf x
  let v := tailOf y'
  have hterm : ∀ z : Fin (4 ^ h),
      signVal (decide (Bool.xor (p z (X x)) (q π z (Y y) (send (X x))) = dotBool x y')) =
        signBool (Bool.xor (bentFn (fun t => Bool.xor (u t) (eZ z t)))
          (dotBool (fun t => Bool.xor (u t) (eZ z t)) v)) * signBool (bentFn v) := by
    intro z
    rw [signVal_eq_signBool_xor]
    simp only [p, q, send, hinvX, hinvY]
    have hdot := dotBool_split hch x y'
    have hdx := dotBool_xor_left u (eZ z) v
    change signBool (Bool.xor (Bool.xor (bentFn (fun t => Bool.xor (u t) (eZ z t)))
      (Bool.xor (Bool.xor (dotBool (headOf x) (headOf y')) (dotBool (eZ z) v)) (bentFn v)))
      (dotBool x y')) = _
    rw [hdot, ← signBool_xor]
    have hbool_eq :
        Bool.xor (Bool.xor (bentFn (fun t => Bool.xor (u t) (eZ z t)))
          (Bool.xor (Bool.xor (dotBool (headOf x) (headOf y')) (dotBool (eZ z) v)) (bentFn v)))
          (Bool.xor (dotBool (headOf x) (headOf y')) (dotBool u v)) =
        Bool.xor (Bool.xor (bentFn (fun t => Bool.xor (u t) (eZ z t)))
          (dotBool (fun t => Bool.xor (u t) (eZ z t)) v)) (bentFn v) := by
      rw [hdx]
      cases bentFn (fun t => Bool.xor (u t) (eZ z t)) <;>
        cases dotBool (headOf x) (headOf y') <;>
        cases dotBool (eZ z) v <;>
        cases dotBool u v <;>
        cases bentFn v <;> rfl
    rw [hbool_eq]
  change (∑ z : Fin (4 ^ h),
    signVal (decide (Bool.xor (p z (X x)) (q π z (Y y) (send (X x))) = dotBool x y'))) = _
  simp_rw [hterm]
  rw [← Finset.sum_mul]
  rw [Equiv.sum_comp eZ (fun z : Fin (2 * h) → Bool =>
    signBool (Bool.xor (bentFn (fun t => Bool.xor (u t) (z t)))
      (dotBool (fun t => Bool.xor (u t) (z t)) v)))]
  let shiftU : (Fin (2 * h) → Bool) ≃ (Fin (2 * h) → Bool) :=
    { toFun := fun z t => Bool.xor (u t) (z t)
      invFun := fun z t => Bool.xor (u t) (z t)
      left_inv := fun z => by funext t; dsimp only; cases u t <;> cases z t <;> rfl
      right_inv := fun z => by funext t; dsimp only; cases u t <;> cases z t <;> rfl }
  have hshift : (∑ z : Fin (2 * h) → Bool,
      signBool (Bool.xor (bentFn (fun t => Bool.xor (u t) (z t)))
        (dotBool (fun t => Bool.xor (u t) (z t)) v))) =
      ∑ w : Fin (2 * h) → Bool, signBool (Bool.xor (bentFn w) (dotBool w v)) :=
    Equiv.sum_comp shiftU (fun w => signBool (Bool.xor (bentFn w) (dotBool w v)))
  rw [hshift, bent_walsh_transform h v, mul_assoc, signBool_sq, mul_one]

end BentAttainment

lemma finset_union_eq {α : Type*} (d1 d2 : DecidableEq α) (A B : Finset α) :
    (letI := d1; A ∪ B) = (letI := d2; A ∪ B) := by
  ext x; simp

lemma finset_sdiff_eq {α : Type*} (d1 d2 : DecidableEq α) (A B : Finset α) :
    (letI := d1; A \ B) = (letI := d2; A \ B) := by
  ext x; simp

end PEqualNP.Outside.L_lib_3260

theorem PEqualNP.Outside.L_lib_3260 : (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
∀ m : ℕ,
  let len := 2*m+1
  let n := len+1
  let V := Fin n
  let E := V × V
  ∀ s l t r : V, s ≠ l → t ≠ r →
  let F := Finset.univ.filter (fun D : Finset E =>
    D.card = 2*len ∧ ∃ f : (Fin 2 × Fin (len+1)) ≃ (V ⊕ V),
      f (0,0) = Sum.inl s ∧ f (1,0) = Sum.inl l ∧
      ((f (0,Fin.last len) = Sum.inr t ∧ f (1,Fin.last len) = Sum.inr r) ∨
       (f (0,Fin.last len) = Sum.inr r ∧ f (1,Fin.last len) = Sum.inr t)) ∧
      ∀ (j : Fin 2) (i : Fin len), ∃ e ∈ D,
        (f (j,i.castSucc) = Sum.inl e.1 ∧ f (j,i.succ) = Sum.inr e.2) ∨
        (f (j,i.castSucc) = Sum.inr e.2 ∧ f (j,i.succ) = Sum.inl e.1))
  let good := fun D : Finset E =>
    ∃ (c p : Fin 3) (left right : V → Fin 3), c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
      (∀ i, left i ≠ c ∧ right i ≠ c) ∧ ∀ e ∈ D, left e.1 ≠ right e.2
  ∀ k : ℕ, 2 ≤ k → 24*k+16 ≤ n →
    let I := Fin k
    let W := I → Bool
    let dot := fun (x y : W) => decide
      (((Finset.univ.filter (fun i : I => x i = true ∧ y i = true)).card % 2) = 1)
    ∃ (X Y : W → Finset E) (C : Equiv.Perm I → Finset E),
      Function.Injective X ∧ Function.Injective Y ∧
      (∀ x y π, Disjoint (X x) (Y y) ∧ Disjoint (X x) (C π) ∧ Disjoint (Y y) (C π)) ∧
      (∀ i j : I, let D := C (Equiv.swap i j)
                  (D \ C 1).card + (C 1 \ D).card ≤ 64) ∧
      (∀ π x y, let D := X x ∪ Y y ∪ C π
                D ∈ F ∧ (good D ↔ dot x (fun i => y (π i)) = true)) ∧
      ∀ c : ℕ, c ≤ k →
        let N : ℕ := 2^k
        let budget : ℕ := 2^c
        let τ := Real.sqrt ((budget : ℝ)/(N : ℝ))
        let sign := fun (v : Bool) => if v then (1 : ℝ) else -1
        (∀ K : ℕ, let S := Fin K
          let J := Fin budget
          ∀ (mass : S → ℝ) (A B : S → J → Finset E → Prop)
            (leftBit rightBit : S → J → Finset E → Bool),
            (∀ sidx, 0 < mass sidx) → (∑ sidx, mass sidx) = 1 →
            (∀ sidx x y, ∃! j : J, A sidx j (X x) ∧ B sidx j (Y y)) →
            let hit := fun sidx x y => decide (∃ j : J, A sidx j (X x) ∧ B sidx j (Y y) ∧
              (Bool.xor (leftBit sidx j (X x)) (rightBit sidx j (Y y)) = true ↔
                good (X x ∪ Y y ∪ C 1)))
            ∀ b : ℝ, 0 ≤ b → (∀ x y, b ≤ ∑ sidx, mass sidx * sign (hit sidx x y)) →
              (∃ h : ℕ, h ≤ N*N ∧ b ≤ (2*(h : ℝ)-(N : ℝ)^2)/(N : ℝ)^2 ∧
                (2*(h : ℝ)-(N : ℝ)^2)/(N : ℝ)^2 ≤ τ) ∧
              (b = τ → N ≤ K*budget ∧ ∀ sidx, mass sidx ≤ (budget : ℝ)/N)) ∧
        ∀ h : ℕ, c+2*h=k →
          let Z := Fin (4^h)
          ∃ (send : Finset E → (Fin c → Bool)) (p : Z → Finset E → Bool)
            (q : Equiv.Perm I → Z → Finset E → (Fin c → Bool) → Bool),
            ∀ π x y, (∑ z : Z, sign (decide
              (Bool.xor (p z (X x)) (q π z (Y y) (send (X x))) = true ↔
                good (X x ∪ Y y ∪ C π)))) = (2^h : ℕ)) := by
  letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
  intro m len n V E s l t r hsl htr F good k hk hkn I W dot
  obtain ⟨X, Y, C, hX_inj, hY_inj, hdisj, hswap, hmain⟩ :=
    PEqualNP.Outside.L_lib_3260.exists_two_path_embedding s l t r hsl htr hk hkn
  have hdec_eq : ∀ (P : Prop) (d1 d2 : Decidable P), @decide P d1 = @decide P d2 := by
    intro P d1 d2; by_cases h : P <;> simp [h]
  have hdot_eq : ∀ x y : W, dot x y = PEqualNP.Outside.L_lib_3260.dotBool x y := by
    intro x y
    apply Bool.eq_iff_iff.mpr
    simp only [dot, PEqualNP.Outside.L_lib_3260.dotBool, decide_eq_true_eq]
    apply iff_of_eq; congr 3; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hmain' : ∀ (π : Equiv.Perm I) (x y : W),
      (X x ∪ Y y ∪ C π) ∈ F ∧
      (good (X x ∪ Y y ∪ C π) ↔ PEqualNP.Outside.L_lib_3260.dotBool x (fun i => y (π i)) = true) := by
    intro π x y
    obtain ⟨hmem, hgood⟩ := hmain π x y
    dsimp only at hmem hgood
    constructor
    · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcard_eq : (X x ∪ Y y ∪ C π).card = 2 * len := by
        convert hmem.1 using 1; congr 1; ext e; simp [Finset.mem_union]
      refine ⟨hcard_eq, ?_⟩
      obtain ⟨f, hf0, hf1, hfe, hfs⟩ := hmem.2
      refine ⟨f, hf0, hf1, hfe, fun j i => ?_⟩
      obtain ⟨e, he, hstep⟩ := hfs j i
      exact ⟨e, by simpa only [Finset.mem_union] using he, hstep⟩
    · constructor
      · rintro ⟨c, p, left, right, hcp, hls, hrt, hnc, hD⟩
        have h1 := hgood.mp ⟨c, p, left, right, hcp, hls, hrt, hnc,
          fun e he => hD e (by simpa only [Finset.mem_union] using he)⟩
        rw [@decide_eq_true_eq _ (instDecidableEqNat _ _)] at h1
        rw [PEqualNP.Outside.L_lib_3260.dotBool, @decide_eq_true_eq _ (instDecidableEqNat _ _)]
        convert h1 using 2
      · intro h2
        rw [PEqualNP.Outside.L_lib_3260.dotBool, @decide_eq_true_eq _ (instDecidableEqNat _ _)] at h2
        obtain ⟨c, p, left, right, hcp, hls, hrt, hnc, hD⟩ := hgood.mpr (by
          rw [@decide_eq_true_eq _ (instDecidableEqNat _ _)]
          convert h2 using 2)
        exact ⟨c, p, left, right, hcp, hls, hrt, hnc,
          fun e he => hD e (by simpa only [Finset.mem_union] using he)⟩
  refine ⟨X, Y, C, hX_inj, hY_inj, hdisj, ?_, ?_, ?_⟩
  · intro i j
    have hswap_eq : @Equiv.swap I (fun a b => Classical.propDecidable (a = b)) i j =
        @Equiv.swap I (instDecidableEqFin k) i j := by
      ext x
      simp only [Equiv.swap_apply_def]
      by_cases h1 : x = i <;> by_cases h2 : x = j <;> simp [h1, h2]
    have h1 := hswap i j
    dsimp only at h1 ⊢
    rw [hswap_eq]
    convert h1 using 2 <;> (congr 1; ext e; simp [Finset.mem_sdiff])
  · intro π x y
    dsimp only
    rw [hdot_eq]
    exact hmain' π x y
  · intro c hck N budget τ sign
    refine ⟨?_, ?_⟩
    · intro K S J mass A B leftBit rightBit hmass_pos hmass_sum hpart hit b hb0 hbias
      let u : S → J → W → ℝ := fun sidx j x =>
        if A sidx j (X x) then PEqualNP.Outside.L_lib_3260.signVal (leftBit sidx j (X x)) else 0
      let v : S → J → W → ℝ := fun sidx j y =>
        if B sidx j (Y y) then -PEqualNP.Outside.L_lib_3260.signVal (rightBit sidx j (Y y)) else 0
      have hpart_sq : ∀ sidx x y, (∑ j : J, u sidx j x ^ 2 * v sidx j y ^ 2) = 1 := by
        intro sidx x y
        obtain ⟨j0, hj0, huniq⟩ := hpart sidx x y
        rw [Finset.sum_eq_single j0]
        · simp only [u, v, hj0.1, hj0.2, ↓reduceIte, neg_sq, PEqualNP.Outside.L_lib_3260.signVal_sq, mul_one]
        · intro j _ hne
          by_cases hA : A sidx j (X x)
          · have hB : ¬ B sidx j (Y y) := fun hB => hne (huniq j ⟨hA, hB⟩)
            simp [u, v, hA, hB]
          · simp [u, v, hA]
        · intro h; exact absurd (Finset.mem_univ j0) h
      have hM_pm1 : ∀ sidx x y, (∑ j : J, u sidx j x * v sidx j y) ^ 2 = 1 := by
        intro sidx x y
        obtain ⟨j0, hj0, huniq⟩ := hpart sidx x y
        rw [Finset.sum_eq_single j0]
        · simp only [u, v, hj0.1, hj0.2, ↓reduceIte, mul_neg, neg_sq, mul_pow,
            PEqualNP.Outside.L_lib_3260.signVal_sq, mul_one]
        · intro j _ hne
          by_cases hA : A sidx j (X x)
          · have hB : ¬ B sidx j (Y y) := fun hB => hne (huniq j ⟨hA, hB⟩)
            simp [u, v, hA, hB]
          · simp [u, v, hA]
        · intro h; exact absurd (Finset.mem_univ j0) h
      have hhit_eq : ∀ sidx x y, PEqualNP.Outside.L_lib_3260.signVal (hit sidx x y) =
          (∑ j : J, u sidx j x * v sidx j y) * PEqualNP.Outside.L_lib_3260.walshMat x y := by
        intro sidx x y
        obtain ⟨j0, hj0, huniq⟩ := hpart sidx x y
        have hsum : (∑ j : J, u sidx j x * v sidx j y) =
            PEqualNP.Outside.L_lib_3260.signVal (Bool.xor (leftBit sidx j0 (X x)) (rightBit sidx j0 (Y y))) := by
          rw [Finset.sum_eq_single j0]
          · simp only [u, v, hj0.1, hj0.2, ↓reduceIte, mul_neg, PEqualNP.Outside.L_lib_3260.signVal_xor]
          · intro j _ hne
            by_cases hA : A sidx j (X x)
            · have hB : ¬ B sidx j (Y y) := fun hB => hne (huniq j ⟨hA, hB⟩)
              simp [u, v, hA, hB]
            · simp [u, v, hA]
          · intro h; exact absurd (Finset.mem_univ j0) h
        rw [hsum]
        have hgood1 : good (X x ∪ Y y ∪ C 1) ↔ PEqualNP.Outside.L_lib_3260.dotBool x y = true := by
          simpa only [Equiv.Perm.coe_one, id] using (hmain' 1 x y).2
        have hhit_iff : hit sidx x y = decide (Bool.xor (leftBit sidx j0 (X x)) (rightBit sidx j0 (Y y)) =
            PEqualNP.Outside.L_lib_3260.dotBool x y) := by
          apply Bool.eq_iff_iff.mpr
          simp only [hit, decide_eq_true_eq]
          constructor
          · rintro ⟨j, hAj, hBj, hiff⟩
            have hj : j = j0 := huniq j ⟨hAj, hBj⟩
            subst hj
            exact Bool.eq_iff_iff.mpr (hiff.trans hgood1)
          · intro heq
            exact ⟨j0, hj0.1, hj0.2, (Bool.eq_iff_iff.mp heq).trans hgood1.symm⟩
        rw [hhit_iff, hdec_eq _ _ (instDecidableEqBool _ _)]
        exact PEqualNP.Outside.L_lib_3260.signVal_eq_iff _ _
      have hsign_eq : ∀ v : Bool, sign v = PEqualNP.Outside.L_lib_3260.signVal v := fun v => by
        cases v <;> simp [sign, PEqualNP.Outside.L_lib_3260.signVal]
      have hbias' : ∀ x y : W, b ≤ ∑ sidx, mass sidx * PEqualNP.Outside.L_lib_3260.signVal (hit sidx x y) := by
        intro x y; simpa only [hsign_eq] using hbias x y
      exact PEqualNP.Outside.L_lib_3260.lower_bound_part hck mass u v hmass_pos hmass_sum hpart_sq hM_pm1
        hit hhit_eq b hb0 hbias'
    · intro h hch Z
      obtain ⟨send, p, q, hsum⟩ := PEqualNP.Outside.L_lib_3260.attainment_part hch X Y hX_inj hY_inj
      refine ⟨send, p, q, fun π x y => ?_⟩
      have hgood : good (X x ∪ Y y ∪ C π) ↔
          PEqualNP.Outside.L_lib_3260.dotBool x (fun i => y (π i)) = true :=
        (hmain' π x y).2
      have hcongr : ∀ z : Z,
          sign (decide (Bool.xor (p z (X x)) (q π z (Y y) (send (X x))) = true ↔ good (X x ∪ Y y ∪ C π))) =
          PEqualNP.Outside.L_lib_3260.signVal
            (@decide (Bool.xor (p z (X x)) (q π z (Y y) (send (X x))) =
              PEqualNP.Outside.L_lib_3260.dotBool x (fun i => y (π i))) (instDecidableEqBool _ _)) := by
        intro z
        have hsign_eq : ∀ v : Bool, sign v = PEqualNP.Outside.L_lib_3260.signVal v := fun v => by
          cases v <;> simp [sign, PEqualNP.Outside.L_lib_3260.signVal]
        rw [hsign_eq]
        congr 1
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq, @decide_eq_true_eq _ (instDecidableEqBool _ _), hgood]
        exact Bool.eq_iff_iff.symm
      simp_rw [hcongr]
      exact hsum π x y
