import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2390

private lemma list_length_filter_map {α β : Type*} (f : α → β) (p : β → Bool) (l : List α) :
    ((l.map f).filter p).length = (l.filter (fun a => p (f a))).length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.filter_cons]
    cases p (f a) <;> simp [ih]

private lemma list_zip_map_left_right {α β γ δ : Type*} (f : α → γ) (g : β → δ)
    (l1 : List α) (l2 : List β) :
    (l1.map f).zip (l2.map g) = (l1.zip l2).map (fun v => (f v.1, g v.2)) := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons a t1 ih =>
    cases l2 with
    | nil => simp
    | cons b t2 => simp [ih]

private lemma opt_map_not_eq_none (a : Option Bool) :
    (a.map (! ·) = none) ↔ (a = none) := by
  cases a <;> simp

private lemma opt_map_not_ne_some (a : Option Bool) (b : Bool) :
    (a.map (! ·) ≠ none ∧ a.map (! ·) ≠ some (!b)) ↔ (a ≠ none ∧ a ≠ some b) := by
  cases a with
  | none => simp
  | some v => cases v <;> cases b <;> simp

private lemma hist_pos_cons (y : Nat → Bool) {i : Nat} (hi : 0 < i) :
    List.ofFn (fun j : Fin i => y j.val) =
      y 0 :: List.ofFn (fun j : Fin (i - 1) => y (j.val + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hi)
  simp [List.ofFn_succ]

private lemma hist_map_not (y : Nat → Bool) (i : Nat) :
    List.ofFn (fun j : Fin i => !(y j.val)) =
      (List.ofFn (fun j : Fin i => y j.val)).map (! ·) := by
  induction i generalizing y with
  | zero => simp
  | succ m ih =>
    simp only [List.ofFn_succ, List.map_cons]
    congr 1
    exact ih (fun t => y (t + 1))

private lemma dual_ideal {n : Nat} {le : Fin n → Fin n → Prop}
    {s : Fin n → Fin n} (hs_anti : ∀ x y, le x y ↔ le (s y) (s x))
    {I : Finset (Fin n)} (hI : ∀ x y, le x y → y ∈ I → x ∈ I) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ x y, le x y → y ∈ Finset.univ.filter (fun u => s u ∉ I) →
      x ∈ Finset.univ.filter (fun u => s u ∉ I) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro x y hxy hy
  rw [Finset.mem_filter] at hy ⊢
  refine ⟨Finset.mem_univ _, fun hsx => hy.2 ?_⟩
  exact hI (s y) (s x) ((hs_anti x y).mp hxy) hsx

private lemma dual_invol {n : Nat} {s : Fin n → Fin n} (hs_inv : ∀ x, s (s x) = x)
    (I : Finset (Fin n)) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    Finset.univ.filter (fun x => s x ∉ Finset.univ.filter (fun u => s u ∉ I)) = I := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ext x
  simp [hs_inv]

private lemma decide_mem_dual {n : Nat} {s : Fin n → Fin n} (hs_inv : ∀ x, s (s x) = x)
    (I : Finset (Fin n)) (x : Fin n) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    decide (s x ∈ I) = !(decide (x ∈ Finset.univ.filter (fun u => s u ∉ I))) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  by_cases h : s x ∈ I
  · have hn : x ∉ Finset.univ.filter (fun u => s u ∉ I) := by simp [h]
    simp [h, hn]
  · have hm : x ∈ Finset.univ.filter (fun u => s u ∉ I) := by simp [h]
    simp [h, hm]

private lemma bool_not_eq_of_ne {a b : Bool} (h : a ≠ b) : (!a) = b := by
  cases a <;> cases b <;> simp_all

private lemma main_dir {n : Nat} {le : Fin n → Fin n → Prop}
    {s : Fin n → Fin n} (hs_inv : ∀ x, s (s x) = x)
    (hs_anti : ∀ x y, le x y ↔ le (s y) (s x))
    {A : Finset (Fin n)} {p w : Fin n → Nat} {spent : Finset (Fin n) → Nat}
    (hA : ∀ x, x ∈ A ↔ s x ∈ A)
    (hpw : ∀ x, p (s x) = p x ∧ w (s x) = w x)
    (hspent : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
      ∀ I, (∀ x y, le x y → y ∈ I → x ∈ I) →
        spent (Finset.univ.filter (fun x => s x ∉ I)) = spent I)
    {h t z q : Nat} (hh : 0 < h)
    {P : List Bool → Fin n} {B : List Bool → List (Fin n)}
    (hPA : ∀ u, P u ∈ A)
    (hbudg : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
      ∀ (I : Finset (Fin n)) (y : Nat → Bool),
        (∀ x y, le x y → y ∈ I → x ∈ I) → spent I ≤ t →
        (∀ i : Fin h, y i.val = decide (P (List.ofFn (fun j : Fin i.val => y j.val)) ∈ I)) →
        (∑ i : Fin h, p (P (List.ofFn (fun j : Fin i.val => y j.val)))) +
          ((B (List.ofFn (fun j : Fin h => y j.val))).map w).sum ≤ q)
    (hrec : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
      ∀ (I J : Finset (Fin n)) (y : Nat → Bool) (ans : List (Option Bool)),
        (∀ x y, le x y → y ∈ I → x ∈ I) → (∀ x y, le x y → y ∈ J → x ∈ J) →
        (∀ i : Fin h, y i.val = decide (P (List.ofFn (fun j : Fin i.val => y j.val)) ∈ I)) →
        (∀ i : Fin h, y i.val = decide (P (List.ofFn (fun j : Fin i.val => y j.val)) ∈ J)) →
        (let word := (B (List.ofFn (fun j : Fin h => y j.val))).map (fun x => decide (x ∈ I))
         ans.length = word.length ∧
         (ans.filter (fun x => decide (x = none))).length ≤ z ∧
         spent I + ((ans.zip word).filter (fun v => decide (v.1 ≠ none ∧ v.1 ≠ some v.2))).length ≤ t) →
        (let word := (B (List.ofFn (fun j : Fin h => y j.val))).map (fun x => decide (x ∈ J))
         ans.length = word.length ∧
         (ans.filter (fun x => decide (x = none))).length ≤ z ∧
         spent J + ((ans.zip word).filter (fun v => decide (v.1 ≠ none ∧ v.1 ≠ some v.2))).length ≤ t) →
        I = J)
    {c : Fin n} (hcA : c ∈ A) (hsc : s c = c) (hpc : p c ≤ p (P []))
    {b0 : Bool}
    (hb0 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
      ∀ I : Finset (Fin n), (∀ x y, le x y → y ∈ I → x ∈ I) →
        decide (c ∈ I) = b0 → decide (P [] ∈ I) = b0) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let hist := fun (y : Nat → Bool) (i : Nat) => List.ofFn (fun j : Fin i => y j.val)
    ∃ (P' : List Bool → Fin n) (B' : List Bool → List (Fin n)),
      P' [] ∈ A.filter (fun x => s x = x) ∧ (∀ u, P' u ∈ A) ∧
      (∀ (I : Finset (Fin n)) (y : Nat → Bool),
        (∀ x y, le x y → y ∈ I → x ∈ I) → spent I ≤ t →
        (∀ i : Fin h, y i.val = decide (P' (hist y i.val) ∈ I)) →
        (∑ i : Fin h, p (P' (hist y i.val))) + ((B' (hist y h)).map w).sum ≤ q) ∧
      (∀ (I J : Finset (Fin n)) (y : Nat → Bool) (ans : List (Option Bool)),
        (∀ x y, le x y → y ∈ I → x ∈ I) → (∀ x y, le x y → y ∈ J → x ∈ J) →
        (∀ i : Fin h, y i.val = decide (P' (hist y i.val) ∈ I)) →
        (∀ i : Fin h, y i.val = decide (P' (hist y i.val) ∈ J)) →
        (let word := (B' (hist y h)).map (fun x => decide (x ∈ I))
         ans.length = word.length ∧ (ans.filter (fun x => decide (x = none))).length ≤ z ∧
         spent I + ((ans.zip word).filter (fun v => decide (v.1 ≠ none ∧ v.1 ≠ some v.2))).length ≤ t) →
        (let word := (B' (hist y h)).map (fun x => decide (x ∈ J))
         ans.length = word.length ∧ (ans.filter (fun x => decide (x = none))).length ≤ z ∧
         spent J + ((ans.zip word).filter (fun v => decide (v.1 ≠ none ∧ v.1 ≠ some v.2))).length ≤ t) →
        I = J) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let hist := fun (y : Nat → Bool) (i : Nat) => List.ofFn (fun j : Fin i => y j.val)
  let dual := fun (I : Finset (Fin n)) => Finset.univ.filter (fun x => s x ∉ I)
  let P' : List Bool → Fin n := fun u =>
    match u with
    | [] => c
    | b :: rest => if b = b0 then P (b0 :: rest) else s (P (b0 :: rest.map (! ·)))
  let B' : List Bool → List (Fin n) := fun u =>
    match u with
    | [] => B []
    | b :: rest => if b = b0 then B (b0 :: rest) else (B (b0 :: rest.map (! ·))).map s
  have hP'0 : P' [] = c := rfl
  have hP'A : ∀ u, P' u ∈ A := by
    intro u
    cases u with
    | nil => exact hcA
    | cons b rest =>
      dsimp only [P']
      split_ifs
      · exact hPA _
      · exact (hA _).mp (hPA _)
  have hsame_path : ∀ (I : Finset (Fin n)) (y : Nat → Bool),
      (∀ x y, le x y → y ∈ I → x ∈ I) → y 0 = b0 →
      (∀ i : Fin h, y i.val = decide (P' (hist y i.val) ∈ I)) →
      ∀ i : Fin h, y i.val = decide (P (hist y i.val) ∈ I) := by
    intro I y hI hy0 hpath' i
    by_cases hi0 : i.val = 0
    · have h0 := hpath' ⟨0, hh⟩
      have hhist0 : hist y 0 = [] := by simp [hist]
      rw [hhist0, hP'0] at h0
      have hcI : decide (c ∈ I) = b0 := h0.symm.trans hy0
      have hxI := hb0 I hI hcI
      rw [hi0, hhist0, hy0, hxI]
    · have hpos : 0 < i.val := Nat.pos_of_ne_zero hi0
      have hcons := hist_pos_cons y hpos
      have hp' : P' (hist y i.val) = P (hist y i.val) := by
        dsimp only [hist]
        rw [hcons, hy0]
        dsimp only [P']
        rw [if_pos rfl]
      have hi' := hpath' i
      rw [hp'] at hi'
      exact hi'
  have hopp_path : ∀ (I : Finset (Fin n)) (y : Nat → Bool),
      (∀ x y, le x y → y ∈ I → x ∈ I) → y 0 ≠ b0 →
      (∀ i : Fin h, y i.val = decide (P' (hist y i.val) ∈ I)) →
      ∀ i : Fin h, (!(y i.val)) = decide (P (hist (fun j => !(y j)) i.val) ∈ dual I) := by
    intro I y hI hy0 hpath' i
    have hy0_eq : (!(y 0)) = b0 := bool_not_eq_of_ne hy0
    by_cases hi0 : i.val = 0
    · have h0 := hpath' ⟨0, hh⟩
      have hhist0 : hist y 0 = [] := by simp [hist]
      rw [hhist0, hP'0] at h0
      have hcD : decide (c ∈ dual I) = b0 := by
        have hd : decide (s c ∈ I) = !(decide (c ∈ dual I)) := decide_mem_dual hs_inv I c
        rw [hsc] at hd
        have h1 : decide (c ∈ I) = y 0 := h0.symm
        rw [h1] at hd
        have h2 : (!(y 0)) = decide (c ∈ dual I) := by rw [hd, Bool.not_not]
        exact h2.symm.trans hy0_eq
      have hDI : ∀ x y, le x y → y ∈ dual I → x ∈ dual I := dual_ideal hs_anti hI
      have hxD := hb0 (dual I) hDI hcD
      have hhist0' : hist (fun j => !(y j)) 0 = [] := by simp [hist]
      rw [hi0, hhist0', hy0_eq, hxD]
    · have hpos : 0 < i.val := Nat.pos_of_ne_zero hi0
      have hcons := hist_pos_cons y hpos
      have hcons' := hist_pos_cons (fun j => !(y j)) hpos
      have hmap : hist (fun j => !(y j)) i.val =
          b0 :: (List.ofFn (fun j : Fin (i.val - 1) => y (j.val + 1))).map (! ·) := by
        dsimp only [hist]
        rw [hcons', hy0_eq]
        congr 1
        exact hist_map_not (fun t => y (t + 1)) (i.val - 1)
      have hp' : P' (hist y i.val) = s (P (hist (fun j => !(y j)) i.val)) := by
        dsimp only [hist] at hmap ⊢
        rw [hcons, hmap]
        dsimp only [P']
        rw [if_neg hy0]
      have hi' := hpath' i
      have hd : decide (s (P (hist (fun j => !(y j)) i.val)) ∈ I) =
          !(decide (P (hist (fun j => !(y j)) i.val) ∈ dual I)) :=
        decide_mem_dual hs_inv I _
      rw [hp', hd] at hi'
      rw [hi', Bool.not_not]
  refine ⟨P', B', Finset.mem_filter.mpr ⟨hcA, hsc⟩, hP'A, ?_, ?_⟩
  · intro I y hI hsp hpath'
    by_cases hy0 : y 0 = b0
    · have hpath := hsame_path I y hI hy0 hpath'
      have hold := hbudg I y hI hsp hpath
      have hB' : B' (hist y h) = B (hist y h) := by
        dsimp only [hist]; rw [hist_pos_cons y hh, hy0]; dsimp only [B']; rw [if_pos rfl]
      have hsum_le : (∑ i : Fin h, p (P' (hist y i.val))) ≤
          ∑ i : Fin h, p (P (hist y i.val)) := by
        apply Finset.sum_le_sum; intro i _
        by_cases hi0 : i.val = 0
        · rw [hi0]; simp [hist, P', hpc]
        · have hcons := hist_pos_cons y (Nat.pos_of_ne_zero hi0)
          dsimp only [hist]; rw [hcons, hy0]; dsimp only [P']; rw [if_pos rfl]
      dsimp only [hist] at hB' hsum_le ⊢
      rw [hB']
      exact Nat.le_trans (Nat.add_le_add_right hsum_le _) hold
    · let y' : Nat → Bool := fun j => !(y j)
      have hy0_eq : y' 0 = b0 := bool_not_eq_of_ne hy0
      have hpath := hopp_path I y hI hy0 hpath'
      have hspD : spent (dual I) ≤ t := by dsimp only [dual]; rw [hspent I hI]; exact hsp
      have hDI : ∀ x y, le x y → y ∈ dual I → x ∈ dual I := dual_ideal hs_anti hI
      have hold := hbudg (dual I) y' hDI hspD hpath
      have hmap_h : hist y' h = b0 :: (List.ofFn (fun j : Fin (h - 1) => y (j.val + 1))).map (! ·) := by
        dsimp only [hist]
        rw [hist_pos_cons y' hh, hy0_eq]
        congr 1
        exact hist_map_not (fun t => y (t + 1)) (h - 1)
      have hB' : B' (hist y h) = (B (hist y' h)).map s := by
        dsimp only [hist] at hmap_h ⊢
        rw [hist_pos_cons y hh, hmap_h]
        dsimp only [B']
        rw [if_neg hy0]
      have hwB : ((B' (hist y h)).map w).sum = ((B (hist y' h)).map w).sum := by
        rw [hB', List.map_map]
        congr 1
        apply List.map_congr_left
        intro x _; exact (hpw x).2
      have hsum_le : (∑ i : Fin h, p (P' (hist y i.val))) ≤
          ∑ i : Fin h, p (P (hist y' i.val)) := by
        apply Finset.sum_le_sum; intro i _
        by_cases hi0 : i.val = 0
        · rw [hi0]; simp [hist, P', hpc]
        · have hpos := Nat.pos_of_ne_zero hi0
          have hmap_i : hist y' i.val =
              b0 :: (List.ofFn (fun j : Fin (i.val - 1) => y (j.val + 1))).map (! ·) := by
            dsimp only [hist]
            rw [hist_pos_cons y' hpos, hy0_eq]
            congr 1
            exact hist_map_not (fun t => y (t + 1)) (i.val - 1)
          have hp' : P' (hist y i.val) = s (P (hist y' i.val)) := by
            dsimp only [hist] at hmap_i ⊢
            rw [hist_pos_cons y hpos, hmap_i]
            dsimp only [P']
            rw [if_neg hy0]
          rw [hp', (hpw _).1]
      dsimp only [hist] at hwB hsum_le ⊢
      rw [hwB]
      exact Nat.le_trans (Nat.add_le_add_right hsum_le _) hold
  · intro I J y ans hI hJ hpathI' hpathJ' hnoisyI' hnoisyJ'
    by_cases hy0 : y 0 = b0
    · have hpathI := hsame_path I y hI hy0 hpathI'
      have hpathJ := hsame_path J y hJ hy0 hpathJ'
      have hB' : B' (hist y h) = B (hist y h) := by
        dsimp only [hist]; rw [hist_pos_cons y hh, hy0]; dsimp only [B']; rw [if_pos rfl]
      dsimp only [hist] at hB' hnoisyI' hnoisyJ'
      rw [hB'] at hnoisyI' hnoisyJ'
      exact hrec I J y ans hI hJ hpathI hpathJ hnoisyI' hnoisyJ'
    · let y' : Nat → Bool := fun j => !(y j)
      have hy0_eq : y' 0 = b0 := bool_not_eq_of_ne hy0
      have hpathI := hopp_path I y hI hy0 hpathI'
      have hpathJ := hopp_path J y hJ hy0 hpathJ'
      have hmap_h : hist y' h = b0 :: (List.ofFn (fun j : Fin (h - 1) => y (j.val + 1))).map (! ·) := by
        dsimp only [hist]
        rw [hist_pos_cons y' hh, hy0_eq]
        congr 1
        exact hist_map_not (fun t => y (t + 1)) (h - 1)
      have hB' : B' (hist y h) = (B (hist y' h)).map s := by
        dsimp only [hist] at hmap_h ⊢
        rw [hist_pos_cons y hh, hmap_h]
        dsimp only [B']
        rw [if_neg hy0]
      let ans' : List (Option Bool) := ans.map (Option.map (! ·))
      have hnoisy_tr : ∀ (K : Finset (Fin n)), (∀ x y, le x y → y ∈ K → x ∈ K) →
          (let word := (B' (hist y h)).map (fun x => decide (x ∈ K))
           ans.length = word.length ∧ (ans.filter (fun x => decide (x = none))).length ≤ z ∧
           spent K + ((ans.zip word).filter (fun v => decide (v.1 ≠ none ∧ v.1 ≠ some v.2))).length ≤ t) →
          (let word := (B (hist y' h)).map (fun x => decide (x ∈ dual K))
           ans'.length = word.length ∧ (ans'.filter (fun x => decide (x = none))).length ≤ z ∧
           spent (dual K) + ((ans'.zip word).filter (fun v => decide (v.1 ≠ none ∧ v.1 ≠ some v.2))).length ≤ t) := by
        intro K hK ⟨hlen, hbl, herr⟩
        have hword_eq : (B' (hist y h)).map (fun x => decide (x ∈ K)) =
            ((B (hist y' h)).map (fun x => decide (x ∈ dual K))).map (! ·) := by
          rw [hB', List.map_map, List.map_map]
          apply List.map_congr_left
          intro x _
          exact decide_mem_dual hs_inv K x
        have hword_inv : (B (hist y' h)).map (fun x => decide (x ∈ dual K)) =
            ((B' (hist y h)).map (fun x => decide (x ∈ K))).map (! ·) := by
          rw [hword_eq, List.map_map]
          have hnn : ((fun x : Bool => !x) ∘ (fun x : Bool => !x)) = id := by funext b; simp
          rw [hnn, List.map_id]
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [ans']; rw [List.length_map, hlen, hword_eq, List.length_map]
        · dsimp only [ans']
          rw [list_length_filter_map]
          have hpred : (fun a : Option Bool => decide (Option.map (! ·) a = none)) =
              (fun a : Option Bool => decide (a = none)) := by
            funext a; cases a <;> simp
          rw [hpred]; exact hbl
        · have hspK : spent (dual K) = spent K := hspent K hK
          rw [hspK]
          dsimp only [ans']
          rw [hword_inv, list_zip_map_left_right, list_length_filter_map]
          have hpred : (fun v : Option Bool × Bool =>
              decide (Option.map (! ·) v.1 ≠ none ∧ Option.map (! ·) v.1 ≠ some (!v.2))) =
              (fun v : Option Bool × Bool => decide (v.1 ≠ none ∧ v.1 ≠ some v.2)) := by
            funext v
            simp [opt_map_not_ne_some]
          rw [hpred]; exact herr
      have hDI : ∀ x y, le x y → y ∈ dual I → x ∈ dual I := dual_ideal hs_anti hI
      have hDJ : ∀ x y, le x y → y ∈ dual J → x ∈ dual J := dual_ideal hs_anti hJ
      have hD_eq : dual I = dual J :=
        hrec (dual I) (dual J) y' ans' hDI hDJ
          hpathI hpathJ (hnoisy_tr I hI hnoisyI') (hnoisy_tr J hJ hnoisyJ')
      have h1 : dual (dual I) = dual (dual J) := congrArg dual hD_eq
      dsimp only [dual] at h1
      rw [dual_invol hs_inv I, dual_invol hs_inv J] at h1
      exact h1

end PEqualNP.Outside.L_lib_2390

theorem PEqualNP.Outside.L_lib_2390 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : Nat) (le : Fin n → Fin n → Prop),
  (∀ x, le x x) → (∀ x y z, le x y → le y z → le x z) →
  (∀ x y, le x y → le y x → x = y) →
  let X := Fin n
  let U := Finset X
  let ideal := fun (I : U) => ∀ x y, le x y → y ∈ I → x ∈ I
  ∀ (s : X → X), (∀ x, s (s x) = x) → (∀ x y, le x y ↔ le (s y) (s x)) →
  let dual := fun (I : U) => Finset.univ.filter (fun x => s x ∉ I)
  ∀ (A : U) (p w : X → Nat) (spent : U → Nat),
    (∀ x, x ∈ A ↔ s x ∈ A) → (∀ x, p (s x) = p x ∧ w (s x) = w x) →
    (∀ I, ideal I → spent (dual I) = spent I) →
    (∀ x ∈ A, ∃ c ∈ A, s c = c ∧ p c ≤ p x ∧ (le x c ∨ le c x)) →
    ∀ h t z q : Nat, 0 < h →
      let hist := fun (y : Nat → Bool) (i : Nat) => List.ofFn (fun j : Fin i => y j.val)
      let works := fun (roots : U) => ∃ (P : List Bool → X) (B : List Bool → List X),
        P [] ∈ roots ∧ (∀ u, P u ∈ A) ∧
        (let path := fun (I : U) (y : Nat → Bool) => ∀ i : Fin h,
           y i.val = decide (P (hist y i.val) ∈ I)
         let noisy := fun (I : U) (y : Nat → Bool) (ans : List (Option Bool)) =>
           let word := (B (hist y h)).map (fun x => decide (x ∈ I))
           ans.length = word.length ∧ (ans.filter (fun x => decide (x = none))).length ≤ z ∧
             spent I + ((ans.zip word).filter (fun v => decide (v.1 ≠ none ∧ v.1 ≠ some v.2))).length ≤ t
         (∀ (I : U) (y : Nat → Bool), ideal I → spent I ≤ t → path I y →
           (∑ i : Fin h, p (P (hist y i.val))) + ((B (hist y h)).map w).sum ≤ q) ∧
         ∀ (I J : U) (y : Nat → Bool) (ans : List (Option Bool)), ideal I → ideal J →
           path I y → path J y → noisy I y ans → noisy J y ans → I = J)
      works A ↔ works (A.filter (fun x => s x = x))) := by
  dsimp only
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro n le _ _ _ s hs_inv hs_anti A p w spent hA hpw hspent hcomp h t z q hh
  constructor
  · rintro ⟨P, B, hP0, hPA, hbudg, hrec⟩
    obtain ⟨c, hcA, hsc, hpc, hcmp⟩ := hcomp (P []) hP0
    rcases hcmp with hle | hge
    · exact PEqualNP.Outside.L_lib_2390.main_dir hs_inv hs_anti hA hpw hspent hh hPA hbudg hrec
        hcA hsc hpc (b0 := true) (fun I hI hcI => by
          have hc : c ∈ I := of_decide_eq_true hcI
          exact decide_eq_true (hI (P []) c hle hc))
    · exact PEqualNP.Outside.L_lib_2390.main_dir hs_inv hs_anti hA hpw hspent hh hPA hbudg hrec
        hcA hsc hpc (b0 := false) (fun I hI hcI => by
          have hnc : c ∉ I := of_decide_eq_false hcI
          exact decide_eq_false (fun hx => hnc (hI c (P []) hge hx)))
  · rintro ⟨P, B, hP0, hPA, hbudg, hrec⟩
    exact ⟨P, B, (Finset.mem_filter.mp hP0).1, hPA, hbudg, hrec⟩
