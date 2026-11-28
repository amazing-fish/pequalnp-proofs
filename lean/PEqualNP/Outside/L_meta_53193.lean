import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSeedSamples
import PEqualNP.Library.Helpers.GraphPriceCalibration
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Push

namespace PEqualNP.Outside.L_meta_53193

open Classical PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private lemma getD_append_lt {α : Type} (l₁ l₂ : List α) (d : α) {i : Nat} (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hi,
      List.getElem_append_left hi]

private lemma getD_append_singleton_eq {α : Type} (l : List α) (a d : α) :
    (l ++ [a]).getD l.length d = a := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

private lemma foldl_remap (n₁ n₂ : Nat) (σ : Nat → Nat)
    (hσ_lt : ∀ k w, w < n₁ + k → σ w < n₂ + k)
    (hσ_ge : ∀ k, σ (n₁ + k) = n₂ + k)
    (gs : List Gate) (k : Nat) (w₁ w₂ : List Bool)
    (hl₁ : w₁.length = n₁ + k) (hl₂ : w₂.length = n₂ + k)
    (hrb : ∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < n₁ + k + j)
    (hinv : ∀ j < n₁ + k, w₂.getD (σ j) false = w₁.getD j false) :
    ∀ j < n₁ + k + gs.length,
      ((gs.map (fun g : Gate => ({ op := g.op, inputs := g.inputs.map σ } : Gate))).foldl
        (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w₂).getD (σ j) false =
      (gs.foldl
        (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w₁).getD j false := by
  induction gs generalizing k w₁ w₂ with
  | nil =>
    intro j hj
    simpa using hinv j (by omega)
  | cons g gs ih =>
    have hg_rb : ∀ i ∈ g.inputs, i < n₁ + k := by
      intro i hi
      have h0 := hrb 0 (by simp) i
      simpa using h0 hi
    have hmap_eq : (g.inputs.map σ).map (fun i => w₂.getD i false) =
        g.inputs.map (fun i => w₁.getD i false) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro i hi
      exact hinv i (hg_rb i hi)
    set b := g.op.eval (g.inputs.map fun i => w₁.getD i false)
    have hinv' : ∀ j < n₁ + (k + 1),
        (w₂ ++ [g.op.eval ((g.inputs.map σ).map fun i => w₂.getD i false)]).getD (σ j) false =
        (w₁ ++ [b]).getD j false := by
      rw [hmap_eq]
      intro j hj
      by_cases hlt : j < n₁ + k
      · have hσlt : σ j < w₂.length := by rw [hl₂]; exact hσ_lt k j hlt
        rw [getD_append_lt _ _ _ hσlt, getD_append_lt _ _ _ (by omega)]
        exact hinv j hlt
      · have hjeq : j = n₁ + k := by omega
        subst hjeq
        rw [hσ_ge k, ← hl₂, getD_append_singleton_eq, ← hl₁, getD_append_singleton_eq]
    have hrb' : ∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < n₁ + (k + 1) + j := by
      intro j hj i hi
      have h := hrb (j + 1) (by simp; omega) i
      simp only [List.getD_cons_succ] at h
      have := h hi
      omega
    intro j hj
    simp only [List.map_cons, List.foldl_cons]
    exact ih (k + 1) (w₁ ++ [b])
      (w₂ ++ [g.op.eval ((g.inputs.map σ).map fun i => w₂.getD i false)])
      (by simp [hl₁]; omega) (by simp [hl₂]; omega) hrb' hinv' j (by simp at hj; omega)

private lemma remap_fits {X : Type} {A : Set X} {L₁ L₂ : List (X → Bool)}
    {T : Finset (X → Bool)} {p : Nat}
    (hL₁₂ : ∀ i < L₁.length, ∃ i' < L₂.length,
      ∀ x ∈ A, L₁.getD i (fun _ => false) x = L₂.getD i' (fun _ => false) x)
    (hfit : ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack L₁.length C ∧
      C.output < L₁.length + C.size ∧ C.size ≤ p ∧
      ∀ f ∈ T, ∃ j < L₁.length + C.size,
        ∀ x ∈ A, (C.wires (L₁.map (fun g => g x))).getD j false = f x) :
    ∃ C' : Circuit, Monotone2 C' ∧ NestedCover.ReadsBack L₂.length C' ∧
      C'.output < L₂.length + C'.size ∧ C'.size ≤ p ∧
      ∀ f ∈ T, ∃ j < L₂.length + C'.size,
        ∀ x ∈ A, (C'.wires (L₂.map (fun g => g x))).getD j false = f x := by
  obtain ⟨C, hmono, hrb, hout, hsz, hall⟩ := hfit
  let mapIn : Nat → Nat := fun i =>
    if hi : i < L₁.length then (hL₁₂ i hi).choose else 0
  have hmap_lt : ∀ i < L₁.length, mapIn i < L₂.length := fun i hi => by
    simp only [mapIn, dif_pos hi]; exact (hL₁₂ i hi).choose_spec.1
  have hmap_eq : ∀ i < L₁.length, ∀ x ∈ A,
      L₁.getD i (fun _ => false) x = L₂.getD (mapIn i) (fun _ => false) x := fun i hi => by
    simp only [mapIn, dif_pos hi]; exact (hL₁₂ i hi).choose_spec.2
  let σ : Nat → Nat := fun w => if w < L₁.length then mapIn w else L₂.length + (w - L₁.length)
  have hσ_lt : ∀ k w, w < L₁.length + k → σ w < L₂.length + k := by
    intro k w hw
    by_cases h : w < L₁.length
    · simp only [σ, if_pos h]; have := hmap_lt w h; omega
    · simp only [σ, if_neg h]; omega
  have hσ_ge : ∀ k, σ (L₁.length + k) = L₂.length + k := by
    intro k
    have h : ¬ (L₁.length + k < L₁.length) := by omega
    simp only [σ, if_neg h]; omega
  let C' : Circuit := ⟨C.gates.map (fun g : Gate => ({ op := g.op, inputs := g.inputs.map σ } : Gate)), σ C.output⟩
  have hC'sz : C'.size = C.size := by simp [C', Circuit.size]
  refine ⟨C', ?_, ?_, ?_, ?_, ?_⟩
  · intro g' hg'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
    have ⟨ho, hl⟩ := hmono g hg
    exact ⟨ho, by simpa using hl⟩
  · intro j hj i hi
    simp only [C', List.length_map] at hj
    have hgate : NestedCover.gateAt C' j = ⟨(NestedCover.gateAt C j).op, (NestedCover.gateAt C j).inputs.map σ⟩ := by
      rw [NestedCover.gateAt, NestedCover.gateAt,
          List.getD_eq_getElem _ _ (by simp [C', hj]), List.getD_eq_getElem _ _ hj]
      simp [C']
    rw [hgate] at hi
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hi
    exact hσ_lt j w (hrb j hj w hw)
  · rw [hC'sz]; exact hσ_lt C.size C.output hout
  · rw [hC'sz]; exact hsz
  · intro f hf
    obtain ⟨j, hj, hjf⟩ := hall f hf
    refine ⟨σ j, by rw [hC'sz]; exact hσ_lt C.size j hj, fun x hx => ?_⟩
    have hinv : ∀ i < L₁.length + 0,
        (L₂.map (fun g => g x)).getD (σ i) false = (L₁.map (fun g => g x)).getD i false := by
      intro i hi
      have hilt : i < L₁.length := by omega
      simp only [σ, if_pos hilt]
      have hi' : mapIn i < L₂.length := hmap_lt i hilt
      rw [List.getD_eq_getElem _ _ (by simp [hi']), List.getD_eq_getElem _ _ (by simp [hilt]),
          List.getElem_map, List.getElem_map]
      have heq := hmap_eq i hilt x hx
      rw [List.getD_eq_getElem _ _ hilt, List.getD_eq_getElem _ _ hi'] at heq
      exact heq.symm
    have hrb0 : ∀ idx < C.gates.length, ∀ i ∈ (C.gates.getD idx ⟨GateOp.or, []⟩).inputs,
        i < L₁.length + 0 + idx := by
      intro idx hidx i hi
      have := hrb idx hidx i hi
      omega
    have hw := foldl_remap L₁.length L₂.length σ hσ_lt hσ_ge C.gates 0
      (L₁.map (fun g => g x)) (L₂.map (fun g => g x))
      (by simp) (by simp) hrb0 hinv j (by simpa [Circuit.size] using hj)
    change (C'.wires (L₂.map (fun g => g x))).getD (σ j) false = f x
    rw [← hjf x hx]
    exact hw

private lemma edge_same_color {n c : Nat} {E : Finset (Fin n × Fin n)} {color : Fin n → Fin c}
    (hpart : ∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
      ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z))
    {e : Fin n × Fin n} (he : e ∈ E) : color e.1 = color e.2 := by
  let Z : Finset (Fin n) := Finset.univ.filter (fun i => color i = color e.2)
  have hcl : ∀ e' ∈ E, e'.1 ∈ Z ↔ e'.2 ∈ Z :=
    (hpart Z).mpr (fun i j hij => by simp [Z, hij])
  have hmem : e.2 ∈ Z := by simp [Z]
  exact (Finset.mem_filter.mp ((hcl e he).mpr hmem)).2

private lemma collapse_card_le {n c : Nat} (color : Fin n → Fin c) (onto : Function.Surjective color)
    (D : Finset (Fin c)) (A : Finset (Finset (Fin n)))
    (htested : ∀ j ∈ D, ∃ x ∈ A,
      Disjoint x (Finset.univ.filter (fun i => color i = j)) ∧
      x ∪ Finset.univ.filter (fun i => color i = j) ∈ A) :
    (A.image (fun w => w.filter (fun i => ¬ (color i ∈ D ∧ Finset.univ.filter (fun k => color k = color i) ⊆ w)))).card + D.card ≤ A.card := by
  induction D using Finset.induction_on generalizing A with
  | empty =>
    have hEq : A.image (fun w => w.filter (fun i => ¬ (color i ∈ (∅ : Finset (Fin c)) ∧
        Finset.univ.filter (fun k => color k = color i) ⊆ w))) = A := by
      ext w
      simp only [Finset.mem_image, Finset.notMem_empty, false_and, not_false_eq_true,
                 Finset.filter_true, exists_eq_right]
    rw [hEq, Finset.card_empty, add_zero]
  | @insert j D hj ih =>
    let B : Fin c → Finset (Fin n) := fun q => Finset.univ.filter (fun i => color i = q)
    let dropJ : Finset (Fin n) → Finset (Fin n) := fun w => if B j ⊆ w then w \ B j else w
    obtain ⟨x₀, hx₀, hdisj₀, hy₀⟩ := htested j (Finset.mem_insert_self j D)
    have hBj_ne : (B j).Nonempty := by
      obtain ⟨i, hi⟩ := onto j
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    have hnot_sub : ¬ (B j ⊆ x₀) := by
      intro hsub
      obtain ⟨i, hi⟩ := hBj_ne
      exact Finset.disjoint_left.mp hdisj₀ (hsub hi) hi
    have hsub_y : B j ⊆ x₀ ∪ B j := Finset.subset_union_right
    have hdrop_x : dropJ x₀ = x₀ := if_neg hnot_sub
    have hdrop_y : dropJ (x₀ ∪ B j) = x₀ := by
      rw [show dropJ (x₀ ∪ B j) = (x₀ ∪ B j) \ B j from if_pos hsub_y]
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hi | hi, hni⟩
        · exact hi
        · exact (hni hi).elim
      · intro hi
        exact ⟨Or.inl hi, fun hbi => Finset.disjoint_left.mp hdisj₀ hi hbi⟩
    have hne_xy : x₀ ≠ x₀ ∪ B j := by
      intro heq
      obtain ⟨i, hi⟩ := hBj_ne
      have : i ∈ x₀ := heq ▸ Finset.mem_union_right _ hi
      exact Finset.disjoint_left.mp hdisj₀ this hi
    have hstrict : (A.image dropJ).card < A.card := by
      apply lt_of_le_of_ne Finset.card_image_le
      intro heq
      have hinj := Finset.card_image_iff.mp heq
      exact hne_xy (hinj hx₀ hy₀ (hdrop_x.trans hdrop_y.symm))
    have htested' : ∀ q ∈ D, ∃ x ∈ A.image dropJ, Disjoint x (B q) ∧ x ∪ B q ∈ A.image dropJ := by
      intro q hq
      have hqj : q ≠ j := fun h => hj (h ▸ hq)
      obtain ⟨x, hx, hdx, hux⟩ := htested q (Finset.mem_insert_of_mem hq)
      have hdisj_Bq_Bj : Disjoint (B q) (B j) := by
        rw [Finset.disjoint_left]
        intro i hiq hij
        exact hqj ((Finset.mem_filter.mp hiq).2.symm.trans (Finset.mem_filter.mp hij).2)
      refine ⟨dropJ x, Finset.mem_image_of_mem _ hx, ?_, ?_⟩
      · apply Finset.disjoint_of_subset_left _ hdx
        intro i hi
        by_cases hsub : B j ⊆ x
        · simp only [dropJ, if_pos hsub, Finset.mem_sdiff] at hi; exact hi.1
        · simp only [dropJ, if_neg hsub] at hi; exact hi
      · have hsub_iff : B j ⊆ x ∪ B q ↔ B j ⊆ x := by
          constructor
          · intro h i hi
            rcases Finset.mem_union.mp (h hi) with hx' | hq'
            · exact hx'
            · exact (Finset.disjoint_left.mp hdisj_Bq_Bj hq' hi).elim
          · intro h; exact Finset.Subset.trans h Finset.subset_union_left
        have hdrop_union : dropJ (x ∪ B q) = dropJ x ∪ B q := by
          by_cases hsub : B j ⊆ x
          · have hsub2 : B j ⊆ x ∪ B q := hsub_iff.mpr hsub
            simp only [dropJ, if_pos hsub, if_pos hsub2]
            ext i
            simp only [Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨h1 | h2, hni⟩
              · exact Or.inl ⟨h1, hni⟩
              · exact Or.inr h2
            · rintro (⟨h1, hni⟩ | h2)
              · exact ⟨Or.inl h1, hni⟩
              · exact ⟨Or.inr h2, fun hbi => Finset.disjoint_left.mp hdisj_Bq_Bj h2 hbi⟩
          · have hsub2 : ¬ (B j ⊆ x ∪ B q) := fun h => hsub (hsub_iff.mp h)
            simp only [dropJ, if_neg hsub, if_neg hsub2]
        rw [← hdrop_union]
        exact Finset.mem_image_of_mem _ hux
    have hih := ih (A.image dropJ) htested'
    have hcomp : A.image (fun w => w.filter (fun i => ¬ (color i ∈ insert j D ∧ B (color i) ⊆ w))) =
        (A.image dropJ).image (fun w => w.filter (fun i => ¬ (color i ∈ D ∧ B (color i) ⊆ w))) := by
      rw [Finset.image_image]
      apply Finset.image_congr
      intro w _
      ext i
      simp only [Finset.mem_filter, Finset.mem_insert]
      by_cases hci : color i = j
      · have hniD : color i ∉ D := hci ▸ hj
        by_cases hsub : B j ⊆ w
        · have hiB : i ∈ B j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩
          simp [dropJ, hsub, hci, hniD, hiB]
        · simp [dropJ, hsub, hci, hniD]
      · have hsub_eq : B (color i) ⊆ dropJ w ↔ B (color i) ⊆ w := by
          by_cases hsub : B j ⊆ w
          · simp only [dropJ, if_pos hsub]
            constructor
            · intro h k hk; exact (Finset.mem_sdiff.mp (h hk)).1
            · intro h k hk
              refine Finset.mem_sdiff.mpr ⟨h hk, fun hkj => hci ?_⟩
              exact (Finset.mem_filter.mp hk).2.symm.trans (Finset.mem_filter.mp hkj).2
          · simp only [dropJ, if_neg hsub]
        have hi_drop : i ∈ dropJ w ↔ i ∈ w := by
          by_cases hsub : B j ⊆ w
          · simp only [dropJ, if_pos hsub, Finset.mem_sdiff]
            exact ⟨fun h => h.1, fun h => ⟨h, fun hij => hci (Finset.mem_filter.mp hij).2⟩⟩
          · simp only [dropJ, if_neg hsub]
        simp [hci, hsub_eq, hi_drop]
    change (A.image (fun w => w.filter (fun i => ¬ (color i ∈ insert j D ∧ B (color i) ⊆ w)))).card + (insert j D).card ≤ A.card
    change ((A.image dropJ).image (fun w => w.filter (fun i => ¬ (color i ∈ D ∧ B (color i) ⊆ w)))).card + D.card ≤ (A.image dropJ).card at hih
    rw [hcomp, Finset.card_insert_of_notMem hj]
    omega

private lemma card_union_image_eq_add {α β γ : Type} [DecidableEq γ]
    {s : Finset α} {t : Finset β} {f : α → γ} {g : β → γ}
    (h : (s.image f ∪ t.image g).card = s.card + t.card) :
    Set.InjOn f s ∧ Set.InjOn g t ∧ Disjoint (s.image f) (t.image g) := by
  have h1 : (s.image f ∪ t.image g).card ≤ (s.image f).card + (t.image g).card :=
    Finset.card_union_le _ _
  have h2 : (s.image f).card ≤ s.card := Finset.card_image_le
  have h3 : (t.image g).card ≤ t.card := Finset.card_image_le
  have hsf : (s.image f).card = s.card := by omega
  have htg : (t.image g).card = t.card := by omega
  have hiu := Finset.card_union_add_card_inter (s.image f) (t.image g)
  have hinter : (s.image f ∩ t.image g).card = 0 := by omega
  exact ⟨Finset.card_image_iff.mp hsf, Finset.card_image_iff.mp htg,
         Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter)⟩

private lemma target_count_eq {n : Nat} (E : Finset (Fin n × Fin n))
    (hsorted : ∀ e ∈ E, e.1 < e.2) :
    (PEqualNP.GraphInversionSeeds.target E \ PEqualNP.GraphInversionSeeds.raw E).card =
      n + 3 * E.card := by
  have h := (PEqualNP.GraphInversionSeeds.criterion n E hsorted ∅).1
  simp only [Finset.image_empty, Finset.union_empty, Finset.card_empty, Nat.sub_zero] at h
  dsimp only [PEqualNP.GraphInversionSeeds.target, PEqualNP.GraphInversionSeeds.raw,
              PEqualNP.GraphInversionSeeds.pos, PEqualNP.GraphInversionSeeds.neg,
              PEqualNP.GraphInversionSeeds.eqBit, PEqualNP.GraphInversionSeeds.xorBit,
              PEqualNP.GraphInversionSeeds.zz, PEqualNP.GraphInversionSeeds.oz,
              PEqualNP.GraphInversionSeeds.zo]
  convert! h using 0 <;> congr! <;> apply Subsingleton.elim

private abbrev W (n : Nat) := Finset (Fin n)
private abbrev bitF {n : Nat} (i : Fin n) (x : W n) : Bool := decide (i ∈ x)
private abbrev negF {n : Nat} (i : Fin n) (x : W n) : Bool := !(bitF i x)
private abbrev sameF {n : Nat} (e : Fin n × Fin n) (x : W n) : Bool := bitF e.1 x == bitF e.2 x
private abbrev toVec {n : Nat} (x : W n) : Fin n → Bool := fun i => decide (i ∈ x)
private abbrev compB {n c : Nat} (color : Fin n → Fin c) (j : Fin c) : W n :=
  Finset.univ.filter (fun i => color i = j)

private noncomputable def rawF {n : Nat} (E : Finset (Fin n × Fin n)) : Finset (W n → Bool) :=
  {fun _ => false, fun _ => true} ∪ Finset.univ.image bitF ∪
  E.image sameF ∪ E.image (fun e x => !(sameF e x))

private noncomputable def needF {n : Nat} (E : Finset (Fin n × Fin n)) : Finset (W n → Bool) :=
  Finset.univ.image negF ∪ E.image (fun e x => negF e.1 x && negF e.2 x) ∪
  E.image (fun e x => bitF e.1 x && negF e.2 x) ∪ E.image (fun e x => negF e.1 x && bitF e.2 x)

private def keepsF {n c : Nat} (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c)
    (A : Finset (W n)) : Prop :=
  ∀ (S : W n) (p : Nat),
    let L := (rawF E ∪ S.image negF).toList
    (∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧
      C.output < L.length + C.size ∧ C.size ≤ p ∧
      ∀ f ∈ needF E, ∃ j < L.length + C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ j, ∃ i ∈ S, color i = j) ∧ n + 3 * E.card - S.card ≤ p

private lemma bridge_keeps {n c : Nat} {E : Finset (Fin n × Fin n)} {color : Fin n → Fin c}
    (hsorted : ∀ e ∈ E, e.1 < e.2) (honto : Function.Surjective color)
    (hpart : ∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
      ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z))
    (A : Finset (W n)) (m : Nat) (enum : Fin m → W n)
    (hsurj : ∀ w ∈ A, ∃ k : Fin m, enum k = w) (hmem : ∀ k : Fin m, enum k ∈ A) :
    keepsF E color A ↔
      ((∀ j : Fin c, ∃ w ∈ A, Disjoint w (compB color j) ∧ w ∪ compB color j ∈ A) ∧
       (PEqualNP.GraphPriceCalibration.T (fun k => toVec (enum k)) E \
        PEqualNP.GraphPriceCalibration.R (fun k => toVec (enum k)) E).card =
          n + 3 * E.card) := by
  let x : Fin m → Fin n → Bool := fun k => toVec (enum k)
  let proj : ((Fin n → Bool) → Bool) → (Fin m → Bool) := fun f k => f (x k)
  let pull : ((Fin n → Bool) → Bool) → (W n → Bool) := fun f w => f (toVec w)
  let rep : Fin c → Fin n := fun j => (honto j).choose
  have hrep : ∀ j : Fin c, color (rep j) = j := fun j => (honto j).choose_spec
  let K : Finset (Fin n) := Finset.univ.image rep
  have hK_one : ∀ j : Fin c, ∃! i : Fin n, i ∈ K ∧ color i = j := by
    intro j
    refine ⟨rep j, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hrep j⟩, ?_⟩
    rintro i ⟨hiK, hci⟩
    obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp hiK
    have : j' = j := (hrep j').symm.trans hci
    subst this; rfl
  have hraw_eq : rawF E = (PEqualNP.GraphInversionSeeds.raw E).image pull := by
    ext f
    simp only [rawF, PEqualNP.GraphInversionSeeds.raw, Finset.image_union, Finset.image_insert,
               Finset.image_singleton, Finset.image_image, Finset.mem_union, Finset.mem_insert,
               Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_def]
    have h3 : ∀ e : Fin n × Fin n, pull (PEqualNP.GraphInversionSeeds.xorBit e) = (fun w => !(sameF e w)) := by
      intro e; funext w
      simp only [pull, PEqualNP.GraphInversionSeeds.xorBit, toVec, sameF, bitF]
      cases decide (e.1 ∈ w) <;> cases decide (e.2 ∈ w) <;> rfl
    simp_rw [h3]
    rfl
  have hneed_eq : needF E = (PEqualNP.GraphInversionSeeds.target E).image pull := by
    ext f
    simp only [needF, PEqualNP.GraphInversionSeeds.target, Finset.image_union, Finset.image_image]
    rfl
  have hneg_eq : ∀ S : W n, S.image negF = S.image (fun i => pull (PEqualNP.GraphInversionSeeds.neg i)) :=
    fun _ => rfl
  have hfits_iff : ∀ (S : W n) (p : Nat),
      (∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack (rawF E ∪ S.image negF).toList.length C ∧
        C.output < (rawF E ∪ S.image negF).toList.length + C.size ∧ C.size ≤ p ∧
        ∀ f ∈ needF E, ∃ j < (rawF E ∪ S.image negF).toList.length + C.size,
          ∀ w ∈ A, (C.wires ((rawF E ∪ S.image negF).toList.map (fun g => g w))).getD j false = f w) ↔
      (∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack (PEqualNP.GraphPriceCalibration.bank x E S).toList.length C ∧
        C.output < (PEqualNP.GraphPriceCalibration.bank x E S).toList.length + C.size ∧ C.size ≤ p ∧
        ∀ f ∈ PEqualNP.GraphPriceCalibration.T x E, ∃ j < (PEqualNP.GraphPriceCalibration.bank x E S).toList.length + C.size,
          ∀ k : Fin m, (C.wires ((PEqualNP.GraphPriceCalibration.bank x E S).toList.map (fun g => g k))).getD j false = f k) := by
    intro S p
    let L := (rawF E ∪ S.image negF).toList
    let L' := (PEqualNP.GraphPriceCalibration.bank x E S).toList
    let L₁ : List (Fin m → Bool) := L.map (fun g k => g (enum k))
    have hL₁_len : L₁.length = L.length := List.length_map _
    have hL₁_map : ∀ k : Fin m, L₁.map (fun g => g k) = L.map (fun g => g (enum k)) := by
      intro k; simp [L₁, List.map_map]
    have hL₁_to_L' : ∀ i < L₁.length, ∃ i' < L'.length,
        ∀ k ∈ (Set.univ : Set (Fin m)), L₁.getD i (fun _ => false) k = L'.getD i' (fun _ => false) k := by
      intro i hi
      have hiL : i < L.length := hL₁_len ▸ hi
      have hmemL : L[i] ∈ rawF E ∪ S.image negF := Finset.mem_toList.mp (List.getElem_mem hiL)
      have hmem_bank : (fun k => L[i] (enum k)) ∈ PEqualNP.GraphPriceCalibration.bank x E S := by
        rcases Finset.mem_union.mp hmemL with hr | hs
        · rw [hraw_eq] at hr
          obtain ⟨g, hg, hgeq⟩ := Finset.mem_image.mp hr
          refine Finset.mem_union_left _ ?_
          rw [← hgeq]
          exact Finset.mem_image_of_mem _ hg
        · rw [hneg_eq] at hs
          obtain ⟨v, hv, hveq⟩ := Finset.mem_image.mp hs
          refine Finset.mem_union_right _ ?_
          rw [← hveq]
          exact Finset.mem_image_of_mem _ hv
      have hmemL' : (fun k => L[i] (enum k)) ∈ L' := Finset.mem_toList.mpr hmem_bank
      obtain ⟨i', hi', hget'⟩ := List.getElem_of_mem hmemL'
      refine ⟨i', hi', fun k _ => ?_⟩
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi', hget']
      simp [L₁]
    have hL'_to_L₁ : ∀ i < L'.length, ∃ i' < L₁.length,
        ∀ k ∈ (Set.univ : Set (Fin m)), L'.getD i (fun _ => false) k = L₁.getD i' (fun _ => false) k := by
      intro i hi
      have hmemB : L'[i] ∈ PEqualNP.GraphPriceCalibration.bank x E S :=
        Finset.mem_toList.mp (List.getElem_mem hi)
      have hmemL₁ : L'[i] ∈ L₁ := by
        rcases Finset.mem_union.mp hmemB with hr | hs
        · obtain ⟨g, hg, hgeq⟩ := Finset.mem_image.mp hr
          refine List.mem_map.mpr ⟨pull g, Finset.mem_toList.mpr (Finset.mem_union_left _ ?_), ?_⟩
          · rw [hraw_eq]; exact Finset.mem_image_of_mem _ hg
          · exact hgeq
        · obtain ⟨v, hv, hveq⟩ := Finset.mem_image.mp hs
          refine List.mem_map.mpr ⟨negF v, Finset.mem_toList.mpr (Finset.mem_union_right _ ?_), ?_⟩
          · exact Finset.mem_image_of_mem _ hv
          · exact hveq
      obtain ⟨i', hi', hget'⟩ := List.getElem_of_mem hmemL₁
      refine ⟨i', hi', fun k _ => ?_⟩
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi', hget']
    have hstep1 :
        (∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧
          C.output < L.length + C.size ∧ C.size ≤ p ∧
          ∀ f ∈ needF E, ∃ j < L.length + C.size,
            ∀ w ∈ A, (C.wires (L.map (fun g => g w))).getD j false = f w) ↔
        (∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack L₁.length C ∧
          C.output < L₁.length + C.size ∧ C.size ≤ p ∧
          ∀ f ∈ PEqualNP.GraphPriceCalibration.T x E, ∃ j < L₁.length + C.size,
            ∀ k ∈ (Set.univ : Set (Fin m)), (C.wires (L₁.map (fun g => g k))).getD j false = f k) := by
      constructor
      · rintro ⟨C, hm, hr, ho, hs, hall⟩
        refine ⟨C, hm, hL₁_len ▸ hr, hL₁_len ▸ ho, hs, fun f hf => ?_⟩
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
        have hpg : pull g ∈ needF E := by rw [hneed_eq]; exact Finset.mem_image_of_mem _ hg
        obtain ⟨j, hj, hjw⟩ := hall (pull g) hpg
        refine ⟨j, hL₁_len ▸ hj, fun k _ => ?_⟩
        rw [hL₁_map k]
        exact hjw (enum k) (hmem k)
      · rintro ⟨C, hm, hr, ho, hs, hall⟩
        refine ⟨C, hm, hL₁_len.symm ▸ hr, hL₁_len.symm ▸ ho, hs, fun f hf => ?_⟩
        rw [hneed_eq] at hf
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
        obtain ⟨j, hj, hjk⟩ := hall (proj g) (Finset.mem_image_of_mem _ hg)
        refine ⟨j, hL₁_len.symm ▸ hj, fun w hw => ?_⟩
        obtain ⟨k, rfl⟩ := hsurj w hw
        have := hjk k trivial
        rwa [hL₁_map k] at this
    rw [hstep1]
    constructor
    · intro h
      obtain ⟨C', hm, hr, ho, hs, hall⟩ := remap_fits hL₁_to_L' h
      exact ⟨C', hm, hr, ho, hs, fun f hf => by
        obtain ⟨j, hj, hjk⟩ := hall f hf
        exact ⟨j, hj, fun k => hjk k trivial⟩⟩
    · intro h
      refine remap_fits hL'_to_L₁ ?_
      obtain ⟨C', hm, hr, ho, hs, hall⟩ := h
      exact ⟨C', hm, hr, ho, hs, fun f hf => by
        obtain ⟨j, hj, hjk⟩ := hall f hf
        exact ⟨j, hj, fun k _ => hjk k⟩⟩
  have hpure_iff : PEqualNP.GraphPriceCalibration.pure x color ↔
      ∀ j : Fin c, ∃ w ∈ A, Disjoint w (compB color j) ∧ w ∪ compB color j ∈ A := by
    constructor
    · intro hp j
      obtain ⟨a, b, hflip, hfix⟩ := hp j
      refine ⟨enum a, hmem a, ?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro i hia hiB
        have hci : color i = j := (Finset.mem_filter.mp hiB).2
        have hf := (hflip i hci).1
        simp only [x, toVec, decide_eq_false_iff_not] at hf
        exact hf hia
      · have heq : enum a ∪ compB color j = enum b := by
          ext i
          simp only [Finset.mem_union, compB, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hci : color i = j
          · have hb := (hflip i hci).2
            simp only [x, toVec, decide_eq_true_eq] at hb
            simp [hci, hb]
          · have hfx := hfix i hci
            simp only [x, toVec, decide_eq_decide] at hfx
            simp [hci, hfx]
        rw [heq]; exact hmem b
    · intro ht j
      obtain ⟨w, hw, hdisj, hwu⟩ := ht j
      obtain ⟨a, rfl⟩ := hsurj w hw
      obtain ⟨b, hb⟩ := hsurj (enum a ∪ compB color j) hwu
      refine ⟨a, b, ?_, ?_⟩
      · intro i hci
        have hiB : i ∈ compB color j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩
        have hna : i ∉ enum a := fun h => Finset.disjoint_left.mp hdisj h hiB
        have hmb : i ∈ enum b := hb ▸ Finset.mem_union_right _ hiB
        simp [x, toVec, hna, hmb]
      · intro i hci
        have hniB : i ∉ compB color j := fun h => hci (Finset.mem_filter.mp h).2
        have hiff : i ∈ enum b ↔ i ∈ enum a := by
          rw [hb]; simp [hniB]
        simp [x, toVec, hiff]
  constructor
  · intro hkeeps
    have hcrit := PEqualNP.GraphSeedSamples.criterion n c E color honto hpart (needF E) (by
      intro i
      have hneg_inv : (fun w : W n => decide (i ∉ w)) = negF i := by
        funext w; by_cases h : i ∈ w <;> simp [negF, bitF, h]
      dsimp only
      rw [hneg_inv]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))
    have htested : ∀ j : Fin c, ∃ w ∈ A, Disjoint w (compB color j) ∧ w ∪ compB color j ∈ A := by
      apply (hcrit.1 A).mp
      intro S
      let bankGS_fs : Finset (W n → Bool) :=
        ({fun _ : W n => false, fun _ => true} : Finset (W n → Bool)) ∪
        Finset.univ.image (fun i w => decide (i ∈ w)) ∪
        E.image (fun e w => decide (e.1 ∈ w ↔ e.2 ∈ w)) ∪
        E.image (fun e w => !(decide (e.1 ∈ w ↔ e.2 ∈ w))) ∪
        S.image (fun i w => decide (i ∉ w))
      have hfs_eq : bankGS_fs = rawF E ∪ S.image negF := by
        have hs : (fun (e : Fin n × Fin n) (w : W n) => decide (e.1 ∈ w ↔ e.2 ∈ w)) = sameF := by
          funext e w; by_cases h1 : e.1 ∈ w <;> by_cases h2 : e.2 ∈ w <;> simp [sameF, bitF, h1, h2]
        have hi : (fun (i : Fin n) (w : W n) => decide (i ∉ w)) = negF := by
          funext i w; by_cases h1 : i ∈ w <;> simp [negF, bitF, h1]
        ext f
        simp only [bankGS_fs, rawF, hs, hi, Finset.mem_union]
        tauto
      let L := (rawF E ∪ S.image negF).toList
      let Lgs := bankGS_fs.toList
      have hLgs_to_L : ∀ i < Lgs.length, ∃ i' < L.length,
          ∀ w ∈ (A : Set (W n)), Lgs.getD i (fun _ => false) w = L.getD i' (fun _ => false) w := by
        intro i hi
        have hmem' : Lgs[i] ∈ rawF E ∪ S.image negF := hfs_eq ▸ Finset.mem_toList.mp (List.getElem_mem hi)
        obtain ⟨i', hi', hget'⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hmem')
        refine ⟨i', hi', fun w _ => ?_⟩
        rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi', hget']
      have hL_to_Lgs : ∀ i < L.length, ∃ i' < Lgs.length,
          ∀ w ∈ (A : Set (W n)), L.getD i (fun _ => false) w = Lgs.getD i' (fun _ => false) w := by
        intro i hi
        have hmem' : L[i] ∈ bankGS_fs := hfs_eq.symm ▸ Finset.mem_toList.mp (List.getElem_mem hi)
        obtain ⟨i', hi', hget'⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hmem')
        refine ⟨i', hi', fun w _ => ?_⟩
        rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi', hget']
      constructor
      · rintro ⟨D, hm, hr, ho, hall⟩
        have hC := remap_fits (p := D.size) hLgs_to_L ⟨D, hm, hr, ho, le_rfl, hall⟩
        exact ((hkeeps S D.size).mp hC).1
      · intro hcov
        have hC := (hkeeps S (n + 3 * E.card)).mpr ⟨hcov, by omega⟩
        obtain ⟨D, hm, hr, ho, _, hall⟩ := remap_fits hL_to_Lgs hC
        exact ⟨D, hm, hr, ho, hall⟩
    have hpure : PEqualNP.GraphPriceCalibration.pure x color := hpure_iff.mpr htested
    have hcal := PEqualNP.GraphPriceCalibration.criterion n m c E color x hsorted hpart hpure K hK_one
      (fun S => (PEqualNP.GraphPriceCalibration.bank x E S).toList)
      (fun S => by simpa [PEqualNP.GraphPriceCalibration.bank, PEqualNP.GraphPriceCalibration.R,
        PEqualNP.GraphPriceCalibration.N, PEqualNP.GraphInversionSeeds.raw,
        PEqualNP.GraphInversionSeeds.pos, PEqualNP.GraphInversionSeeds.neg,
        PEqualNP.GraphInversionSeeds.eqBit, PEqualNP.GraphInversionSeeds.xorBit,
        PEqualNP.GraphPriceCalibration.proj] using Finset.toList_toFinset (PEqualNP.GraphPriceCalibration.bank x E S))
    have hcal1 : ∀ S p,
        (∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack (PEqualNP.GraphPriceCalibration.bank x E S).toList.length C ∧
          C.output < (PEqualNP.GraphPriceCalibration.bank x E S).toList.length + C.size ∧ C.size ≤ p ∧
          ∀ f ∈ PEqualNP.GraphPriceCalibration.T x E, ∃ j < (PEqualNP.GraphPriceCalibration.bank x E S).toList.length + C.size,
            ∀ k : Fin m, (C.wires ((PEqualNP.GraphPriceCalibration.bank x E S).toList.map (fun g => g k))).getD j false = f k) ↔
        (∀ j, ∃ i ∈ S, color i = j) ∧ PEqualNP.GraphPriceCalibration.price x E S ≤ p := hcal.1
    have hcal2 : ∀ S, PEqualNP.GraphPriceCalibration.price x E S + (PEqualNP.GraphPriceCalibration.N x S).card =
        PEqualNP.GraphPriceCalibration.price x E K + K.card := hcal.2.1
    have hall_fits : ∀ S p,
        (∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack (PEqualNP.GraphPriceCalibration.bank x E S).toList.length C ∧
          C.output < (PEqualNP.GraphPriceCalibration.bank x E S).toList.length + C.size ∧ C.size ≤ p ∧
          ∀ f ∈ PEqualNP.GraphPriceCalibration.T x E, ∃ j < (PEqualNP.GraphPriceCalibration.bank x E S).toList.length + C.size,
            ∀ k : Fin m, (C.wires ((PEqualNP.GraphPriceCalibration.bank x E S).toList.map (fun g => g k))).getD j false = f k) ↔
        (∀ j, ∃ i ∈ S, color i = j) ∧ n + 3 * E.card - S.card ≤ p := by
      intro S p
      rw [← hfits_iff S p]
      exact hkeeps S p
    have hK_cov : ∀ j : Fin c, ∃ i ∈ K, color i = j := fun j =>
      let ⟨i, hi, _⟩ := hK_one j; ⟨i, hi⟩
    have hcost_K_le : PEqualNP.GraphPriceCalibration.price x E K ≤ n + 3 * E.card - K.card :=
      ((hcal1 K (n + 3 * E.card - K.card)).mp ((hall_fits K (n + 3 * E.card - K.card)).mpr ⟨hK_cov, le_rfl⟩)).2
    have hcost_K_ge : n + 3 * E.card - K.card ≤ PEqualNP.GraphPriceCalibration.price x E K :=
      ((hall_fits K (PEqualNP.GraphPriceCalibration.price x E K)).mp ((hcal1 K _).mpr ⟨hK_cov, le_rfl⟩)).2
    have hcost_K : PEqualNP.GraphPriceCalibration.price x E K = n + 3 * E.card - K.card :=
      le_antisymm hcost_K_le hcost_K_ge
    have hsum := hcal2 ∅
    simp only [PEqualNP.GraphPriceCalibration.N, Finset.image_empty, Finset.card_empty, add_zero] at hsum
    have hK_le_n : K.card ≤ n := (Finset.card_le_univ K).trans (by simp)
    have hprice_empty : PEqualNP.GraphPriceCalibration.price x E ∅ =
        (PEqualNP.GraphPriceCalibration.T x E \ PEqualNP.GraphPriceCalibration.R x E).card := by
      simp [PEqualNP.GraphPriceCalibration.price, PEqualNP.GraphPriceCalibration.bank,
            PEqualNP.GraphPriceCalibration.N]
    refine ⟨htested, ?_⟩
    rw [← hprice_empty, hsum, hcost_K]
    omega
  · rintro ⟨htested, hcard⟩
    have hpure : PEqualNP.GraphPriceCalibration.pure x color := hpure_iff.mpr htested
    have hcal := PEqualNP.GraphPriceCalibration.criterion n m c E color x hsorted hpart hpure K hK_one
      (fun S => (PEqualNP.GraphPriceCalibration.bank x E S).toList)
      (fun S => by simpa [PEqualNP.GraphPriceCalibration.bank, PEqualNP.GraphPriceCalibration.R,
        PEqualNP.GraphPriceCalibration.N, PEqualNP.GraphInversionSeeds.raw,
        PEqualNP.GraphInversionSeeds.pos, PEqualNP.GraphInversionSeeds.neg,
        PEqualNP.GraphInversionSeeds.eqBit, PEqualNP.GraphInversionSeeds.xorBit,
        PEqualNP.GraphPriceCalibration.proj] using Finset.toList_toFinset (PEqualNP.GraphPriceCalibration.bank x E S))
    have hcal1 : ∀ S p,
        (∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack (PEqualNP.GraphPriceCalibration.bank x E S).toList.length C ∧
          C.output < (PEqualNP.GraphPriceCalibration.bank x E S).toList.length + C.size ∧ C.size ≤ p ∧
          ∀ f ∈ PEqualNP.GraphPriceCalibration.T x E, ∃ j < (PEqualNP.GraphPriceCalibration.bank x E S).toList.length + C.size,
            ∀ k : Fin m, (C.wires ((PEqualNP.GraphPriceCalibration.bank x E S).toList.map (fun g => g k))).getD j false = f k) ↔
        (∀ j, ∃ i ∈ S, color i = j) ∧ PEqualNP.GraphPriceCalibration.price x E S ≤ p := hcal.1
    have hcal2 : ∀ S, PEqualNP.GraphPriceCalibration.price x E S + (PEqualNP.GraphPriceCalibration.N x S).card =
        PEqualNP.GraphPriceCalibration.price x E K + K.card := hcal.2.1
    have hsum := hcal2 ∅
    simp only [PEqualNP.GraphPriceCalibration.N, Finset.image_empty, Finset.card_empty, add_zero] at hsum
    have hprice_empty : PEqualNP.GraphPriceCalibration.price x E ∅ =
        (PEqualNP.GraphPriceCalibration.T x E \ PEqualNP.GraphPriceCalibration.R x E).card := by
      simp [PEqualNP.GraphPriceCalibration.price, PEqualNP.GraphPriceCalibration.bank,
            PEqualNP.GraphPriceCalibration.N]
    have hK_le_n : K.card ≤ n := (Finset.card_le_univ K).trans (by simp)
    have hcost_K : PEqualNP.GraphPriceCalibration.price x E K = n + 3 * E.card - K.card := by
      rw [hprice_empty, hcard] at hsum; omega
    have hK_cov : ∀ j : Fin c, ∃ i ∈ K, color i = j := fun j =>
      let ⟨i, hi, _⟩ := hK_one j; ⟨i, hi⟩
    have hanchor : ∀ p,
        (∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack (PEqualNP.GraphPriceCalibration.bank x E K).toList.length C ∧
          C.output < (PEqualNP.GraphPriceCalibration.bank x E K).toList.length + C.size ∧ C.size ≤ p ∧
          ∀ f ∈ PEqualNP.GraphPriceCalibration.T x E, ∃ j < (PEqualNP.GraphPriceCalibration.bank x E K).toList.length + C.size,
            ∀ k : Fin m, (C.wires ((PEqualNP.GraphPriceCalibration.bank x E K).toList.map (fun g => g k))).getD j false = f k) ↔
        n + 3 * E.card - K.card ≤ p := by
      intro p
      rw [hcal1 K p, hcost_K]
      simp [hK_cov]
    have hall := hcal.2.2.mp hanchor
    intro S p
    dsimp only [keepsF]
    rw [hfits_iff S p]
    exact hall S p

private lemma forward_dir {n c t : Nat} {E : Finset (Fin n × Fin n)} {color : Fin n → Fin c}
    (hsorted : ∀ e ∈ E, e.1 < e.2) (honto : Function.Surjective color)
    (hpart : ∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
      ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z))
    (hc_pos : 0 < c) {A : Finset (W n)} (hkeeps : keepsF E color A) (hAcard : A.card ≤ c + t) :
    ∃ V : Fin n → Finset (Fin t),
      (∀ j : Fin c, ∃ r : Fin t, ∀ i, color i = j → r ∉ V i) ∧
      (∀ j : Fin c,
        let vs := Finset.univ.filter (fun i => color i = j)
        let es := E.filter (fun e => color e.1 = j)
        ((vs.image V) ∪ es.image (fun e => V e.1 ∪ V e.2)).card = vs.card + es.card) ∧
      (let D := E.image (fun e => V e.1 \ V e.2) ∪ E.image (fun e => V e.2 \ V e.1)
       D.card = 2 * E.card ∧ ∀ d ∈ D, d.Nonempty ∧ ∀ e ∈ E,
         let u := (V e.1 \ V e.2) ∪ (V e.2 \ V e.1)
         d ≠ u ∧ d ≠ Finset.univ \ u) := by
  let aL := A.toList
  let enum : Fin aL.length → W n := fun k => aL[k.val]
  have hsurj : ∀ w ∈ A, ∃ k : Fin aL.length, enum k = w := by
    intro w hw
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hw)
    exact ⟨⟨k, hk⟩, hget⟩
  have hmem : ∀ k : Fin aL.length, enum k ∈ A := fun k =>
    Finset.mem_toList.mp (List.getElem_mem k.isLt)
  obtain ⟨htested, hTR_card⟩ := (bridge_keeps hsorted honto hpart A aL.length enum hsurj hmem).mp hkeeps
  let x : Fin aL.length → Fin n → Bool := fun k => toVec (enum k)
  change (PEqualNP.GraphPriceCalibration.T x E \ PEqualNP.GraphPriceCalibration.R x E).card = n + 3 * E.card at hTR_card
  let proj : ((Fin n → Bool) → Bool) → (Fin aL.length → Bool) := fun f k => f (x k)
  let full := PEqualNP.GraphInversionSeeds.target E \ PEqualNP.GraphInversionSeeds.raw E
  have hfull_card : full.card = n + 3 * E.card := target_count_eq E hsorted
  have hsub_TR : PEqualNP.GraphPriceCalibration.T x E \ PEqualNP.GraphPriceCalibration.R x E ⊆
      full.image proj := by
    intro f hf
    obtain ⟨htf, hnr⟩ := Finset.mem_sdiff.mp hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp htf
    refine Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hg, fun hgr => hnr ?_⟩)
    exact Finset.mem_image_of_mem _ hgr
  have himg_eq : (full.image proj).card = full.card := by
    have h1 : (PEqualNP.GraphPriceCalibration.T x E \ PEqualNP.GraphPriceCalibration.R x E).card ≤
        (full.image proj).card := Finset.card_le_card hsub_TR
    have h2 : (full.image proj).card ≤ full.card := Finset.card_image_le
    omega
  have hTR_eq_img : PEqualNP.GraphPriceCalibration.T x E \ PEqualNP.GraphPriceCalibration.R x E =
      full.image proj := Finset.eq_of_subset_of_card_le hsub_TR (by omega)
  have hproj_inj : Set.InjOn proj full := Finset.card_image_iff.mp himg_eq
  have hproj_not_R : ∀ g ∈ full, proj g ∉ PEqualNP.GraphPriceCalibration.R x E := by
    intro g hg
    have hmem' : proj g ∈ PEqualNP.GraphPriceCalibration.T x E \ PEqualNP.GraphPriceCalibration.R x E := by
      rw [hTR_eq_img]; exact Finset.mem_image_of_mem _ hg
    exact (Finset.mem_sdiff.mp hmem').2
  have htarget_le : (PEqualNP.GraphInversionSeeds.target E).card ≤ n + 3 * E.card := by
    unfold PEqualNP.GraphInversionSeeds.target
    have h1 := Finset.card_union_le
      (Finset.univ.image PEqualNP.GraphInversionSeeds.neg ∪ E.image PEqualNP.GraphInversionSeeds.zz ∪
        E.image PEqualNP.GraphInversionSeeds.oz)
      (E.image PEqualNP.GraphInversionSeeds.zo)
    have h2 := Finset.card_union_le
      (Finset.univ.image PEqualNP.GraphInversionSeeds.neg ∪ E.image PEqualNP.GraphInversionSeeds.zz)
      (E.image PEqualNP.GraphInversionSeeds.oz)
    have h3 := Finset.card_union_le
      (Finset.univ.image PEqualNP.GraphInversionSeeds.neg)
      (E.image PEqualNP.GraphInversionSeeds.zz)
    have h4 : (Finset.univ.image (PEqualNP.GraphInversionSeeds.neg (n := n))).card ≤ n :=
      Finset.card_image_le.trans (by simp)
    have h5 : (E.image PEqualNP.GraphInversionSeeds.zz).card ≤ E.card := Finset.card_image_le
    have h6 : (E.image PEqualNP.GraphInversionSeeds.oz).card ≤ E.card := Finset.card_image_le
    have h7 : (E.image PEqualNP.GraphInversionSeeds.zo).card ≤ E.card := Finset.card_image_le
    omega
  have hfull_eq_target : full = PEqualNP.GraphInversionSeeds.target E :=
    Finset.eq_of_subset_of_card_le Finset.sdiff_subset (by omega)
  let coll : W n → W n := fun w => w.filter (fun i => ¬ (compB color (color i) ⊆ w))
  let Q := A.image coll
  have hQ_bound : Q.card + c ≤ A.card := by
    have h := collapse_card_le color honto Finset.univ A (fun j _ => htested j)
    simpa only [Q, coll, compB, Finset.mem_univ, true_and, Finset.card_univ, Fintype.card_fin] using h
  have hQ_le : Q.card ≤ t := by omega
  obtain ⟨w₀, hw₀, _, _⟩ := htested ⟨0, hc_pos⟩
  have hQ_ne : Q.Nonempty := ⟨coll w₀, Finset.mem_image_of_mem _ hw₀⟩
  let qL := Q.toList
  have hqL_len : qL.length = Q.card := Finset.length_toList Q
  let q0 : W n := hQ_ne.choose
  have hq0 : q0 ∈ Q := hQ_ne.choose_spec
  let row : Fin t → W n := fun r => qL.getD r.val q0
  have hrow_surj : ∀ w ∈ Q, ∃ r : Fin t, row r = w := by
    intro w hw
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hw)
    have hidx' : idx < qL.length := hidx
    refine ⟨⟨idx, by omega⟩, ?_⟩
    dsimp only [row]
    rw [List.getD_eq_getElem _ _ hidx']
    exact hget
  let V : Fin n → Finset (Fin t) := fun i => Finset.univ.filter (fun r : Fin t => i ∈ row r)
  have hmemV : ∀ i r, r ∈ V i ↔ i ∈ row r := fun i r => by simp [V]
  refine ⟨V, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨w, hw, hdisj, _⟩ := htested j
    obtain ⟨r, hr⟩ := hrow_surj (coll w) (Finset.mem_image_of_mem _ hw)
    refine ⟨r, fun i hci hiV => ?_⟩
    have hi_row : i ∈ coll w := hr ▸ (hmemV i r).mp hiV
    have hi_w : i ∈ w := (Finset.mem_filter.mp hi_row).1
    exact Finset.disjoint_left.mp hdisj hi_w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩)
  · intro j
    dsimp only
    let vs := Finset.univ.filter (fun i => color i = j)
    let es := E.filter (fun e => color e.1 = j)
    have hlocal_eq : ∀ g₁ g₂ : (Fin n → Bool) → Bool,
        g₁ ∈ PEqualNP.GraphInversionSeeds.target E →
        g₂ ∈ PEqualNP.GraphInversionSeeds.target E →
        (∀ w, compB color j ⊆ w → g₁ (toVec w) = false ∧ g₂ (toVec w) = false) →
        (∀ w, ¬ (compB color j ⊆ w) → g₁ (toVec w) = g₁ (toVec (coll w)) ∧ g₂ (toVec w) = g₂ (toVec (coll w))) →
        (∀ r : Fin t, g₁ (toVec (row r)) = g₂ (toVec (row r))) →
        g₁ = g₂ := by
      intro g₁ g₂ hg₁ hg₂ hhi hlo hrow_eq
      apply hproj_inj (hfull_eq_target ▸ hg₁) (hfull_eq_target ▸ hg₂)
      funext k
      change g₁ (toVec (enum k)) = g₂ (toVec (enum k))
      by_cases hsub : compB color j ⊆ enum k
      · rw [(hhi _ hsub).1, (hhi _ hsub).2]
      · rw [(hlo _ hsub).1, (hlo _ hsub).2]
        obtain ⟨r, hr⟩ := hrow_surj (coll (enum k)) (Finset.mem_image_of_mem _ (hmem k))
        rw [← hr]
        exact hrow_eq r
    have hcoll_agree : ∀ (w : W n) (i : Fin n), color i = j → ¬ (compB color j ⊆ w) →
        (i ∈ coll w ↔ i ∈ w) := by
      intro w i hci hns
      simp only [coll, Finset.mem_filter, hci, hns, not_false_eq_true, and_true]
    have hinj_vs : Set.InjOn V vs := by
      intro i₁ hi₁ i₂ hi₂ heq
      have hc₁ : color i₁ = j := (Finset.mem_filter.mp hi₁).2
      have hc₂ : color i₂ = j := (Finset.mem_filter.mp hi₂).2
      have hfn : PEqualNP.GraphInversionSeeds.neg i₁ = PEqualNP.GraphInversionSeeds.neg i₂ := by
        apply hlocal_eq _ _ (by simp [PEqualNP.GraphInversionSeeds.target])
          (by simp [PEqualNP.GraphInversionSeeds.target])
        · intro w hsub
          have h1 : i₁ ∈ w := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₁⟩)
          have h2 : i₂ ∈ w := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₂⟩)
          simp [PEqualNP.GraphInversionSeeds.neg, toVec, h1, h2]
        · intro w hns
          simp [PEqualNP.GraphInversionSeeds.neg, toVec, hcoll_agree w i₁ hc₁ hns,
                hcoll_agree w i₂ hc₂ hns]
        · intro r
          have hiff : r ∈ V i₁ ↔ r ∈ V i₂ := by rw [heq]
          rw [hmemV, hmemV] at hiff
          simp [PEqualNP.GraphInversionSeeds.neg, toVec, hiff]
      by_contra hne
      have hv := congrFun hfn (fun k => decide (k = i₁))
      simp only [PEqualNP.GraphInversionSeeds.neg, decide_true, Bool.not_true, Bool.false_eq,
                 Bool.not_eq_false', decide_eq_true_eq] at hv
      exact hne hv.symm
    have hinj_es : Set.InjOn (fun e : Fin n × Fin n => V e.1 ∪ V e.2) es := by
      intro e₁ he₁ e₂ he₂ heq
      have he₁E : e₁ ∈ E := (Finset.mem_filter.mp he₁).1
      have he₂E : e₂ ∈ E := (Finset.mem_filter.mp he₂).1
      have hc₁1 : color e₁.1 = j := (Finset.mem_filter.mp he₁).2
      have hc₁2 : color e₁.2 = j := (edge_same_color hpart he₁E).symm.trans hc₁1
      have hc₂1 : color e₂.1 = j := (Finset.mem_filter.mp he₂).2
      have hc₂2 : color e₂.2 = j := (edge_same_color hpart he₂E).symm.trans hc₂1
      have hfn : PEqualNP.GraphInversionSeeds.zz e₁ = PEqualNP.GraphInversionSeeds.zz e₂ := by
        apply hlocal_eq _ _
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ he₁E))))
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ he₂E))))
        · intro w hsub
          have h11 : e₁.1 ∈ w := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₁1⟩)
          have h21 : e₂.1 ∈ w := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₂1⟩)
          simp [PEqualNP.GraphInversionSeeds.zz, toVec, h11, h21]
        · intro w hns
          simp [PEqualNP.GraphInversionSeeds.zz, toVec,
                hcoll_agree w e₁.1 hc₁1 hns, hcoll_agree w e₁.2 hc₁2 hns,
                hcoll_agree w e₂.1 hc₂1 hns, hcoll_agree w e₂.2 hc₂2 hns]
        · intro r
          dsimp only at heq
          have hiff : r ∈ V e₁.1 ∪ V e₁.2 ↔ r ∈ V e₂.1 ∪ V e₂.2 := by rw [heq]
          simp only [Finset.mem_union, hmemV] at hiff
          by_cases h1 : e₁.1 ∈ row r ∨ e₁.2 ∈ row r
          · have h2 := hiff.mp h1
            rcases h1 with ha | ha <;> rcases h2 with hb | hb <;>
              simp [PEqualNP.GraphInversionSeeds.zz, toVec, ha, hb]
          · have h2 : ¬ (e₂.1 ∈ row r ∨ e₂.2 ∈ row r) := fun h => h1 (hiff.mpr h)
            push Not at h1 h2
            simp [PEqualNP.GraphInversionSeeds.zz, toVec, h1.1, h1.2, h2.1, h2.2]
      have hlt₁ := hsorted e₁ he₁E
      have hlt₂ := hsorted e₂ he₂E
      have hpair : ∀ k : Fin n, (k = e₁.1 ∨ k = e₁.2) ↔ (k = e₂.1 ∨ k = e₂.2) := by
        intro k
        have hv := congrFun hfn (fun z => decide (z = k))
        simp only [PEqualNP.GraphInversionSeeds.zz] at hv
        have hbool : ∀ a b : Fin n, (!(decide (a = k)) && !(decide (b = k))) = false ↔ (k = a ∨ k = b) := by
          intro a b
          by_cases ha : a = k
          · subst ha; simp
          · by_cases hb : b = k
            · subst hb; simp
            · simp [ha, hb, Ne.symm ha, Ne.symm hb]
        rw [← hbool e₁.1 e₁.2, ← hbool e₂.1 e₂.2, hv]
      have h1mem := (hpair e₁.1).mp (Or.inl rfl)
      have h2mem := (hpair e₁.2).mp (Or.inr rfl)
      rcases e₁ with ⟨a₁, b₁⟩; rcases e₂ with ⟨a₂, b₂⟩
      simp only at hlt₁ hlt₂ h1mem h2mem
      rcases h1mem with rfl | rfl <;> rcases h2mem with rfl | rfl
      · exact (lt_irrefl _ hlt₁).elim
      · rfl
      · exact (lt_asymm hlt₁ hlt₂).elim
      · exact (lt_irrefl _ hlt₁).elim
    have hdisj_ve : Disjoint (vs.image V) (es.image (fun e => V e.1 ∪ V e.2)) := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs1
      obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hs2
      have heE : e ∈ E := (Finset.mem_filter.mp he).1
      have hci : color i = j := (Finset.mem_filter.mp hi).2
      have hc1 : color e.1 = j := (Finset.mem_filter.mp he).2
      have hc2 : color e.2 = j := (edge_same_color hpart heE).symm.trans hc1
      have hfn : PEqualNP.GraphInversionSeeds.neg i = PEqualNP.GraphInversionSeeds.zz e := by
        apply hlocal_eq _ _ (by simp [PEqualNP.GraphInversionSeeds.target])
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ heE))))
        · intro w hsub
          have h1 : i ∈ w := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩)
          have h2 : e.1 ∈ w := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1⟩)
          simp [PEqualNP.GraphInversionSeeds.neg, PEqualNP.GraphInversionSeeds.zz, toVec, h1, h2]
        · intro w hns
          simp [PEqualNP.GraphInversionSeeds.neg, PEqualNP.GraphInversionSeeds.zz, toVec,
                hcoll_agree w i hci hns, hcoll_agree w e.1 hc1 hns, hcoll_agree w e.2 hc2 hns]
        · intro r
          have hiff : r ∈ V i ↔ r ∈ V e.1 ∪ V e.2 := by rw [heq]
          simp only [Finset.mem_union, hmemV] at hiff
          by_cases h1 : i ∈ row r
          · rcases hiff.mp h1 with h2 | h2 <;>
              simp [PEqualNP.GraphInversionSeeds.neg, PEqualNP.GraphInversionSeeds.zz, toVec, h1, h2]
          · have h2 : ¬ (e.1 ∈ row r ∨ e.2 ∈ row r) := fun h => h1 (hiff.mpr h)
            push Not at h2
            simp [PEqualNP.GraphInversionSeeds.neg, PEqualNP.GraphInversionSeeds.zz, toVec, h1, h2.1, h2.2]
      have hlt := hsorted e heE
      have h1 := congrFun hfn (fun z => decide (z = e.1))
      have h2 := congrFun hfn (fun z => decide (z = e.2))
      simp only [PEqualNP.GraphInversionSeeds.neg, PEqualNP.GraphInversionSeeds.zz] at h1 h2
      by_cases hi1 : i = e.1
      · subst hi1; have hne : e.1 ≠ e.2 := ne_of_lt hlt; simp [hne] at h2
      · simp [hi1] at h1
    rw [Finset.card_union_of_disjoint hdisj_ve,
        Finset.card_image_of_injOn hinj_vs, Finset.card_image_of_injOn hinj_es]
  · dsimp only
    have hcoll_edge : ∀ (w : W n) (e : Fin n × Fin n), e ∈ E →
        (PEqualNP.GraphInversionSeeds.oz e (toVec (coll w)) = PEqualNP.GraphInversionSeeds.oz e (toVec w)) ∧
        (PEqualNP.GraphInversionSeeds.zo e (toVec (coll w)) = PEqualNP.GraphInversionSeeds.zo e (toVec w)) ∧
        (PEqualNP.GraphInversionSeeds.eqBit e (toVec (coll w)) = PEqualNP.GraphInversionSeeds.eqBit e (toVec w)) ∧
        (PEqualNP.GraphInversionSeeds.xorBit e (toVec (coll w)) = PEqualNP.GraphInversionSeeds.xorBit e (toVec w)) := by
      intro w e he
      have hc := edge_same_color hpart he
      by_cases hsub : compB color (color e.1) ⊆ w
      · have h1w : e.1 ∈ w := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        have h2w : e.2 ∈ w := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.symm⟩)
        have h1c : e.1 ∉ coll w := by simp [coll, hsub]
        have h2c : e.2 ∉ coll w := by simp [coll, ← hc, hsub]
        simp [PEqualNP.GraphInversionSeeds.oz, PEqualNP.GraphInversionSeeds.zo,
              PEqualNP.GraphInversionSeeds.eqBit, PEqualNP.GraphInversionSeeds.xorBit,
              toVec, h1w, h2w, h1c, h2c]
      · have h1 : e.1 ∈ coll w ↔ e.1 ∈ w := by simp [coll, hsub]
        have h2 : e.2 ∈ coll w ↔ e.2 ∈ w := by simp [coll, ← hc, hsub]
        simp [PEqualNP.GraphInversionSeeds.oz, PEqualNP.GraphInversionSeeds.zo,
              PEqualNP.GraphInversionSeeds.eqBit, PEqualNP.GraphInversionSeeds.xorBit,
              toVec, h1, h2]
    have hinv_proj : ∀ (g₁ g₂ : (Fin n → Bool) → Bool),
        (∀ w, g₁ (toVec (coll w)) = g₁ (toVec w)) →
        (∀ w, g₂ (toVec (coll w)) = g₂ (toVec w)) →
        (∀ r : Fin t, g₁ (toVec (row r)) = g₂ (toVec (row r))) →
        proj g₁ = proj g₂ := by
      intro g₁ g₂ hi₁ hi₂ hreq
      funext k
      change g₁ (toVec (enum k)) = g₂ (toVec (enum k))
      rw [← hi₁ (enum k), ← hi₂ (enum k)]
      obtain ⟨r, hr⟩ := hrow_surj (coll (enum k)) (Finset.mem_image_of_mem _ (hmem k))
      rw [← hr]
      exact hreq r
    have hinj_oz : Set.InjOn (fun e : Fin n × Fin n => V e.1 \ V e.2) E := by
      intro e₁ he₁ e₂ he₂ heq
      have hpeq : proj (PEqualNP.GraphInversionSeeds.oz e₁) = proj (PEqualNP.GraphInversionSeeds.oz e₂) := by
        apply hinv_proj _ _ (fun w => (hcoll_edge w e₁ he₁).1) (fun w => (hcoll_edge w e₂ he₂).1)
        intro r
        dsimp only at heq
        have hiff : r ∈ V e₁.1 \ V e₁.2 ↔ r ∈ V e₂.1 \ V e₂.2 := by rw [heq]
        simp only [Finset.mem_sdiff, hmemV] at hiff
        apply Bool.eq_iff_iff.mpr
        simpa only [PEqualNP.GraphInversionSeeds.oz, toVec, Bool.and_eq_true, Bool.not_eq_true',
                    decide_eq_true_eq, decide_eq_false_iff_not] using hiff
      have hfn : PEqualNP.GraphInversionSeeds.oz e₁ = PEqualNP.GraphInversionSeeds.oz e₂ :=
        hproj_inj
          (hfull_eq_target ▸ Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ he₁)))
          (hfull_eq_target ▸ Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ he₂)))
          hpeq
      have hv1 := congrFun hfn (fun z => decide (z = e₁.1))
      have hlt1 := hsorted e₁ he₁
      have hne1 : e₁.2 ≠ e₁.1 := ne_of_gt hlt1
      simp only [PEqualNP.GraphInversionSeeds.oz, decide_true, hne1, decide_false,
                 Bool.not_false, Bool.and_true] at hv1
      have he1 : e₂.1 = e₁.1 := by by_contra h; simp [h] at hv1
      have hv2 := congrFun hfn (fun z => decide (z ≠ e₁.2))
      have hne1' : e₁.1 ≠ e₁.2 := ne_of_lt hlt1
      simp only [PEqualNP.GraphInversionSeeds.oz, hne1', ne_eq, not_false_eq_true, decide_true,
                 not_true_eq_false, decide_false, Bool.not_false, Bool.and_true] at hv2
      have he2 : e₂.2 = e₁.2 := by by_contra h; simp [h] at hv2
      exact Prod.ext he1.symm he2.symm
    have hinj_zo : Set.InjOn (fun e : Fin n × Fin n => V e.2 \ V e.1) E := by
      intro e₁ he₁ e₂ he₂ heq
      have hpeq : proj (PEqualNP.GraphInversionSeeds.zo e₁) = proj (PEqualNP.GraphInversionSeeds.zo e₂) := by
        apply hinv_proj _ _ (fun w => (hcoll_edge w e₁ he₁).2.1) (fun w => (hcoll_edge w e₂ he₂).2.1)
        intro r
        dsimp only at heq
        have hiff : r ∈ V e₁.2 \ V e₁.1 ↔ r ∈ V e₂.2 \ V e₂.1 := by rw [heq]
        simp only [Finset.mem_sdiff, hmemV] at hiff
        apply Bool.eq_iff_iff.mpr
        simpa only [PEqualNP.GraphInversionSeeds.zo, toVec, Bool.and_eq_true, Bool.not_eq_true',
                    decide_eq_true_eq, decide_eq_false_iff_not, and_comm] using hiff
      have hfn : PEqualNP.GraphInversionSeeds.zo e₁ = PEqualNP.GraphInversionSeeds.zo e₂ :=
        hproj_inj
          (hfull_eq_target ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ he₁))
          (hfull_eq_target ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ he₂))
          hpeq
      have hlt1 := hsorted e₁ he₁
      have hv1 := congrFun hfn (fun z => decide (z = e₁.2))
      have hne1 : e₁.1 ≠ e₁.2 := ne_of_lt hlt1
      simp only [PEqualNP.GraphInversionSeeds.zo, hne1, decide_false, Bool.not_false,
                 decide_true, Bool.and_true] at hv1
      have he2 : e₂.2 = e₁.2 := by by_contra h; simp [h] at hv1
      have hv2 := congrFun hfn (fun z => decide (z ≠ e₁.1))
      have hne1' : e₁.2 ≠ e₁.1 := ne_of_gt hlt1
      simp only [PEqualNP.GraphInversionSeeds.zo, ne_eq, not_true_eq_false, decide_false,
                 Bool.not_false, hne1', not_false_eq_true, decide_true, Bool.and_true] at hv2
      have he1 : e₂.1 = e₁.1 := by by_contra h; simp [h] at hv2
      exact Prod.ext he1.symm he2.symm
    have hdisj_oz_zo : Disjoint (E.image (fun e => V e.1 \ V e.2))
        (E.image (fun e => V e.2 \ V e.1)) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hd1
      obtain ⟨e₂, he₂, heq⟩ := Finset.mem_image.mp hd2
      have hpeq : proj (PEqualNP.GraphInversionSeeds.oz e₁) = proj (PEqualNP.GraphInversionSeeds.zo e₂) := by
        apply hinv_proj _ _ (fun w => (hcoll_edge w e₁ he₁).1) (fun w => (hcoll_edge w e₂ he₂).2.1)
        intro r
        have hiff : r ∈ V e₁.1 \ V e₁.2 ↔ r ∈ V e₂.2 \ V e₂.1 := by rw [heq]
        simp only [Finset.mem_sdiff, hmemV] at hiff
        apply Bool.eq_iff_iff.mpr
        simpa only [PEqualNP.GraphInversionSeeds.oz, PEqualNP.GraphInversionSeeds.zo, toVec,
                    Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
                    and_comm] using hiff
      have hfn : PEqualNP.GraphInversionSeeds.oz e₁ = PEqualNP.GraphInversionSeeds.zo e₂ :=
        hproj_inj
          (hfull_eq_target ▸ Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ he₁)))
          (hfull_eq_target ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ he₂))
          hpeq
      have hlt1 := hsorted e₁ he₁
      have hlt2 := hsorted e₂ he₂
      have hv1 := congrFun hfn (fun z => decide (z = e₁.1))
      have hne1 : e₁.2 ≠ e₁.1 := ne_of_gt hlt1
      simp only [PEqualNP.GraphInversionSeeds.oz, PEqualNP.GraphInversionSeeds.zo,
                 decide_true, hne1, decide_false, Bool.not_false, Bool.and_true] at hv1
      have h22 : e₂.2 = e₁.1 := by by_contra h; simp [h] at hv1
      have hv2 := congrFun hfn (fun z => decide (z ≠ e₁.2))
      have hne1' : e₁.1 ≠ e₁.2 := ne_of_lt hlt1
      simp only [PEqualNP.GraphInversionSeeds.oz, PEqualNP.GraphInversionSeeds.zo,
                 hne1', ne_eq, not_false_eq_true, decide_true, not_true_eq_false,
                 decide_false, Bool.not_false, Bool.and_true] at hv2
      have h21 : e₂.1 = e₁.2 := by by_contra h; simp [h] at hv2
      rw [h21, h22] at hlt2
      exact lt_asymm hlt1 hlt2
    constructor
    · rw [Finset.card_union_of_disjoint hdisj_oz_zo,
          Finset.card_image_of_injOn hinj_oz, Finset.card_image_of_injOn hinj_zo]
      omega
    · intro d hd
      have hdir : ∃ g ∈ full, (∀ w, g (toVec (coll w)) = g (toVec w)) ∧
          (∀ r : Fin t, g (toVec (row r)) = true ↔ r ∈ d) := by
        rcases Finset.mem_union.mp hd with hd1 | hd2
        · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp hd1
          refine ⟨PEqualNP.GraphInversionSeeds.oz e₀,
            hfull_eq_target ▸ Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ he₀)),
            fun w => (hcoll_edge w e₀ he₀).1, fun r => ?_⟩
          simp [PEqualNP.GraphInversionSeeds.oz, toVec, Finset.mem_sdiff, hmemV]
        · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp hd2
          refine ⟨PEqualNP.GraphInversionSeeds.zo e₀,
            hfull_eq_target ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ he₀),
            fun w => (hcoll_edge w e₀ he₀).2.1, fun r => ?_⟩
          simp [PEqualNP.GraphInversionSeeds.zo, toVec, Finset.mem_sdiff, hmemV, and_comm]
      obtain ⟨g, hg, hginv, hgsupp⟩ := hdir
      constructor
      · by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hpeq : proj g = proj (fun _ => false) := by
          apply hinv_proj g (fun _ => false) hginv (fun _ => rfl)
          intro r
          have hnr : r ∉ d := by rw [hemp]; exact Finset.notMem_empty r
          have hfalse : g (toVec (row r)) ≠ true := fun h => hnr ((hgsupp r).mp h)
          cases hgv : g (toVec (row r))
          · rfl
          · exact (hfalse hgv).elim
        apply hproj_not_R g hg
        rw [hpeq]
        exact Finset.mem_image_of_mem _ (by simp [PEqualNP.GraphInversionSeeds.raw])
      · intro e he
        set u := (V e.1 \ V e.2) ∪ (V e.2 \ V e.1)
        constructor
        · intro hdu
          have hpeq : proj g = proj (PEqualNP.GraphInversionSeeds.xorBit e) := by
            apply hinv_proj _ _ hginv (fun w => (hcoll_edge w e he).2.2.2)
            intro r
            have h1 : g (toVec (row r)) = true ↔ r ∈ u := hdu ▸ hgsupp r
            have h2 : PEqualNP.GraphInversionSeeds.xorBit e (toVec (row r)) = true ↔ r ∈ u := by
              simp only [u, Finset.mem_union, Finset.mem_sdiff, hmemV,
                         PEqualNP.GraphInversionSeeds.xorBit, toVec]
              by_cases ha : e.1 ∈ row r <;> by_cases hb : e.2 ∈ row r <;> simp [ha, hb]
            exact Bool.eq_iff_iff.mpr (h1.trans h2.symm)
          apply hproj_not_R g hg
          rw [hpeq]
          exact Finset.mem_image_of_mem _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ he))
        · intro hdu
          have hpeq : proj g = proj (PEqualNP.GraphInversionSeeds.eqBit e) := by
            apply hinv_proj _ _ hginv (fun w => (hcoll_edge w e he).2.2.1)
            intro r
            have h1 : g (toVec (row r)) = true ↔ r ∈ Finset.univ \ u := hdu ▸ hgsupp r
            have h2 : PEqualNP.GraphInversionSeeds.eqBit e (toVec (row r)) = true ↔ r ∈ Finset.univ \ u := by
              simp only [u, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, hmemV,
                         PEqualNP.GraphInversionSeeds.eqBit, toVec]
              by_cases ha : e.1 ∈ row r <;> by_cases hb : e.2 ∈ row r <;> simp [ha, hb]
            exact Bool.eq_iff_iff.mpr (h1.trans h2.symm)
          apply hproj_not_R g hg
          rw [hpeq]
          exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ he)))

set_option maxHeartbeats 800000 in
private lemma backward_dir {n c t : Nat} {E : Finset (Fin n × Fin n)} {color : Fin n → Fin c}
    (hsorted : ∀ e ∈ E, e.1 < e.2) (honto : Function.Surjective color)
    (hpart : ∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
      ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z))
    {V : Fin n → Finset (Fin t)}
    (hcond1 : ∀ j : Fin c, ∃ r : Fin t, ∀ i, color i = j → r ∉ V i)
    (hcond2 : ∀ j : Fin c,
      let vs := Finset.univ.filter (fun i => color i = j)
      let es := E.filter (fun e => color e.1 = j)
      ((vs.image V) ∪ es.image (fun e => V e.1 ∪ V e.2)).card = vs.card + es.card)
    (hDcard : (E.image (fun e => V e.1 \ V e.2) ∪ E.image (fun e => V e.2 \ V e.1)).card = 2 * E.card)
    (hDprop : ∀ d ∈ E.image (fun e => V e.1 \ V e.2) ∪ E.image (fun e => V e.2 \ V e.1),
      d.Nonempty ∧ ∀ e ∈ E,
        let u := (V e.1 \ V e.2) ∪ (V e.2 \ V e.1)
        d ≠ u ∧ d ≠ Finset.univ \ u) :
    ∃ A : Finset (W n), keepsF E color A ∧ A.card ≤ c + t := by
  let base : Fin t → W n := fun r => Finset.univ.filter (fun i : Fin n => r ∈ V i)
  have hmemBase : ∀ i r, i ∈ base r ↔ r ∈ V i := fun i r => by simp [base]
  let rj : Fin c → Fin t := fun j => (hcond1 j).choose
  have hrj : ∀ j : Fin c, ∀ i, color i = j → rj j ∉ V i := fun j => (hcond1 j).choose_spec
  have hdisj_rj : ∀ j : Fin c, Disjoint (base (rj j)) (compB color j) := by
    intro j
    rw [Finset.disjoint_left]
    intro i hib hiB
    exact hrj j i (Finset.mem_filter.mp hiB).2 ((hmemBase i (rj j)).mp hib)
  let hiRow : Fin c → W n := fun j => base (rj j) ∪ compB color j
  let A : Finset (W n) := Finset.univ.image base ∪ Finset.univ.image hiRow
  have hAcard : A.card ≤ c + t := by
    have h1 : A.card ≤ (Finset.univ.image base).card + (Finset.univ.image hiRow).card :=
      Finset.card_union_le (Finset.univ.image base) (Finset.univ.image hiRow)
    have h2 : (Finset.univ.image base).card ≤ t := Finset.card_image_le.trans (by simp)
    have h3 : (Finset.univ.image hiRow).card ≤ c := Finset.card_image_le.trans (by simp)
    omega
  have htested : ∀ j : Fin c, ∃ w ∈ A, Disjoint w (compB color j) ∧ w ∪ compB color j ∈ A := by
    intro j
    refine ⟨base (rj j), Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
            hdisj_rj j, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
  refine ⟨A, ?_, hAcard⟩
  let aL := A.toList
  let enum : Fin aL.length → W n := fun k => aL[k.val]
  have hsurj : ∀ w ∈ A, ∃ k : Fin aL.length, enum k = w := by
    intro w hw
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hw)
    exact ⟨⟨k, hk⟩, hget⟩
  have hmem : ∀ k : Fin aL.length, enum k ∈ A := fun k =>
    Finset.mem_toList.mp (List.getElem_mem k.isLt)
  apply (bridge_keeps hsorted honto hpart A aL.length enum hsurj hmem).mpr
  refine ⟨htested, ?_⟩
  let x : Fin aL.length → Fin n → Bool := fun k => toVec (enum k)
  let proj : ((Fin n → Bool) → Bool) → (Fin aL.length → Bool) := fun f k => f (x k)
  have heq_on_A : ∀ g₁ g₂ : (Fin n → Bool) → Bool,
      proj g₁ = proj g₂ → ∀ w ∈ A, g₁ (toVec w) = g₂ (toVec w) := by
    intro g₁ g₂ heq w hw
    obtain ⟨k, rfl⟩ := hsurj w hw
    exact congrFun heq k
  have hbase_in : ∀ r : Fin t, base r ∈ A := fun r =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))
  have hhi_in : ∀ j : Fin c, hiRow j ∈ A := fun j =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hraw_mono : ∀ g ∈ PEqualNP.GraphInversionSeeds.raw E, ∀ j : Fin c,
      g (toVec (base (rj j))) = true → g (toVec (hiRow j)) = true := by
    intro g hg j htrue
    simp only [PEqualNP.GraphInversionSeeds.raw, Finset.mem_union, Finset.mem_insert,
               Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hg
    rcases hg with ((((rfl | rfl) | ⟨i, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩)
    · exact htrue
    · exact htrue
    · simp only [PEqualNP.GraphInversionSeeds.pos, toVec, decide_eq_true_eq] at htrue ⊢
      exact Finset.mem_union_left _ htrue
    · have hc := edge_same_color hpart he
      by_cases hce : color e.1 = j
      · have h1 : e.1 ∈ hiRow j := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hce⟩)
        have h2 : e.2 ∈ hiRow j := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.symm.trans hce⟩)
        simp [PEqualNP.GraphInversionSeeds.eqBit, toVec, h1, h2]
      · have h1 : e.1 ∈ hiRow j ↔ e.1 ∈ base (rj j) := by simp [hiRow, compB, hce]
        have h2 : e.2 ∈ hiRow j ↔ e.2 ∈ base (rj j) := by simp [hiRow, compB, ← hc, hce]
        simpa [PEqualNP.GraphInversionSeeds.eqBit, toVec, h1, h2] using htrue
    · have hc := edge_same_color hpart he
      by_cases hce : color e.1 = j
      · have h1 : e.1 ∉ base (rj j) := fun h => hrj j e.1 hce ((hmemBase _ _).mp h)
        have h2 : e.2 ∉ base (rj j) := fun h => hrj j e.2 (hc.symm.trans hce) ((hmemBase _ _).mp h)
        simp [PEqualNP.GraphInversionSeeds.xorBit, toVec, h1, h2] at htrue
      · have h1 : e.1 ∈ hiRow j ↔ e.1 ∈ base (rj j) := by simp [hiRow, compB, hce]
        have h2 : e.2 ∈ hiRow j ↔ e.2 ∈ base (rj j) := by simp [hiRow, compB, ← hc, hce]
        simpa [PEqualNP.GraphInversionSeeds.xorBit, toVec, h1, h2] using htrue
  have hneg_fall : ∀ i : Fin n,
      PEqualNP.GraphInversionSeeds.neg i (toVec (base (rj (color i)))) = true ∧
      PEqualNP.GraphInversionSeeds.neg i (toVec (hiRow (color i))) = false := by
    intro i
    have h1 : i ∉ base (rj (color i)) := fun h => hrj (color i) i rfl ((hmemBase _ _).mp h)
    have h2 : i ∈ hiRow (color i) := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    simp [PEqualNP.GraphInversionSeeds.neg, toVec, h1, h2]
  have hneg_inv : ∀ (i : Fin n) (j : Fin c), color i ≠ j →
      PEqualNP.GraphInversionSeeds.neg i (toVec (base (rj j))) =
      PEqualNP.GraphInversionSeeds.neg i (toVec (hiRow j)) := by
    intro i j hne
    have h1 : i ∈ hiRow j ↔ i ∈ base (rj j) := by simp [hiRow, compB, hne]
    simp [PEqualNP.GraphInversionSeeds.neg, toVec, h1]
  have hzz_fall : ∀ e ∈ E,
      PEqualNP.GraphInversionSeeds.zz e (toVec (base (rj (color e.1)))) = true ∧
      PEqualNP.GraphInversionSeeds.zz e (toVec (hiRow (color e.1))) = false := by
    intro e he
    have hc := edge_same_color hpart he
    have h1 : e.1 ∉ base (rj (color e.1)) := fun h => hrj _ _ rfl ((hmemBase _ _).mp h)
    have h2 : e.2 ∉ base (rj (color e.1)) := fun h => hrj _ _ hc.symm ((hmemBase _ _).mp h)
    have h3 : e.1 ∈ hiRow (color e.1) := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    simp [PEqualNP.GraphInversionSeeds.zz, toVec, h1, h2, h3]
  have hzz_inv : ∀ e ∈ E, ∀ j : Fin c, color e.1 ≠ j →
      PEqualNP.GraphInversionSeeds.zz e (toVec (base (rj j))) =
      PEqualNP.GraphInversionSeeds.zz e (toVec (hiRow j)) := by
    intro e he j hne
    have hc := edge_same_color hpart he
    have h1 : e.1 ∈ hiRow j ↔ e.1 ∈ base (rj j) := by simp [hiRow, compB, hne]
    have h2 : e.2 ∈ hiRow j ↔ e.2 ∈ base (rj j) := by simp [hiRow, compB, ← hc, hne]
    simp [PEqualNP.GraphInversionSeeds.zz, toVec, h1, h2]
  have hoz_inv : ∀ e ∈ E, ∀ j : Fin c,
      PEqualNP.GraphInversionSeeds.oz e (toVec (base (rj j))) =
      PEqualNP.GraphInversionSeeds.oz e (toVec (hiRow j)) := by
    intro e he j
    have hc := edge_same_color hpart he
    by_cases hce : color e.1 = j
    · have h1 : e.1 ∉ base (rj j) := fun h => hrj j e.1 hce ((hmemBase _ _).mp h)
      have h2 : e.2 ∈ hiRow j := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.symm.trans hce⟩)
      simp [PEqualNP.GraphInversionSeeds.oz, toVec, h1, h2]
    · have h1 : e.1 ∈ hiRow j ↔ e.1 ∈ base (rj j) := by simp [hiRow, compB, hce]
      have h2 : e.2 ∈ hiRow j ↔ e.2 ∈ base (rj j) := by simp [hiRow, compB, ← hc, hce]
      simp [PEqualNP.GraphInversionSeeds.oz, toVec, h1, h2]
  have hzo_inv : ∀ e ∈ E, ∀ j : Fin c,
      PEqualNP.GraphInversionSeeds.zo e (toVec (base (rj j))) =
      PEqualNP.GraphInversionSeeds.zo e (toVec (hiRow j)) := by
    intro e he j
    have hc := edge_same_color hpart he
    by_cases hce : color e.1 = j
    · have h1 : e.2 ∉ base (rj j) := fun h => hrj j e.2 (hc.symm.trans hce) ((hmemBase _ _).mp h)
      have h2 : e.1 ∈ hiRow j := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hce⟩)
      simp [PEqualNP.GraphInversionSeeds.zo, toVec, h1, h2]
    · have h1 : e.1 ∈ hiRow j ↔ e.1 ∈ base (rj j) := by simp [hiRow, compB, hce]
      have h2 : e.2 ∈ hiRow j ↔ e.2 ∈ base (rj j) := by simp [hiRow, compB, ← hc, hce]
      simp [PEqualNP.GraphInversionSeeds.zo, toVec, h1, h2]
  have hnot_in_R : ∀ f ∈ PEqualNP.GraphInversionSeeds.target E,
      proj f ∉ PEqualNP.GraphPriceCalibration.R x E := by
    intro f hf hmemR
    obtain ⟨g, hg, hgeq⟩ := Finset.mem_image.mp hmemR
    have hagree := heq_on_A g f hgeq
    simp only [PEqualNP.GraphInversionSeeds.target, Finset.mem_union, Finset.mem_image,
               Finset.mem_univ, true_and] at hf
    rcases hf with (((⟨i, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩)
    · have h1 := hraw_mono g hg (color i)
      rw [hagree _ (hbase_in _), hagree _ (hhi_in _)] at h1
      have h2 := hneg_fall i
      rw [h2.1, h2.2] at h1
      exact Bool.noConfusion (h1 rfl)
    · have h1 := hraw_mono g hg (color e.1)
      rw [hagree _ (hbase_in _), hagree _ (hhi_in _)] at h1
      have h2 := hzz_fall e he
      rw [h2.1, h2.2] at h1
      exact Bool.noConfusion (h1 rfl)
    · have hd_mem : V e.1 \ V e.2 ∈ E.image (fun e => V e.1 \ V e.2) ∪ E.image (fun e => V e.2 \ V e.1) :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)
      obtain ⟨hd_ne, hd_nu⟩ := hDprop (V e.1 \ V e.2) hd_mem
      simp only [PEqualNP.GraphInversionSeeds.raw, Finset.mem_union, Finset.mem_insert,
                 Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hg
      rcases hg with ((((rfl | rfl) | ⟨i, rfl⟩) | ⟨e', he', rfl⟩) | ⟨e', he', rfl⟩)
      · obtain ⟨r, hr⟩ := hd_ne
        have h1 := hagree (base r) (hbase_in r)
        simp only [Finset.mem_sdiff] at hr
        simp [PEqualNP.GraphInversionSeeds.oz, toVec, hmemBase, hr.1, hr.2] at h1
      · have h1 := hagree (base (rj (color e.1))) (hbase_in _)
        have h2 : e.1 ∉ base (rj (color e.1)) := fun h => hrj _ _ rfl ((hmemBase _ _).mp h)
        simp [PEqualNP.GraphInversionSeeds.oz, toVec, h2] at h1
      · have ha := hagree (base (rj (color i))) (hbase_in _)
        have hb := hagree (hiRow (color i)) (hhi_in _)
        have hi1 : i ∉ base (rj (color i)) := fun h => hrj _ _ rfl ((hmemBase _ _).mp h)
        have hi2 : i ∈ hiRow (color i) := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        simp only [PEqualNP.GraphInversionSeeds.pos, toVec, hi1, hi2, decide_false, decide_true] at ha hb
        have hinv := hoz_inv e he (color i)
        rw [← ha, ← hb] at hinv
        exact Bool.noConfusion hinv
      · apply (hd_nu e' he').2
        ext r
        have h1 := congrArg (· = true) (hagree (base r) (hbase_in r))
        simp only [PEqualNP.GraphInversionSeeds.eqBit, PEqualNP.GraphInversionSeeds.oz,
                   toVec, hmemBase] at h1
        have hL : (decide (r ∈ V e.1) && !decide (r ∈ V e.2)) = true ↔ r ∈ V e.1 \ V e.2 := by
          simp [Finset.mem_sdiff]
        have hR : (decide (r ∈ V e'.1) == decide (r ∈ V e'.2)) = true ↔
            r ∈ Finset.univ \ ((V e'.1 \ V e'.2) ∪ (V e'.2 \ V e'.1)) := by
          by_cases a2 : r ∈ V e'.1 <;> by_cases b2 : r ∈ V e'.2 <;> simp [a2, b2]
        exact hL.symm.trans ((Iff.of_eq h1.symm).trans hR)
      · apply (hd_nu e' he').1
        ext r
        have h1 := congrArg (· = true) (hagree (base r) (hbase_in r))
        simp only [PEqualNP.GraphInversionSeeds.xorBit, PEqualNP.GraphInversionSeeds.oz,
                   toVec, hmemBase] at h1
        have hL : (decide (r ∈ V e.1) && !decide (r ∈ V e.2)) = true ↔ r ∈ V e.1 \ V e.2 := by
          simp [Finset.mem_sdiff]
        have hR : xor (decide (r ∈ V e'.1)) (decide (r ∈ V e'.2)) = true ↔
            r ∈ (V e'.1 \ V e'.2) ∪ (V e'.2 \ V e'.1) := by
          by_cases a2 : r ∈ V e'.1 <;> by_cases b2 : r ∈ V e'.2 <;> simp [a2, b2]
        exact hL.symm.trans ((Iff.of_eq h1.symm).trans hR)
    · have hd_mem : V e.2 \ V e.1 ∈ E.image (fun e => V e.1 \ V e.2) ∪ E.image (fun e => V e.2 \ V e.1) :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
      obtain ⟨hd_ne, hd_nu⟩ := hDprop (V e.2 \ V e.1) hd_mem
      simp only [PEqualNP.GraphInversionSeeds.raw, Finset.mem_union, Finset.mem_insert,
                 Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hg
      rcases hg with ((((rfl | rfl) | ⟨i, rfl⟩) | ⟨e', he', rfl⟩) | ⟨e', he', rfl⟩)
      · obtain ⟨r, hr⟩ := hd_ne
        have h1 := hagree (base r) (hbase_in r)
        simp only [Finset.mem_sdiff] at hr
        simp [PEqualNP.GraphInversionSeeds.zo, toVec, hmemBase, hr.1, hr.2] at h1
      · have h1 := hagree (base (rj (color e.1))) (hbase_in _)
        have hc := edge_same_color hpart he
        have h2 : e.2 ∉ base (rj (color e.1)) := fun h => hrj _ _ hc.symm ((hmemBase _ _).mp h)
        simp [PEqualNP.GraphInversionSeeds.zo, toVec, h2] at h1
      · have ha := hagree (base (rj (color i))) (hbase_in _)
        have hb := hagree (hiRow (color i)) (hhi_in _)
        have hi1 : i ∉ base (rj (color i)) := fun h => hrj _ _ rfl ((hmemBase _ _).mp h)
        have hi2 : i ∈ hiRow (color i) := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        simp only [PEqualNP.GraphInversionSeeds.pos, toVec, hi1, hi2, decide_false, decide_true] at ha hb
        have hinv := hzo_inv e he (color i)
        rw [← ha, ← hb] at hinv
        exact Bool.noConfusion hinv
      · apply (hd_nu e' he').2
        ext r
        have h1 := congrArg (· = true) (hagree (base r) (hbase_in r))
        simp only [PEqualNP.GraphInversionSeeds.eqBit, PEqualNP.GraphInversionSeeds.zo,
                   toVec, hmemBase] at h1
        have hL : (!decide (r ∈ V e.1) && decide (r ∈ V e.2)) = true ↔ r ∈ V e.2 \ V e.1 := by
          simp [Finset.mem_sdiff, and_comm]
        have hR : (decide (r ∈ V e'.1) == decide (r ∈ V e'.2)) = true ↔
            r ∈ Finset.univ \ ((V e'.1 \ V e'.2) ∪ (V e'.2 \ V e'.1)) := by
          by_cases a2 : r ∈ V e'.1 <;> by_cases b2 : r ∈ V e'.2 <;> simp [a2, b2]
        exact hL.symm.trans ((Iff.of_eq h1.symm).trans hR)
      · apply (hd_nu e' he').1
        ext r
        have h1 := congrArg (· = true) (hagree (base r) (hbase_in r))
        simp only [PEqualNP.GraphInversionSeeds.xorBit, PEqualNP.GraphInversionSeeds.zo,
                   toVec, hmemBase] at h1
        have hL : (!decide (r ∈ V e.1) && decide (r ∈ V e.2)) = true ↔ r ∈ V e.2 \ V e.1 := by
          simp [Finset.mem_sdiff, and_comm]
        have hR : xor (decide (r ∈ V e'.1)) (decide (r ∈ V e'.2)) = true ↔
            r ∈ (V e'.1 \ V e'.2) ∪ (V e'.2 \ V e'.1) := by
          by_cases a2 : r ∈ V e'.1 <;> by_cases b2 : r ∈ V e'.2 <;> simp [a2, b2]
        exact hL.symm.trans ((Iff.of_eq h1.symm).trans hR)
  have hTR_eq_T : PEqualNP.GraphPriceCalibration.T x E \ PEqualNP.GraphPriceCalibration.R x E =
      PEqualNP.GraphPriceCalibration.T x E := by
    ext f
    simp only [Finset.mem_sdiff, and_iff_left_iff_imp]
    intro hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
    exact hnot_in_R g hg
  rw [hTR_eq_T]
  let fallJ : Fin c → Finset (Fin aL.length → Bool) := fun j =>
    (Finset.univ.filter (fun i => color i = j)).image (fun i => proj (PEqualNP.GraphInversionSeeds.neg i)) ∪
    (E.filter (fun e => color e.1 = j)).image (fun e => proj (PEqualNP.GraphInversionSeeds.zz e))
  let dirSet : Finset (Fin aL.length → Bool) :=
    E.image (fun e => proj (PEqualNP.GraphInversionSeeds.oz e)) ∪
    E.image (fun e => proj (PEqualNP.GraphInversionSeeds.zo e))
  have hT_decomp : PEqualNP.GraphPriceCalibration.T x E =
      (Finset.univ.biUnion fallJ) ∪ dirSet := by
    ext f
    simp only [PEqualNP.GraphPriceCalibration.T, PEqualNP.GraphInversionSeeds.target,
               Finset.image_union, Finset.image_image, Finset.mem_union, Finset.mem_biUnion,
               Finset.mem_univ, true_and, fallJ, dirSet, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro (((⟨i, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩)
      · exact Or.inl ⟨color i, Or.inl ⟨i, rfl, rfl⟩⟩
      · exact Or.inl ⟨color e.1, Or.inr ⟨e, ⟨he, rfl⟩, rfl⟩⟩
      · exact Or.inr (Or.inl ⟨e, he, rfl⟩)
      · exact Or.inr (Or.inr ⟨e, he, rfl⟩)
    · rintro (⟨j, ⟨i, _, rfl⟩ | ⟨e, ⟨he, _⟩, rfl⟩⟩ | (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩))
      · exact Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨e, he, rfl⟩))
      · exact Or.inl (Or.inr ⟨e, he, rfl⟩)
      · exact Or.inr ⟨e, he, rfl⟩
  have hfallJ_beh : ∀ j f, f ∈ fallJ j →
      (∃ a b : Fin aL.length, enum a = base (rj j) ∧ enum b = hiRow j ∧ f a = true ∧ f b = false) ∧
      (∀ j' : Fin c, j' ≠ j → ∀ a b : Fin aL.length,
        enum a = base (rj j') → enum b = hiRow j' → f a = f b) := by
    intro j f hf
    obtain ⟨a0, ha0⟩ := hsurj (base (rj j)) (hbase_in (rj j))
    obtain ⟨b0, hb0⟩ := hsurj (hiRow j) (hhi_in j)
    rcases Finset.mem_union.mp hf with h1 | h2
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
      have hci : color i = j := (Finset.mem_filter.mp hi).2
      refine ⟨⟨a0, b0, ha0, hb0, ?_, ?_⟩, fun j' hj' a b ha hb => ?_⟩
      · change PEqualNP.GraphInversionSeeds.neg i (toVec (enum a0)) = true
        rw [ha0, ← hci]; exact (hneg_fall i).1
      · change PEqualNP.GraphInversionSeeds.neg i (toVec (enum b0)) = false
        rw [hb0, ← hci]; exact (hneg_fall i).2
      · change PEqualNP.GraphInversionSeeds.neg i (toVec (enum a)) =
          PEqualNP.GraphInversionSeeds.neg i (toVec (enum b))
        rw [ha, hb]; exact hneg_inv i j' (by rw [hci]; exact hj'.symm)
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h2
      have heE : e ∈ E := (Finset.mem_filter.mp he).1
      have hce : color e.1 = j := (Finset.mem_filter.mp he).2
      refine ⟨⟨a0, b0, ha0, hb0, ?_, ?_⟩, fun j' hj' a b ha hb => ?_⟩
      · change PEqualNP.GraphInversionSeeds.zz e (toVec (enum a0)) = true
        rw [ha0, ← hce]; exact (hzz_fall e heE).1
      · change PEqualNP.GraphInversionSeeds.zz e (toVec (enum b0)) = false
        rw [hb0, ← hce]; exact (hzz_fall e heE).2
      · change PEqualNP.GraphInversionSeeds.zz e (toVec (enum a)) =
          PEqualNP.GraphInversionSeeds.zz e (toVec (enum b))
        rw [ha, hb]; exact hzz_inv e heE j' (by rw [hce]; exact hj'.symm)
  have hdir_inv : ∀ f ∈ dirSet, ∀ j : Fin c, ∀ a b : Fin aL.length,
      enum a = base (rj j) → enum b = hiRow j → f a = f b := by
    intro f hf j a b ha hb
    rcases Finset.mem_union.mp hf with h1 | h2
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h1
      change PEqualNP.GraphInversionSeeds.oz e (toVec (enum a)) =
        PEqualNP.GraphInversionSeeds.oz e (toVec (enum b))
      rw [ha, hb]; exact hoz_inv e he j
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h2
      change PEqualNP.GraphInversionSeeds.zo e (toVec (enum a)) =
        PEqualNP.GraphInversionSeeds.zo e (toVec (enum b))
      rw [ha, hb]; exact hzo_inv e he j
  have hdisj_fall_dir : Disjoint (Finset.univ.biUnion fallJ) dirSet := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    obtain ⟨j, _, hfj⟩ := Finset.mem_biUnion.mp hf1
    obtain ⟨⟨a, b, ha, hb, hfa, hfb⟩, _⟩ := hfallJ_beh j f hfj
    have hinv := hdir_inv f hf2 j a b ha hb
    rw [hfa, hfb] at hinv
    exact Bool.noConfusion hinv
  have hpw_fall : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin c)) : Set (Fin c)) fallJ := by
    intro j₁ _ j₂ _ hne
    change Disjoint (fallJ j₁) (fallJ j₂)
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    obtain ⟨⟨a, b, ha, hb, hfa, hfb⟩, _⟩ := hfallJ_beh j₁ f hf1
    have hinv := (hfallJ_beh j₂ f hf2).2 j₁ hne a b ha hb
    rw [hfa, hfb] at hinv
    exact Bool.noConfusion hinv
  have hcard_fallJ : ∀ j : Fin c,
      (fallJ j).card = (Finset.univ.filter (fun i => color i = j)).card +
        (E.filter (fun e => color e.1 = j)).card := by
    intro j
    have hcj := hcond2 j
    dsimp only at hcj
    obtain ⟨hinj_vs, hinj_es, hdisj_ve⟩ := card_union_image_eq_add hcj
    have h1 : Set.InjOn (fun i => proj (PEqualNP.GraphInversionSeeds.neg i))
        (Finset.univ.filter (fun i => color i = j)) := by
      intro i₁ hi₁ i₂ hi₂ heq
      apply hinj_vs hi₁ hi₂
      ext r
      have hv := congrArg (· = false) (heq_on_A _ _ heq (base r) (hbase_in r))
      simpa only [PEqualNP.GraphInversionSeeds.neg, toVec, hmemBase, Bool.not_eq_false',
                  decide_eq_true_eq] using Iff.of_eq hv
    have h2 : Set.InjOn (fun e => proj (PEqualNP.GraphInversionSeeds.zz e))
        (E.filter (fun e => color e.1 = j)) := by
      intro e₁ he₁ e₂ he₂ heq
      apply hinj_es he₁ he₂
      ext r
      have hv := congrArg (· = false) (heq_on_A _ _ heq (base r) (hbase_in r))
      simpa only [PEqualNP.GraphInversionSeeds.zz, toVec, hmemBase, Bool.and_eq_false_iff,
                  Bool.not_eq_false', decide_eq_true_eq, Finset.mem_union] using Iff.of_eq hv
    have h3 : Disjoint
        ((Finset.univ.filter (fun i => color i = j)).image (fun i => proj (PEqualNP.GraphInversionSeeds.neg i)))
        ((E.filter (fun e => color e.1 = j)).image (fun e => proj (PEqualNP.GraphInversionSeeds.zz e))) := by
      rw [Finset.disjoint_left]
      intro f hf1 hf2
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hf1
      obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hf2
      have hVeq : V i = V e.1 ∪ V e.2 := by
        ext r
        have hv := congrArg (· = false) (heq_on_A _ _ heq (base r) (hbase_in r))
        simpa only [PEqualNP.GraphInversionSeeds.neg, PEqualNP.GraphInversionSeeds.zz, toVec,
                    hmemBase, Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq,
                    Finset.mem_union] using Iff.of_eq hv.symm
      exact Finset.disjoint_left.mp hdisj_ve
        (Finset.mem_image_of_mem _ hi) (hVeq ▸ Finset.mem_image_of_mem _ he)
    rw [Finset.card_union_of_disjoint h3,
        Finset.card_image_of_injOn h1, Finset.card_image_of_injOn h2]
  have hcard_dir : dirSet.card = 2 * E.card := by
    have hD' : (E.image (fun e => V e.1 \ V e.2) ∪ E.image (fun e => V e.2 \ V e.1)).card =
        E.card + E.card := by omega
    obtain ⟨hinj1, hinj2, hdisj12⟩ := card_union_image_eq_add hD'
    have h1 : Set.InjOn (fun e => proj (PEqualNP.GraphInversionSeeds.oz e)) E := by
      intro e₁ he₁ e₂ he₂ heq
      apply hinj1 he₁ he₂
      ext r
      have hv := congrArg (· = true) (heq_on_A _ _ heq (base r) (hbase_in r))
      simpa only [PEqualNP.GraphInversionSeeds.oz, toVec, hmemBase, Bool.and_eq_true,
                  Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
                  Finset.mem_sdiff] using Iff.of_eq hv
    have h2 : Set.InjOn (fun e => proj (PEqualNP.GraphInversionSeeds.zo e)) E := by
      intro e₁ he₁ e₂ he₂ heq
      apply hinj2 he₁ he₂
      ext r
      have hv := congrArg (· = true) (heq_on_A _ _ heq (base r) (hbase_in r))
      simpa only [PEqualNP.GraphInversionSeeds.zo, toVec, hmemBase, Bool.and_eq_true,
                  Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
                  Finset.mem_sdiff, and_comm] using Iff.of_eq hv
    have h3 : Disjoint
        (E.image (fun e => proj (PEqualNP.GraphInversionSeeds.oz e)))
        (E.image (fun e => proj (PEqualNP.GraphInversionSeeds.zo e))) := by
      rw [Finset.disjoint_left]
      intro f hf1 hf2
      obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hf1
      obtain ⟨e₂, he₂, heq⟩ := Finset.mem_image.mp hf2
      have hVeq : V e₁.1 \ V e₁.2 = V e₂.2 \ V e₂.1 := by
        ext r
        have hv := congrArg (· = true) (heq_on_A _ _ heq (base r) (hbase_in r))
        simpa only [PEqualNP.GraphInversionSeeds.oz, PEqualNP.GraphInversionSeeds.zo, toVec,
                    hmemBase, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
                    decide_eq_false_iff_not, Finset.mem_sdiff, and_comm] using Iff.of_eq hv.symm
      exact Finset.disjoint_left.mp hdisj12
        (Finset.mem_image_of_mem _ he₁) (hVeq ▸ Finset.mem_image_of_mem _ he₂)
    rw [Finset.card_union_of_disjoint h3,
        Finset.card_image_of_injOn h1, Finset.card_image_of_injOn h2]
    omega
  rw [hT_decomp, Finset.card_union_of_disjoint hdisj_fall_dir,
      Finset.card_biUnion hpw_fall, hcard_dir]
  have hsum_vs : ∑ j : Fin c, (Finset.univ.filter (fun i : Fin n => color i = j)).card = n := by
    rw [← Finset.card_biUnion]
    · have : (Finset.univ.biUnion fun j : Fin c => Finset.univ.filter (fun i : Fin n => color i = j)) =
          Finset.univ := by ext i; simp
      rw [this, Finset.card_univ, Fintype.card_fin]
    · intro j₁ _ j₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      exact hne ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2)
  have hsum_es : ∑ j : Fin c, (E.filter (fun e => color e.1 = j)).card = E.card := by
    rw [← Finset.card_biUnion]
    · have : (Finset.univ.biUnion fun j : Fin c => E.filter (fun e => color e.1 = j)) = E := by
        ext e; simp
      rw [this]
    · intro j₁ _ j₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he1 he2
      exact hne ((Finset.mem_filter.mp he1).2.symm.trans (Finset.mem_filter.mp he2).2)
  have hsum_fall : ∑ j : Fin c, (fallJ j).card = n + E.card := by
    simp_rw [hcard_fallJ]
    rw [Finset.sum_add_distrib, hsum_vs, hsum_es]
  omega

private lemma main_clean (n c : Nat) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c)
    (hsorted : ∀ e ∈ E, e.1 < e.2) (honto : Function.Surjective color)
    (hpart : ∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
      ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z)) (t : Nat) :
    (∃ A : Finset (W n), keepsF E color A ∧ A.card ≤ c + t) ↔
      ∃ V : Fin n → Finset (Fin t),
        (∀ j : Fin c, ∃ r : Fin t, ∀ i, color i = j → r ∉ V i) ∧
        (∀ j : Fin c,
          let vs := Finset.univ.filter (fun i => color i = j)
          let es := E.filter (fun e => color e.1 = j)
          ((vs.image V) ∪ es.image (fun e => V e.1 ∪ V e.2)).card = vs.card + es.card) ∧
        (let D := E.image (fun e => V e.1 \ V e.2) ∪ E.image (fun e => V e.2 \ V e.1)
         D.card = 2 * E.card ∧ ∀ d ∈ D, d.Nonempty ∧ ∀ e ∈ E,
           let u := (V e.1 \ V e.2) ∪ (V e.2 \ V e.1)
           d ≠ u ∧ d ≠ Finset.univ \ u) := by
  by_cases hc0 : c = 0
  · subst hc0
    have hn0 : n = 0 := by
      by_contra hne
      exact Fin.elim0 (color ⟨0, Nat.pos_of_ne_zero hne⟩)
    subst hn0
    have hE0 : E = ∅ := by ext e; exact Fin.elim0 e.1
    subst hE0
    constructor
    · intro _
      refine ⟨Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, by simp, by simp⟩
    · intro _
      refine ⟨∅, ?_, by simp⟩
      intro S p
      have hS0 : S = ∅ := by ext i; exact Fin.elim0 i
      subst hS0
      constructor
      · intro _; exact ⟨fun j => Fin.elim0 j, by simp⟩
      · intro _
        have hLpos : 0 < (rawF (∅ : Finset (Fin 0 × Fin 0)) ∪ (∅ : W 0).image negF).toList.length := by
          apply List.length_pos_of_mem (a := fun _ : W 0 => false)
          rw [Finset.mem_toList]
          simp [rawF]
        refine ⟨⟨[], 0⟩, fun g hg => by simp at hg, fun j hj => by simp at hj,
                by simp only [Circuit.size, List.length_nil, add_zero]; exact hLpos,
                by simp [Circuit.size], ?_⟩
        intro f hf
        simp only [needF, Finset.image_empty, Finset.union_empty, Finset.mem_image,
                   Finset.mem_univ, true_and] at hf
        obtain ⟨i, _⟩ := hf
        exact Fin.elim0 i
  · have hc_pos : 0 < c := Nat.pos_of_ne_zero hc0
    constructor
    · rintro ⟨A, hkeeps, hAcard⟩
      exact forward_dir hsorted honto hpart hc_pos hkeeps hAcard
    · rintro ⟨V, h1, h2, h3, h4⟩
      exact backward_dir hsorted honto hpart h1 h2 h3 h4

theorem main_proof : ∀ (n c : Nat) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c),
  (∀ e ∈ E, e.1 < e.2) → Function.Surjective color →
  (∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
    ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z)) →
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let same := fun (e : Fin n × Fin n) (x : W) => bit e.1 x == bit e.2 x
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit ∪
    E.image same ∪ E.image (fun e x => !(same e x))
  let need := Finset.univ.image neg ∪ E.image (fun e x => neg e.1 x && neg e.2 x) ∪
    E.image (fun e x => bit e.1 x && neg e.2 x) ∪ E.image (fun e x => neg e.1 x && bit e.2 x)
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ j, ∃ i ∈ S, color i = j) ∧ n+3*E.card-S.card ≤ p
  ∀ t : Nat, (∃ A : Finset W, keeps A ∧ A.card ≤ c+t) ↔
    ∃ V : Fin n → Finset (Fin t),
      (∀ j : Fin c, ∃ r : Fin t, ∀ i, color i = j → r ∉ V i) ∧
      (∀ j : Fin c,
        let vs := Finset.univ.filter (fun i => color i = j)
        let es := E.filter (fun e => color e.1 = j)
        ((vs.image V) ∪ es.image (fun e => V e.1 ∪ V e.2)).card = vs.card + es.card) ∧
      (let D := E.image (fun e => V e.1 \ V e.2) ∪ E.image (fun e => V e.2 \ V e.1)
       D.card = 2*E.card ∧ ∀ d ∈ D, d.Nonempty ∧ ∀ e ∈ E,
         let u := (V e.1 \ V e.2) ∪ (V e.2 \ V e.1)
         d ≠ u ∧ d ≠ Finset.univ \ u) := by
  intro n c E color hsorted honto hpart
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  dsimp only
  intro t
  have h := main_clean n c E color hsorted honto hpart t
  dsimp only [keepsF, rawF, needF, W, bitF, negF, sameF] at h
  convert! h using 0 <;> congr! <;> apply Subsingleton.elim

end PEqualNP.Outside.L_meta_53193

theorem PEqualNP.Outside.L_meta_53193 : (∀ (n c : Nat) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c),
  (∀ e ∈ E, e.1 < e.2) → Function.Surjective color →
  (∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
    ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z)) →
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let same := fun (e : Fin n × Fin n) (x : W) => bit e.1 x == bit e.2 x
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit ∪
    E.image same ∪ E.image (fun e x => !(same e x))
  let need := Finset.univ.image neg ∪ E.image (fun e x => neg e.1 x && neg e.2 x) ∪
    E.image (fun e x => bit e.1 x && neg e.2 x) ∪ E.image (fun e x => neg e.1 x && bit e.2 x)
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ j, ∃ i ∈ S, color i = j) ∧ n+3*E.card-S.card ≤ p
  ∀ t : Nat, (∃ A : Finset W, keeps A ∧ A.card ≤ c+t) ↔
    ∃ V : Fin n → Finset (Fin t),
      (∀ j : Fin c, ∃ r : Fin t, ∀ i, color i = j → r ∉ V i) ∧
      (∀ j : Fin c,
        let vs := Finset.univ.filter (fun i => color i = j)
        let es := E.filter (fun e => color e.1 = j)
        ((vs.image V) ∪ es.image (fun e => V e.1 ∪ V e.2)).card = vs.card + es.card) ∧
      (let D := E.image (fun e => V e.1 \ V e.2) ∪ E.image (fun e => V e.2 \ V e.1)
       D.card = 2*E.card ∧ ∀ d ∈ D, d.Nonempty ∧ ∀ e ∈ E,
         let u := (V e.1 \ V e.2) ∪ (V e.2 \ V e.1)
         d ≠ u ∧ d ≠ Finset.univ \ u)) :=
  PEqualNP.Outside.L_meta_53193.main_proof
