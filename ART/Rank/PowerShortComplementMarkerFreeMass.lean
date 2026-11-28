module

public import ART.Semicanonical.CyclicPieceIntersectionMass
public import ART.Word.FinitePairedCostBudget

/-! # Marker-free retained arcs in the actual short-complement period -/

@[expose] public section

namespace ART

/-- The actual smoothing arc consists of six free pieces and at most one
fractional piece. Its counted mass is at most 380 in every cyclic cut.
The two fractional candidates cannot both survive the actual output cut. -/
theorem short_complement_marker_free_period_mass_le_380 (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 557 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m))
    (s : Finset ((List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
      FreeGroup (Fin m)))
    (hdata : ∀ p ∈ s, IsMaximalRankOccurrence n r A p.1.1 p.1.2.1 p.1.2.2 ∧
      p.2 ^ n ∈ relators n r ∧ ∃ K : ℕ,
        p.1.2.1 <+: (List.replicate K p.2.toWord).flatten ∧
        (47 : ℚ) * p.2.toWord.length ≤ p.1.2.1.length)
    (seam P capLeft v capRight own arcBefore commonArc arcAfter : List (Fin m × Bool))
    (hArcBefore : arcBefore <:+: P ++ capLeft ++ v ++ capRight ++ own)
    (hRotation : List.IsRotated (seam ++ arcBefore ++ commonArc ++ arcAfter) A.toWord)
    (hFree : ∀ F ∈ [seam, P, capLeft, capRight, commonArc, arcAfter],
      ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
        ¬(List.replicate 15 b.toWord).flatten <:+: F)
    (a b : FreeGroup (Fin m))
    (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (Ka Kb : ℕ)
    (hv : v <:+: (List.replicate Ka a.toWord).flatten)
    (hown : own <:+: (List.replicate Kb b.toWord).flatten)
    (hvShort : v.length < 168 * a.toWord.length)
    (hownShort : own.length < 30 * b.toWord.length)
    (hExclusive : v = [] ∨ own = []) :
    (∑ p ∈ s, (p.1.2.1.length : ℚ) / p.2.toWord.length) ≤ 380 := by
  classical
  obtain ⟨PL, vPart, RO, hArc, hPL, hvPart, hRO⟩ := exists_infix_three_parts
    arcBefore (P ++ capLeft) v (capRight ++ own)
      (by simpa only [List.append_assoc] using hArcBefore)
  obtain ⟨pPart, lPart, hPLword, hpPart, hlPart⟩ := exists_infix_append_split PL P capLeft hPL
  obtain ⟨rPart, ownPart, hROword, hrPart, hownPart⟩ := exists_infix_append_split RO capRight own hRO
  have hArcWord : arcBefore = pPart ++ lPart ++ vPart ++ rPart ++ ownPart := by
    simp only [hArc, hPLword, hROword, List.append_assoc]
  have hFreePart (F G : List (Fin m × Bool))
      (hFG : F <:+: G) (hG : G ∈ [seam, P, capLeft, capRight, commonArc, arcAfter]) :
      ∀ d : FreeGroup (Fin m), d ^ n ∈ relators n r →
        ¬(List.replicate 15 d.toWord).flatten <:+: F := by
    intro d hd hIn
    exact hFree G hG d hd (hIn.trans hFG)
  have hFractionBudget (F : List (Fin m × Bool)) (d : FreeGroup (Fin m)) (K : ℕ)
      (hd : d ^ n ∈ relators n r)
      (hF : F <:+: (List.replicate K d.toWord).flatten)
      (hShort : F.length < 168 * d.toWord.length) :
      ∃ a : FreeGroup (Fin m), ∃ K : ℕ, a ^ n ∈ relators n r ∧
        F <:+: (List.replicate K a.toWord).flatten ∧
        max ((F.length : ℚ) / a.toWord.length + 32) 64 ≤ 200 := by
    have hdPos : (0 : ℚ) < d.toWord.length := Nat.cast_pos.mpr
      (List.length_pos_iff.mpr (fun hz =>
        (root_properties_of_pow_mem_relators n r (by omega) hr d hd).1.ne_one
          (FreeGroup.toWord_eq_nil_iff.mp hz)))
    have hmeasure : (F.length : ℚ) / d.toWord.length < 168 := by
      apply (div_lt_iff₀ hdPos).mpr
      exact_mod_cast hShort
    refine ⟨d, K, hd, hF, max_le ?_ (by norm_num)⟩
    linarith only [hmeasure]
  rcases hExclusive with hEmptyV | hEmptyOwn
  · have hvPartEmpty : vPart = [] := List.length_eq_zero_iff.mp
      (by have h := hvPart.length_le; rw [hEmptyV, List.length_nil] at h; omega)
    let pieces : List (List (Fin m × Bool) × ℚ) :=
      [(seam, 30), (pPart, 30), (lPart, 30), (rPart, 30),
        (ownPart, 200), (commonArc, 30), (arcAfter, 30)]
    have hrot : List.IsRotated (pieces.map Prod.fst).flatten A.toWord := by
      simpa only [pieces, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil, hArcWord, hvPartEmpty, List.append_assoc, List.nil_append] using hRotation
    have hbudget := rank_occurrence_sum_le_rotated_piece_budgets m n hm hn hbound r hr hprev
      A s hdata pieces (by simp [pieces]) (by
        intro w hw
        simp only [pieces, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl ⟨rfl, hFree seam (by simp)⟩
        · exact Or.inl ⟨rfl, hFreePart pPart P hpPart (by simp)⟩
        · exact Or.inl ⟨rfl, hFreePart lPart capLeft hlPart (by simp)⟩
        · exact Or.inl ⟨rfl, hFreePart rPart capRight hrPart (by simp)⟩
        · apply Or.inr
          apply hFractionBudget ownPart b Kb hb (hownPart.trans hown)
          exact hownPart.length_le.trans_lt
            (hownShort.trans_le (Nat.mul_le_mul_right _ (by omega : 30 ≤ 168)))
        · exact Or.inl ⟨rfl, hFree commonArc (by simp)⟩
        · exact Or.inl ⟨rfl, hFree arcAfter (by simp)⟩) hrot
    norm_num only [pieces, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hbudget
    exact hbudget
  · have hownPartEmpty : ownPart = [] := List.length_eq_zero_iff.mp
      (by have h := hownPart.length_le; rw [hEmptyOwn, List.length_nil] at h; omega)
    let pieces : List (List (Fin m × Bool) × ℚ) :=
      [(seam, 30), (pPart, 30), (lPart, 30), (vPart, 200),
        (rPart, 30), (commonArc, 30), (arcAfter, 30)]
    have hrot : List.IsRotated (pieces.map Prod.fst).flatten A.toWord := by
      simpa only [pieces, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil, hArcWord, hownPartEmpty, List.append_assoc] using hRotation
    have hbudget := rank_occurrence_sum_le_rotated_piece_budgets m n hm hn hbound r hr hprev
      A s hdata pieces (by simp [pieces]) (by
        intro w hw
        simp only [pieces, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl ⟨rfl, hFree seam (by simp)⟩
        · exact Or.inl ⟨rfl, hFreePart pPart P hpPart (by simp)⟩
        · exact Or.inl ⟨rfl, hFreePart lPart capLeft hlPart (by simp)⟩
        · apply Or.inr
          exact hFractionBudget vPart a Ka ha (hvPart.trans hv) (hvPart.length_le.trans_lt hvShort)
        · exact Or.inl ⟨rfl, hFreePart rPart capRight hrPart (by simp)⟩
        · exact Or.inl ⟨rfl, hFree commonArc (by simp)⟩
        · exact Or.inl ⟨rfl, hFree arcAfter (by simp)⟩) hrot
    norm_num only [pieces, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hbudget
    exact hbudget

/-- When the entire new mass fits the birth budget, zero literal credit
is sufficient; reserve the designated original mark as removed mass. -/
theorem finite_paired_cost_budget_of_small_new_sum {α β : Type*} [DecidableEq β]
    (new : Finset α) (old : Finset β) (newCost : α → ℚ) (oldCost : β → ℚ)
    (source : β) (hSource : source ∈ old)
    (hOldNonnegative : ∀ q ∈ old, 0 ≤ oldCost q)
    (removed born : ℚ) (hRemoved : removed ≤ oldCost source)
    (hBorn : (∑ p ∈ new, newCost p) ≤ born) :
    FinitePairedCostBudgetHypotheses new old newCost oldCost
      (fun _ _ => 0) newCost (fun q => if q = source then oldCost q else 0) removed born := by
  refine ⟨?_, ?_, ?_, hBorn⟩
  · intro p _hp
    simp only [Finset.sum_const_zero, zero_add, le_refl]
  · intro q hq
    simp only [Finset.sum_const_zero, zero_add]
    split_ifs
    · exact le_rfl
    · exact hOldNonnegative q hq
  · simpa only [Finset.sum_ite_eq', hSource, ite_true] using hRemoved

/-- The marker-free actual arc supplies the original finite budget with
zero credit. The old mark is the supplied original source mark; no
normalization of its period or weakening of the removed mass is used. -/
theorem exists_short_complement_zero_credit_budget_of_marker_free_arc (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 557 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (D C sourceRoot : FreeGroup (Fin m)) (u tail : List (Fin m × Bool))
    (hC : FreeGroup.IsCyclicallyReduced C.toWord)
    (hSource : (([], u, tail), sourceRoot) ∈
      (finite_maximal_rank_occurrences_at_least n r (by omega) hr D 47 (by norm_num)).toFinset)
    (hRemoved : (n : ℚ) - 138 ≤ (u.length : ℚ) / sourceRoot.toWord.length)
    (seam P capLeft v capRight own arcBefore commonArc arcAfter : List (Fin m × Bool))
    (hArcBefore : arcBefore <:+: P ++ capLeft ++ v ++ capRight ++ own)
    (hRotation : List.IsRotated (seam ++ arcBefore ++ commonArc ++ arcAfter) C.toWord)
    (hFree : ∀ F ∈ [seam, P, capLeft, capRight, commonArc, arcAfter],
      ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
        ¬(List.replicate 15 b.toWord).flatten <:+: F)
    (a b : FreeGroup (Fin m))
    (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (Ka Kb : ℕ)
    (hv : v <:+: (List.replicate Ka a.toWord).flatten)
    (hown : own <:+: (List.replicate Kb b.toWord).flatten)
    (hvShort : v.length < 168 * a.toWord.length)
    (hownShort : own.length < 30 * b.toWord.length)
    (hExclusive : v = [] ∨ own = []) :
    let O := (List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) × FreeGroup (Fin m);
    ∀ k : ℕ, ∃ j : ℕ,
      let newMarks := (finite_maximal_rank_occurrences_at_least n r (by omega)
        hr (FreeGroup.mk (C.toWord.rotate k)) 47 (by norm_num)).toFinset;
      let oldMarks := (finite_maximal_rank_occurrences_at_least n r (by omega)
        hr (FreeGroup.mk (D.toWord.rotate j)) 47 (by norm_num)).toFinset;
      ∃ credit : O → O → ℚ, ∃ birth loss : O → ℚ,
        FinitePairedCostBudgetHypotheses newMarks oldMarks
          (fun p => (p.1.2.1.length : ℚ) / p.2.toWord.length)
          (fun q => (q.1.2.1.length : ℚ) / q.2.toWord.length)
          credit birth loss ((n : ℚ) - 138) 418 ∧
        (∀ p ∈ newMarks, 0 ≤ birth p) ∧ (∀ q ∈ oldMarks, 0 ≤ loss q) ∧
        (∀ p ∈ newMarks, ∀ q ∈ oldMarks, 0 ≤ credit p q) ∧
        (∀ p ∈ newMarks, ∀ q ∈ oldMarks, 0 < credit p q →
          ∃ trace P₀ P₁ Q₀ Q₁ : List (Fin m × Bool),
            p.1.2.1 = P₀ ++ trace ++ P₁ ∧ q.1.2.1 = Q₀ ++ trace ++ Q₁ ∧
            p.2.toWord.length = q.2.toWord.length ∧
            credit p q = (trace.length : ℚ) / p.2.toWord.length) := by
  classical
  intro resultOcc targetCut
  refine ⟨0, ?_⟩
  simp only [List.rotate_zero, FreeGroup.mk_toWord]
  let target : FreeGroup (Fin m) := FreeGroup.mk (C.toWord.rotate targetCut)
  let Occ := (List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) × FreeGroup (Fin m)
  let newMarks := (finite_maximal_rank_occurrences_at_least n r (by omega)
    hr target 47 (by norm_num)).toFinset
  let oldMarks := (finite_maximal_rank_occurrences_at_least n r (by omega)
    hr D 47 (by norm_num)).toFinset
  let weight (p : Occ) : ℚ := (p.1.2.1.length : ℚ) / p.2.toWord.length
  let source : Occ := (([], u, tail), sourceRoot)
  let loss (q : Occ) : ℚ := @ite ℚ (q = source) (Classical.propDecidable (q = source)) (weight q) 0
  have hTargetWord : target.toWord = C.toWord.rotate targetCut :=
    FreeGroup.toWord_mk.trans (cyclicallyReduced_rotate C.toWord hC targetCut).isReduced.reduce_eq
  have hrot : List.IsRotated (seam ++ arcBefore ++ commonArc ++ arcAfter) target.toWord := by
    rw [hTargetWord]
    exact hRotation.trans ⟨targetCut, rfl⟩
  have hNewMass : newMarks.sum weight ≤ 380 :=
    short_complement_marker_free_period_mass_le_380 m n hm hn hbound r hr hprev target newMarks
      (fun p hp => (finite_maximal_rank_occurrences_at_least n r (by omega)
        hr target 47 (by norm_num)).mem_toFinset.mp hp)
      seam P capLeft v capRight own arcBefore commonArc arcAfter hArcBefore hrot hFree
      a b ha hb Ka Kb hv hown hvShort hownShort hExclusive
  refine ⟨(fun _ _ => 0), weight, loss, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [loss] using finite_paired_cost_budget_of_small_new_sum newMarks oldMarks weight weight source hSource
      (fun q _hq => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      ((n : ℚ) - 138) 418 hRemoved (hNewMass.trans (by norm_num))
  · intro p _hp
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · intro q _hq
    dsimp only [loss]
    split_ifs
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact le_rfl
  · intro p _hp q _hq
    exact le_rfl
  · intro p _hp q _hq hPositive
    norm_num at hPositive

end ART
