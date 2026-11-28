module

public import ART.Rank.PowerGreedySplicing
public import ART.Rank.PowerShortComplementNormalizedTurn
public import ART.Semicanonical.NormalizedFactorCaps
public import ART.Turns.MatchedNormalizationMarkBounds
public import ART.Turns.Prolongation
public import ART.Rank.PowerShortComplementMarkerFreeMass
public import ART.Rank.PowerShortComplementRepeatedCost

/-! # Direct original short-complement scalar budget -/

@[expose] public section

namespace ART

theorem short_complement_periodic_family_paired_cut_cost (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 557 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (hcore : RankCoreHypotheses m n (r + 1) triangles)
    (B A : FreeGroup (Fin m)) (hB : IsCyclicallyCanonical n r B)
    (hnon : B ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i))
    (X Y L u R : List (Fin m × Bool)) (N : ℕ) (a : FreeGroup (Fin m)) (J : ℕ)
    (hmark : RankGreedyPeriodicMarkHypotheses n r B A X Y L u R N a J)
    (hshort : u.length ≤ B.toWord.length)
    (k : ℕ) (b : List (Fin m × Bool)) (hb : b <+: a.toWord)
    (hbshort : b.length < a.toWord.length)
    (hdecomp : u = (List.replicate k a.toWord).flatten ++ b)
    (hk : k < n + 15)
    (cut : ℕ) (D : FreeGroup (Fin m))
    (hDsource : D = FreeGroup.mk (B.toWord.rotate cut))
    (hposition : L.length = X.length + cut)
    (hD : IsCyclicallyCanonical n r D)
    (hDnon : D ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i))
    (hprefix : u <+: D.toWord)
    (U : FreeGroup (Fin m))
    (hU : U = rankCanonicalForm n r ((a ^ n)⁻¹ * D))
    (htail : u.length < D.toWord.length)
    (c : FreeGroup (Fin m)) (hc : IsPrimitive c) (hcrel : c ^ n ∈ relators n (r + 1))
    (hcoreMark : (List.replicate 45 c.toWord).flatten <:+:
      FreeGroup.reduceCyclically U.toWord)
    (d : FreeGroup (Fin m)) (hd : IsPrimitive d)
    (hdcyc : FreeGroup.IsCyclicallyReduced d.toWord) (hdrel : d ^ n ∈ relators n (r + 1))
    (Jd : ℕ) (z : List (Fin m × Bool))
    (hzperiod : z <:+: (List.replicate Jd d.toWord).flatten)
    (hzU : z <:+: U.toWord) (hzlarge : (198 : ℚ) * d.toWord.length < (z.length : ℚ))
    (C : FreeGroup (Fin m))
    (hperiodic : ∃ K M₀ : ℕ, ∃ W Z : FreeGroup (Fin m),
      ∀ M, M₀ ≤ M → (rankCanonicalForm n r (U ^ M)).toWord =
        W.toWord ++ (List.replicate (M - K) C.toWord).flatten ++ Z.toWord)
    (hC : IsCyclicallyCanonical n r C)
    (hCnon : C ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) :
    ∀ k : ℕ, ∃ j : ℕ,
      (∑ p ∈ (finite_maximal_rank_occurrences_at_least n (r + 1) (by omega)
        (by omega) (FreeGroup.mk (C.toWord.rotate k)) 47 (by norm_num)).toFinset,
          (p.1.2.1.length : ℚ) / (p.2.toWord.length : ℚ)) + ((n : ℚ) - 556) ≤
      (∑ p ∈ (finite_maximal_rank_occurrences_at_least n (r + 1) (by omega)
        (by omega) (FreeGroup.mk (D.toWord.rotate j)) 47 (by norm_num)).toFinset,
          (p.1.2.1.length : ℚ) / (p.2.toWord.length : ℚ)) := by
  classical
  have _ := hcore
  have _ := hnon
  have _ := hshort
  have _ := hD
  have _ := hDnon
  have _ := hd
  have _ := hdcyc
  have _ := hCnon
  obtain ⟨actualTail, hDword, hTailNonempty, hPreviousD, hNextTail, hMaxD⟩ :=
    exists_maximal_short_greedy_period_prefix_with_tail m n hm hn hbound r
      (fun i hi => (hprev i hi).toRankCoreHypotheses) B A hB.cyclicallyReduced
      X Y L u R N a J hmark cut D hDsource hposition hprefix htail
  have hSourceCounted : (47 : ℚ) * a.toWord.length ≤ u.length := by
    have hnQ : (557 : ℚ) ≤ n := Nat.cast_le.mpr hbound
    have hlarge := hmark.large
    have hlength : (0 : ℚ) ≤ a.toWord.length := Nat.cast_nonneg _
    have hcoef : (47 : ℚ) ≤ (n : ℚ) - 138 := by linarith only [hnQ]
    exact (mul_le_mul_of_nonneg_right hcoef hlength).trans hlarge.le
  have hOldMark : (([], u, actualTail), a) ∈
      (finite_maximal_rank_occurrences_at_least n (r + 1) (by omega) (by omega) D 47 (by norm_num)).toFinset := by
    exact (finite_maximal_rank_occurrences_at_least n (r + 1) (by omega) (by omega) D
      47 (by norm_num)).mem_toFinset.mpr ⟨hMaxD, hmark.relator, J, hmark.fractional, hSourceCounted⟩
  have hSourceRemoved : (n : ℚ) - 138 < (u.length : ℚ) / a.toWord.length := by
    have hapos : (0 : ℚ) < a.toWord.length := Nat.cast_pos.mpr
      (List.length_pos_iff.mpr (fun hz =>
        (root_properties_of_pow_mem_relators n (r + 1) (by omega) (by omega)
          a hmark.relator).1.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz)))
    exact (lt_div_iff₀ hapos).mpr hmark.large
  have hUcan : U ∈ canonicalWords n r := by
    rw [hU]
    exact rankCanonicalForm_mem (hprev r le_rfl).toRankCoreHypotheses _
  obtain ⟨smoothP, smoothQ, smoothX, smoothD₁, smoothD₂, smoothD₃, hSquare,
    middle, hCoreCut, hProtected, hCrotation, hSamePowerFamily⟩ :=
    exists_actual_smoothing_period_of_cyclic_core_marker (by omega)
      (hprev r le_rfl).toRankCoreHypotheses U hUcan c hc hcrel hcoreMark C hperiodic
  have hSmoothingWord : U.toWord =
      (FreeGroup.reduceCyclically.conjugator U.toWord ++ smoothD₂.toWord) ++ middle ++
        (smoothD₁.toWord ++ FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator U.toWord)) := by
    have h := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically U.toWord
    rw [hCoreCut] at h
    simpa only [List.append_assoc] using h.symm
  have hSmoothingTriangle : IsCanonicalTriangle n r smoothD₁ smoothD₂ smoothD₃ :=
    ((triangleRealizes_iff n r U U smoothP smoothQ smoothX smoothD₁ smoothD₂ smoothD₃).mp hSquare).1
  have hRawUpper : u.length < (n + 15) * a.toWord.length := by
    rw [hdecomp, List.length_append, PowerRemainder.length_flatten_replicate]
    calc
      k * a.toWord.length + b.length < k * a.toWord.length + a.toWord.length :=
        Nat.add_lt_add_left hbshort _
      _ = (k + 1) * a.toWord.length := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ (n + 15) * a.toWord.length := Nat.mul_le_mul_right _ (by omega)
  have hRoot := root_properties_of_pow_mem_relators n (r + 1) (by omega) (by omega)
    a hmark.relator
  have hRawComplement : ((a ^ n)⁻¹ * FreeGroup.mk u).toWord.length <
      138 * a.toWord.length :=
    greedy_raw_complement_length_lt_138 (by omega) a hRoot.2
      (fun hz => hRoot.1.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz)) u J
      hmark.fractional hmark.large hRawUpper
  have hRawReduced : FreeGroup.IsReduced
      (((a ^ n)⁻¹ * FreeGroup.mk u).toWord ++ actualTail) := by
    by_cases hv : (a ^ n)⁻¹ * FreeGroup.mk u = 1
    · rw [hv, FreeGroup.toWord_one, List.nil_append]
      exact hMaxD.reduced_parts.2.2
    · simpa only [List.nil_append] using hMaxD.isReduced_complement m n hm hn hbound
        (r + 1) (fun i hi => (hprev i (by omega)).toRankCoreHypotheses)
        D [] u actualTail a hmark.relator k b hb hdecomp
        ((a ^ n)⁻¹ * FreeGroup.mk u) rfl hv
  have hRawGroup : (a ^ n)⁻¹ * D =
      FreeGroup.mk (((a ^ n)⁻¹ * FreeGroup.mk u).toWord ++ actualTail) := by
    have hDgroup : D = FreeGroup.mk u * FreeGroup.mk actualTail := by
      rw [FreeGroup.mul_mk, ← hDword, FreeGroup.mk_toWord]
    rw [hDgroup, ← mul_assoc, ← FreeGroup.mul_mk, FreeGroup.mk_toWord]
  have hRawWord : ((a ^ n)⁻¹ * D).toWord =
      ((a ^ n)⁻¹ * FreeGroup.mk u).toWord ++ actualTail := by
    rw [hRawGroup, FreeGroup.toWord_mk, hRawReduced.reduce_eq]
  have hPreviousCanonicalCuts : ∃ leftCap retained rightCap : FreeGroup (Fin m),
      (rankCanonicalForm n r D).toWord =
        leftCap.toWord ++ retained.toWord ++ rightCap.toWord ∧
      retained.toWord <:+: D.toWord ∧ IsPowerFreeModulo n r 15 leftCap ∧
        IsPowerFreeModulo n r 15 rightCap := by
    let Aleft := FreeGroup.mk L
    have hAleft : Aleft.toWord = L := by
      rw [FreeGroup.toWord_mk, (show IsMaximalRankOccurrence _ _ _ _ _ _ from hmark.maximal).reduced_parts.1.reduce_eq]
    have hPrefix : Aleft.toWord <+: A.toWord := by
      rw [hAleft]
      exact ⟨u ++ R, by
        simpa only [List.append_assoc] using
          ((isMaximalRankOccurrence_iff n (r + 1) A L u R).mp hmark.maximal).2.1.symm⟩
    obtain ⟨p, e₁, e₃, hTriangle, hIncoming, hOutgoing⟩ :=
      (hprev r le_rfl).prefix_triangle A hmark.canonical Aleft hPrefix
    have hFifteenLength : 15 * a.toWord.length ≤ u.length := by
      have h47 : 47 * a.toWord.length ≤ u.length := by exact_mod_cast hSourceCounted
      exact (Nat.mul_le_mul_right a.toWord.length (by omega : 15 ≤ 47)).trans h47
    have hFifteen : (List.replicate 15 a.toWord).flatten <+: u :=
      List.prefix_of_prefix_length_le
        (flatten_replicate_prefix a.toWord (le_max_left 15 J))
        (hmark.fractional.trans (flatten_replicate_prefix a.toWord (le_max_right 15 J)))
        (by simpa only [PowerRemainder.length_flatten_replicate] using hFifteenLength)
    have hSize : e₁.toWord.length ≤ D.toWord.length := by
      by_contra hTooLong
      have hDleft : D.toWord <:+ Aleft.toWord := by simpa only [hAleft] using hPreviousD
      have hEleft : e₁.toWord <:+ Aleft.toWord := ⟨p.toWord, hIncoming.symm⟩
      have hDin : D.toWord <:+ e₁.toWord := List.suffix_of_suffix_length_le hDleft hEleft (by omega)
      have hNo := (isPowerFreeModulo_iff n r 15 e₁).mp hTriangle.free.1 a hRoot.1
        (relator_not_mem_earlier_of_definition n (r + 1) (by omega) (by omega)
          (a ^ n) hmark.relator)
      exact hNo (hFifteen.isInfix.trans ((show u <+: D.toWord from ⟨actualTail, hDword.symm⟩).isInfix.trans hDin.isInfix))
    obtain ⟨Xleft, hXleft⟩ := hPreviousD
    exact exists_normalized_factor_caps_of_short_ending_cut n r
      (fun i hi => (hprev i hi).toRankCoreHypotheses)
      Aleft D p e₁ e₃ Xleft (by simpa only [hAleft] using hXleft.symm)
      hTriangle hIncoming hOutgoing hSize
  obtain ⟨previousPrefix, hPreviousPrefix⟩ := hPreviousD
  have hPreviousWord : A.toWord = previousPrefix ++ u ++ actualTail ++ (u ++ R) := by
    have hAword := ((isMaximalRankOccurrence_iff n (r + 1) A L u R).mp hmark.maximal).2.1
    rw [← hPreviousPrefix, hDword] at hAword
    simpa only [List.append_assoc] using hAword
  obtain ⟨sourceLeftCap, sourceRightCap, normalizedLeftCap, normalizedRightCap,
    normalizedMiddle, hSourceMatchedCuts, hNormalizedMatchedCuts,
    hSourceLeftFree, hSourceRightFree, hNormalizedLeftFree, hNormalizedRightFree,
    hLeftCapClass, hRightCapClass⟩ :=
    exists_normalized_long_initial_factor_coupled_caps m n hm hn hbound (r + 1) (by omega)
      (fun i hi => (hprev i (by omega)).toRankCoreHypotheses)
      A D a (by simpa only [Nat.add_sub_cancel] using hmark.canonical)
      previousPrefix u actualTail (u ++ R) hPreviousWord hDword hmark.relator J
      hmark.fractional (by exact_mod_cast hSourceCounted)
  obtain ⟨matchedTrace, matchedRest, matchedMiddleTail, hMatchedSourceTrace,
    hMatchedMiddleTrace, hMatchedTraceLoss, hMatchedTraceLong⟩ :=
    exists_common_initial_trace_of_coupled_free_caps m n hm hn hbound (r + 1) (by omega)
      (fun i hi => (hprev i (by omega)).toRankCoreHypotheses)
      D a sourceLeftCap sourceRightCap u actualTail normalizedMiddle hDword
      hSourceMatchedCuts hmark.relator J hmark.fractional
      (by exact_mod_cast hSourceCounted) hSourceLeftFree hSourceRightFree
  have hMatchedNormalizedTrace : (rankCanonicalForm n r D).toWord =
      normalizedLeftCap.toWord ++ matchedTrace ++ (matchedMiddleTail ++ normalizedRightCap.toWord) := by
    simpa only [Nat.add_sub_cancel, hMatchedMiddleTrace, List.append_assoc] using hNormalizedMatchedCuts
  let old := (hprev r le_rfl).toRankCoreHypotheses
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators (m := m) n i))
  obtain ⟨matchedRoot, hMatchedRootRelator, hMatchedRootLength, hMatchedTailPeriod,
    hMatchedConjugate⟩ := exists_rank_period_at_cut m n hm hn hbound (r + 1) (by omega)
      (fun i hi => (hprev i (by omega)).toRankCoreHypotheses) a hmark.relator
      sourceLeftCap.toWord (matchedTrace ++ matchedRest) J
      (by simpa only [hMatchedSourceTrace, List.append_assoc] using hmark.fractional)
  have hMatchedFraction : matchedTrace <+: (List.replicate J matchedRoot.toWord).flatten :=
    (List.prefix_append matchedTrace matchedRest).trans hMatchedTailPeriod
  have hOriginalPhase : sourceLeftCap * matchedRoot ^ n * sourceLeftCap⁻¹ = a ^ n := by
    rw [← hMatchedConjugate n]
    simp only [FreeGroup.mk_toWord, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
  have hRelatorClass : f (FreeGroup.mk normalizedLeftCap.toWord * matchedRoot ^ n *
      (FreeGroup.mk normalizedLeftCap.toWord)⁻¹) = f (a ^ n) := by
    have hCapClass : f sourceLeftCap = f normalizedLeftCap := by
      have h := hLeftCapClass
      rw [show r + 1 - 1 = r by omega] at h
      exact h
    simp only [FreeGroup.mk_toWord, map_mul, map_inv]
    rw [← hCapClass]
    simpa only [map_mul, map_inv] using congrArg f hOriginalPhase
  have hU' : U = rankCanonicalForm n r ((a ^ n)⁻¹ * rankCanonicalForm n r D) :=
    hU.trans (rankCanonicalForm_mul_right old ((a ^ n)⁻¹) D).symm
  obtain ⟨canonicalLeft, canonicalBody, canonicalRight, canonicalRoot, canonicalPower,
    hCanonicalMax, hCanonicalRelator, hCanonicalFraction, hCanonicalRootLength,
    hCanonicalTraceLength, hActualOutput, hActualTurn, canonicalBefore, canonicalAfter,
    hCanonicalPrefix, hCanonicalSuffix, hCanonicalBody, hCanonicalConjugate, hCanonicalWholePhase⟩ :=
    exists_rank_turn_of_long_trace_and_conjugated_power_class m n hm hn hbound
      (r + 1) (by omega) (fun i hi => (hprev i (by omega)).toRankCoreHypotheses)
      (rankCanonicalForm n r D) U matchedRoot (a ^ n)
      (by simpa only [Nat.add_sub_cancel] using rankCanonicalForm_mem old D)
      normalizedLeftCap.toWord matchedTrace (matchedMiddleTail ++ normalizedRightCap.toWord)
      hMatchedNormalizedTrace hMatchedRootRelator J hMatchedFraction
      (by simpa only [hMatchedRootLength] using hMatchedTraceLong)
      hRelatorClass (by simpa only [Nat.add_sub_cancel] using hU')
  have hCanonicalPeriodLength : canonicalRoot.toWord.length = a.toWord.length :=
    hCanonicalRootLength.trans hMatchedRootLength
  have hCanonicalRetained : u.length < canonicalBody.length + 30 * a.toWord.length := by omega
  have hCanonicalLeftWord : (FreeGroup.mk canonicalLeft).toWord = canonicalLeft := by
    rw [FreeGroup.toWord_mk, hCanonicalMax.reduced_parts.1.reduce_eq]
  have hActualLeftFree : IsPowerFreeModulo n r 15 (FreeGroup.mk canonicalLeft) := by
    apply (show IsPowerFreeModulo n r 15 normalizedLeftCap from by
      simpa only [Nat.add_sub_cancel] using hNormalizedLeftFree).of_infix
    rw [hCanonicalLeftWord, hCanonicalPrefix]
    exact List.infix_append_left
  have hCanonicalGrowth : canonicalBody.length < u.length + 30 * a.toWord.length :=
    normalized_rank_fraction_length_lt_source_add_thirty m n hm hn hbound
      (r + 1) (by omega) (fun i hi => (hprev i (by omega)).toRankCoreHypotheses)
      D a canonicalRoot sourceLeftCap sourceRightCap normalizedLeftCap normalizedRightCap
      u actualTail normalizedMiddle matchedTrace matchedRest matchedMiddleTail
      canonicalLeft canonicalBody canonicalRight canonicalBefore canonicalAfter
      hMaxD hSourceMatchedCuts hMatchedSourceTrace hMatchedMiddleTrace
      hCanonicalPrefix hCanonicalSuffix hCanonicalBody hmark.relator hCanonicalRelator
      hCanonicalPeriodLength J canonicalPower hmark.fractional hCanonicalFraction
      hMatchedTraceLong hNormalizedLeftFree hNormalizedRightFree
  have hOriginalMatchedMax : IsMaximalRankOccurrence n (r + 1) D []
      (sourceLeftCap.toWord ++ (matchedTrace ++ matchedRest)) actualTail := by
    simpa only [hMatchedSourceTrace, List.append_assoc] using hMaxD
  have hCanonicalMatchedMax : IsMaximalRankOccurrence n (r + 1)
      (rankCanonicalForm n r D) canonicalLeft
      (canonicalBefore ++ (matchedTrace ++ canonicalAfter)) canonicalRight := by
    simpa only [hCanonicalBody, List.append_assoc] using hCanonicalMax
  have hCanonicalMatchedWord : (rankCanonicalForm n r D).toWord =
      canonicalLeft ++ canonicalBefore ++ normalizedMiddle ++ normalizedRightCap.toWord := by
    simpa only [Nat.add_sub_cancel, hCanonicalPrefix, List.append_assoc] using hNormalizedMatchedCuts
  have haNonempty : a.toWord ≠ [] := fun h =>
    hRoot.1.ne_one (FreeGroup.toWord_eq_nil_iff.mp h)
  have hCanonicalNonempty : canonicalRoot.toWord ≠ [] := by
    intro h
    have hLength := congrArg List.length h
    rw [hCanonicalPeriodLength, List.length_nil] at hLength
    exact haNonempty (List.length_eq_zero_iff.mp hLength)
  obtain ⟨hMatchedRightEndpoint, hMatchedRightTail,
    hMatchedTailInOriginal, hMatchedTailInNormalized, hOriginalTailCut, hCanonicalTailCut⟩ :=
    maximal_rank_occurrences_shared_middle_right_tail_eq
      D (rankCanonicalForm n r D) a canonicalRoot
      [] sourceLeftCap.toWord (matchedTrace ++ matchedRest) actualTail sourceRightCap.toWord
      canonicalLeft canonicalBefore (matchedTrace ++ canonicalAfter) canonicalRight
      normalizedRightCap.toWord normalizedMiddle hOriginalMatchedMax hCanonicalMatchedMax
      (by simpa only [List.nil_append] using hSourceMatchedCuts) hCanonicalMatchedWord
      hmark.relator hCanonicalRelator haNonempty hCanonicalNonempty hCanonicalPeriodLength
      J canonicalPower
      (by simpa only [hMatchedSourceTrace, List.append_assoc] using hmark.fractional)
      (by simpa only [hCanonicalBody, List.append_assoc] using hCanonicalFraction)
      (by simp only [List.length_append]; omega)
      (by rw [hCanonicalPeriodLength]; simp only [List.length_append]; omega)
  let retainedTail := normalizedMiddle.drop (matchedTrace ++ matchedRest).length
  let originalEndCap := FreeGroup.mk
    (sourceRightCap.toWord.drop ((matchedTrace ++ matchedRest).length - normalizedMiddle.length))
  let canonicalEndCap := FreeGroup.mk
    (normalizedRightCap.toWord.drop ((matchedTrace ++ canonicalAfter).length - normalizedMiddle.length))
  have hOriginalEndCapWord : originalEndCap.toWord =
      sourceRightCap.toWord.drop ((matchedTrace ++ matchedRest).length - normalizedMiddle.length) := by
    exact FreeGroup.toWord_mk.trans
      (FreeGroup.isReduced_toWord.infix (List.drop_suffix _ _).isInfix).reduce_eq
  have hCanonicalEndCapWord : canonicalEndCap.toWord =
      normalizedRightCap.toWord.drop ((matchedTrace ++ canonicalAfter).length - normalizedMiddle.length) := by
    exact FreeGroup.toWord_mk.trans
      (FreeGroup.isReduced_toWord.infix (List.drop_suffix _ _).isInfix).reduce_eq
  have hOriginalTailExact : actualTail = retainedTail ++ originalEndCap.toWord := by
    simpa only [retainedTail, hOriginalEndCapWord] using hOriginalTailCut
  have hCanonicalTailExact : canonicalRight = retainedTail ++ canonicalEndCap.toWord := by
    simpa only [retainedTail, hCanonicalEndCapWord, hMatchedRightTail] using hCanonicalTailCut
  have hOriginalEndCapFree : IsPowerFreeModulo n r 15 originalEndCap := by
    apply (show IsPowerFreeModulo n r 15 sourceRightCap from by
      simpa only [Nat.add_sub_cancel] using hSourceRightFree).of_infix
    rw [hOriginalEndCapWord]
    exact (List.drop_suffix _ _).isInfix
  have hCanonicalEndCapFree : IsPowerFreeModulo n r 15 canonicalEndCap := by
    apply (show IsPowerFreeModulo n r 15 normalizedRightCap from by
      simpa only [Nat.add_sub_cancel] using hNormalizedRightFree).of_infix
    rw [hCanonicalEndCapWord]
    exact (List.drop_suffix _ _).isInfix
  have hCanonicalUpper : canonicalBody.length < (n + 45) * canonicalRoot.toWord.length := by
    rw [hCanonicalPeriodLength]
    have hUpper := hRawUpper
    simp only [Nat.add_mul] at hUpper ⊢
    omega
  have hCanonicalLarge : ((n : ℚ) - 168) * canonicalRoot.toWord.length <
      (canonicalBody.length : ℚ) := by
    rw [hCanonicalPeriodLength]
    have hLoss : (u.length : ℚ) < (canonicalBody.length : ℚ) + 30 * a.toWord.length := by
      exact_mod_cast hCanonicalRetained
    have hLarge := hmark.large
    linarith only [hLoss, hLarge]
  have hCanonicalLower : (n - 168) * canonicalRoot.toWord.length < canonicalBody.length := by
    have hCast : ((n - 168 : ℕ) : ℚ) = (n : ℚ) - 168 := by
      rw [Nat.cast_sub (by omega : 168 ≤ n)]
      norm_num
    exact_mod_cast (by simpa only [Nat.cast_mul, hCast] using hCanonicalLarge :
      (((n - 168) * canonicalRoot.toWord.length : ℕ) : ℚ) < canonicalBody.length)
  have hCanonicalRoot := root_properties_of_pow_mem_relators n (r + 1) (by omega) (by omega)
    canonicalRoot hCanonicalRelator
  have hCanonicalRaw : ((canonicalRoot ^ n)⁻¹ * FreeGroup.mk canonicalBody).toWord.length <
      168 * canonicalRoot.toWord.length := by
    by_cases hNegative : canonicalBody.length ≤ n * canonicalRoot.toWord.length
    · have hLength := (complement_prefix_and_length canonicalRoot hCanonicalRoot.2 n canonicalBody
        canonicalPower hCanonicalFraction hNegative ((canonicalRoot ^ n)⁻¹ * FreeGroup.mk canonicalBody) rfl).2
      have hSplit : (n - 168) * canonicalRoot.toWord.length + 168 * canonicalRoot.toWord.length =
          n * canonicalRoot.toWord.length := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 168 ≤ n)]
      omega
    · obtain ⟨_, _, hDelete, _⟩ := positive_complement_word_prefix_and_deletion canonicalRoot
        hCanonicalRoot.2 (fun h => hCanonicalRoot.1.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
        n canonicalPower canonicalBody hCanonicalFraction (by omega)
        ((canonicalRoot ^ n)⁻¹ * FreeGroup.mk canonicalBody) rfl
      have hLength := congrArg List.length hDelete
      simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hLength
      have hUpper := hCanonicalUpper
      rw [Nat.add_mul] at hUpper
      have hAllowance : 45 * canonicalRoot.toWord.length ≤ 168 * canonicalRoot.toWord.length :=
        Nat.mul_le_mul_right _ (by omega)
      omega
  let rawCanonical := (canonicalRoot ^ n)⁻¹ * FreeGroup.mk canonicalBody
  have hCanonicalSourceCan : rankCanonicalForm n r D ∈ canonicalWords n (r + 1 - 1) := by
    simpa only [Nat.add_sub_cancel] using rankCanonicalForm_mem old D
  obtain ⟨ownCount, ownRemainder, hOwnPrefix, hOwnRemainderShort, hOwnDecomp⟩ :=
    PowerRemainder.exists_of_prefix_power canonicalRoot.toWord canonicalBody hCanonicalNonempty
      canonicalPower hCanonicalFraction
  have hOwnLength : canonicalBody.length = ownCount * canonicalRoot.toWord.length + ownRemainder.length := by
    rw [hOwnDecomp, List.length_append, PowerRemainder.length_flatten_replicate]
  have hOwnFifteen : 15 ≤ ownCount := by
    by_contra hSmall
    have hmul := Nat.mul_le_mul_right canonicalRoot.toWord.length (by omega : ownCount + 1 ≤ n - 168)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have hActualCuts := exists_actual_near_turn_output_cuts m n hm hn hbound r
    (fun i hi => (hprev i hi).toRankCoreHypotheses)
    (rankCanonicalForm n r D) U canonicalRoot rawCanonical (rankCanonicalForm_mem old D)
    canonicalLeft canonicalBody canonicalRight ownRemainder hCanonicalMax hCanonicalRelator
    ownCount hOwnPrefix hOwnRemainderShort hOwnFifteen hOwnDecomp rfl
    (by simpa only [Nat.add_sub_cancel] using hActualOutput)
  obtain ⟨turnP, turnLeftCap, turnRightCap, turnMiddle, turnTail,
    hTurnPrefix, hTurnSuffix, hTurnSuffixLength, hTurnWord,
    hTurnLeftFree, hTurnRightFree, hTurnMiddleInRaw, hTurnCases⟩ := hActualCuts
  have hTurnPrefixFree : IsPowerFreeModulo n r 15 turnP := by
    apply hActualLeftFree.of_infix
    rw [hCanonicalLeftWord]
    exact hTurnPrefix.isInfix
  obtain ⟨zBefore, zAfter, hzWord⟩ := hzU
  have hZWord : U.toWord = zBefore ++ z ++ zAfter := by
    simpa only [List.append_assoc] using hzWord.symm
  obtain ⟨zAligned, zPower, hzAlignedRelator, hzAlignedLength, hzAlignedFraction⟩ :=
    exists_aligned_rank_period m n hm hn hbound (r + 1) (by omega)
      (fun i hi => (hprev i (by omega)).toRankCoreHypotheses) d hdrel z Jd hzperiod
  have hzNatLarge : 198 * d.toWord.length < z.length := by exact_mod_cast hzlarge
  obtain ⟨zLeft, zBody, zRight, zRoot, zExponent, hZMax, hZRelator, hZFraction,
    hZPeriodLength, hZStart, hZEnd, hZInMax⟩ :=
    exists_maximalRankOccurrence_containing_same_period_length m n hm hn hbound
      (r + 1) (by omega) (fun i hi => (hprev i (by omega)).toRankCoreHypotheses)
      U zBefore z zAfter hZWord zAligned hzAlignedRelator zPower hzAlignedFraction
      (by rw [hzAlignedLength]; omega)
  have hZDenominator : zRoot.toWord.length = d.toWord.length :=
    hZPeriodLength.trans hzAlignedLength
  have hZBodyLarge : 198 * zRoot.toWord.length < zBody.length := by
    rw [hZDenominator]
    have h := hZInMax.length_le
    omega
  let turnTailCut := (canonicalBody ++ canonicalRight).length - turnTail.length
  let ownTail := canonicalBody.drop turnTailCut
  let oldTail := retainedTail.drop (turnTailCut - canonicalBody.length)
  let endTail := canonicalEndCap.toWord.drop
    (turnTailCut - (canonicalBody.length + retainedTail.length))
  have hTurnTailDrop : turnTail = (canonicalBody ++ canonicalRight).drop turnTailCut :=
    List.suffix_iff_eq_drop.mp hTurnSuffix
  have hTurnTailParts : turnTail = ownTail ++ oldTail ++ endTail := by
    simpa only [ownTail, oldTail, endTail, hCanonicalTailExact, List.drop_append,
      List.append_assoc, Nat.sub_sub] using hTurnTailDrop
  have hOwnTailShort : ownTail.length < 30 * canonicalRoot.toWord.length := by
    have hLength := hTurnSuffix.length_le
    have hPositiveLength := List.length_pos_iff.mpr hCanonicalNonempty
    simp only [List.length_append] at hLength
    dsimp only [ownTail, turnTailCut]
    simp only [List.length_drop, List.length_append]
    omega
  have hOwnTailInFraction : ownTail <:+: (List.replicate canonicalPower canonicalRoot.toWord).flatten :=
    (List.drop_suffix turnTailCut canonicalBody).isInfix.trans hCanonicalFraction.isInfix
  have hOldTailInOriginal : oldTail <:+: actualTail :=
    (List.drop_suffix _ retainedTail).isInfix.trans hMatchedTailInOriginal.isInfix
  have hEndTailInCap : endTail <:+: canonicalEndCap.toWord := (List.drop_suffix _ _).isInfix
  let beforeTail := turnP.toWord ++ turnLeftCap.toWord ++ turnMiddle ++ turnRightCap.toWord ++ ownTail
  have hBeforeTailWord : U.toWord = beforeTail ++ oldTail ++ endTail := by
    rw [hTurnWord, hTurnTailParts]
    simp only [beforeTail, List.append_assoc]
  have hZActualWord := ((isMaximalRankOccurrence_iff n (r + 1) U zLeft zBody zRight).mp hZMax).2.1
  have hNoFifteen (F : FreeGroup (Fin m)) (hF : IsPowerFreeModulo n r 15 F)
      (b' : FreeGroup (Fin m)) (hb' : b' ^ n ∈ relators n (r + 1)) :
      ¬(List.replicate 15 b'.toWord).flatten <:+: F.toWord :=
    not_rank_power_fifteen_in_free_fragment n (r + 1) (by omega) (by omega) F
      (by simpa only [Nat.add_sub_cancel] using hF) F.toWord (List.infix_refl _) b' hb'
  have hOwnNoThirty (b' : FreeGroup (Fin m)) (hb' : b' ^ n ∈ relators n (r + 1)) :
      ¬(List.replicate 30 b'.toWord).flatten <:+: ownTail :=
    not_rank_power_in_short_fractional m n hm hn hbound (r + 1) (by omega)
      (fun i hi => (hprev i (by omega)).toRankCoreHypotheses) canonicalRoot hCanonicalRelator
      ownTail canonicalPower 30 (by omega) hOwnTailInFraction hOwnTailShort b' hb'
  have hBeforeBoundOfFree (q : ℕ) (hq : 0 < q)
      (hFree : ∀ b' : FreeGroup (Fin m), b' ^ n ∈ relators n (r + 1) →
        ¬(List.replicate q b'.toWord).flatten <:+: beforeTail) :
      min (zLeft.length + zBody.length) beforeTail.length - zLeft.length < q * zRoot.toWord.length := by
    have h := rank_fractional_interval_intersection_lt m n hm hn hbound (r + 1) (by omega)
      (fun i hi => (hprev i (by omega)).toRankCoreHypotheses) zRoot hZRelator zExponent q hq
      U.toWord zLeft zBody zRight [] beforeTail (oldTail ++ endTail) hZActualWord
      (by simpa only [List.nil_append, List.append_assoc] using hBeforeTailWord) hZFraction hFree
    simpa only [List.length_nil, Nat.zero_add, Nat.max_zero] using h
  have hBeforeTailBound : min (zLeft.length + zBody.length) beforeTail.length - zLeft.length <
      91 * zRoot.toWord.length := by
    rcases hTurnCases with hEmpty | hPositive | hNegative
    · have hFree (b' : FreeGroup (Fin m)) (hb' : b' ^ n ∈ relators n (r + 1)) :
          ¬(List.replicate 75 b'.toWord).flatten <:+: beforeTail := by
        have h₀ := not_replicate_infix_append b'.toWord turnP.toWord turnLeftCap.toWord 15 15
          (hNoFifteen turnP hTurnPrefixFree b' hb') (hNoFifteen turnLeftCap hTurnLeftFree b' hb')
        have h₁ := not_replicate_infix_append b'.toWord (turnP.toWord ++ turnLeftCap.toWord)
          turnRightCap.toWord 30 15 h₀ (hNoFifteen turnRightCap hTurnRightFree b' hb')
        have h₂ := not_replicate_infix_append b'.toWord
          ((turnP.toWord ++ turnLeftCap.toWord) ++ turnRightCap.toWord) ownTail 45 30 h₁ (hOwnNoThirty b' hb')
        simpa only [beforeTail, hEmpty, List.nil_append, List.append_assoc] using h₂
      have h := hBeforeBoundOfFree 75 (by omega) hFree
      omega
    · obtain ⟨_hP, hTail, hMiddle, hPositiveLength⟩ := hPositive
      have hOwnNil : ownTail = [] := by
        simp only [ownTail, turnTailCut, hTail, List.length_append, Nat.add_sub_cancel_right, List.drop_length]
      obtain ⟨J', hRawFraction, hDelete, _⟩ := positive_complement_word_prefix_and_deletion canonicalRoot
        hCanonicalRoot.2 hCanonicalNonempty n canonicalPower canonicalBody hCanonicalFraction
        hPositiveLength rawCanonical rfl
      have hRawLength := congrArg List.length hDelete
      simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hRawLength
      have hVShort : turnMiddle.length < 45 * canonicalRoot.toWord.length := by
        rw [hMiddle]
        have h := hCanonicalUpper
        rw [Nat.add_mul] at h
        omega
      have hVNo (b' : FreeGroup (Fin m)) (hb' : b' ^ n ∈ relators n (r + 1)) :
          ¬(List.replicate 45 b'.toWord).flatten <:+: turnMiddle :=
        not_rank_power_in_short_fractional m n hm hn hbound (r + 1) (by omega)
          (fun i hi => (hprev i (by omega)).toRankCoreHypotheses) canonicalRoot hCanonicalRelator
          turnMiddle J' 45 (by omega) (by simpa only [hMiddle] using hRawFraction.isInfix) hVShort b' hb'
      have hFree (b' : FreeGroup (Fin m)) (hb' : b' ^ n ∈ relators n (r + 1)) :
          ¬(List.replicate 90 b'.toWord).flatten <:+: beforeTail := by
        have h₀ := not_replicate_infix_append b'.toWord turnP.toWord turnLeftCap.toWord 15 15
          (hNoFifteen turnP hTurnPrefixFree b' hb') (hNoFifteen turnLeftCap hTurnLeftFree b' hb')
        have h₁ := not_replicate_infix_append b'.toWord (turnP.toWord ++ turnLeftCap.toWord) turnMiddle
          30 45 h₀ (hVNo b' hb')
        have h₂ := not_replicate_infix_append b'.toWord
          ((turnP.toWord ++ turnLeftCap.toWord) ++ turnMiddle) turnRightCap.toWord 75 15 h₁
          (hNoFifteen turnRightCap hTurnRightFree b' hb')
        simpa only [beforeTail, hOwnNil, List.append_nil, List.append_assoc] using h₂
      have h := hBeforeBoundOfFree 90 (by omega) hFree
      omega
    · obtain ⟨d₁, d₂, e₁, e₂, hD, hE, hLeftCut, hRightCut, hRawCut, hNegativeLength⟩ := hNegative
      have hRawFraction := (complement_prefix_and_length canonicalRoot hCanonicalRoot.2 n canonicalBody
        canonicalPower hCanonicalFraction hNegativeLength rawCanonical rfl).1
      have hInverseRelator : canonicalRoot⁻¹ ^ n ∈ relators n (r + 1) := by
        rw [inv_pow]
        exact relators_inv_of_core n (r + 1) (by omega) (by omega)
          (fun i hi => (hprev i (by omega)).toRankCoreHypotheses) (canonicalRoot ^ n) hCanonicalRelator
      have hMiddlePeriod := hTurnMiddleInRaw.trans hRawFraction.isInfix
      by_cases hLongMiddle : 16 * canonicalRoot.toWord.length ≤ turnMiddle.length
      · have hSourceWord : (rankCanonicalForm n r D).toWord =
            turnP.toWord ++ d₁.toWord ++ canonicalBody ++ e₂.toWord ++ turnTail := by
          have h := ((isMaximalRankOccurrence_iff n (r + 1) (rankCanonicalForm n r D)
            canonicalLeft canonicalBody canonicalRight).mp hCanonicalMax).2.1
          simpa only [hLeftCut, hRightCut, List.append_assoc] using h
        have hTurnTailAsWord : (FreeGroup.mk turnTail).toWord = turnTail := by
          have hIn : turnTail <:+: U.toWord :=
            ⟨turnP.toWord ++ turnLeftCap.toWord ++ turnMiddle ++ turnRightCap.toWord, [], by
              simpa only [List.append_nil, List.append_assoc] using hTurnWord.symm⟩
          exact FreeGroup.toWord_mk.trans (FreeGroup.isReduced_toWord.infix hIn).reduce_eq
        have hFifteenBody : 15 * canonicalRoot.toWord.length ≤ canonicalBody.length :=
          (Nat.mul_le_mul_right canonicalRoot.toWord.length hOwnFifteen).trans (by omega)
        have hSourceFraction := prefix_replicate_of_prefix_length_le canonicalRoot.toWord canonicalBody
          canonicalPower n hCanonicalFraction hNegativeLength
        obtain ⟨centralLeft, centralBefore, centralAfter, centralRight, centralRoot, centralPower,
          hCentralMax, hCentralRelator, hCentralFraction, hCentralRootLength, hCentralLeft, hCentralRight,
          _hCentralBeforeShort, _hCentralAfterShort, hCentralLength, _hCentralTotal⟩ :=
          exists_bounded_maximal_complement_prolongation m n hm hn hbound (r + 1) (by omega)
            (fun i hi => (hprev i (by omega)).toRankCoreHypotheses)
            (rankCanonicalForm n r D) U canonicalRoot rawCanonical turnP (FreeGroup.mk turnTail)
            d₁ d₂ turnLeftCap e₁ e₂ turnRightCap hCanonicalSourceCan hCanonicalRelator hD hE
            canonicalBody turnMiddle (by simpa only [hTurnTailAsWord] using hSourceWord)
            (by simpa only [hTurnTailAsWord] using hTurnWord)
            hSourceFraction rfl hRawCut hFifteenBody hLongMiddle
        have hCentralShort : (centralBefore ++ turnMiddle ++ centralAfter).length <
            198 * canonicalRoot.toWord.length := by
          have hSize := hTurnMiddleInRaw.length_le
          have hRawShort := hCanonicalRaw
          change rawCanonical.toWord.length < 168 * canonicalRoot.toWord.length at hRawShort
          omega
        have hCentralLong : 16 * centralRoot.toWord.length ≤
            (centralBefore ++ turnMiddle ++ centralAfter).length := by
          rw [hCentralRootLength]
          simp only [List.length_append]
          omega
        have hDifferent : ¬(zLeft = centralLeft ∧ zBody = centralBefore ++ turnMiddle ++ centralAfter ∧
            zRight = centralRight) := by
          rintro ⟨hL, hBody, hR⟩
          have hSamePeriod := eq_of_aligned_rank_periods_long n (r + 1) (by omega) (by omega)
            centralRoot zRoot hCentralRelator hZRelator (centralBefore ++ turnMiddle ++ centralAfter)
            centralPower zExponent hCentralFraction (by simpa only [hBody] using hZFraction) hCentralLong
          have hLarge := hZBodyLarge
          rw [← hSamePeriod, hCentralRootLength, hBody] at hLarge
          omega
        obtain ⟨middleRoot, middlePower, hMiddleRelator, hMiddleRootLength, hMiddleFraction⟩ :=
          exists_aligned_rank_period m n hm hn hbound (r + 1) (by omega)
            (fun i hi => (hprev i (by omega)).toRankCoreHypotheses) canonicalRoot⁻¹
            hInverseRelator turnMiddle n hMiddlePeriod
        have hMiddleRootLength' : middleRoot.toWord.length = canonicalRoot.toWord.length := by
          simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hMiddleRootLength
        have hGeometry := (noncentral_complement_intersection_lt_thirtyone m n hm hn hbound
          (r + 1) (by omega) (fun i hi => (hprev i (by omega)).toRankCoreHypotheses)
          U turnP.toWord turnLeftCap.toWord turnMiddle turnRightCap.toWord turnTail
          zLeft zBody zRight centralLeft (centralBefore ++ turnMiddle ++ centralAfter) centralRight
          hTurnWord hZMax hCentralMax hDifferent middleRoot zRoot hMiddleRelator hZRelator
          middlePower zExponent hMiddleFraction hZFraction
          (by rw [hMiddleRootLength']; exact hLongMiddle)
          (by have h := congrArg List.length hCentralLeft; simp only [List.length_append] at h; omega)
          (by have h := congrArg List.length hCentralLeft; simp only [List.length_append] at h ⊢; omega)
          (hNoFifteen turnLeftCap hTurnLeftFree) (hNoFifteen turnRightCap hTurnRightFree)).1
        have hPGeometry := rank_fractional_interval_intersection_lt m n hm hn hbound (r + 1) (by omega)
          (fun i hi => (hprev i (by omega)).toRankCoreHypotheses) zRoot hZRelator zExponent 15 (by omega)
          U.toWord zLeft zBody zRight [] turnP.toWord
          (turnLeftCap.toWord ++ turnMiddle ++ turnRightCap.toWord ++ turnTail) hZActualWord
          (by simpa only [List.nil_append, List.append_assoc] using hTurnWord) hZFraction (hNoFifteen turnP hTurnPrefixFree)
        have hOwnGeometry := rank_fractional_interval_intersection_lt m n hm hn hbound (r + 1) (by omega)
          (fun i hi => (hprev i (by omega)).toRankCoreHypotheses) zRoot hZRelator zExponent 30 (by omega)
          U.toWord zLeft zBody zRight
          (turnP.toWord ++ turnLeftCap.toWord ++ turnMiddle ++ turnRightCap.toWord) ownTail
          (oldTail ++ endTail) hZActualWord
          (by simpa only [beforeTail, List.append_assoc] using hBeforeTailWord) hZFraction hOwnNoThirty
        simp only [List.length_nil, List.length_append, Nat.zero_add, Nat.max_zero] at hPGeometry hOwnGeometry
        simp only [beforeTail, List.length_append]
        omega
      · have hMiddleShort : turnMiddle.length < 16 * canonicalRoot⁻¹.toWord.length := by
          simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using (show turnMiddle.length <
            16 * canonicalRoot.toWord.length by omega)
        have hVNo (b' : FreeGroup (Fin m)) (hb' : b' ^ n ∈ relators n (r + 1)) :
            ¬(List.replicate 16 b'.toWord).flatten <:+: turnMiddle :=
          not_rank_power_in_short_fractional m n hm hn hbound (r + 1) (by omega)
            (fun i hi => (hprev i (by omega)).toRankCoreHypotheses) canonicalRoot⁻¹ hInverseRelator
            turnMiddle n 16 (by omega) hMiddlePeriod hMiddleShort b' hb'
        have hFree (b' : FreeGroup (Fin m)) (hb' : b' ^ n ∈ relators n (r + 1)) :
            ¬(List.replicate 91 b'.toWord).flatten <:+: beforeTail := by
          have h₀ := not_replicate_infix_append b'.toWord turnP.toWord turnLeftCap.toWord 15 15
            (hNoFifteen turnP hTurnPrefixFree b' hb') (hNoFifteen turnLeftCap hTurnLeftFree b' hb')
          have h₁ := not_replicate_infix_append b'.toWord (turnP.toWord ++ turnLeftCap.toWord)
            turnMiddle 30 16 h₀ (hVNo b' hb')
          have h₂ := not_replicate_infix_append b'.toWord ((turnP.toWord ++ turnLeftCap.toWord) ++ turnMiddle)
            turnRightCap.toWord 46 15 h₁ (hNoFifteen turnRightCap hTurnRightFree b' hb')
          have h₃ := not_replicate_infix_append b'.toWord
            (((turnP.toWord ++ turnLeftCap.toWord) ++ turnMiddle) ++ turnRightCap.toWord)
            ownTail 61 30 h₂ (hOwnNoThirty b' hb')
          simpa only [beforeTail, List.append_assoc] using h₃
        exact hBeforeBoundOfFree 91 (by omega) hFree
  have hEndNoFifteen (b' : FreeGroup (Fin m)) (hb' : b' ^ n ∈ relators n (r + 1)) :
      ¬(List.replicate 15 b'.toWord).flatten <:+: endTail :=
    not_rank_power_fifteen_in_free_fragment n (r + 1) (by omega) (by omega) canonicalEndCap
      (by simpa only [Nat.add_sub_cancel] using hCanonicalEndCapFree) endTail hEndTailInCap b' hb'
  have hEndGeometry := rank_fractional_interval_intersection_lt m n hm hn hbound (r + 1) (by omega)
    (fun i hi => (hprev i (by omega)).toRankCoreHypotheses) zRoot hZRelator zExponent 15 (by omega)
    U.toWord zLeft zBody zRight (beforeTail ++ oldTail) endTail [] hZActualWord
    (by simpa only [List.append_nil, List.append_assoc] using hBeforeTailWord) hZFraction hEndNoFifteen
  have hZTotal := congrArg List.length hZActualWord
  have hOutputTotal := congrArg List.length hBeforeTailWord
  simp only [List.length_append] at hZTotal hOutputTotal hEndGeometry
  have hMeetLeft : beforeTail.length ≤ zLeft.length + zBody.length := by omega
  have hMeetRight : zLeft.length ≤ beforeTail.length + oldTail.length := by omega
  obtain ⟨zBeforeOld, longTrace, zAfterOld, hBodyTrace, hTraceBefore, hTraceOld, hTraceAfter,
    hTraceStart, hTraceEnd⟩ := exists_positioned_three_intersection U.toWord zLeft zBody zRight
      beforeTail oldTail endTail hZActualWord hBeforeTailWord hMeetLeft hMeetRight
  have hBeforeShort : zBeforeOld.length < 91 * zRoot.toWord.length := by omega
  have hAfterInBody : zAfterOld <:+: zBody :=
    ⟨zBeforeOld ++ longTrace, [], by simpa only [List.append_nil, List.append_assoc] using hBodyTrace.symm⟩
  have hAfterShort := rank_fractional_infix_length_lt_of_powerFreeModulo m n hm hn hbound (r + 1)
    (by omega) (fun i hi => (hprev i (by omega)).toRankCoreHypotheses) zRoot canonicalEndCap
    hZRelator 15 zExponent (by simpa only [Nat.add_sub_cancel] using hCanonicalEndCapFree)
    zAfterOld (hTraceAfter.trans hEndTailInCap) (hAfterInBody.trans hZFraction.isInfix)
  have hTraceLength := congrArg List.length hBodyTrace
  simp only [List.length_append] at hTraceLength
  have hTraceLong : 78 * zRoot.toWord.length ≤ longTrace.length := by omega
  have hTraceInBody : longTrace <:+: zBody :=
    ⟨zBeforeOld, zAfterOld, hBodyTrace.symm⟩
  have hTracePeriod : longTrace <:+: (List.replicate zExponent zRoot.toWord).flatten :=
    hTraceInBody.trans hZFraction.isInfix
  have hTraceInOriginalTail : longTrace <:+: actualTail := hTraceOld.trans hOldTailInOriginal
  have hTraceInOriginalPeriod : longTrace <:+: D.toWord := hTraceInOriginalTail.trans
    (show actualTail <:+: D.toWord from ⟨u, [], by simpa only [List.append_nil] using hDword.symm⟩)
  have hZRootPositive : 0 < zRoot.toWord.length := List.length_pos_iff.mpr (fun h =>
    (root_properties_of_pow_mem_relators n (r + 1) (by omega) (by omega) zRoot hZRelator).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h))
  have hLongTracePositive : 0 < longTrace.length := by omega
  have hOldTailPositive : 0 < oldTail.length := lt_of_lt_of_le hLongTracePositive hTraceOld.length_le
  have hRetainedTailPositive : 0 < retainedTail.length :=
    lt_of_lt_of_le hOldTailPositive (List.drop_suffix _ retainedTail).length_le
  have hOriginalEndBeforeMiddle : (matchedTrace ++ matchedRest).length < normalizedMiddle.length := by
    exact Nat.sub_pos_iff_lt.mp (by simpa only [retainedTail, List.length_drop] using hRetainedTailPositive)
  have hCanonicalEndBeforeMiddle : (matchedTrace ++ canonicalAfter).length < normalizedMiddle.length := by
    have hMin : min (matchedTrace ++ canonicalAfter).length normalizedMiddle.length < normalizedMiddle.length := by
      rw [← hMatchedRightEndpoint, Nat.min_eq_left hOriginalEndBeforeMiddle.le]
      exact hOriginalEndBeforeMiddle
    exact (min_lt_iff.mp hMin).resolve_right (lt_irrefl _)
  have hOriginalEndCapEq : originalEndCap = sourceRightCap := by
    apply FreeGroup.toWord_injective
    simpa only [Nat.sub_eq_zero_of_le hOriginalEndBeforeMiddle.le, List.drop_zero] using hOriginalEndCapWord
  have hCanonicalEndCapEq : canonicalEndCap = normalizedRightCap := by
    apply FreeGroup.toWord_injective
    simpa only [Nat.sub_eq_zero_of_le hCanonicalEndBeforeMiddle.le, List.drop_zero] using hCanonicalEndCapWord
  have hEndTailWhole : endTail = normalizedRightCap.toWord := by
    have hCut : turnTailCut < canonicalBody.length + retainedTail.length := by
      have hSub : turnTailCut - canonicalBody.length < retainedTail.length :=
        Nat.sub_pos_iff_lt.mp (by simpa only [oldTail, List.length_drop] using hOldTailPositive)
      by_cases hBefore : canonicalBody.length ≤ turnTailCut
      · exact (Nat.sub_lt_iff_lt_add' hBefore).mp hSub
      · exact (Nat.lt_of_not_ge hBefore).trans_le (Nat.le_add_right _ _)
    simp only [endTail, Nat.sub_eq_zero_of_le hCut.le, List.drop_zero, hCanonicalEndCapEq]
  let originalTailPrefix := u ++ retainedTail.take (turnTailCut - canonicalBody.length)
  have hOriginalRetainedWord : D.toWord = originalTailPrefix ++ oldTail ++ sourceRightCap.toWord := by
    rw [hDword, hOriginalTailExact, hOriginalEndCapEq]
    simpa only [originalTailPrefix, oldTail, List.append_assoc] using
      congrArg (fun w => u ++ w ++ sourceRightCap.toWord)
        (List.take_append_drop (turnTailCut - canonicalBody.length) retainedTail).symm
  have hOutputRetainedWord : U.toWord = beforeTail ++ oldTail ++ normalizedRightCap.toWord := by
    simpa only [hEndTailWhole] using hBeforeTailWord
  have hMatchedEndCapClass : f sourceRightCap = f normalizedRightCap := by
    have h := hRightCapClass
    rw [show r + 1 - 1 = r by omega] at h
    exact h
  have hOriginalRetainedGroup : D = FreeGroup.mk originalTailPrefix * FreeGroup.mk oldTail * sourceRightCap := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord, mul_assoc] using
      congrArg FreeGroup.mk hOriginalRetainedWord
  have hOutputRetainedGroup : U = FreeGroup.mk beforeTail * FreeGroup.mk oldTail * normalizedRightCap := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord, mul_assoc] using
      congrArg FreeGroup.mk hOutputRetainedWord
  have hUOldClass : f U = f ((a ^ n)⁻¹ * D) := by
    rw [hU]
    exact rankCanonicalForm_preserves_coset old _
  have hRetainedPrefixClass : f (FreeGroup.mk beforeTail) =
      f ((a ^ n)⁻¹ * FreeGroup.mk originalTailPrefix) := by
    apply mul_right_cancel (b := f (FreeGroup.mk oldTail) * f normalizedRightCap)
    have h := hUOldClass
    rw [hOriginalRetainedGroup, hOutputRetainedGroup] at h
    simpa only [map_mul, mul_assoc, hMatchedEndCapClass] using h
  let smoothHead := FreeGroup.reduceCyclically.conjugator U.toWord ++ smoothD₂.toWord
  let smoothTail := smoothD₁.toWord ++ FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator U.toWord)
  have hSmoothWord : U.toWord = smoothHead ++ middle ++ smoothTail := hSmoothingWord
  have hSmoothTotal := congrArg List.length hSmoothWord
  simp only [List.length_append] at hSmoothTotal
  have hSmoothStart : smoothHead.length < beforeTail.length + oldTail.length := by
    by_contra hAfter
    have hInside : middle <:+: endTail := isInfix_of_literal_interval_containment U.toWord
      smoothHead middle smoothTail (beforeTail ++ oldTail) endTail [] hSmoothWord
      (by simpa only [List.append_nil, List.append_assoc] using hBeforeTailWord)
      (by simp only [List.length_append]; omega)
      (by simp only [List.length_append]; omega)
    exact hEndNoFifteen c hcrel (hProtected.trans hInside)
  have hSmoothingArc : ∃ arcBefore commonArc arcAfter : List (Fin m × Bool),
      middle = arcBefore ++ commonArc ++ arcAfter ∧
      arcBefore <:+: beforeTail ∧ commonArc <:+: oldTail ∧ arcAfter <:+: endTail ∧
      (commonArc ≠ [] →
        smoothHead.length + arcBefore.length = max smoothHead.length beforeTail.length ∧
        smoothHead.length + arcBefore.length + commonArc.length =
          min (smoothHead.length + middle.length) (beforeTail.length + oldTail.length)) := by
    by_cases hMeet : beforeTail.length ≤ smoothHead.length + middle.length
    · obtain ⟨arcBefore, commonArc, arcAfter, hParts, hBefore, hCommon, hAfter, hStart, hEnd⟩ :=
        exists_positioned_three_intersection U.toWord smoothHead middle smoothTail beforeTail oldTail
          endTail hSmoothWord hBeforeTailWord hMeet hSmoothStart.le
      exact ⟨arcBefore, commonArc, arcAfter, hParts, hBefore, hCommon, hAfter, fun _ => ⟨hStart, hEnd⟩⟩
    · have hInside : middle <:+: beforeTail := isInfix_of_literal_interval_containment U.toWord
        smoothHead middle smoothTail [] beforeTail (oldTail ++ endTail) hSmoothWord
        (by simpa only [List.nil_append, List.append_assoc] using hBeforeTailWord)
        (by simp only [List.length_nil]; omega) (by simp only [List.length_nil, Nat.zero_add]; omega)
      exact ⟨middle, [], [], by simp only [List.append_nil], hInside, List.nil_infix, List.nil_infix,
        fun h => False.elim (h rfl)⟩
  obtain ⟨arcBefore, commonArc, arcAfter, hSmoothingParts, hArcBefore, hCommonArc, hArcAfter,
    hCommonArcPosition⟩ := hSmoothingArc
  have hCommonArcInOriginal : commonArc <:+: D.toWord := hCommonArc.trans
    (hOldTailInOriginal.trans
      (show actualTail <:+: D.toWord from ⟨u, [], by simpa only [List.append_nil] using hDword.symm⟩))
  have hActualPeriodArc : List.IsRotated
      (smoothD₃.toWord ++ arcBefore ++ commonArc ++ arcAfter) C.toWord := by
    simpa only [hSmoothingParts, List.append_assoc] using hCrotation
  have hProtectedSourceArc (g : FreeGroup (Fin m)) (hg : g ^ n ∈ relators n (r + 1))
      (hMarker : (List.replicate 15 g.toWord).flatten <:+: commonArc) :
      ∃ H before after T outputMiddle : List (Fin m × Bool), ∃ B' : FreeGroup (Fin m),
        L = H ++ (List.replicate 15 g.toWord).flatten ++ before ∧
        R = after ++ (List.replicate 15 g.toWord).flatten ++ T ∧
        IsRankTurn n (r + 1) A B' ∧
        B' = rankCanonicalForm n r (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R) ∧
        B'.toWord = H ++ (List.replicate 15 g.toWord).flatten ++ outputMiddle ++
          (List.replicate 15 g.toWord).flatten ++ T ∧
        List.IsRotated ((List.replicate 15 g.toWord).flatten ++ before ++ u ++ after) D.toWord ∧
        List.IsRotated ((List.replicate 15 g.toWord).flatten ++ outputMiddle) C.toWord := by
    have hG := root_properties_of_pow_mem_relators n (r + 1) (by omega) (by omega) g hg
    have hGnot : g ^ n ∉ (⋃ i ≤ r, relators n i) := by
      simpa only [Nat.add_sub_cancel] using
        relator_not_mem_earlier_of_definition n (r + 1) (by omega) (by omega) (g ^ n) hg
    have hSquareMiddle : (rankCanonicalForm n r (U ^ 2)).toWord =
        smoothHead ++ middle ++ smoothD₃.toWord ++ middle ++ smoothTail := by
      simpa only [smoothHead, smoothTail, List.replicate_one, List.flatten_singleton,
        List.append_assoc] using hSamePowerFamily 1
    exact exists_original_rank_turn_of_positioned_smoothing_arc_guard old
      A D U C a g sourceRightCap normalizedRightCap smoothD₃ hG.1 hGnot hmark.canonical
      L u R actualTail (retainedTail.take (turnTailCut - canonicalBody.length))
      beforeTail oldTail smoothHead smoothTail middle arcBefore commonArc arcAfter
      J hmark.maximal hmark.relator hmark.fractional hDword
      (show D.toWord <:+ L from ⟨previousPrefix, hPreviousPrefix⟩) hNextTail
      (by simpa only [originalTailPrefix] using hOriginalRetainedWord)
      hOutputRetainedWord hSmoothWord hSmoothingParts hCommonArcPosition hMarker hSquareMiddle
      (by simpa only [originalTailPrefix] using hRetainedPrefixClass) hMatchedEndCapClass hCrotation
  have hRawPeriod : ∃ rawRoot : FreeGroup (Fin m), ∃ rawPower : ℕ,
      rawRoot ^ n ∈ relators n (r + 1) ∧ rawRoot.toWord.length = canonicalRoot.toWord.length ∧
        rawCanonical.toWord <+: (List.replicate rawPower rawRoot.toWord).flatten := by
    by_cases hNegative : canonicalBody.length ≤ n * canonicalRoot.toWord.length
    · refine ⟨canonicalRoot⁻¹, n, ?_, ?_, ?_⟩
      · simpa only [inv_pow] using relators_inv_of_core n (r + 1) (by omega) (by omega)
          (fun i hi => (hprev i (by omega)).toRankCoreHypotheses)
          (canonicalRoot ^ n) hCanonicalRelator
      · simp only [FreeGroup.toWord_inv, FreeGroup.invRev_length]
      · exact (complement_prefix_and_length canonicalRoot hCanonicalRoot.2 n canonicalBody
          canonicalPower hCanonicalFraction hNegative rawCanonical rfl).1
    · obtain ⟨rawPower, hperiod, _, _⟩ := positive_complement_word_prefix_and_deletion
        canonicalRoot hCanonicalRoot.2 hCanonicalNonempty n canonicalPower canonicalBody
        hCanonicalFraction (by omega) rawCanonical rfl
      exact ⟨canonicalRoot, rawPower, hCanonicalRelator, rfl, hperiod⟩
  obtain ⟨rawRoot, rawPower, hRawRelator, hRawRootLength, hRawFraction⟩ := hRawPeriod
  have hOnlyOneFraction : turnMiddle = [] ∨ ownTail = [] := by
    have hOwnEmpty (hSmall : turnTail.length ≤ canonicalRight.length) : ownTail = [] := by
      apply List.length_eq_zero_iff.mp
      simp only [ownTail, List.length_drop, turnTailCut, List.length_append]
      omega
    rcases hTurnCases with hEmpty | hPositive | hNegative
    · exact Or.inl hEmpty
    · exact Or.inr (hOwnEmpty (by rw [hPositive.2.1]))
    · obtain ⟨d₁, d₂, e₁, e₂, _hD, _hE, _hLeft, hRight, _hRaw, _hLength⟩ := hNegative
      exact Or.inr (hOwnEmpty (by rw [hRight, List.length_append]; omega))
  by_cases hMarker : ∃ g : FreeGroup (Fin m),
      g ^ n ∈ relators n (r + 1) ∧ (List.replicate 15 g.toWord).flatten <:+: commonArc
  · obtain ⟨g, hg, hGuard⟩ := hMarker
    obtain ⟨H, before, after, T, outputMiddle, B', hLeftGuard, hRightGuard, hTurn,
      hTurnValue, hOutputGuards, hSourcePeriod, hTargetPeriod⟩ := hProtectedSourceArc g hg hGuard
    have hG := root_properties_of_pow_mem_relators n (r + 1) (by omega) (by omega) g hg
    have hGnot : g ^ n ∉ (⋃ i ≤ r, relators n i) := by
      simpa only [Nat.add_sub_cancel] using
        relator_not_mem_earlier_of_definition n (r + 1) (by omega) (by omega) (g ^ n) hg
    exact guarded_original_short_turn_period_cut_cost m n hm hn hbound r
      (fun i hi => (hprev i hi).toRankCoreHypotheses)
      A B' D C a g hG.1 hGnot hmark.canonical L u R J hmark.maximal hmark.relator
      hmark.fractional hmark.large hRawUpper H before after T outputMiddle
      hLeftGuard hRightGuard hTurnValue hOutputGuards hSourcePeriod hTargetPeriod hC.cyclicallyReduced
  · classical
    have hCommonFree (g : FreeGroup (Fin m)) (hg : g ^ n ∈ relators n (r + 1)) :
        ¬(List.replicate 15 g.toWord).flatten <:+: commonArc := by
      intro hIn
      exact hMarker ⟨g, hg, hIn⟩
    have hFreePieces :
        ∀ F ∈ [smoothD₃.toWord, turnP.toWord, turnLeftCap.toWord, turnRightCap.toWord, commonArc, arcAfter],
          ∀ g : FreeGroup (Fin m), g ^ n ∈ relators n (r + 1) →
            ¬(List.replicate 15 g.toWord).flatten <:+: F := by
      intro F hF
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hNoFifteen smoothD₃ hSmoothingTriangle.free.2.2
      · exact hNoFifteen turnP hTurnPrefixFree
      · exact hNoFifteen turnLeftCap hTurnLeftFree
      · exact hNoFifteen turnRightCap hTurnRightFree
      · exact hCommonFree
      · intro g hg hIn
        exact hEndNoFifteen g hg (hIn.trans hArcAfter)
    have hpackets := exists_short_complement_zero_credit_budget_of_marker_free_arc m n hm hn hbound
      (r + 1) (by omega) (fun i hi => (hprev i (by omega)).toRankCoreHypotheses)
      D C a u actualTail hC.cyclicallyReduced hOldMark hSourceRemoved.le
      smoothD₃.toWord turnP.toWord turnLeftCap.toWord turnMiddle turnRightCap.toWord ownTail
      arcBefore commonArc arcAfter
      (by simpa only [beforeTail, List.append_assoc] using hArcBefore)
      hActualPeriodArc hFreePieces rawRoot canonicalRoot hRawRelator hCanonicalRelator rawPower canonicalPower
      (hTurnMiddleInRaw.trans hRawFraction.isInfix) hOwnTailInFraction
      (by rw [hRawRootLength]; exact hTurnMiddleInRaw.length_le.trans_lt hCanonicalRaw)
      hOwnTailShort hOnlyOneFraction
    intro targetCut
    obtain ⟨j, credit, birth, loss, hbudget, _hbirth, _hloss, _hcredit, _htraces⟩ := hpackets targetCut
    refine ⟨j, ?_⟩
    have hcost := hbudget.cost_le
    have hconstant : (n : ℚ) - 138 - 418 = (n : ℚ) - 556 := by ring
    simpa only [hconstant] using hcost

end ART

