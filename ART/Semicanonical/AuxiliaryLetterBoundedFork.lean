module

public import ART.Semicanonical.AuxiliaryLetterCommonCompletion

/-! # The bounded fork where the two actual letter seam histories separate -/

@[expose] public section

namespace ART

/-- Higher: synchronize the two selected shrinking seam histories until
their first unmatched turn or an empty remaining history. At that point
construct one old canonical mu-bounded word with actual high paths to the
appended first preparation and the prescribed refined second endpoint.
The original unbounded prefixes need no common working band. -/
theorem exists_rank_appended_preparation_bounded_fork (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 557 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A B F : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61) X})
    (hA : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) A.val)
    (hB : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) B.val)
    (x : Fin m × Bool) (hx : FreeGroup.mk [x] ∈ canonicalWords n (s - 1))
    (p q X C L Q R U V p' q' X' C' L' Q' R' U' V' : FreeGroup (Fin m))
    (hprepared : RankPreparedProductHypotheses m n s ((n : ℚ) / 2 + 92)
      A.val B.val p q X C L Q R U V)
    (hprepared' : RankPreparedProductHypotheses m n s ((n : ℚ) / 2 + 92)
      A.val (rankCanonicalForm n (s - 1) (B.val * FreeGroup.mk [x]))
      p' q' X' C' L' Q' R' U' V')
    (hpath' : Relation.ReflTransGen (IsRankTurnAtLeast n s ((n : ℚ) / 2 + 30)) C' F.val) :
    ∃ W : FreeGroup (Fin m), W ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) - 123) W ∧
      Relation.ReflTransGen (IsRankTurnAtLeast n s 140) W
        (rankCanonicalForm n (s - 1) (C * FreeGroup.mk [x])) ∧
      Relation.ReflTransGen (IsRankTurnAtLeast n s 140) W F.val := by
  have hcores : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hnQ : (557 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  have hletter := not_hasLargeRankPower_normalized_mul_letter m n hm hn hbound s
    (by omega) hcores ((n : ℚ) / 2 + 92 + 46) (by linarith only [hnQ])
    C hprepared.canonical hprepared.bounded x hx
  have hletterMu : ¬HasLargeRankPower n s ((n : ℚ) - 123)
      (rankCanonicalForm n (s - 1) (C * FreeGroup.mk [x])) := by
    intro hlarge
    exact hletter (hlarge.mono_threshold (by linarith only [hnQ]))
  have hsecondMu : ¬HasLargeRankPower n s ((n : ℚ) - 123) C' := by
    intro hlarge
    exact hprepared'.bounded (hlarge.mono_threshold (by linarith only [hnQ]))
  obtain ⟨H, _hH, _hHsmall, hletterH, hsecondH⟩ :=
    exists_rank_appended_preparations_small_common_completion m n hm hn hbound s hs
      triangles hprev A B hA hB x hx p q X C L Q R U V
        p' q' X' C' L' Q' R' U' V' hprepared hprepared'
  have hsecondF : Relation.ReflTransGen (IsRankTurnAtLeast n s 140) C' F.val :=
    Relation.ReflTransGen.mono (fun _ _ hstep =>
      hstep.mono_threshold (by linarith only [hnQ])) _ _ hpath'
  have hHF := high_turn_chain_of_two_high_chains_to_small_endpoint m n hm hn hbound s
    (by omega) hcores C' H F.val hprepared'.canonical hsecondMu F.property.2 hsecondH hsecondF
  exact ⟨rankCanonicalForm n (s - 1) (C * FreeGroup.mk [x]),
    rankCanonicalForm_mem (hcores (s - 1) le_rfl) _, hletterMu,
    Relation.ReflTransGen.refl, hletterH.trans hHF⟩

end ART
