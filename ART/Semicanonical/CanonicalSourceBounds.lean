module

public import ART.Semicanonical.WinnerRunIngredients

/-! # The existing winner bound on a canonical source -/

@[expose] public section

namespace ART

/-- Read the canonical set's image definition and apply the already proved
finite-run output bound. This uses no current-rank representative or geometry
realization, and supplies the domain for an actual run on a canonical end word. -/
theorem canonical_source_previous_rank_and_winner_bound
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 557 ≤ n)
    (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n s) :
    A ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) A := by
  obtain ⟨B, hB, hsmall, hOutput⟩ :=
    (canonicalWords_succ_iff_winner_output n s hs A).mp hA
  have hmu : ¬HasLargeRankPower n s ((n : ℚ) - 123) B := by
    intro h
    apply hsmall
    apply h.mono_threshold
    have hnQ : (557 : ℚ) ≤ n := Nat.cast_le.mpr hbound
    linarith only [hnQ]
  have hResult := (rank_winner_output_laws_of_runs m n hm hn hbound s hs triangles hprev).output_properties
    B A hB hmu hOutput
  exact ⟨hResult.1, hResult.2.1⟩

/-- A canonical source is in the same explicit mu-domain used by the existing
run constructor. The strict end-window proof can therefore construct its run
before attempting any local scan or admissibility correspondence. -/
theorem canonical_source_in_winner_run_domain
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 557 ≤ n)
    (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n s) :
    A ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) - 123) A := by
  obtain ⟨hOld, hBound⟩ := canonical_source_previous_rank_and_winner_bound
    m n hm hn hbound s hs triangles hprev A hA
  refine ⟨hOld, fun h => hBound (h.mono_threshold ?_)⟩
  have hnQ : (557 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  linarith only [hnQ]

end ART
