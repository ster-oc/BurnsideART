module

public import ART.Semicanonical.AuxiliaryLeftInputCommonCompletion

/-! # One bounded comparison point for a left-input seam change -/

@[expose] public section

namespace ART

/-- Higher: match the actual shrinking seam histories for one left-input
turn, or equal inputs with different terminal histories. Retained, cancelled,
crossed and empty-history cases all owe the SAME bounded comparison point
and actual directed paths to the prescribed endpoints. -/
theorem exists_rank_auxiliary_left_input_comparison_mu_source (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 557 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A A' B D E : FreeGroup (Fin m))
    (hsource : A = A' ∨
      (IsRankTurnAtLeast n s 140 A A' ∧ IsRankTurnAtLeast n s 140 A' A))
    (hD : RankAuxiliaryPreparedEndpointHypotheses m n s A B D)
    (hE : RankAuxiliaryPreparedEndpointHypotheses m n s A' B E) :
    ∃ Z : FreeGroup (Fin m), Z ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) - 123) Z ∧
      Relation.ReflTransGen (IsRankTurnAtLeast n s 140) Z D ∧
      Relation.ReflTransGen (IsRankTurnAtLeast n s 140) Z E := by
  have hcores : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hnQ : (557 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  have hDmu : ¬HasLargeRankPower n s ((n : ℚ) - 123) D := by
    intro hlarge
    exact hD.bounded (hlarge.mono_threshold (by linarith only [hnQ]))
  have hEmu : ¬HasLargeRankPower n s ((n : ℚ) - 123) E := by
    intro hlarge
    exact hE.bounded (hlarge.mono_threshold (by linarith only [hnQ]))
  obtain ⟨H, _hH, _hHsmall, hDH, hEH⟩ :=
    exists_rank_auxiliary_left_input_small_common_completion m n hm hn hbound s hs
      triangles hprev A A' B D E hsource hD hE
  have hHE := high_turn_chain_of_two_high_chains_to_small_endpoint m n hm hn hbound s
    (by omega) hcores E H E hE.canonical hEmu hE.bounded hEH Relation.ReflTransGen.refl
  exact ⟨D, hD.canonical, hDmu, Relation.ReflTransGen.refl, hDH.trans hHE⟩

end ART
