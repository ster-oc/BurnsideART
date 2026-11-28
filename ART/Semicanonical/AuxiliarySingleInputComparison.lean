module

public import ART.Semicanonical.AuxiliarySingleInputCommonSource
public import ART.Semicanonical.HighChainConfluence
public import ART.Turns.AuxiliaryHighTurns

/-! # One-input seam comparisons before iteration on equivalence chains

Inputs have the full 92 band required for intermediate representatives.
Outputs are actual prepared/refined endpoints in the 61 carrier band.
The equality case includes independence of the two terminal histories.
-/

@[expose] public section

namespace ART

/-- Higher: compare one actual left-input turn with the shrinking seam
histories. Include retained, fully cancelled and crossed occurrences and
independence of terminal choices, before any auxiliary operation is lifted. -/
theorem rank_auxiliary_endpoints_equivalent_of_left_input_step (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 557 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A A' B D E : FreeGroup (Fin m))
    (hsource : A = A' ∨ IsRankTurnAtLeast n s 15 A A')
    (hD : RankAuxiliaryPreparedEndpointHypotheses m n s A B D)
    (hE : RankAuxiliaryPreparedEndpointHypotheses m n s A' B E) :
    IsSemicanonicalTurnEquivalent n s D E := by
  have hcores : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hsourceHigh : A = A' ∨
      (IsRankTurnAtLeast n s 140 A A' ∧ IsRankTurnAtLeast n s 140 A' A) := by
    rcases hsource with heq | hturn
    · exact Or.inl heq
    · exact Or.inr (hturn.high_of_auxiliary_endpoint_bounds m n hm hn hbound s (by omega)
        hcores A A' hD.left_bounded hE.left_bounded)
  obtain ⟨Z, hZ, hsmallZ, hZD, hZE⟩ :=
    exists_rank_auxiliary_single_input_comparison_mu_source m n hm hn hbound s hs
      triangles hprev A A' B B D E (Or.inr ⟨rfl, hsourceHigh⟩) hD hE
  exact semicanonical_equivalent_of_two_high_turn_chains m n hm hn hbound s (by omega)
    hcores Z D E hZ hsmallZ hD.bounded hE.bounded hZD hZE

/-- Higher: the corresponding right-input comparison. Its proof must
transport the same actual seam data under inversion, or prove the mirrored
cuts directly. A pointwise unrelated inverse witness is insufficient. -/
theorem rank_auxiliary_endpoints_equivalent_of_right_input_step (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 557 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A B B' D E : FreeGroup (Fin m))
    (hsource : B = B' ∨ IsRankTurnAtLeast n s 15 B B')
    (hD : RankAuxiliaryPreparedEndpointHypotheses m n s A B D)
    (hE : RankAuxiliaryPreparedEndpointHypotheses m n s A B' E) :
    IsSemicanonicalTurnEquivalent n s D E := by
  have hcores : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hsourceHigh : B = B' ∨
      (IsRankTurnAtLeast n s 140 B B' ∧ IsRankTurnAtLeast n s 140 B' B) := by
    rcases hsource with heq | hturn
    · exact Or.inl heq
    · exact Or.inr (hturn.high_of_auxiliary_endpoint_bounds m n hm hn hbound s (by omega)
        hcores B B' hD.right_bounded hE.right_bounded)
  obtain ⟨Z, hZ, hsmallZ, hZD, hZE⟩ :=
    exists_rank_auxiliary_single_input_comparison_mu_source m n hm hn hbound s hs
      triangles hprev A A B B' D E (Or.inl ⟨rfl, hsourceHigh⟩) hD hE
  exact semicanonical_equivalent_of_two_high_turn_chains m n hm hn hbound s (by omega)
    hcores Z D E hZ hsmallZ hD.bounded hE.bounded hZD hZE

end ART
