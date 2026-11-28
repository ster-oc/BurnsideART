module

public import ART.Semicanonical.AuxiliaryLeftInputCommonSource
public import ART.Semicanonical.AuxiliaryEndpointReverse

/-! # A common actual source for the two orientations of an input seam change -/

@[expose] public section

namespace ART

/-- Higher: match the actual preparation histories after changing one
input. In either orientation the supplied input turn and its actual inverse
are high. Construct ONE old canonical mu-bounded source with two actual high
paths to the prescribed endpoints. Include equality, retained, cancelled and
crossed seam cases. No common bound on the original histories is assumed. -/
theorem exists_rank_auxiliary_single_input_comparison_mu_source (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 557 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A A' B B' D E : FreeGroup (Fin m))
    (hsource :
      (A = A' ∧ (B = B' ∨
        (IsRankTurnAtLeast n s 140 B B' ∧ IsRankTurnAtLeast n s 140 B' B))) ∨
      (B = B' ∧ (A = A' ∨
        (IsRankTurnAtLeast n s 140 A A' ∧ IsRankTurnAtLeast n s 140 A' A))))
    (hD : RankAuxiliaryPreparedEndpointHypotheses m n s A B D)
    (hE : RankAuxiliaryPreparedEndpointHypotheses m n s A' B' E) :
    ∃ Z : FreeGroup (Fin m), Z ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) - 123) Z ∧
      Relation.ReflTransGen (IsRankTurnAtLeast n s 140) Z D ∧
      Relation.ReflTransGen (IsRankTurnAtLeast n s 140) Z E := by
  have hcores : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  rcases hsource with ⟨hAA', hBB'⟩ | ⟨hBB', hAA'⟩
  · subst A'
    have hsourceInv : B⁻¹ = B'⁻¹ ∨
        (IsRankTurnAtLeast n s 140 B⁻¹ B'⁻¹ ∧ IsRankTurnAtLeast n s 140 B'⁻¹ B⁻¹) := by
      rcases hBB' with heq | ⟨hforward, hbackward⟩
      · exact Or.inl (congrArg Inv.inv heq)
      · exact Or.inr ⟨hforward.inv m n hm hn hbound s (by omega) hcores,
          hbackward.inv m n hm hn hbound s (by omega) hcores⟩
    obtain ⟨W, hW, hsmallW, hWD, hWE⟩ :=
      exists_rank_auxiliary_left_input_comparison_mu_source m n hm hn hbound s hs
        triangles hprev B⁻¹ B'⁻¹ A⁻¹ D⁻¹ E⁻¹ hsourceInv
        (hD.reverse m n hm hn hbound s hs hcores)
        (hE.reverse m n hm hn hbound s hs hcores)
    refine ⟨W⁻¹, canonicalWords_inv (hcores (s - 1) le_rfl) W hW, ?_, ?_, ?_⟩
    · intro hlarge
      exact hsmallW (by
        simpa only [inv_inv] using hlarge.inv_of_core n s (by omega) (by omega) hcores)
    · simpa only [inv_inv] using
        rank_measured_turn_chain_inv m n hm hn hbound s (by omega) hcores hWD
    · simpa only [inv_inv] using
        rank_measured_turn_chain_inv m n hm hn hbound s (by omega) hcores hWE
  · subst B'
    exact exists_rank_auxiliary_left_input_comparison_mu_source m n hm hn hbound s hs
      triangles hprev A A' B D E hAA' hD hE

end ART
