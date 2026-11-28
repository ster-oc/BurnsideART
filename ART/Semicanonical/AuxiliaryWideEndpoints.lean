module

public import ART.Semicanonical.AuxiliaryEndpointInterface
public import ART.Semicanonical.ProductPreparation
public import ART.Semicanonical.Refinement

/-! # Actual small endpoints for equivalence-domain representatives -/

@[expose] public section

namespace ART

/-- Extend the existing endpoint construction to its actual input range.
Wide intermediate representatives are NOT asserted to belong to the narrow
auxiliary carrier. Their actual refined endpoint does belong to that carrier. -/
theorem exists_rank_auxiliary_wide_prepared_endpoint (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 557 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (s - 1)) (hB : B ∈ canonicalWords n (s - 1))
    (hsmallA : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 92) A)
    (hsmallB : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 92) B) :
    ∃ D : FreeGroup (Fin m), RankAuxiliaryPreparedEndpointHypotheses m n s A B D := by
  rcases hselected : triangles (s - 1) A B with ⟨p₀, q₀, X, e₁, e₂, e₃⟩
  obtain ⟨C, L, Q, R, U, V, hprepared⟩ :=
    exists_semicanonical_product_preparation_of_bounds m n hm hn hbound s hs hprev
      ((n : ℚ) / 2 + 92) (by linarith) le_rfl
      A B p₀ q₀ X e₁ e₂ e₃ hA hB hsmallA hsmallB hselected
  have hnQ : (557 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  obtain ⟨D, hD, hsmallD, hpath⟩ := exists_semicanonical_refinement_chain
    m n hm hn hbound s (by omega) hprev
    ((n : ℚ) / 2 + 30) ((n : ℚ) / 2 + 92 + 46)
    (by linarith) (by linarith) (by linarith only [hnQ])
    C hprepared.canonical hprepared.bounded
  have hsmall : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61) D := by
    simpa only [show (n : ℚ) / 2 + 30 + 31 = (n : ℚ) / 2 + 61 by ring] using hsmallD
  refine ⟨D, {
    left := hA
    right := hB
    left_bounded := hsmallA
    right_bounded := hsmallB
    canonical := hD
    bounded := hsmall
    history := ⟨p₀, q₀, X, C, L, Q, R, U, V, hprepared, ?_⟩ }⟩
  exact Relation.ReflTransGen.mono
    (r := fun E F => ¬HasLargeRankPower n s ((n : ℚ) / 2 + 92 + 46 + 31) E ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 92 + 46 + 31) F ∧
        IsRankTurnAtLeast n s ((n : ℚ) / 2 + 30) E F)
    (fun _ _ hstep => hstep.2.2) C D hpath

end ART
