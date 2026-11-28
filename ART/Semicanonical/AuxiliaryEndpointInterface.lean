module

public import ART.Semicanonical.ProductPreparationInterface

/-! # Actual auxiliary endpoints for the full equivalence-domain input band

The operation's carrier still has bound n/2+61. Intermediate representatives
of its defining equivalence have bound n/2+92, so their prepared endpoints
must be constructed before iterating the one-input comparison.
-/

@[expose] public section

namespace ART

/-- All inputs and the endpoint are parameters. The history is the same
actual prepared seam followed by high refinement; it has no invented common
intermediate band. Endpoint existence and compatibility are proof obligations. -/
structure RankAuxiliaryPreparedEndpointHypotheses (m n s : ℕ)
    (A B D : FreeGroup (Fin m)) : Prop where
  left : A ∈ canonicalWords n (s - 1)
  right : B ∈ canonicalWords n (s - 1)
  left_bounded : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 92) A
  right_bounded : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 92) B
  canonical : D ∈ canonicalWords n (s - 1)
  bounded : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61) D
  history : ∃ p₀ q₀ X C L Q R U V : FreeGroup (Fin m),
    RankPreparedProductHypotheses m n s ((n : ℚ) / 2 + 92)
      A B p₀ q₀ X C L Q R U V ∧
    Relation.ReflTransGen (IsRankTurnAtLeast n s ((n : ℚ) / 2 + 30)) C D

end ART
