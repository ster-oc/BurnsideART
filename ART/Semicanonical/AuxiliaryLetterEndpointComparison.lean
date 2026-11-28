module

public import ART.Semicanonical.AuxiliaryLetterCommonSource
public import ART.Semicanonical.HighChainConfluence

/-! # Comparing the two actual seam histories before the last letter -/

@[expose] public section

namespace ART

/-- Higher: compare the prepared product A*B, followed by a lambda
representative and its final letter, with the prepared product A*can(B*x).
All endpoints, both preparation histories and the actual representative
equivalence are retained. The conclusion is a bounded word-level chain;
it assumes no multiplication, associativity or auxiliary Group law. This is
the actual seam/letter commutation and terminal-history argument of the paper. -/
theorem rank_auxiliary_right_letter_prepared_endpoints_equivalent (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 557 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A B D F : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61) X})
    (hA : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) A.val)
    (hB : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) B.val)
    (x : Fin m × Bool)
    (hx : FreeGroup.mk [x] ∈ canonicalWords n (s - 1))
    (D₀ : FreeGroup (Fin m)) (hD₀ : D₀ ∈ canonicalWords n (s - 1))
    (hsmallD₀ : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) D₀)
    (hDD₀ : IsSemicanonicalTurnEquivalent n s D.val D₀)
    (p q X C L Q R U V p' q' X' C' L' Q' R' U' V' : FreeGroup (Fin m))
    (hprepared : RankPreparedProductHypotheses m n s ((n : ℚ) / 2 + 92)
      A.val B.val p q X C L Q R U V)
    (hpath : Relation.ReflTransGen (IsRankTurnAtLeast n s ((n : ℚ) / 2 + 30)) C D.val)
    (hprepared' : RankPreparedProductHypotheses m n s ((n : ℚ) / 2 + 92)
      A.val (rankCanonicalForm n (s - 1) (B.val * FreeGroup.mk [x]))
      p' q' X' C' L' Q' R' U' V')
    (hpath' : Relation.ReflTransGen (IsRankTurnAtLeast n s ((n : ℚ) / 2 + 30)) C' F.val) :
    IsSemicanonicalTurnEquivalent n s
      (rankCanonicalForm n (s - 1) (D₀ * FreeGroup.mk [x])) F.val := by
  have hcores : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  obtain ⟨Z, hZ, hsmallZ, hZE, hZF⟩ := exists_rank_auxiliary_letter_comparison_mu_source
    m n hm hn hbound s hs triangles hprev A B D F hA hB x hx D₀ hD₀ hsmallD₀ hDD₀
    p q X C L Q R U V p' q' X' C' L' Q' R' U' V' hprepared hpath hprepared' hpath'
  have hnQ : (557 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  have hsmallE : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61)
      (rankCanonicalForm n (s - 1) (D₀ * FreeGroup.mk [x])) := by
    have h := not_hasLargeRankPower_normalized_mul_letter m n hm hn hbound s
      (by omega) hcores ((n : ℚ) / 2 + 46) (by linarith only [hnQ])
      D₀ hD₀ hsmallD₀ x hx
    simpa only [show (n : ℚ) / 2 + 46 + 15 = (n : ℚ) / 2 + 61 by ring] using h
  exact semicanonical_equivalent_of_two_high_turn_chains m n hm hn hbound s (by omega) hcores
    Z (rankCanonicalForm n (s - 1) (D₀ * FreeGroup.mk [x])) F.val hZ hsmallZ hsmallE F.property.2 hZE hZF

end ART
