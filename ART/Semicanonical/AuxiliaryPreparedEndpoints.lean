module

public import ART.Semicanonical.ProductPreparation
public import ART.Semicanonical.Refinement

/-! # Actual prepared products and high-refined endpoints before quotient lifting -/

@[expose] public section

namespace ART

/-- The old selected triangle and the already proved preparation supply an
actual wide-band seam history for every pair in the auxiliary carrier. -/
theorem exists_rank_auxiliary_preparation (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 557 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (A B : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61) X}) :
    ∃ p₀ q₀ X C L Q R U V : FreeGroup (Fin m),
      RankPreparedProductHypotheses m n s ((n : ℚ) / 2 + 92)
        A.val B.val p₀ q₀ X C L Q R U V := by
  rcases hselected : triangles (s - 1) A.val B.val with ⟨p₀, q₀, X, e₁, e₂, e₃⟩
  obtain ⟨C, L, Q, R, U, V, hprepared⟩ :=
    exists_semicanonical_product_preparation_of_bounds m n hm hn hbound s hs hprev
      ((n : ℚ) / 2 + 92) (by linarith) le_rfl
      A.val B.val p₀ q₀ X e₁ e₂ e₃ A.property.1 B.property.1
      (fun h => A.property.2 (h.mono_threshold (by linarith)))
      (fun h => B.property.2 (h.mono_threshold (by linarith))) hselected
  exact ⟨p₀, q₀, X, C, L, Q, R, U, V, hprepared⟩

/-- A chosen prepared product admits the required high-turn descent to the
carrier. Its intermediate bounds are n/2+169, not the smaller auxiliary
equivalence band. Only the endpoints are asserted to belong to the carrier. -/
theorem exists_rank_auxiliary_prepared_endpoint (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 557 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (A B : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61) X}) :
    ∃ D : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61) X},
    ∃ p₀ q₀ X C L Q R U V : FreeGroup (Fin m),
      RankPreparedProductHypotheses m n s ((n : ℚ) / 2 + 92)
        A.val B.val p₀ q₀ X C L Q R U V ∧
      Relation.ReflTransGen (IsRankTurnAtLeast n s ((n : ℚ) / 2 + 30)) C D.val := by
  obtain ⟨p₀, q₀, X, C, L, Q, R, U, V, hprepared⟩ :=
    exists_rank_auxiliary_preparation m n hm hn hbound s hs hprev A B
  have hnQ : (557 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  obtain ⟨D, hD, hsmallD, hpath⟩ := exists_semicanonical_refinement_chain
    m n hm hn hbound s (by omega) hprev
    ((n : ℚ) / 2 + 30) ((n : ℚ) / 2 + 92 + 46)
    (by linarith) (by linarith) (by linarith only [hnQ])
    C hprepared.canonical hprepared.bounded
  have hsmall : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61) D := by
    simpa only [show (n : ℚ) / 2 + 30 + 31 = (n : ℚ) / 2 + 61 by ring] using hsmallD
  refine ⟨⟨D, hD, hsmall⟩, p₀, q₀, X, C, L, Q, R, U, V, hprepared, ?_⟩
  exact Relation.ReflTransGen.mono
    (r := fun E F => ¬HasLargeRankPower n s ((n : ℚ) / 2 + 92 + 46 + 31) E ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 92 + 46 + 31) F ∧
        IsRankTurnAtLeast n s ((n : ℚ) / 2 + 30) E F)
    (fun _ _ hstep => hstep.2.2) C D hpath

end ART
