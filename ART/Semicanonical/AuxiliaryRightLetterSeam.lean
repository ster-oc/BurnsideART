module

public import ART.Semicanonical.AuxiliaryPreparedEndpoints
public import ART.Semicanonical.AuxiliaryRefinement
public import ART.Semicanonical.AuxiliaryLetterEndpointComparison

/-! # The two actual seam histories with a last signed letter -/

@[expose] public section

namespace ART

/-- Higher: for two lambda-bounded representatives and one literal letter,
compare the actual prepared/refined seam histories. The operation's descent
packet is already available, but contains no associativity or Group law.
Track the inherited letter through every high seam turn and compare the
bounded terminal histories in the auxiliary relation, as in the paper's
first case of `associativity_in_scan`. -/
theorem rank_auxiliary_right_letter_assoc_of_lambda_representatives (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 557 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (hmul : RankAuxiliaryMulRealizationHypotheses m n s (rankAuxiliaryMul n s))
    (A B : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61) X})
    (hA : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) A.val)
    (hB : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) B.val)
    (x : Fin m × Bool)
    (hx : FreeGroup.mk [x] ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61) (FreeGroup.mk [x])) :
    rankAuxiliaryMul n s
        (rankAuxiliaryMul n s (rankAuxiliaryClassOf n s A) (rankAuxiliaryClassOf n s B))
        (rankAuxiliaryClassOf n s ⟨FreeGroup.mk [x], hx⟩) =
      rankAuxiliaryMul n s (rankAuxiliaryClassOf n s A)
        (rankAuxiliaryMul n s (rankAuxiliaryClassOf n s B)
          (rankAuxiliaryClassOf n s ⟨FreeGroup.mk [x], hx⟩)) := by
  have hcores : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have heq := equivalence_semicanonical_turns_on_subtype m n hm hn hbound s
    (by omega) hcores ((n : ℚ) / 2 + 61) (by linarith)
  obtain ⟨D, p, q, X, C, L, Q, R, U, V, hprepared, hpath⟩ :=
    exists_rank_auxiliary_prepared_endpoint m n hm hn hbound s hs hcores A B
  obtain ⟨D₀, hD₀, hsmallD₀, hDD₀⟩ := exists_lambda_representative_in_auxiliary_class
    m n hm hn hbound s (by omega) hcores D.val D.property.1 D.property.2
  let D' : {Y : FreeGroup (Fin m) // Y ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61) Y} :=
    ⟨D₀, hD₀, fun h => hsmallD₀ (h.mono_threshold (by linarith))⟩
  have hclass : rankAuxiliaryClassOf n s D = rankAuxiliaryClassOf n s D' :=
    (rankAuxiliaryClassOf_eq_iff n s heq D D').mpr hDD₀
  have hnQ : (557 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  have hletterBound (H : FreeGroup (Fin m)) (hH : H ∈ canonicalWords n (s - 1))
      (hsmallH : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) H) :
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61)
        (rankCanonicalForm n (s - 1) (H * FreeGroup.mk [x])) := by
    have h := not_hasLargeRankPower_normalized_mul_letter m n hm hn hbound s
      (by omega) hcores ((n : ℚ) / 2 + 46) (by linarith only [hnQ])
      H hH hsmallH x hx.1
    simpa only [show (n : ℚ) / 2 + 46 + 15 = (n : ℚ) / 2 + 61 by ring] using h
  let Bx : {Y : FreeGroup (Fin m) // Y ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61) Y} :=
    ⟨rankCanonicalForm n (s - 1) (B.val * FreeGroup.mk [x]),
      rankCanonicalForm_mem (hcores (s - 1) le_rfl) _, hletterBound B.val B.property.1 hB⟩
  let E : {Y : FreeGroup (Fin m) // Y ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61) Y} :=
    ⟨rankCanonicalForm n (s - 1) (D₀ * FreeGroup.mk [x]),
      rankCanonicalForm_mem (hcores (s - 1) le_rfl) _, hletterBound D₀ hD₀ hsmallD₀⟩
  obtain ⟨F, p', q', X', C', L', Q', R', U', V', hprepared', hpath'⟩ :=
    exists_rank_auxiliary_prepared_endpoint m n hm hn hbound s hs hcores A Bx
  rw [hmul.prepared_product A B D p q X C L Q R U V hprepared hpath,
    hclass, hmul.bounded_product D' ⟨FreeGroup.mk [x], hx⟩ E rfl,
    hmul.bounded_product B ⟨FreeGroup.mk [x], hx⟩ Bx rfl,
    hmul.prepared_product A Bx F p' q' X' C' L' Q' R' U' V' hprepared' hpath']
  apply (rankAuxiliaryClassOf_eq_iff n s heq E F).mpr
  exact rank_auxiliary_right_letter_prepared_endpoints_equivalent m n hm hn hbound
    s hs triangles hprev A B D F hA hB x hx.1 D₀ hD₀ hsmallD₀ hDD₀
    p q X C L Q R U V p' q' X' C' L' Q' R' U' V' hprepared hpath hprepared' hpath'

end ART
