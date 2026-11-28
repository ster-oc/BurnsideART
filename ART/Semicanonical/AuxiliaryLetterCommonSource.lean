module

public import ART.Semicanonical.AuxiliaryLetterSeamTransport
public import ART.Turns.AuxiliaryHighTurns

/-! # Matched actual seam histories with one inherited final letter -/

@[expose] public section

namespace ART

/-- Higher: match the two actual seam histories until they reach one common
mu-bounded old canonical word. Retain the inherited letter through all high
turns and the actual bounded chain D~D0. Both displayed terminal words must
be reached from the SAME chosen source by actual turns of at least 140 periods.
No individual-turn working-band history or current quotient classification
is assumed. -/
theorem exists_rank_auxiliary_letter_comparison_mu_source (m n : ℕ)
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
    (D₀ : FreeGroup (Fin m)) (_hD₀ : D₀ ∈ canonicalWords n (s - 1))
    (_hsmallD₀ : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) D₀)
    (hDD₀ : IsSemicanonicalTurnEquivalent n s D.val D₀)
    (p q X C L Q R U V p' q' X' C' L' Q' R' U' V' : FreeGroup (Fin m))
    (hprepared : RankPreparedProductHypotheses m n s ((n : ℚ) / 2 + 92)
      A.val B.val p q X C L Q R U V)
    (hpath : Relation.ReflTransGen (IsRankTurnAtLeast n s ((n : ℚ) / 2 + 30)) C D.val)
    (hprepared' : RankPreparedProductHypotheses m n s ((n : ℚ) / 2 + 92)
      A.val (rankCanonicalForm n (s - 1) (B.val * FreeGroup.mk [x]))
      p' q' X' C' L' Q' R' U' V')
    (hpath' : Relation.ReflTransGen (IsRankTurnAtLeast n s ((n : ℚ) / 2 + 30)) C' F.val) :
    ∃ Z : FreeGroup (Fin m), Z ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) - 123) Z ∧
      Relation.ReflTransGen (IsRankTurnAtLeast n s 140) Z
        (rankCanonicalForm n (s - 1) (D₀ * FreeGroup.mk [x])) ∧
      Relation.ReflTransGen (IsRankTurnAtLeast n s 140) Z F.val := by
  have hcores : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hnQ : (557 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  have hCbound := not_hasLargeRankPower_normalized_mul_letter m n hm hn hbound s
    (by omega) hcores ((n : ℚ) / 2 + 92 + 46) (by linarith only [hnQ])
    C hprepared.canonical hprepared.bounded x hx
  have hZbound : ¬HasLargeRankPower n s ((n : ℚ) - 123)
      (rankCanonicalForm n (s - 1) (C * FreeGroup.mk [x])) := by
    intro hlarge
    exact hCbound (hlarge.mono_threshold (by linarith only [hnQ]))
  have hCD : Relation.ReflTransGen (IsRankTurnAtLeast n s 156) C D.val :=
    Relation.ReflTransGen.mono (fun _ _ hstep =>
      hstep.mono_threshold (by linarith only [hnQ])) _ _ hpath
  have hDx := rank_high_turn_chain_append_letter_chain m n hm hn hbound s
    (by omega) hcores C D.val hCD x hx
  have hDD₀x : Relation.ReflTransGen (IsRankTurnAtLeast n s 140)
      (rankCanonicalForm n (s - 1) (D.val * FreeGroup.mk [x]))
      (rankCanonicalForm n (s - 1) (D₀ * FreeGroup.mk [x])) := by
    have hchain := ((isSemicanonicalTurnEquivalent_iff n s D.val D₀).mp hDD₀).2.2
    clear hDD₀ _hD₀ _hsmallD₀
    induction hchain with
    | refl => exact .refl
    | tail _ hstep ih =>
      have hhigh := hstep.2.2.high156_of_auxiliary_endpoint_bounds m n hm hn hbound s
        (by omega) hcores _ _
        (by simpa only [show (n : ℚ) / 2 + 6 * 15 + 2 = (n : ℚ) / 2 + 92 by ring]
          using hstep.1.2)
        (by simpa only [show (n : ℚ) / 2 + 6 * 15 + 2 = (n : ℚ) / 2 + 92 by ring]
          using hstep.2.1.2)
      exact ih.trans (rank_high_turn_append_letter_chain m n hm hn hbound s
        (by omega) hcores _ _ hhigh.1 x hx)
  refine ⟨rankCanonicalForm n (s - 1) (C * FreeGroup.mk [x]),
    rankCanonicalForm_mem (hcores (s - 1) le_rfl) _, hZbound,
      hDx.trans hDD₀x, ?_⟩
  exact rank_auxiliary_preparation_append_letter_chain m n hm hn hbound s hs
    triangles hprev A B F hA hB x hx p q X C L Q R U V
      p' q' X' C' L' Q' R' U' V' hprepared hprepared' hpath'

end ART
