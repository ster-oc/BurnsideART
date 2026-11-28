module

public import ART.Semicanonical.AuxiliaryLetterBoundedFork

/-! # The fixed appended source and the second actual preparation history -/

@[expose] public section

namespace ART

/-- Higher: commute the final letter through the two actual seam
preparations. The source is the old normal form of C*x, fixed by the first
history, rather than an independently chosen common ancestor. Retain the
second prescribed endpoint and its directed refinement history. This owes
the retained, cancelled and crossed seam cuts. -/
theorem rank_auxiliary_preparation_append_letter_chain (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 557 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A B F : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61) X})
    (hA : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) A.val)
    (hB : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) B.val)
    (x : Fin m × Bool) (hx : FreeGroup.mk [x] ∈ canonicalWords n (s - 1))
    (p q X C L Q R U V p' q' X' C' L' Q' R' U' V' : FreeGroup (Fin m))
    (hprepared : RankPreparedProductHypotheses m n s ((n : ℚ) / 2 + 92)
      A.val B.val p q X C L Q R U V)
    (hprepared' : RankPreparedProductHypotheses m n s ((n : ℚ) / 2 + 92)
      A.val (rankCanonicalForm n (s - 1) (B.val * FreeGroup.mk [x]))
      p' q' X' C' L' Q' R' U' V')
    (hpath' : Relation.ReflTransGen (IsRankTurnAtLeast n s ((n : ℚ) / 2 + 30)) C' F.val) :
    Relation.ReflTransGen (IsRankTurnAtLeast n s 140)
      (rankCanonicalForm n (s - 1) (C * FreeGroup.mk [x])) F.val := by
  have hcores : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  obtain ⟨W, hW, hsmallW, hWZ, hWF⟩ := exists_rank_appended_preparation_bounded_fork
    m n hm hn hbound s hs triangles hprev A B F hA hB x hx
    p q X C L Q R U V p' q' X' C' L' Q' R' U' V' hprepared hprepared' hpath'
  exact high_turn_chain_of_two_high_chains_to_small_endpoint m n hm hn hbound s
    (by omega) hcores W (rankCanonicalForm n (s - 1) (C * FreeGroup.mk [x])) F.val
    hW hsmallW F.property.2 hWZ hWF

end ART
