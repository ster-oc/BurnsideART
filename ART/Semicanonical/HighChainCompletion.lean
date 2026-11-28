module

public import ART.Semicanonical.CertificationSetup
public import ART.Semicanonical.HighTurnFamilyMasks
public import ART.Semicanonical.SignedDirectedMaskPath

/-! # Complete a bounded high-turn fork toward its small endpoint -/

@[expose] public section

namespace ART

/-- Two high chains from one mu-bounded source admit an actual directed
high connection from the first endpoint to the second when only the second
endpoint is kappa-small. The first endpoint and the original histories need
no auxiliary-band bound. -/
theorem high_turn_chain_of_two_high_chains_to_small_endpoint (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 557 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B C : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (hsmallA : ¬HasLargeRankPower n r ((n : ℚ) - 123) A)
    (hsmallC : ¬HasLargeRankPower n r ((n : ℚ) / 2 + 61) C)
    (hAB : Relation.ReflTransGen (IsRankTurnAtLeast n r 140) A B)
    (hAC : Relation.ReflTransGen (IsRankTurnAtLeast n r 140) A C) :
    Relation.ReflTransGen (IsRankTurnAtLeast n r 140) B C := by
  obtain ⟨N, lengths, cores, coreRoots, words, familyOcc, familyRoots,
    familyLeft, familyRight, sideOcc, sideRoots, signedOcc, signedRoots,
    signedLeft, signedRight, sideCores, sideCoreRoots, cost, hCert, hSigned, _⟩ :=
    exists_rank_certification_setup m n hm hn hbound r hr hprev A hA hsmallA
  have hE : ∀ i j : Fin N,
      (i.val + 1 = j.val ∨ j.val + 1 = i.val) ↔ i ⋖ j ∨ j ⋖ i := by
    intro i j
    simp only [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
  obtain ⟨S, hB⟩ := rank_high_turn_chain_has_family_mask hCert hSigned hm hn hbound hr hprev hAB
  obtain ⟨T, hC⟩ := rank_high_turn_chain_has_family_mask hCert hSigned hm hn hbound hr hprev hAC
  have hT : ¬HasLargeRankPower n r ((n : ℚ) / 2 + 61) (words T) := by
    simpa only [hC] using hsmallC
  rw [hB, hC]
  exact rank_signed_masks_high_chain_to_small_endpoint hSigned hbound hr hE S T hT

end ART
