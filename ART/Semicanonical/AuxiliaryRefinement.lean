module

public import ART.Semicanonical.Refinement
public import ART.Semicanonical.Equivalence

/-! # Every auxiliary class has a λ-bounded representative -/

@[expose] public section

namespace ART

/-- Refinement of a κ=n/2+61 input stays in the auxiliary n/2+92
band and reaches λ=n/2+46. This is independent of the auxiliary group,
its collection homomorphism and its relator kernel. -/
theorem exists_lambda_representative_in_auxiliary_class (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 557 ≤ n) (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (s - 1))
    (hsmallA : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61) A) :
    ∃ B : FreeGroup (Fin m), B ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) B ∧
      IsSemicanonicalTurnEquivalent n s A B := by
  have hnQ : (557 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  obtain ⟨B, hB, hsmallB, hpath⟩ := exists_semicanonical_refinement_chain m n hm hn hbound
    s hs hprev ((n : ℚ) / 2 + 15) ((n : ℚ) / 2 + 61) le_rfl
    (by linarith) (by linarith only [hnQ]) A hA hsmallA
  have hsmallB' : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) B := by
    simpa only [show (n : ℚ) / 2 + 15 + 31 = (n : ℚ) / 2 + 46 by ring] using hsmallB
  refine ⟨B, hB, hsmallB', (isSemicanonicalTurnEquivalent_iff n s A B).mpr ?_⟩
  refine ⟨⟨hA, fun h => hsmallA (h.mono_threshold (by linarith))⟩,
    ⟨hB, fun h => hsmallB' (h.mono_threshold (by linarith))⟩, ?_⟩
  apply Relation.ReflTransGen.mono (r := fun X Y =>
    ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61 + 31) X ∧
    ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61 + 31) Y ∧
      IsRankTurnAtLeast n s ((n : ℚ) / 2 + 15) X Y) ?_ A B hpath
  intro X Y hstep
  have hturn := IsRankTurnAtLeast.mono_threshold (by linarith only [hnQ] :
    (15 : ℚ) ≤ (n : ℚ) / 2 + 15) hstep.2.2
  refine ⟨⟨((isRankTurnAtLeast_iff n s 15 X Y).mp hturn).1, ?_⟩,
    ⟨hturn.isRankTurn.mem_canonicalWords (hprev (s - 1) le_rfl), ?_⟩, hturn⟩
  · simpa only [show (n : ℚ) / 2 + 61 + 31 = (n : ℚ) / 2 + 6 * 15 + 2 by ring] using hstep.1
  · simpa only [show (n : ℚ) / 2 + 61 + 31 = (n : ℚ) / 2 + 6 * 15 + 2 by ring] using hstep.2.1

end ART
