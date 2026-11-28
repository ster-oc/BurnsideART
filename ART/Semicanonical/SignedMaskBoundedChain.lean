module

public import ART.Semicanonical.SignedOrderedMixBound
public import ART.Semicanonical.Equivalence
public import ART.Word.OrderedMaskPath

/-! # A bounded measured connection between two small signed-family masks -/

@[expose] public section

namespace ART

section

variable {m n r N : ℕ} {A : FreeGroup (Fin m)}
  {E : Fin N → Fin N → Prop} [DecidableRel E] {lengths : Fin N → ℕ}
  {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
  {words : Finset (Fin N) → FreeGroup (Fin m)}
  {familyOcc signedOcc : Finset (Fin N) → Fin N →
    List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
  {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
  {familyLeft familyRight signedLeft signedRight :
    Finset (Fin N) → Fin N → List (Fin m × Bool)}
  {sideOcc : Finset (Fin N) → Fin N →
    List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
  {sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
  {sideCores : Fin N → Bool → List (Fin m × Bool)}
  {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
  (hCert : RankCertificationFamilyHypotheses m n r N A E lengths cores coreRoots
    words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
  (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
    signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)

include hCert hSigned

/-- The actual left-to-right mask path connects two kappa=n/2+61 words
inside the auxiliary n/2+92 band. Every nontrivial step turns the prescribed
signed occurrence of at least sixteen periods. -/
theorem rank_signed_masks_equivalent_of_kappa_bounds
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 557 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (hE : ∀ i j, E i j ↔ i ⋖ j ∨ j ⋖ i)
    (S T : Finset (Fin N))
    (hS : ¬HasLargeRankPower n r ((n : ℚ) / 2 + 61) (words S))
    (hT : ¬HasLargeRankPower n r ((n : ℚ) / 2 + 61) (words T)) :
    IsSemicanonicalTurnEquivalent n r (words S) (words T) := by
  classical
  obtain ⟨mix, hzero, hlast, hmix, hsteps⟩ := exists_ordered_mask_interpolation S T
  let P := fun X : FreeGroup (Fin m) => X ∈ canonicalWords n (r - 1) ∧
    ¬HasLargeRankPower n r ((n : ℚ) / 2 + 92) X
  have hnQ : (557 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  have hdomain (k : ℕ) : P (words (mix k)) := by
    refine ⟨(hCert.stage (mix k)).canonical, ?_⟩
    have h := not_hasLargeRankPower_ordered_signed_mask_mix hCert hSigned hm hn hbound hr
      hprev hE ((n : ℚ) / 2 + 61) (by linarith only [hnQ]) S T (mix k) k (hmix k) hS hT
    simpa only [show ((n : ℚ) / 2 + 61) + 31 = (n : ℚ) / 2 + 92 by ring] using h
  have hstep (k : ℕ) (hk : k < N) :
      Relation.ReflTransGen (fun X Y => P X ∧ P Y ∧ IsRankTurnAtLeast n r 15 X Y)
        (words (mix k)) (words (mix (k + 1))) := by
    rcases hsteps k hk with heq | heq
    · rw [heq]
    · let j : Fin N := ⟨k, hk⟩
      have hside := hSigned.side (mix k) j
      obtain ⟨J, hperiod⟩ := hside.fractional
      have hmeasure : (15 : ℚ) * ((signedRoots (mix k) j).toWord.length : ℚ) ≤
          ((signedOcc (mix k) j).2.1.length : ℚ) := by
        have hnat : 15 * (signedRoots (mix k) j).toWord.length ≤
            (signedOcc (mix k) j).2.1.length := by
          rw [hside.period_length]
          have hlow := hside.lower
          omega
        exact_mod_cast hnat
      apply Relation.ReflTransGen.single
      refine ⟨hdomain k, hdomain (k + 1), ?_⟩
      apply (isRankTurnAtLeast_iff n r 15 _ _).mpr
      refine ⟨hside.canonical, (signedOcc (mix k) j).1, (signedOcc (mix k) j).2.1,
        (signedOcc (mix k) j).2.2, signedRoots (mix k) j, J, hside.maximal,
        hside.relator, hperiod, hmeasure, ?_⟩
      rw [heq]
      exact hside.output
  have hprefix : ∀ k, k ≤ N →
      Relation.ReflTransGen (fun X Y => P X ∧ P Y ∧ IsRankTurnAtLeast n r 15 X Y)
        (words (mix 0)) (words (mix k)) := by
    intro k
    induction k with
    | zero => intro _; exact .refl
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans (hstep k (by omega))
  have hpath := hprefix N le_rfl
  have hstart := hdomain 0
  have hend := hdomain N
  rw [hzero, hlast] at hpath
  rw [hzero] at hstart
  rw [hlast] at hend
  apply (isSemicanonicalTurnEquivalent_iff n r (words S) (words T)).mpr
  have hconstant : (n : ℚ) / 2 + 6 * 15 + 2 = (n : ℚ) / 2 + 92 := by ring
  simpa only [P, hconstant] using And.intro hstart (And.intro hend hpath)

end

end ART
