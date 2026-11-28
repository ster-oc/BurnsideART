module

public import ART.Semicanonical.HighChainCompletion

/-! # An actual counted first turn before two high histories -/

@[expose] public section

namespace ART

/-- A counted original occurrence determines one actual family mask.
Only the original source is mu-bounded; the other initial word and both
later histories need no extra bound. -/
theorem high_turn_chains_join_after_counted_rank_turn (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 557 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B D E : FreeGroup (Fin m))
    (hturn : IsRankTurnAtLeast n r 78 A B)
    (hsmallA : ¬HasLargeRankPower n r ((n : ℚ) - 123) A)
    (hsmallE : ¬HasLargeRankPower n r ((n : ℚ) / 2 + 61) E)
    (hAD : Relation.ReflTransGen (IsRankTurnAtLeast n r 140) A D)
    (hBE : Relation.ReflTransGen (IsRankTurnAtLeast n r 140) B E) :
    Relation.ReflTransGen (IsRankTurnAtLeast n r 140) D E := by
  classical
  obtain ⟨hA, L, u, R, a, K, hmax, ha, hu, hmeasure, hB⟩ :=
    (isRankTurnAtLeast_iff n r 78 A B).mp hturn
  have h78 : 78 * a.toWord.length ≤ u.length := by exact_mod_cast hmeasure
  obtain ⟨N, lengths, cores, coreRoots, words, familyOcc, familyRoots,
      familyLeft, familyRight, sideOcc, sideRoots, signedOcc, signedRoots,
      signedLeft, signedRight, sideCores, sideCoreRoots, cost, hCert, hSigned, _⟩ :=
    exists_rank_certification_setup m n hm hn hbound r hr hprev A hA hsmallA
  have hEgraph : ∀ i j : Fin N,
      (i.val + 1 = j.val ∨ j.val + 1 = i.val) ↔ i ⋖ j ∨ j ⋖ i := by
    intro i j
    simp only [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
  have hmem : (L, u, R) ∈ Set.range (familyOcc ∅) := by
    rw [hCert.complete]
    exact ⟨hmax, a, ha, K, hu, h78⟩
  obtain ⟨j, hOcc⟩ := hmem
  have hj : j ∈ Finset.univ \ (∅ : Finset (Fin N)) := by simp
  obtain ⟨I, hPeriod⟩ := (hCert.stage ∅).fractional j hj
  have hRel := (hCert.stage ∅).relator j hj
  rw [hOcc] at hPeriod
  have hRoot := eq_of_aligned_rank_periods_long n r (by omega) hr
    a (familyRoots ∅ j) ha hRel u K I hu hPeriod (by omega)
  have hBmask : B = words {j} := by
    have hFace := (hCert.face ∅ j hj).2.1
    rw [hOcc, ← hRoot] at hFace
    simpa only [Finset.insert_empty] using hB.trans hFace.symm
  obtain ⟨S, hDmask⟩ := rank_high_turn_chain_has_family_mask hCert hSigned
    hm hn hbound hr hprev hAD
  have hEmask : ∃ T : Finset (Fin N), E = words T := by
    clear hsmallE
    induction hBE with
    | refl => exact ⟨{j}, hBmask⟩
    | @tail V W _ hStep ih =>
      obtain ⟨T, hV⟩ := ih
      obtain ⟨k, hW⟩ := rank_high_turn_is_family_toggle hCert hSigned
        hm hn hbound hr hprev T W (by simpa only [hV] using hStep)
      exact ⟨if k ∈ T then T.erase k else insert k T, hW⟩
  obtain ⟨T, hEmask⟩ := hEmask
  rw [hDmask, hEmask]
  exact rank_signed_masks_high_chain_to_small_endpoint hSigned hbound hr hEgraph S T
    (by simpa only [hEmask] using hsmallE)

end ART
