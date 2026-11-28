module

public import ART.Semicanonical.CertificationShortScan

/-! # Nonempty literal policies from actual one-step certification scans -/

@[expose] public section

namespace ART

/-- At an irrelevant neighbour the original orientation is allowed. At an
essential neighbour a uniformly short orientation has a one-step low scan,
so its only required interaction is the given essential edge. -/
theorem exists_rank_literal_right_policy_side {m n s N : ℕ}
    {E : Fin N → Fin N → Prop} {lengths : Fin N → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hSigned : RankCertificationSignedFamilyHypotheses m n s N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (sequence : ℕ → Bool) (interacts : Fin N → Fin N → Prop) (j : Fin N) :
    ∃ own : Bool,
      (∀ i, ¬j ⋖ i) ∨
      (own = false ∧ ∀ i, j ⋖ i → ¬interacts j i) ∨
      ∃ (ha : j.val + 1 < N) (t : ℕ) (g : ℕ → Bool)
        (mask : Finset (Fin N)) (W : FreeGroup (Fin m))
        (hscan : RankCertificationScanWordHypotheses m n s N lengths words signedOcc signedRoots
          j.val t ha own (fun q => (n : ℚ) / 2 + 77 + if sequence q then 31 else 0)
          g mask W),
        (∀ i k : Fin N, i ⋖ k → j.val ≤ i.val → k.val ≤ j.val + t → interacts i k) ∧
        ((signedOcc mask ⟨j.val + t, hscan.end_bound⟩).2.1.length : ℚ) /
          (lengths ⟨j.val + t, hscan.end_bound⟩ : ℚ) ≤
            (n : ℚ) / 2 + 77 + if sequence t then 31 else 0 := by
  classical
  by_cases hnext : ∃ i : Fin N, j ⋖ i
  · obtain ⟨i, hji⟩ := hnext
    by_cases heffect : interacts j i
    · have hi : j.val + 1 = i.val := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hji)
      have hjnext : j.val + 1 < N := by rw [hi]; exact i.isLt
      have hthreshold : (n : ℚ) / 2 + 77 ≤
          (n : ℚ) / 2 + 77 + if sequence 1 then 31 else 0 := by
        split_ifs <;> linarith
      obtain ⟨own, g, mask, W, hscan, hlow⟩ :=
        exists_rank_certification_short_scan_word hSigned hTables j.val hjnext
          (fun q => (n : ℚ) / 2 + 77 + if sequence q then 31 else 0) hthreshold
      refine ⟨own, Or.inr (Or.inr ⟨hjnext, 1, g, mask, W, hscan, ?_, hlow.le⟩)⟩
      intro a b hab hja hbj
      have hab' := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hab)
      have haj : a = j := Fin.ext (by omega)
      have hbi : b = i := Fin.ext (by omega)
      simpa only [haj, hbi] using heffect
    · refine ⟨false, Or.inr (Or.inl ⟨rfl, ?_⟩)⟩
      intro k hjk
      have hki : k = i := hji.unique_right hjk |>.symm
      simpa only [hki] using heffect
  · exact ⟨false, Or.inl (fun i h => hnext ⟨i, h⟩)⟩

end ART
