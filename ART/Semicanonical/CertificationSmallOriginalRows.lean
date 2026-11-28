module

public import ART.Semicanonical.CertificationInteriorOrientation
public import ART.Semicanonical.WinnerOutputInterface

/-! # Small original marks cannot fill three consecutive continuing rows -/

@[expose] public section

namespace ART

/-- Three consecutive original measures below79 force three high sequence
bits in any actual continuing scan. False-own rows are below141; the
complement budget puts true-own rows above n-171, hence above the lower
threshold when n>=557. This is the small-measure period-one branch. -/
theorem rank_certification_scan_false_of_three_small_original_rows
    {m n r J : ℕ} (hbound : 557 ≤ n)
    {lengths : Fin J → ℕ} {words : Finset (Fin J) → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin J) → Fin J →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin J) → Fin J → FreeGroup (Fin m)}
    {cost : Fin J → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n J lengths signedOcc cost)
    {start t : ℕ} {hstart : start + 1 < J} {own : Bool}
    {g : ℕ → Bool} {mask : Finset (Fin J)} {T : FreeGroup (Fin m)}
    (hScan : RankCertificationScanWordHypotheses m n r J lengths words signedOcc signedRoots
      start t hstart own
      (fun q => (n : ℚ) / 2 + 77 + if rankCertificationSequence q then 31 else 0) g mask T)
    (base : ℕ) (hbase : start < base) (hinside : base + 2 < start + t)
    (hSmall : ∀ q (hqlo : base ≤ q) (hqhi : q ≤ base + 2),
      cost ⟨q, by have := hScan.end_bound; omega⟩ false false false < 79) : False := by
  have hBound := hScan.end_bound
  have hnq : (557 : ℚ) ≤ n := by exact_mod_cast hbound
  have hHigh (q : ℕ) (hqlo : base ≤ q) (hqhi : q ≤ base + 2) :
      rankCertificationSequence (q - start) = true := by
    have hrows := hScan.rows (q - start) (by omega) (by omega)
    dsimp only at hrows
    have hvalue := rank_certification_measure_of_choice hTables g ⟨q, by omega⟩
    have hflip := rank_certification_measure_after_next_choice_toggle hTables g
      ⟨q, by omega⟩ ⟨q + 1, by omega⟩ rfl
    rw [← hScan.mask_eq] at hvalue hflip
    have hrows' :
        cost ⟨q, by omega⟩ (g (q - 1)) (g q) (g (q + 1)) ≤
            (n : ℚ) / 2 + 77 + (if rankCertificationSequence (q - start) then 31 else 0) ∧
        (n : ℚ) / 2 + 77 + (if rankCertificationSequence (q - start) then 31 else 0) <
          cost ⟨q, by omega⟩ (g (q - 1)) (g q) (!(g (q + 1))) := by
      have hcut : start + (q - start) = q := by omega
      have hcut' : start + (q - start) + 1 = q + 1 := by omega
      simpa only [hcut, hcut', hvalue, hflip] using hrows
    have hFalse (l z : Bool) : cost ⟨q, by omega⟩ l false z < 141 := by
      have hvariation := (hTables.diameter ⟨q, by omega⟩ false l z false false).1
      have hsmall := hSmall q hqlo hqhi
      linarith only [hvariation, hsmall]
    cases hs : rankCertificationSequence (q - start) with
    | true => rfl
    | false =>
      simp only [hs, Bool.false_eq_true, ite_false, add_zero] at hrows'
      cases ho : g q with
      | false =>
        rw [ho] at hrows'
        have hf := hFalse (g (q - 1)) (!(g (q + 1)))
        linarith only [hrows'.2, hf, hnq]
      | true =>
        rw [ho] at hrows'
        have hf := hFalse (g (q - 1)) (g (q + 1))
        have hb := (hTables.complement_budget ⟨q, by omega⟩ (g (q - 1)) (g (q + 1))).1
        linarith only [hrows'.1, hf, hb, hnq]
  let first := base - start
  obtain ⟨j, hj, hne⟩ := rankCertificationSequence_spec exists_overlapFree_binary first 1 (by omega)
  have h0 : rankCertificationSequence (first + j) = true := by
    have h := hHigh (base + j) (by omega) (by omega)
    have heq : base + j - start = first + j := by dsimp only [first]; omega
    simpa only [heq] using h
  have h1 : rankCertificationSequence (first + 1 + j) = true := by
    have h := hHigh (base + 1 + j) (by omega) (by omega)
    have heq : base + 1 + j - start = first + 1 + j := by dsimp only [first]; omega
    simpa only [heq] using h
  exact hne (h0.trans h1.symm)

end ART

