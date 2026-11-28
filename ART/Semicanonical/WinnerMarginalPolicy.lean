module

public import ART.Semicanonical.CertificationHighScan
public import ART.Semicanonical.WinnerPolicyInversion
public import ART.Semicanonical.CertificationInversionTables

/-! # Only the original side of a marginal neighbour can be certified -/

@[expose] public section

namespace ART

section

variable {m n s N : ℕ} {lengths : Fin N → ℕ} {sequence : ℕ → Bool}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    {interacts : Fin N → Fin N → Prop}
    {allowedLeft allowedRight : Fin N → Bool → Prop}

/-- A marginal right neighbour has no certified opposite orientation. -/
theorem rank_winner_right_policy_false_of_marginal_neighbor
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (hPolicy : RankWinnerCertifiedPolicyHypotheses m n s N sequence
      lengths words signedOcc signedRoots signedLeft signedRight interacts allowedLeft allowedRight)
    (hbound : 557 ≤ n) (j i : Fin N) (hji : j ⋖ i)
    (l q : Bool) (hsmall : cost i l false q < 78)
    (own : Bool) (hallowed : allowedRight j own) : own = false := by
  cases own with
  | false => rfl
  | true =>
    exfalso
    rcases (hPolicy.right j true).mp hallowed with hnone | ⟨hfalse, _⟩ |
        ⟨ha, t, g, mask, W, hscan, _hedges, hlow⟩
    · exact hnone i hji
    · contradiction
    · have hnQ : (557 : ℚ) ≤ n := Nat.cast_le.mpr hbound
      have hi : (⟨j.val + 1, ha⟩ : Fin N) = i :=
        Fin.ext (Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hji))
      have hsmall' : cost ⟨j.val + 1, ha⟩ l (!true) q < 78 := by
        simpa only [hi, Bool.not_true] using hsmall
      obtain ⟨ht, hhigh⟩ := rank_certification_marginal_opposite_scan_word_end_eq_one_high
        hTables hscan l q hsmall'
        (by split_ifs <;> linarith only [hnQ])
        (by split_ifs <;> linarith only [hnQ])
      have hlow' : ((signedOcc mask ⟨j.val + 1, ha⟩).2.1.length : ℚ) /
          (lengths ⟨j.val + 1, ha⟩ : ℚ) ≤
            (n : ℚ) / 2 + 77 + if sequence 1 then 31 else 0 := by
        simpa only [ht] using hlow
      exact (not_le_of_gt hhigh) hlow'

end

end ART
