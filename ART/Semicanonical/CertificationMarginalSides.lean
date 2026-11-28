module

public import ART.Semicanonical.CertificationMeasureInterface

/-! # Uniformly short and high orientations of a marginal eligible label -/

@[expose] public section

namespace ART

section

variable {m n N : ℕ} {lengths : Fin N → ℕ}
  {signedOcc : Finset (Fin N) → Fin N →
    List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
  {cost : Fin N → Bool → Bool → Bool → ℚ}
  (h : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)

include h

/-- If an actual configuration of a side has measure below 78, every
configuration of that orientation is below 140, and every opposite configuration
is above n−170. Anchor at the genuinely sub-78 configuration; a weaker bound
on the side's current length would lose the needed threshold margin. -/
theorem rank_certification_marginal_side_bounds
    (j : Fin N) (l own q : Bool) (hsmall : cost j l own q < 78) :
    (∀ l' q', cost j l' own q' < 140) ∧
      ∀ l' q', (n : ℚ) - 170 < cost j l' (!own) q' := by
  have hbudget : (n : ℚ) - 30 < cost j l own q + cost j l (!own) q := by
    cases own <;> simpa only [Bool.not_false, Bool.not_true, add_comm] using
      (h.complement_budget j l q).1
  constructor
  · intro l' q'
    have hchange := (h.diameter j own l' q' l q).1
    linarith only [hsmall, hchange]
  · intro l' q'
    have hchange := (h.diameter j (!own) l q l' q').1
    linarith only [hsmall, hbudget, hchange]

/-- Throughout the paper's threshold interval, the marginal orientation
is uniformly low and its opposite uniformly high. This is the quantitative
input for inserting or deleting an eligible terminal label. -/
theorem rank_certification_marginal_side_threshold_bounds
    (j : Fin N) (l own q : Bool) (hsmall : cost j l own q < 78)
    (threshold : ℚ) (hlow : 140 ≤ threshold) (hhigh : threshold ≤ (n : ℚ) - 170) :
    (∀ l' q', cost j l' own q' < threshold) ∧
      ∀ l' q', threshold < cost j l' (!own) q' := by
  obtain ⟨hshort, hlong⟩ := rank_certification_marginal_side_bounds h j l own q hsmall
  exact ⟨fun l' q' => (hshort l' q').trans_le hlow,
    fun l' q' => hhigh.trans_lt (hlong l' q')⟩

end

end ART

