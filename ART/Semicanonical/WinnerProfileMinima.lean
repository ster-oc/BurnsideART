module

public import ART.Semicanonical.CertificationMeasureInterface
public import ART.Semicanonical.WinnerBounds
public import Mathlib.Data.Finset.Max

/-! # Actual finite profile minima and the sharp winning-side bound -/

@[expose] public section

namespace ART

/-- Choose an actual minimizing neighbour configuration for each orientation
from the same nonempty finite set of admissible configurations. -/
theorem exists_two_side_profile_minima (cost : Bool → Bool → Bool → ℚ)
    (admissible : Finset (Bool × Bool)) (hne : admissible.Nonempty) :
    ∃ minimum : Bool → Bool × Bool,
      (∀ own, minimum own ∈ admissible) ∧
      ∀ own, ∀ p ∈ admissible,
        cost (minimum own).1 own (minimum own).2 ≤ cost p.1 own p.2 := by
  have hchoose (own : Bool) :=
    admissible.exists_min_image (fun p => cost p.1 own p.2) hne
  choose minimum hmem hmin using hchoose
  exact ⟨minimum, hmem, hmin⟩

/-- A winning orientation has measure at most n/2+46 in any admissible final
configuration. The SAME final neighbouring choices supply its opposite
candidate, so its actual membership in the compared set is explicit. -/
theorem rank_winner_profile_measure_le
    {m n N : ℕ} {lengths : Fin N → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (h : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (j : Fin N) (admissible : Finset (Bool × Bool))
    (minimum : Bool → Bool × Bool)
    (hmin : ∀ own, ∀ p ∈ admissible,
      cost j (minimum own).1 own (minimum own).2 ≤ cost j p.1 own p.2)
    (own : Bool)
    (hwinner : cost j (minimum own).1 own (minimum own).2 ≤
      cost j (minimum (!own)).1 (!own) (minimum (!own)).2)
    (actual : Bool × Bool) (hactual : actual ∈ admissible) :
    cost j actual.1 own actual.2 ≤ (n : ℚ) / 2 + 46 := by
  have hbudget : cost j actual.1 own actual.2 +
      cost j actual.1 (!own) actual.2 < (n : ℚ) + 30 := by
    cases own <;> simpa only [Bool.not_false, Bool.not_true, add_comm] using
      (h.complement_budget j actual.1 actual.2).2
  exact winner_measure_le_of_complement_comparison (n : ℚ)
    (cost j actual.1 own actual.2)
    (cost j (minimum own).1 own (minimum own).2)
    (cost j actual.1 (!own) actual.2)
    (cost j (minimum (!own)).1 (!own) (minimum (!own)).2)
    hbudget (h.diameter j own actual.1 actual.2 (minimum own).1 (minimum own).2).1
    (hmin (!own) actual hactual) hwinner

end ART

