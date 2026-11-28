module

public import ART.Semicanonical.CertificationMeasureTables
public import ART.Semicanonical.CertificationMeasureBounds

/-! # A proved quantitative measure interface for the certification scan -/

@[expose] public section

namespace ART

section

variable {m n r N : ℕ} {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ} {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)

include hSigned

/-- Construct all measure rows simultaneously from the proved signed words.
No abstract cost or quantitative comparison is supplied as a new assumption. -/
theorem exists_rank_certification_measure_tables
    (hE : ∀ i j, E i j ↔ i ⋖ j ∨ j ⋖ i) (hn : 30 ≤ n) (hr : 0 < r) :
    ∃ cost : Fin N → Bool → Bool → Bool → ℚ,
      RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost := by
  classical
  have hrows (j : Fin N) := exists_rank_certification_signed_measure_table
    hSigned hE (by omega : 0 < n) hr j
  let cost := fun j => Classical.choose (hrows j).2
  have hspec (j : Fin N) := Classical.choose_spec (hrows j).2
  refine ⟨cost, {
    period_pos := fun j => (hrows j).1
    represents := fun j => (hspec j).1
    rectangle := ?_
    left_boundary := fun j => (hspec j).2.1
    right_boundary := fun j => (hspec j).2.2
    lower := ?_
    complement_budget := ?_
    diameter := ?_ }⟩
  · intro j own
    exact rank_certification_measure_table_rectangle hSigned j (cost j)
      (hspec j).1 (hspec j).2.1 (hspec j).2.2 own
  · intro j l own q
    exact rank_certification_measure_ge_sixteen hSigned j (cost j)
      (hspec j).1 (by omega) hr l own q
  · intro j l q
    exact rank_certification_complement_measure_budgets hSigned j (cost j)
      (hspec j).1 hn hr l q
  · intro j own l q l' q'
    exact rank_certification_measure_variation hSigned j (cost j)
      (hspec j).1 hE (by omega) hr own l q l' q'

end

end ART

