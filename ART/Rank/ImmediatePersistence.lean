module

public import ART.Rank.Core
public import Mathlib.Tactic.Linarith

/-! # Persistence from the actual immediate-canonicality laws -/

@[expose] public section

namespace ART

/-- A fixed word already canonical at i remains canonical through R if it is
six-bounded at every intervening rank. No global realization is used. -/
theorem canonicalWords_of_six_bounded_intervening_ranks {m n i R : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hbound : 557 ≤ n)
    (hcore : ∀ j, j ≤ R → RankCoreHypotheses m n j triangles)
    (hiR : i ≤ R) (X : FreeGroup (Fin m)) (hX : X ∈ canonicalWords n i)
    (hsmall : ∀ j, i < j → j ≤ R → ¬HasLargeRankPower n j 6 X) :
    X ∈ canonicalWords n R := by
  have hnQ : (557 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  have hstep : ∀ j, i ≤ j → j ≤ R → X ∈ canonicalWords n j := by
    intro j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; exact hX
    | succ j hij ih =>
      intro hjR
      apply (hcore (j + 1) hjR).immediate (by omega) X
      · simpa only [Nat.add_sub_cancel] using ih (by omega)
      · intro hlarge
        exact hsmall (j + 1) (by omega) hjR
          (hlarge.mono_threshold (by linarith only [hnQ]))
  exact hstep R hiR le_rfl

/-- Once the own-rank image stays canonical, classification and monotonicity
of the old kernels identify every later image with that SAME word. -/
theorem rankCanonicalForm_eq_of_persistent_own_image {m n i R : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hbound : 557 ≤ n)
    (hcore : ∀ j, j ≤ R → RankCoreHypotheses m n j triangles)
    (hiR : i ≤ R) (U : FreeGroup (Fin m))
    (hsmall : ∀ j, i < j → j ≤ R →
      ¬HasLargeRankPower n j 6 (rankCanonicalForm n i U)) :
    rankCanonicalForm n R U = rankCanonicalForm n i U := by
  have hcan := canonicalWords_of_six_bounded_intervening_ranks hbound hcore hiR
    (rankCanonicalForm n i U) (rankCanonicalForm_mem (hcore i hiR) U) hsmall
  rw [← rankCanonicalForm_comp_of_core (hcore i hiR) (hcore R le_rfl) hiR U]
  exact (hcore R le_rfl).fixed _ hcan

end ART
