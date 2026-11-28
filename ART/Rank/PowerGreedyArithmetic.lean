module

public import ART.Semicanonical.CyclicCost
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.Linarith

/-! # The existing floor transform of the deferred cyclic cost -/

@[expose] public section

namespace ART

/-- Nonnegativity follows from the deferred finite maximum formula, without
implementing the paper's cost. -/
theorem rankCyclicOccurrenceCost_nonneg {m : ℕ} (n s : ℕ) (hn : 16 ≤ n) (hs : 0 < s)
    (B : FreeGroup (Fin m)) : 0 ≤ rankCyclicOccurrenceCost n s B := by
  classical
  rw [rankCyclicOccurrenceCost_eq_max n s hn hs B]
  apply Finset.le_sup'_of_le _ (Finset.mem_range.mpr (Nat.succ_pos _))
  exact Finset.sum_nonneg (fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- The supplied uniform rational margin of at least one gives strict
descent of its natural floor. -/
theorem cyclic_cost_floor_lt_of_margin {m : ℕ} (n s : ℕ) (hn : 557 ≤ n) (hs : 0 < s)
    (B C : FreeGroup (Fin m))
    (hdrop : rankCyclicOccurrenceCost n s C + ((n : ℚ) - 556) ≤ rankCyclicOccurrenceCost n s B) :
    ⌊rankCyclicOccurrenceCost n s C⌋₊ < ⌊rankCyclicOccurrenceCost n s B⌋₊ := by
  have hnQ : (557 : ℚ) ≤ n := by exact_mod_cast hn
  have hunit : rankCyclicOccurrenceCost n s C + 1 ≤ rankCyclicOccurrenceCost n s B := by
    linarith only [hdrop, hnQ]
  have hfloor := Nat.floor_mono hunit
  rw [Nat.floor_add_one (rankCyclicOccurrenceCost_nonneg n s (by omega) hs C)] at hfloor
  omega

end ART
