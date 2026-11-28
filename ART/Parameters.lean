module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Parameters

Part of the phase-one ART formalization. See `Infinitude.md` for obligations
and source correspondence.
-/

@[expose] public section

namespace ART

/-- The elementary three-piece bound 199 still fits below the immediate
canonicality threshold, including at the smallest allowed exponent 557. -/
theorem no_accumulation_threshold (n : ℕ) (hbound : 557 ≤ n) :
    (199 : ℚ) ≤ (n : ℚ) / 2 - 5 * 15 - 2 := by
  have hn : (557 : ℚ) ≤ (n : ℚ) := Nat.cast_le.mpr hbound
  calc
    (199 : ℚ) ≤ (557 : ℚ) / 2 - 5 * 15 - 2 := by norm_num
    _ ≤ (n : ℚ) / 2 - 5 * 15 - 2 :=
      sub_le_sub_right (sub_le_sub_right
        (div_le_div_of_nonneg_right hn (by norm_num)) (5 * 15)) 2

/-- The auxiliary equivalence band lies inside the reversible-turn range. -/
theorem auxiliary_turn_band_bound (n : ℕ) (hbound : 557 ≤ n) :
    (n : ℚ) / 2 + 6 * 15 + 2 ≤ ((n - 46 : ℕ) : ℚ) := by
  have hn : (276 : ℚ) ≤ (n : ℚ) := (by norm_num : (276 : ℚ) ≤ 557).trans (Nat.cast_le.mpr hbound)
  have hhalf : (138 : ℚ) ≤ (n : ℚ) / 2 := by
    have h := div_le_div_of_nonneg_right hn (by norm_num : (0 : ℚ) ≤ 2)
    norm_num at h
    exact h
  have h92 : (92 : ℚ) ≤ (n : ℚ) / 2 - 46 := (le_sub_iff_add_le).mpr (by
    simpa only [show (92 : ℚ) + 46 = 138 by norm_num] using hhalf)
  have hcast : ((n - 46 : ℕ) : ℚ) + 46 = (n : ℚ) := by
    exact_mod_cast Nat.sub_add_cancel (show 46 ≤ n by omega)
  calc
    (n : ℚ) / 2 + 6 * 15 + 2 = (n : ℚ) / 2 + 92 := by ring
    _ ≤ (n : ℚ) / 2 + ((n : ℚ) / 2 - 46) := add_le_add le_rfl h92
    _ = (n : ℚ) - 46 := by ring
    _ = ((n - 46 : ℕ) : ℚ) := by rw [← hcast]; ring

end ART
