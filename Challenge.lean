module

public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Algebra.Ring.Parity

/-!
# The Burnside infinitude challenge

Theorem 2.1 of Atkarskaya, Rips and Tent, *The Burnside problem for odd exponents*.
The statement uses only Mathlib definitions. Its deliberate proof placeholder is
an independent specification; no proof module imports this file.
-/

@[expose] public section

namespace ART.Results

/-- The free Burnside group on at least two generators is infinite at every
odd exponent at least 557. -/
theorem freeBurnside_infinite (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 557 ≤ n) :
    Infinite (PresentedGroup (Set.range fun w : FreeGroup (Fin m) => w ^ n)) := by
  sorry

end ART.Results
