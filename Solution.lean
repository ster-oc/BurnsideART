module

public import ART

/-! # Proof of the independent Burnside infinitude challenge -/

@[expose] public section

namespace ART.Results

theorem freeBurnside_infinite (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 557 ≤ n) :
    Infinite (PresentedGroup (Set.range fun w : FreeGroup (Fin m) => w ^ n)) := by
  exact ART.freeBurnside_infinite m n hm hn hbound

end ART.Results
