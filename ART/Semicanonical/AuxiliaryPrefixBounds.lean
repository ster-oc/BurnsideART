module

public import ART.Semicanonical.CorrectingCapBounds

/-! # Every old-normalized prefix of a lambda input stays in the auxiliary band -/

@[expose] public section

namespace ART

theorem rank_normalized_prefix_auxiliary_bound (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 557 ≤ n) (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (A a : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (s - 1))
    (hsmall : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) A)
    (hpre : a.toWord <+: A.toWord) :
    ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61) (rankCanonicalForm n (s - 1) a) := by
  obtain ⟨p, d₁, d₃, htri, ha, hword⟩ :=
    (hprev (s - 1) le_rfl).prefix_triangle A hA a hpre
  have hpA : p.toWord <+: A.toWord :=
    (show p.toWord <+: a.toWord from ⟨d₁.toWord, ha.symm⟩).trans hpre
  have hpSmall := not_hasLargeRankPower_of_infix hsmall hpA.isInfix
  have hbound' := not_hasLargeRankPower_append_powerFreeModulo_cap m n hm hn hbound s hs
    hprev ((n : ℚ) / 2 + 46) p d₃ (rankCanonicalForm n (s - 1) a)
      hword hpSmall htri.free.2.2
  simpa only [show (n : ℚ) / 2 + 46 + 15 = (n : ℚ) / 2 + 61 by ring] using hbound'

end ART
