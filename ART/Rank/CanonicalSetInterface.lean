module

public import ART.Rank.Definitions

/-! # Set-level canonical hypotheses below normalization construction -/

@[expose] public section

namespace ART

/-- Canonical-set properties used by geometry. Their construction is proved
separately; importing this interface supplies no existence or normalization. -/
structure RankCanonicalSetHypotheses (m n s : ℕ) : Prop where
  nested : canonicalWords (m := m) n s ⊆ canonicalWords n (s - 1)
  immediate : ∀ x ∈ canonicalWords (m := m) n (s - 1),
    ¬HasLargeRankPower n s ((n : ℚ) / 2 - 5 * 15 - 2) x → x ∈ canonicalWords n s
  inv : ∀ x ∈ canonicalWords (m := m) n s, x⁻¹ ∈ canonicalWords n s
  bounded : ∀ x ∈ canonicalWords (m := m) n s,
    ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) x

end ART
