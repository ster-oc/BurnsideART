module

public import ART.Semicanonical.AuxiliaryProductInterface
public import Mathlib.Data.List.Induction

/-! # Prefix collection using the explicit product before associativity -/

@[expose] public section

namespace ART

theorem rank_auxiliary_prefix_fold_eq_class {m n s : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcore : RankCoreHypotheses m n (s - 1) triangles)
    (hOne : (1 : FreeGroup (Fin m)) ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower (m := m) n s ((n : ℚ) / 2 + 61) 1)
    (hmul : RankAuxiliaryMulRealizationHypotheses m n s (rankAuxiliaryMul n s))
    (generators : Fin m → RankAuxiliaryClass m n s)
    (hletters : ∀ x : Fin m × Bool,
      FreeGroup.mk [x] ∈ canonicalWords n (s - 1) ∧
        ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61) (FreeGroup.mk [x]))
    (hsigned : ∀ x : Fin m × Bool,
      cond x.2 (generators x.1) (rankAuxiliaryInv n s (generators x.1)) =
        rankAuxiliaryClassOf n s ⟨FreeGroup.mk [x], hletters x⟩)
    (w : List (Fin m × Bool))
    (hprefix : ∀ j, j ≤ w.length →
      rankCanonicalForm n (s - 1) (FreeGroup.mk (w.take j)) ∈ canonicalWords n (s - 1) ∧
        ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61)
          (rankCanonicalForm n (s - 1) (FreeGroup.mk (w.take j))))
    (hwhole : rankCanonicalForm n (s - 1) (FreeGroup.mk w) ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61) (rankCanonicalForm n (s - 1) (FreeGroup.mk w))) :
    w.foldl (fun a x => rankAuxiliaryMul n s a
      (cond x.2 (generators x.1) (rankAuxiliaryInv n s (generators x.1))))
        (rankAuxiliaryOne n s hOne) =
      rankAuxiliaryClassOf n s ⟨rankCanonicalForm n (s - 1) (FreeGroup.mk w), hwhole⟩ := by
  induction w using List.reverseRecOn with
  | nil =>
    simpa only [List.foldl_nil, ← FreeGroup.one_eq_mk, hcore.fixed 1 hOne.1] using
      rankAuxiliaryOne_eq_class n s hOne
  | append_singleton w x ih =>
    have hprefixW (j : ℕ) (hj : j ≤ w.length) :
        rankCanonicalForm n (s - 1) (FreeGroup.mk (w.take j)) ∈ canonicalWords n (s - 1) ∧
          ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61)
            (rankCanonicalForm n (s - 1) (FreeGroup.mk (w.take j))) := by
      have h := hprefix j (by simp only [List.length_append, List.length_singleton]; omega)
      simpa only [List.take_append_of_le_length hj] using h
    have hwholeW : rankCanonicalForm n (s - 1) (FreeGroup.mk w) ∈ canonicalWords n (s - 1) ∧
        ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61) (rankCanonicalForm n (s - 1) (FreeGroup.mk w)) := by
      simpa only [List.take_length] using hprefixW w.length le_rfl
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih hprefixW hwholeW, hsigned x]
    apply hmul.bounded_product
      ⟨rankCanonicalForm n (s - 1) (FreeGroup.mk w), hwholeW⟩
      ⟨FreeGroup.mk [x], hletters x⟩
      ⟨rankCanonicalForm n (s - 1) (FreeGroup.mk (w ++ [x])), hwhole⟩
    rw [rankCanonicalForm_mul_left hcore, FreeGroup.mul_mk]

end ART
