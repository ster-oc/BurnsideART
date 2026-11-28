module

public import ART.Semicanonical.AuxiliaryInversion
public import ART.Semicanonical.AuxiliaryProductInterface
public import Mathlib.Tactic.Linarith

/-! # The elementary inverse representative equation with its premises proved -/

@[expose] public section

namespace ART

theorem rankAuxiliaryInv_classOf_of_previous (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 557 ≤ n) (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (A B : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61) X}) (hB : B.val = A.val⁻¹) :
    rankAuxiliaryInv n s (rankAuxiliaryClassOf n s A) = rankAuxiliaryClassOf n s B := by
  have heq := equivalence_semicanonical_turns_on_subtype m n hm hn hbound s hs hprev
    ((n : ℚ) / 2 + 61) (by linarith)
  have hclosed (C : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61) X}) :
      C.val⁻¹ ∈ canonicalWords n (s - 1) ∧
        ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61) C.val⁻¹ := by
    refine ⟨canonicalWords_inv (hprev (s - 1) le_rfl) _ C.property.1, ?_⟩
    intro hlarge
    have hback := hlarge.inv_of_core n s (by omega) hs hprev
    exact C.property.2 (by simpa only [inv_inv] using hback)
  have hrespect (C D : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61) X})
      (hCD : IsSemicanonicalTurnEquivalent n s C.val D.val) :
      IsSemicanonicalTurnEquivalent n s C.val⁻¹ D.val⁻¹ :=
    hCD.inv m n hm hn hbound s hs hprev
  rw [rankAuxiliaryInv_classOf n s heq hclosed hrespect A]
  apply congrArg (rankAuxiliaryClassOf n s)
  exact Subtype.ext hB.symm

end ART
