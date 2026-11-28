module

public import ART.Semicanonical.AuxiliaryLetterInterface
public import ART.Rank.SuccessorInterface
public import ART.Semicanonical.AuxiliaryRefinement

/-! # Every auxiliary class is a finite collected letter fold -/

@[expose] public section

namespace ART

theorem rank_auxiliary_classes_generated_by_letters (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 557 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (hOne : (1 : FreeGroup (Fin m)) ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower (m := m) n s ((n : ℚ) / 2 + 61) 1)
    (generators : Fin m → RankAuxiliaryClass m n s)
    (hletters : RankAuxiliaryLetterCollectionHypotheses m n s hOne generators) :
    ∀ c : RankAuxiliaryClass m n s, ∃ w : List (Fin m × Bool),
      w.foldl (fun a x => rankAuxiliaryMul n s a
        (cond x.2 (generators x.1) (rankAuxiliaryInv n s (generators x.1))))
        (rankAuxiliaryOne n s hOne) = c := by
  intro c
  obtain ⟨A, rfl⟩ := rankAuxiliaryClassOf_surjective n s c
  have hprevCore : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  obtain ⟨B, hB, hsmallB, hAB⟩ := exists_lambda_representative_in_auxiliary_class
    m n hm hn hbound s (by omega) hprevCore A.val A.property.1 A.property.2
  have hBband : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61) B :=
    fun h => hsmallB (h.mono_threshold (by linarith))
  let B' : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61) X} := ⟨B, hB, hBband⟩
  have heq := equivalence_semicanonical_turns_on_subtype m n hm hn hbound s
    (by omega) hprevCore ((n : ℚ) / 2 + 61) (by linarith)
  have hclass : rankAuxiliaryClassOf n s A = rankAuxiliaryClassOf n s B' :=
    (rankAuxiliaryClassOf_eq_iff n s heq A B').mpr hAB
  exact ⟨B.toWord, (hletters.collects B' hsmallB).trans hclass.symm⟩

end ART
