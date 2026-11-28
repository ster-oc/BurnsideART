module

public import ART.Turns.FamilySides
public import ART.Turns.ConsecutiveFamily
public import ART.Turns.FamilyCoherence

/-! # Constructing certification's coherent marked family from its enumeration -/

@[expose] public section

namespace ART

/-- Build all finite subset words and both orientations of every marked
side from a complete ordered enumeration. Every field is proved using the
preceding-rank hypotheses; no current-rank normalization is assumed. -/
theorem exists_rank_certification_family (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 557 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ j, j ≤ r - 1 → RankCoreHypotheses m n j triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1)) (N : ℕ)
    (occ : Fin N → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (roots : Fin N → FreeGroup (Fin m))
    (hdata : ∀ i, IsMaximalRankOccurrence n r A (occ i).1 (occ i).2.1 (occ i).2.2 ∧
      roots i ^ n ∈ relators n r ∧ ∃ K : ℕ,
        (occ i).2.1 <+: (List.replicate K (roots i).toWord).flatten ∧
          78 * (roots i).toWord.length ≤ (occ i).2.1.length ∧
          (occ i).2.1.length ≤ (n - 123) * (roots i).toWord.length)
    (hordered : StrictMono (fun i => (occ i).1.length))
    (hcomplete : Set.range occ = {t | IsMaximalRankOccurrence n r A t.1 t.2.1 t.2.2 ∧
      ∃ a : FreeGroup (Fin m), a ^ n ∈ relators n r ∧ ∃ K : ℕ,
        t.2.1 <+: (List.replicate K a.toWord).flatten ∧ 78 * a.toWord.length ≤ t.2.1.length})
    (E : Fin N → Fin N → Prop) [DecidableRel E]
    (hE : ∀ i j, E i j ↔ i ⋖ j ∨ j ⋖ i) :
    ∃ cores : Fin N → List (Fin m × Bool), ∃ coreRoots : Fin N → FreeGroup (Fin m),
    ∃ words : Finset (Fin N) → FreeGroup (Fin m),
    ∃ familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m),
    ∃ familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool),
    ∃ sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m),
      RankCertificationFamilyHypotheses m n r N A E (fun i => (roots i).toWord.length)
        cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots := by
  obtain ⟨cores, coreRoots, leftCaps, rightCaps, hbase⟩ :=
    exists_initial_consecutive_rank_turn_family m n hm hn hbound r hr hprev A hA occ roots
      hdata hordered E hE
  obtain ⟨words, familyOcc, familyRoots, familyLeft, familyRight,
    hwords, hocc, hroots, _, _, hstage, hface⟩ :=
    exists_coherent_rank_turn_family m n hm hn hbound r hr hprev hbase
  obtain ⟨sideOcc, sideRoots, hsides⟩ := exists_rank_turn_family_sides m n hm hn hbound r hr hprev
    words familyOcc familyRoots familyLeft familyRight hstage
      (fun T hT i hi => (hface T hT i hi).2.1)
  refine ⟨cores, coreRoots, words, familyOcc, familyRoots, familyLeft, familyRight, sideOcc, sideRoots, {
    source := hwords
    graph := hE
    ordered := by simpa only [hocc] using hordered
    complete := by simpa only [hocc] using hcomplete
    original_bounds := ?_
    stage := fun T => hstage T (Finset.subset_univ T)
    face := fun T => hface T (Finset.subset_univ T)
    sides := fun T i => hsides T (Finset.subset_univ T) i (Finset.mem_univ i) }⟩
  intro i
  obtain ⟨_, _, _, _, hlo, hhi⟩ := hdata i
  simpa only [hocc] using And.intro hlo hhi

end ART
