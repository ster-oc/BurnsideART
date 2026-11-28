module

public import ART.Semicanonical.CyclicCost
public import ART.Semicanonical.LiteralPeriodDeletionCost

/-! # The direct paired-cut cost of one protected periodic contraction -/

@[expose] public section

namespace ART

/-- Compare the actual threshold-47 sums at two matched literal
cuts. Reserve the source central occurrence's deleted n periods, construct
nonduplicated old credits, and account for counted or uncounted surviving
marks, spanning marks and the exact fifteen-period remainder. Matching cuts
are supplied; neither an opaque cost inequality nor a rotation allowance is
assumed. The constructed literal-deletion estimate gives the stronger
n-440 drop, which also supplies the original n-556 bound. -/
theorem rank_periodic_contraction_matched_cut_cost (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 557 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ j, j ≤ r → RankCoreHypotheses m n j triangles)
    (a D E : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n (r + 1))
    (hD : IsCyclicallyCanonical n r D) (hE : IsCyclicallyCanonical n r E)
    (_hDnon : D ^ n ∉ Subgroup.normalClosure (⋃ j ≤ r + 1, relators n j))
    (P Q : List (Fin m × Bool)) (k : ℕ) (_hk : n + 15 ≤ k)
    (_hDword : D.toWord = P ++ (List.replicate k a.toWord).flatten ++ Q)
    (_hEword : E.toWord = P ++ (List.replicate (k - n) a.toWord).flatten ++ Q)
    (cut sourceCut : ℕ) (L R : List (Fin m × Bool))
    (hEcut : E.toWord.rotate cut = L ++ R)
    (hDcut : D.toWord.rotate sourceCut =
      L ++ (List.replicate n a.toWord).flatten ++ R) :
      (∑ p ∈ (finite_maximal_rank_occurrences_at_least n (r + 1) (by omega)
        (by omega) (FreeGroup.mk (E.toWord.rotate cut)) 47 (by norm_num)).toFinset,
          (p.1.2.1.length : ℚ) / (p.2.toWord.length : ℚ)) + ((n : ℚ) - 556) ≤
      (∑ p ∈ (finite_maximal_rank_occurrences_at_least n (r + 1) (by omega)
        (by omega) (FreeGroup.mk (D.toWord.rotate sourceCut)) 47 (by norm_num)).toFinset,
          (p.1.2.1.length : ℚ) / (p.2.toWord.length : ℚ)) := by
  have hsource : (FreeGroup.mk (D.toWord.rotate sourceCut)).toWord =
      L ++ (List.replicate n a.toWord).flatten ++ R := by
    rw [FreeGroup.toWord_mk,
      (cyclicallyReduced_rotate D.toWord hD.cyclicallyReduced sourceCut).isReduced.reduce_eq]
    exact hDcut
  have htarget : (FreeGroup.mk (E.toWord.rotate cut)).toWord = L ++ R := by
    rw [FreeGroup.toWord_mk,
      (cyclicallyReduced_rotate E.toWord hE.cyclicallyReduced cut).isReduced.reduce_eq]
    exact hEcut
  have hdrop := occurrence_sum_decreases_of_literal_period_deletion m n hm hn hbound
    (r + 1) (by omega) (fun i hi => hprev i (by omega))
    (FreeGroup.mk (D.toWord.rotate sourceCut)) (FreeGroup.mk (E.toWord.rotate cut))
    a ha L R hsource htarget
  linarith only [hdrop]

end ART
