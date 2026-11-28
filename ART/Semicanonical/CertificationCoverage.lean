module

public import ART.Semicanonical.CertificationCorridor
public import ART.Semicanonical.CertificationBoundaryPullback
public import ART.Semicanonical.OrderedGap
public import ART.Turns.FiniteMarkedReduction
public import ART.Turns.FiniteOccurrences

/-! # Every sufficiently long output occurrence is a stored signed label -/

@[expose] public section

namespace ART

/-- An ordered cut has at most two adjacent labels, including exterior cuts. -/
theorem ordered_gap_boundary_card_le_two {N : ℕ} (T : Finset (Fin N)) (cut : ℕ) :
    (T.filter (fun j => j.val + 1 = cut ∨ j.val = cut)).card ≤ 2 := by
  have hleft : (T.filter (fun j => j.val + 1 = cut)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    apply Fin.ext
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    omega
  have hright : (T.filter (fun j => j.val = cut)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact Fin.ext ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  rw [Finset.filter_or]
  exact (Finset.card_union_le _ _).trans (by omega)

section

variable {m n r N : ℕ} {A : FreeGroup (Fin m)}
  {E : Fin N → Fin N → Prop} [DecidableRel E] {lengths : Fin N → ℕ}
  {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
  {words : Finset (Fin N) → FreeGroup (Fin m)}
  {familyOcc signedOcc : Finset (Fin N) → Fin N →
    List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
  {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
  {familyLeft familyRight signedLeft signedRight :
    Finset (Fin N) → Fin N → List (Fin m × Bool)}
  {sideOcc : Finset (Fin N) → Fin N →
    List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
  {sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
  {sideCores : Fin N → Bool → List (Fin m × Bool)}
  {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
  (hCert : RankCertificationFamilyHypotheses m n r N A E lengths cores coreRoots
    words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
  (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
    signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)

include hCert hSigned

/-- An untracked output occurrence cannot have 140 periods. Erase all
nonboundary turns through the protected-core corridor at zero loss; the
at-most-two remaining forward diagrams each cost less than 31 periods.
The resulting source occurrence still has 78 periods, contrary to completeness. -/
theorem rank_certification_long_gap_false
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 557 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (T : Finset (Fin N)) (cut : ℕ) (hcut : cut ≤ N)
    (c : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n r)
    (M z R : List (Fin m × Bool)) (J : ℕ)
    (hmax : IsMaximalRankOccurrence n r (words T) M z R)
    (hperiod : z <+: (List.replicate J c.toWord).flatten)
    (hlong : 140 * c.toWord.length ≤ z.length)
    (hleft : ∀ j : Fin N, j.val < cut → (signedOcc T j).1.length < M.length)
    (hright : ∀ j : Fin N, cut ≤ j.val → M.length < (signedOcc T j).1.length) : False := by
  classical
  let boundary := fun j : Fin N => j.val + 1 = cut ∨ j.val = cut
  let P := fun (U : Finset (Fin N))
      (state : List (Fin m × Bool) × List (Fin m × Bool)) =>
    IsMaximalRankOccurrence n r (words U) state.1 z state.2 ∧
      (∀ j : Fin N, j.val < cut → (signedOcc U j).1.length < state.1.length) ∧
      (∀ j : Fin N, cut ≤ j.val → state.1.length < (signedOcc U j).1.length)
  have hstep : ∀ U ⊆ (Finset.univ : Finset (Fin N)), ∀ state, P U state →
      ∀ k ∈ U, ¬boundary k → ∃ next, P (U.erase k) next := by
    intro U _ state hstate k hk hnot
    have houtside : k.val + 1 < cut ∨ cut < k.val := by
      dsimp only [boundary] at hnot
      omega
    obtain ⟨M', R', hmax', hleft', hright', _, _⟩ :=
      rank_certification_corridor_erase hm hn hbound hprev hSigned U cut hcut k hk houtside
        state.1 z state.2 hstate.1 hstate.2.1 hstate.2.2
    exact ⟨(M', R'), hmax', hleft', hright'⟩
  obtain ⟨state, hstate⟩ := finite_subset_erase_to_filter boundary Finset.univ P hstep
    T (Finset.subset_univ T) (M, R) ⟨hmax, hleft, hright⟩
  let U₀ := T.filter boundary
  have hcard : U₀.card ≤ 2 := ordered_gap_boundary_card_le_two T cut
  have hboundary : ∀ k ∈ U₀, boundary k := fun k hk => (Finset.mem_filter.mp hk).2
  have pull : ∀ U : Finset (Fin N), (∀ k ∈ U, boundary k) →
      ∀ (L u Q : List (Fin m × Bool)) (d : FreeGroup (Fin m)) (K : ℕ),
      IsMaximalRankOccurrence n r (words U) L u Q →
      d ^ n ∈ relators n r → u <+: (List.replicate K d.toWord).flatten →
      d.toWord.length = c.toWord.length →
      (78 + 31 * U.card) * c.toWord.length ≤ u.length →
      (∀ j : Fin N, j.val < cut → (signedOcc U j).1.length < L.length) →
      (∀ j : Fin N, cut ≤ j.val → L.length < (signedOcc U j).1.length) → False := by
    intro U
    refine Finset.strongInductionOn U ?_
    intro U ih hU L u Q d K hmaxU hd hperiodU hdlen hreserve hleftU hrightU
    by_cases hempty : U = ∅
    · subst U
      have hseventyeight : 78 * d.toWord.length ≤ u.length := by
        simpa only [Finset.card_empty, Nat.mul_zero, Nat.add_zero, hdlen] using hreserve
      have hmem : (L, u, Q) ∈ Set.range (familyOcc ∅) := by
        rw [hCert.complete]
        exact ⟨by simpa only [hCert.source] using hmaxU, d, hd, K, hperiodU, hseventyeight⟩
      obtain ⟨j, hj⟩ := hmem
      have hsigned : signedOcc ∅ j = (L, u, Q) :=
        ((hSigned.side ∅ j).unprocessed (Finset.notMem_empty j)).1.trans hj
      by_cases hjleft : j.val < cut
      · have hbad : L.length < L.length := by simpa only [hsigned] using hleftU j hjleft
        exact (Nat.lt_irrefl _) hbad
      · have hbad : L.length < L.length := by simpa only [hsigned] using hrightU j (by omega)
        exact (Nat.lt_irrefl _) hbad
    · obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hcardPos : 0 < U.card := Finset.card_pos.mpr ⟨k, hk⟩
      have hfortyseven : 47 * d.toWord.length ≤ u.length := by
        rw [hdlen]
        exact (Nat.mul_le_mul_right c.toWord.length (by omega : 47 ≤ 78 + 31 * U.card)).trans hreserve
      obtain ⟨old, e, I, hmaxOld, he, helen, hperiodOld, hloss, hleftOld, hrightOld⟩ :=
        exists_rank_certification_boundary_pullback m n hm hn hbound r hr hprev hCert hSigned
          U k hk cut (hU k hk) d hd L u Q K hmaxU hperiodU hfortyseven hleftU hrightU
      have hsplit : (78 + 31 * U.card) * c.toWord.length =
          (78 + 31 * (U.card - 1)) * c.toWord.length + 31 * c.toWord.length := by
        rw [← Nat.add_mul]
        congr 1
        omega
      have hreserveOld : (78 + 31 * (U.erase k).card) * c.toWord.length ≤ old.2.1.length := by
        rw [Finset.card_erase_of_mem hk]
        rw [hsplit] at hreserve
        rw [hdlen] at hloss
        omega
      exact ih (U.erase k) (Finset.erase_ssubset hk)
        (fun j hj => hU j (Finset.mem_of_mem_erase hj))
        old.1 old.2.1 old.2.2 e I hmaxOld he hperiodOld (helen.trans hdlen)
        hreserveOld hleftOld hrightOld
  apply pull U₀ hboundary state.1 z state.2 c J hstate.1 hc hperiod rfl
  · exact (Nat.mul_le_mul_right c.toWord.length (by omega : 78 + 31 * U₀.card ≤ 140)).trans hlong
  · exact hstate.2.1
  · exact hstate.2.2

/-- Every maximal output occurrence of at least 140 periods is exactly one
stored signed label, with its aligned root. This is coverage, rather than a
bound only on the already stored labels. -/
theorem exists_rank_certification_label_of_large_output
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 557 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (T : Finset (Fin N)) (c : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n r)
    (M z R : List (Fin m × Bool)) (J : ℕ)
    (hmax : IsMaximalRankOccurrence n r (words T) M z R)
    (hperiod : z <+: (List.replicate J c.toWord).flatten)
    (hlong : 140 * c.toWord.length ≤ z.length) :
    ∃ j : Fin N, signedOcc T j = (M, z, R) ∧ signedRoots T j = c := by
  have hmark : ∃ j : Fin N, signedOcc T j = (M, z, R) := by
    by_contra hnone
    have hne (j : Fin N) : (signedOcc T j).1.length ≠ M.length := by
      intro heq
      exact hnone ⟨j, maximalRankOccurrence_start_injOn n r (words T)
        (hSigned.side T j).maximal hmax heq⟩
    obtain ⟨cut, hcut, hleft, hright⟩ := exists_ordered_gap
      (fun j => (signedOcc T j).1.length) (hSigned.ordered T) M.length hne
    exact rank_certification_long_gap_false hCert hSigned hm hn hbound hr hprev
      T cut hcut c hc M z R J hmax hperiod hlong hleft hright
  obtain ⟨j, hj⟩ := hmark
  obtain ⟨K, hperiodJ⟩ := (hSigned.side T j).fractional
  have hroot : c = signedRoots T j := eq_of_aligned_rank_periods_long n r (by omega) hr
    c (signedRoots T j) hc (hSigned.side T j).relator z J K hperiod
      (by simpa only [hj] using hperiodJ)
      ((Nat.mul_le_mul_right c.toWord.length (by omega : 16 ≤ 140)).trans hlong)
  exact ⟨j, hj, hroot.symm⟩

end

end ART

