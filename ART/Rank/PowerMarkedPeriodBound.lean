module

public import ART.Rank.SuccessorInterface
public import ART.Word.CyclicCutBounds
public import ART.Turns.FreeFragments
public import ART.Semicanonical.BoundedFragments

/-! # The sharp periodic-merging dichotomy for the chosen square period -/

@[expose] public section

namespace ART

/-- Higher, the quantitative last part of `lem:power with 3tau+2`. The
actual old square triangle and its chosen smoothing middle determine D.
A large trace in powers of D either violates the 199 bound on C or forces
a conjugate positive power of a primitive next-rank relator root. -/
theorem rank_marked_square_period_bound_or_relator_power (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 557 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (_hcore : RankCoreHypotheses m n (r + 1) triangles)
    (C p q X d₁ d₂ d₃ D : FreeGroup (Fin m)) (M : List (Fin m × Bool))
    (_hC : C ∈ canonicalWords n r)
    (hreal : TriangleRealizes n r C C p q X d₁ d₂ d₃)
    (hcut : FreeGroup.reduceCyclically C.toWord = d₂.toWord ++ M ++ d₁.toWord)
    (hD : D.toWord = d₃.toWord ++ M)
    (hcyc : FreeGroup.IsCyclicallyReduced D.toWord) (hne : D ≠ 1)
    (hbounded : ¬HasLargeRankPower n (r + 1) 199 C) :
    (∀ N : ℕ, 1 ≤ N → ¬HasLargeRankPower n (r + 1) 414 (D ^ N)) ∨
      ∃ a : FreeGroup (Fin m), IsPrimitive a ∧ a ^ n ∈ relators n (r + 1) ∧
        ∃ k : ℕ, 0 < k ∧ IsConj D (a ^ k) := by
  classical
  by_cases hlarge : ∃ N : ℕ, 1 ≤ N ∧ HasLargeRankPower n (r + 1) 414 (D ^ N)
  · obtain ⟨N, _, hlarge⟩ := hlarge
    obtain ⟨c, _, _, hc, K, u, hperiod, hu, hlong⟩ :=
      (hasLargeRankPower_iff n (r + 1) 414 (D ^ N)).mp hlarge
    have hprevCore : ∀ i, i ≤ (r + 1) - 1 → RankCoreHypotheses m n i triangles :=
      fun i hi => (hprev i (by omega)).toRankCoreHypotheses
    obtain ⟨a, J, ha, halen, hup⟩ := exists_aligned_rank_period m n hm hn hbound
      (r + 1) (by omega) hprevCore c hc u K hperiod
    obtain ⟨haprim, hacyc⟩ := root_properties_of_pow_mem_relators n (r + 1)
      (by omega) (by omega) a ha
    have hpower : (List.replicate 414 a.toWord).flatten <+: u := by
      apply List.prefix_of_prefix_length_le
        (flatten_replicate_prefix a.toWord (show 414 ≤ J + 414 by omega))
        (hup.trans (flatten_replicate_prefix a.toWord (show J ≤ J + 414 by omega)))
      have hlen : 414 * a.toWord.length < u.length := by
        rw [halen]
        exact_mod_cast hlong
      simpa only [List.length_flatten, List.map_replicate, List.sum_replicate,
        nsmul_eq_mul, Nat.cast_id] using hlen.le
    have hpowerD : (List.replicate 414 a.toWord).flatten <:+:
        (List.replicate N D.toWord).flatten := by
      rw [word_pow_of_cyclicallyReduced D hcyc N] at hu
      exact hpower.isInfix.trans hu
    have hM : M <:+: C.toWord := by
      apply List.IsInfix.trans (l₂ := FreeGroup.reduceCyclically C.toWord)
      · rw [hcut]
        exact List.infix_append_right.trans List.infix_append_left
      · exact cyclicCore_isInfix C.toWord
    have hd₃ : IsPowerFreeModulo n ((r + 1) - 1) 15 d₃ := by
      simpa only [Nat.add_sub_cancel] using
        ((triangleRealizes_iff n r C C p q X d₁ d₂ d₃).mp hreal).1.free.2.2
    have hcuts : ∀ P Q : List (Fin m × Bool), D.toWord = P ++ Q →
        ¬(List.replicate 413 a.toWord).flatten <:+: Q ++ P := by
      intro P Q hPQ hsub
      let V := (List.replicate 413 a.toWord).flatten
      have hMbound : ∀ v, v <:+: M.reverse → v <:+: V.reverse →
          v.length ≤ 199 * a.toWord.length := by
        intro v hvM hvV
        have hvM' : v.reverse <:+: M := by
          simpa only [List.reverse_reverse] using hvM.reverse
        have hvV' : v.reverse <:+: V := by
          simpa only [List.reverse_reverse] using hvV.reverse
        have h := rank_fractional_infix_length_le_of_bounded n (r + 1)
          (by omega) (by omega) 199 C a hbounded ha 413 v.reverse
            (hvM'.trans hM) hvV'
        have h' : v.reverse.length ≤ 199 * a.toWord.length := by exact_mod_cast h
        simpa only [List.length_reverse] using h'
      have hfreebound : ∀ v, v <:+: d₃.toWord.reverse → v <:+: V.reverse →
          v.length < 15 * a.toWord.length := by
        intro v hvd hvV
        have hvd' : v.reverse <:+: d₃.toWord := by
          simpa only [List.reverse_reverse] using hvd.reverse
        have hvV' : v.reverse <:+: V := by
          simpa only [List.reverse_reverse] using hvV.reverse
        have h := rank_fractional_infix_length_lt_of_powerFreeModulo m n hm hn hbound
          (r + 1) (by omega) hprevCore a d₃ ha 15 413 hd₃ v.reverse hvd' hvV'
        simpa only [List.length_reverse] using h
      have hcutrev : M.reverse ++ d₃.toWord.reverse = Q.reverse ++ P.reverse := by
        simpa only [List.reverse_append] using congrArg List.reverse (hD.symm.trans hPQ)
      have hsubrev : V.reverse <:+: P.reverse ++ Q.reverse := by
        simpa only [List.reverse_append] using hsub.reverse
      have hshort := infix_length_lt_two_piece_cyclic_cut M.reverse d₃.toWord.reverse
        Q.reverse P.reverse V.reverse (199 * a.toWord.length) (15 * a.toWord.length)
          (Nat.mul_le_mul_right a.toWord.length (by omega)) hMbound hfreebound
            hcutrev V.reverse hsubrev (List.infix_refl _)
      have hlength : V.reverse.length = 413 * a.toWord.length := by
        simp only [V, List.length_reverse, List.length_flatten, List.map_replicate,
          List.sum_replicate, nsmul_eq_mul, Nat.cast_id]
      omega
    obtain ⟨k, hconj⟩ := isConj_pow_of_long_power_infix_of_cyclic_cut_bound
      D a hcyc hacyc haprim 413 hcuts N hpowerD
    have hk : 0 < k := by
      by_contra hnot
      have hk0 : k = 0 := by omega
      rw [hk0, pow_zero] at hconj
      exact hne (isConj_one_left.mp hconj)
    exact Or.inr ⟨a, haprim, ha, k, hk, hconj⟩
  · exact Or.inl (fun N hN h => hlarge ⟨N, hN, h⟩)

end ART
