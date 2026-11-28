module

public import ART.Semicanonical.PreparationCommonBoundedFork
public import ART.Semicanonical.DominantSeamOtherOccurrences

/-! # Preparations whose initial old products have one very high turn -/

@[expose] public section

namespace ART

/-- A high initial link may be prepended to the second selected history.
The two histories then agree until one reaches the common bounded band.
At index zero the dominant seam is compared with the supplied link; at later
indices it is compared with the actual step of the second preparation. -/
theorem exists_common_bounded_fork_of_linked_preparations
    {m n s : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 557 ≤ n) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (κ : ℚ) (hmin : 94 ≤ κ) (hmax : κ ≤ (n : ℚ) / 2 + 92)
    (θ : ℚ) (hθlink : κ < θ) (hθhigh : 140 ≤ θ)
    {A B p q X C L Q R U V A' B' p' q' X' C' L' Q' R' U' V' : FreeGroup (Fin m)}
    (hA : ¬HasLargeRankPower n s κ A) (hB : ¬HasLargeRankPower n s κ B)
    (h : RankPreparedProductHypotheses m n s κ A B p q X C L Q R U V)
    (h' : RankPreparedProductHypotheses m n s κ A' B' p' q' X' C' L' Q' R' U' V')
    (hlink : IsRankTurnAtLeast n s θ
      (rankCanonicalForm n (s - 1) (A * B))
      (rankCanonicalForm n (s - 1) (A' * B'))) :
    ∃ Z : FreeGroup (Fin m), Z ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) - 123) Z ∧
      Relation.ReflTransGen (IsRankTurnAtLeast n s 140) Z C ∧
      Relation.ReflTransGen (IsRankTurnAtLeast n s 140) Z C' := by
  have hnQ : (557 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  have hμ : κ + 62 ≤ (n : ℚ) - 123 := by linarith only [hnQ, hmax]
  have hθ (N k : ℕ) : κ + 46 ≤ (if k + 1 < N then (n : ℚ) - 46 else κ + 46) := by
    split_ifs <;> linarith only [hnQ, hmax]
  obtain ⟨N, F, P, Mid, S, hF₀, _hP₀, _hS₀, hFN, _hPN, _hMN, _hSN,
    hstates, hfree, hsteps⟩ := h.selected_run
  obtain ⟨N', F', P', Mid', S', hF'₀, _hP'₀, _hS'₀, hFN', _hPN', _hMN', _hSN',
    _hstates', _hfree', hsteps'⟩ := h'.selected_run
  let G : ℕ → FreeGroup (Fin m) :=
    fun i => Nat.casesOn i (rankCanonicalForm n (s - 1) (A * B)) F'
  obtain ⟨e₁, e₂, e₃, hreal⟩ := h.old_triangle
  obtain ⟨_htri, hleft, hright, _hred, _hword⟩ :=
    (triangleRealizes_iff n (s - 1) A B p q X e₁ e₂ e₃).mp hreal
  have hpA : p.toWord <+: A.toWord :=
    ⟨e₁.toWord ++ X.toWord, by simpa only [List.append_assoc] using hleft.symm⟩
  have hqB : q.toWord <:+ B.toWord := ⟨X⁻¹.toWord ++ e₂.toWord, hright.symm⟩
  have hN : ¬HasLargeRankPower n s ((n : ℚ) - 123) (F N) := by
    rw [hFN]
    exact fun hlarge => h.bounded (hlarge.mono_threshold (by linarith only [hμ]))
  have hN' : ¬HasLargeRankPower n s ((n : ℚ) - 123) (G (N' + 1)) := by
    change ¬HasLargeRankPower n s ((n : ℚ) - 123) (F' N')
    rw [hFN']
    exact fun hlarge => h'.bounded (hlarge.mono_threshold (by linarith only [hμ]))
  obtain ⟨k, hk, hk', heq, hsmall⟩ := exists_common_stopping_index F G N (N' + 1)
    (fun W => ¬HasLargeRankPower n s ((n : ℚ) - 123) W) hF₀ hN hN' (by
      intro i hi hi' hbad heq
      have hlarge : HasLargeRankPower n s ((n : ℚ) - 123) (F i) := Classical.not_not.mp hbad
      obtain ⟨_hcan, _hword, hprefix, hsuffix, _hmiddle⟩ := hstates i (by omega)
      have hP := not_hasLargeRankPower_of_infix hA (hprefix.trans hpA).isInfix
      have hS := not_hasLargeRankPower_of_infix hB (hsuffix.trans hqB).isInfix
      cases i with
      | zero =>
        have hother : IsRankTurnAtLeast n s θ (F 0) (F' 0) := by
          rw [hF₀, hF'₀]
          exact hlink
        exact (hsteps 0 hi).target_eq_of_large_source_and_turn_above_outside_bound hm hn hbound hs hprev κ
          ((n : ℚ) - 123) _ θ (by linarith only [hmin]) hμ (hθ N 0)
          hθlink hother hP hS (hfree 0 hi) hlarge
      | succ i =>
        have heq' : F (i + 1) = F' i := heq
        have hother := hsteps' i (by omega : i < N')
        rw [← heq'] at hother
        exact (hsteps (i + 1) hi).target_eq_of_large_source hm hn hbound hs hprev κ
          ((n : ℚ) - 123) _ _ (by linarith only [hmin]) hμ (hθ N (i + 1)) (hθ N' i)
          hother hP hS (hfree (i + 1) hi) hlarge)
  have hpath : Relation.ReflTransGen (IsRankTurnAtLeast n s 140) (F k) (F N) :=
    reflTransGen_of_finite_history F N (fun i hi =>
      (hsteps i hi).measured.mono_threshold (by have := hθ N i; linarith only [this, hmin])) k hk
  have hstepG : ∀ i, i < N' + 1 → IsRankTurnAtLeast n s 140 (G i) (G (i + 1)) := by
    intro i hi
    cases i with
    | zero =>
      change IsRankTurnAtLeast n s 140 (rankCanonicalForm n (s - 1) (A * B)) (F' 0)
      rw [hF'₀]
      exact hlink.mono_threshold hθhigh
    | succ i =>
      exact (hsteps' i (by omega)).measured.mono_threshold
        (by have := hθ N' i; linarith only [this, hmin])
  have hpath' := reflTransGen_of_finite_history G (N' + 1) hstepG k hk'
  exact ⟨F k, (hstates k hk).1, hsmall, by simpa only [hFN] using hpath,
    by simpa only [← heq, G, Nat.casesOn, hFN'] using hpath'⟩

/-- The original n−61 specialization retains its public interface. -/
theorem exists_common_bounded_fork_of_high_linked_preparations
    {m n s : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 557 ≤ n) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (κ : ℚ) (hmin : 94 ≤ κ) (hmax : κ ≤ (n : ℚ) / 2 + 92)
    {A B p q X C L Q R U V A' B' p' q' X' C' L' Q' R' U' V' : FreeGroup (Fin m)}
    (hA : ¬HasLargeRankPower n s κ A) (hB : ¬HasLargeRankPower n s κ B)
    (h : RankPreparedProductHypotheses m n s κ A B p q X C L Q R U V)
    (h' : RankPreparedProductHypotheses m n s κ A' B' p' q' X' C' L' Q' R' U' V')
    (hlink : IsRankTurnAtLeast n s ((n : ℚ) - 61)
      (rankCanonicalForm n (s - 1) (A * B))
      (rankCanonicalForm n (s - 1) (A' * B'))) :
    ∃ Z : FreeGroup (Fin m), Z ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) - 123) Z ∧
      Relation.ReflTransGen (IsRankTurnAtLeast n s 140) Z C ∧
      Relation.ReflTransGen (IsRankTurnAtLeast n s 140) Z C' := by
  have hnQ : (557 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  exact exists_common_bounded_fork_of_linked_preparations hm hn hbound hs hprev
    κ hmin hmax ((n : ℚ) - 61) (by linarith only [hnQ, hmax])
    (by linarith only [hnQ]) hA hB h h' hlink

end ART
