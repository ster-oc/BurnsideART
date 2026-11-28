module

public import ART.Relation.ForcedPrefix
public import ART.Semicanonical.DominantPreparationTurn
public import ART.Semicanonical.ProductPreparationTermination

/-! # Matching preparation histories before their common bounded fork -/

@[expose] public section

namespace ART

/-- Two actual preparation histories for the same input product have a
common mu-bounded word, followed by directed high paths to both endpoints.
Their earlier, possibly unbounded words are compared by forced seam turns. -/
theorem exists_common_bounded_fork_of_product_preparations
    {m n s : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 557 ≤ n) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (κ : ℚ) (hmin : 94 ≤ κ) (hmax : κ ≤ (n : ℚ) / 2 + 92)
    {A B p q X C L Q R U V p' q' X' C' L' Q' R' U' V' : FreeGroup (Fin m)}
    (hA : ¬HasLargeRankPower n s κ A) (hB : ¬HasLargeRankPower n s κ B)
    (h : RankPreparedProductHypotheses m n s κ A B p q X C L Q R U V)
    (h' : RankPreparedProductHypotheses m n s κ A B p' q' X' C' L' Q' R' U' V') :
    ∃ Z : FreeGroup (Fin m), Z ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) - 123) Z ∧
      Relation.ReflTransGen (IsRankTurnAtLeast n s 140) Z C ∧
      Relation.ReflTransGen (IsRankTurnAtLeast n s 140) Z C' := by
  have hnQ : (557 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  have hμ : κ + 62 ≤ (n : ℚ) - 123 := by linarith only [hnQ, hmax]
  have hθ (N k : ℕ) : κ + 46 ≤ (if k + 1 < N then (n : ℚ) - 46 else κ + 46) := by
    split_ifs <;> linarith only [hnQ, hmax]
  obtain ⟨N, F, P, M, S, hF₀, _hP₀, _hS₀, hFN, _hPN, _hMN, _hSN,
    hstates, hfree, hsteps⟩ := h.selected_run
  obtain ⟨N', F', P', M', S', hF'₀, _hP'₀, _hS'₀, hFN', _hPN', _hMN', _hSN',
    _hstates', _hfree', hsteps'⟩ := h'.selected_run
  obtain ⟨e₁, e₂, e₃, hreal⟩ := h.old_triangle
  obtain ⟨_htri, hleft, hright, _hred, _hword⟩ :=
    (triangleRealizes_iff n (s - 1) A B p q X e₁ e₂ e₃).mp hreal
  have hpA : p.toWord <+: A.toWord :=
    ⟨e₁.toWord ++ X.toWord, by simpa only [List.append_assoc] using hleft.symm⟩
  have hqB : q.toWord <:+ B.toWord := ⟨X⁻¹.toWord ++ e₂.toWord, hright.symm⟩
  have hN : ¬HasLargeRankPower n s ((n : ℚ) - 123) (F N) := by
    rw [hFN]
    exact fun hlarge => h.bounded (hlarge.mono_threshold (by linarith only [hμ]))
  have hN' : ¬HasLargeRankPower n s ((n : ℚ) - 123) (F' N') := by
    rw [hFN']
    exact fun hlarge => h'.bounded (hlarge.mono_threshold (by linarith only [hμ]))
  obtain ⟨k, hk, hk', heq, hsmall⟩ := exists_common_stopping_index F F' N N'
    (fun W => ¬HasLargeRankPower n s ((n : ℚ) - 123) W)
    (hF₀.trans hF'₀.symm) hN hN' (by
      intro i hi hi' hbad heq
      have hlarge : HasLargeRankPower n s ((n : ℚ) - 123) (F i) := Classical.not_not.mp hbad
      obtain ⟨_hcan, _hword, hprefix, hsuffix, _hmiddle⟩ := hstates i (by omega)
      have hP := not_hasLargeRankPower_of_infix hA (hprefix.trans hpA).isInfix
      have hS := not_hasLargeRankPower_of_infix hB (hsuffix.trans hqB).isInfix
      have hstep := hsteps i hi
      have hstep' := hsteps' i hi'
      rw [← heq] at hstep'
      exact hstep.target_eq_of_large_source hm hn hbound hs hprev κ ((n : ℚ) - 123)
        _ _ (by linarith only [hmin]) hμ (hθ N i) (hθ N' i)
        hstep' hP hS (hfree i hi) hlarge)
  have hpath : Relation.ReflTransGen (IsRankTurnAtLeast n s 140) (F k) (F N) :=
    reflTransGen_of_finite_history F N (fun i hi =>
    (hsteps i hi).measured.mono_threshold (by have := hθ N i; linarith only [this, hmin])) k hk
  have hpath' : Relation.ReflTransGen (IsRankTurnAtLeast n s 140) (F' k) (F' N') :=
    reflTransGen_of_finite_history F' N' (fun i hi =>
    (hsteps' i hi).measured.mono_threshold (by have := hθ N' i; linarith only [this, hmin])) k hk'
  exact ⟨F k, (hstates k hk).1, hsmall,
    by simpa only [hFN] using hpath,
    by simpa only [← heq, hFN'] using hpath'⟩

end ART
