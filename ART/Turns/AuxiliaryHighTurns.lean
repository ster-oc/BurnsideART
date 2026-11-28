module

public import ART.Turns.BoundedInverse
public import Mathlib.Tactic.Linarith

/-! # Every turn between two auxiliary-band endpoints is high in both directions -/

@[expose] public section

namespace ART

/-- The actual complement budget and the bounds on BOTH endpoints force
both designated turns above 156. This retains sixteen periods for transport
past one final letter. No new intermediate-band hypothesis is used. -/
theorem IsRankTurnAtLeast.high156_of_auxiliary_endpoint_bounds (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 557 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m)) (hturn : IsRankTurnAtLeast n r 15 A B)
    (hsmallA : ¬HasLargeRankPower n r ((n : ℚ) / 2 + 92) A)
    (hsmallB : ¬HasLargeRankPower n r ((n : ℚ) / 2 + 92) B) :
    IsRankTurnAtLeast n r 156 A B ∧ IsRankTurnAtLeast n r 156 B A := by
  obtain ⟨hA, L, u, R, a, K, hmax, ha, hu, hmeasure, hB⟩ :=
    (isRankTurnAtLeast_iff n r 15 A B).mp hturn
  have huBound := hmax.length_le_of_not_hasLargeRankPower n r (by omega) hr
    ((n : ℚ) / 2 + 92) A L u R a ha K hu hsmallA
  have hband : (n : ℚ) / 2 + 92 ≤ ((n - 46 : ℕ) : ℚ) := by
    convert auxiliary_turn_band_bound n hbound using 1
    ring
  have hiQ := huBound.trans
    (mul_le_mul_of_nonneg_right hband (Nat.cast_nonneg a.toWord.length))
  have hlo : 15 * a.toWord.length ≤ u.length := by exact_mod_cast hmeasure
  have hhi : u.length ≤ (n - 46) * a.toWord.length := by exact_mod_cast hiQ
  obtain ⟨C, M, v, T, b, J, hC, hforward, _hback, hmaxV, hb, hv,
    hblen, hinverse, hbudget, _hupper⟩ :=
    exists_reversible_rank_turn_of_bounded_occurrence m n hm hn hbound r hr hprev
      A hA L u R hmax a ha K hu hlo hhi
  have hCB : C = B := hC.trans hB.symm
  cases hCB
  have hvBound := hmaxV.length_le_of_not_hasLargeRankPower n r (by omega) hr
    ((n : ℚ) / 2 + 92) B M v T b hb J hv hsmallB
  rw [hblen] at hvBound
  have hbudgetQ : ((n : ℚ) - 30) * a.toWord.length < (u.length : ℚ) + v.length := by
    have h := hbudget
    have hcastAdd : ((n - 30 : ℕ) : ℚ) + 30 = n := by
      exact_mod_cast (Nat.sub_add_cancel (show 30 ≤ n by omega) : n - 30 + 30 = n)
    have hcast : ((n - 30 : ℕ) : ℚ) = (n : ℚ) - 30 := by
      linarith only [hcastAdd]
    have hq : ((n - 30 : ℕ) : ℚ) * a.toWord.length < (u.length : ℚ) + v.length := by
      exact_mod_cast h
    simpa only [hcast] using hq
  have hnQ : (557 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  have hnum : (156 : ℚ) ≤ (n : ℚ) - 30 - ((n : ℚ) / 2 + 92) := by
    linarith only [hnQ]
  have hmul := mul_le_mul_of_nonneg_right hnum (Nat.cast_nonneg a.toWord.length)
  have huHigh : (156 : ℚ) * a.toWord.length ≤ (u.length : ℚ) := by
    nlinarith only [hmul, hbudgetQ, hvBound]
  have hvHigh : (156 : ℚ) * b.toWord.length ≤ (v.length : ℚ) := by
    rw [hblen]
    nlinarith only [hmul, hbudgetQ, huBound]
  exact ⟨(isRankTurnAtLeast_iff n r 156 A B).mpr
      ⟨hA, L, u, R, a, K, hmax, ha, hu, huHigh, hB⟩,
    (isRankTurnAtLeast_iff n r 156 B A).mpr
      ⟨hforward.mem_canonicalWords (hprev (r - 1) le_rfl),
        M, v, T, b, J, hmaxV, hb, hv, hvHigh, hinverse⟩⟩

/-- The original 140-period comparison interface follows by lowering
the threshold of the SAME two designated witnesses. -/
theorem IsRankTurnAtLeast.high_of_auxiliary_endpoint_bounds (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 557 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m)) (hturn : IsRankTurnAtLeast n r 15 A B)
    (hsmallA : ¬HasLargeRankPower n r ((n : ℚ) / 2 + 92) A)
    (hsmallB : ¬HasLargeRankPower n r ((n : ℚ) / 2 + 92) B) :
    IsRankTurnAtLeast n r 140 A B ∧ IsRankTurnAtLeast n r 140 B A := by
  have h := hturn.high156_of_auxiliary_endpoint_bounds m n hm hn hbound r hr hprev
    A B hsmallA hsmallB
  exact ⟨h.1.mono_threshold (by norm_num), h.2.mono_threshold (by norm_num)⟩

end ART
