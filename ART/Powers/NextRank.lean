module

public import ART.Powers.Contexts
public import ART.Word.Bounds

/-!
# Powers: NextRank

Part of the phase-one ART formalization. See `Infinitude.md` for obligations
and source correspondence.
-/

@[expose] public section

namespace ART

/-- Uniform exclusion of rank-`r+1` 166-th powers in a period's literal powers
bounds its rank-r canonical powers by 199. The estimate comes from two power-free
triangle ends and the periodic middle; it avoids a sharper unneeded estimate. -/
theorem canonical_power_not_hasLarge_next (m n : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)} (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 557 ≤ n) (r : ℕ) (hcore : ∀ j, j ≤ r + 1 → RankCoreHypotheses m n j triangles) (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot : a ^ n ∉ (⋃ i ≤ r, relators n i))
    (hocc : ∃ A ∈ canonicalWords n r,
      (List.replicate 15 a.toWord).flatten <:+: A.toWord)
    (hfree : ∀ b : FreeGroup (Fin m), IsPrimitive b → b ^ n ∈ relators n (r + 1) →
      ∀ N, ¬(List.replicate 166 b.toWord).flatten <:+: (List.replicate N a.toWord).flatten) :
    ∀ M, 60 ≤ M → ¬HasLargeRankPower n (r + 1) 199 (rankCanonicalForm n r (a ^ M)) := by
  obtain ⟨Y, X, _, _, ⟨D, vL, hD, hvL, hY⟩, ⟨E, vR, hE, hvR, hX⟩, hshape⟩ :=
    canonical_power_shape_with_boundaries m n hm hn hbound r (fun j hj => hcore j (hj.trans (Nat.le_succ r))) a ha hcyc hnot hocc
  intro M hM hlarge
  obtain ⟨b, hb, _, hrel, k, u, hperiod, hword, hlen⟩ :=
    (hasLargeRankPower_iff n (r + 1) 199 (rankCanonicalForm n r (a ^ M))).mp hlarge
  let middle := vL ++ (List.replicate (M - 30) a.toWord).flatten ++ vR
  have htotal : (rankCanonicalForm n r (a ^ M)).toWord = D.toWord ++ middle ++ E.toWord := by
    rw [hshape M hM, hY, hX]
    simp only [middle, List.append_assoc]
  have hmid : middle <:+: (List.replicate M a.toWord).flatten := by
    obtain ⟨L₀, hL₀⟩ := hvL
    obtain ⟨R₀, hR₀⟩ := hvR
    refine ⟨L₀, R₀, ?_⟩
    calc
      L₀ ++ middle ++ R₀ = (L₀ ++ vL) ++
          (List.replicate (M - 30) a.toWord).flatten ++ (vR ++ R₀) := by
        simp only [middle, List.append_assoc]
      _ = (List.replicate 15 a.toWord).flatten ++
          (List.replicate (M - 30) a.toWord).flatten ++
            (List.replicate 15 a.toWord).flatten := by rw [hL₀, hR₀]
      _ = (List.replicate (15 + (M - 30) + 15) a.toWord).flatten := by
        rw [← List.flatten_append, ← List.replicate_add,
          ← List.flatten_append, ← List.replicate_add]
      _ = _ := by rw [show 15 + (M - 30) + 15 = M by omega]
  have hnoD := IsPowerFreeModulo.not_next_rank_power_of_core (hcore (r + 1) le_rfl) hD b hb hrel
  have hnoE := IsPowerFreeModulo.not_next_rank_power_of_core (hcore (r + 1) le_rfl) hE b hb hrel
  have hnoMid : ¬(List.replicate 166 b.toWord).flatten <:+: middle :=
    fun h => hfree b hb hrel M (h.trans hmid)
  rw [htotal] at hword
  have hsmall := periodic_factor_length_lt_three_parts b.toWord D.toWord middle E.toWord
    15 166 15 k hnoD hnoMid hnoE u hword hperiod
  have hsmallNat : u.length < 199 * b.toWord.length := hsmall
  have hsmallQ : (u.length : ℚ) < (199 : ℚ) * (b.toWord.length : ℚ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (show (u.length : ℚ) < ((199 * b.toWord.length : ℕ) : ℚ) from Nat.cast_lt.mpr hsmallNat)
  exact (lt_asymm hlen hsmallQ)

/-- The preceding bound fits below IH 4's threshold, so these canonical powers
are already fixed by the next rank. -/
theorem canonical_power_fixed_next (m n : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)} (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 557 ≤ n) (r : ℕ) (hcore : ∀ j, j ≤ r + 1 → RankCoreHypotheses m n j triangles) (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot : a ^ n ∉ (⋃ i ≤ r, relators n i))
    (hocc : ∃ A ∈ canonicalWords n r,
      (List.replicate 15 a.toWord).flatten <:+: A.toWord)
    (hfree : ∀ b : FreeGroup (Fin m), IsPrimitive b → b ^ n ∈ relators n (r + 1) →
      ∀ N, ¬(List.replicate 166 b.toWord).flatten <:+: (List.replicate N a.toWord).flatten) :
    ∀ M, 60 ≤ M → rankCanonicalForm n (r + 1) (a ^ M) = rankCanonicalForm n r (a ^ M) := by
  intro M hM
  have hsmall := canonical_power_not_hasLarge_next m n hm hn hbound r hcore a ha hcyc hnot hocc hfree M hM
  have hmem : rankCanonicalForm n r (a ^ M) ∈ canonicalWords n (r + 1) := by
    apply (hcore (r + 1) le_rfl).immediate (Nat.zero_lt_succ r)
    · simpa only [Nat.add_sub_cancel] using
        rankCanonicalForm_mem ((hcore r (Nat.le_succ r))) (a ^ M)
    · intro hlarge
      exact hsmall (hlarge.mono_threshold (no_accumulation_threshold n hbound))
  rw [← rankCanonicalForm_comp_of_core (hcore r (Nat.le_succ r))
    (hcore (r + 1) le_rfl) (Nat.le_succ r) (a ^ M)]
  exact (hcore (r + 1) le_rfl).fixed _ hmem

end ART
