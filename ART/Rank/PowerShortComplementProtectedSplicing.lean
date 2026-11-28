module

public import ART.Rank.PowerNormalizedPeriodicFamily
public import ART.Rank.PowerShortComplementPeriodicCost

/-! # Short complements with an actual nonempty untouched tail -/

@[expose] public section

namespace ART

/-- Higher: construct one protected periodic family and the actual paired
cut budget in the remaining nonempty-tail case. The SAME normalized U has
both an actual current forty-fifth power in its cyclic core and an actual
rank fraction above 198. The two explicit easy fallback cases have already
been removed, but the parallel-turn geometry and cost remain unproved. -/
theorem exists_short_complement_protected_splicing_of_large_output (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 557 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (hcore : RankCoreHypotheses m n (r + 1) triangles)
    (B A : FreeGroup (Fin m)) (hB : IsCyclicallyCanonical n r B)
    (hnon : B ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i))
    (X Y L u R : List (Fin m × Bool)) (N : ℕ) (a : FreeGroup (Fin m)) (J : ℕ)
    (hmark : RankGreedyPeriodicMarkHypotheses n r B A X Y L u R N a J)
    (hshort : u.length ≤ B.toWord.length)
    (k : ℕ) (b : List (Fin m × Bool)) (hb : b <+: a.toWord)
    (hbshort : b.length < a.toWord.length)
    (hdecomp : u = (List.replicate k a.toWord).flatten ++ b)
    (hk : k < n + 15)
    (cut : ℕ) (D : FreeGroup (Fin m))
    (hDsource : D = FreeGroup.mk (B.toWord.rotate cut))
    (hposition : L.length = X.length + cut)
    (hD : IsCyclicallyCanonical n r D)
    (hDnon : D ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i))
    (hprefix : u <+: D.toWord)
    (U : FreeGroup (Fin m))
    (hU : U = rankCanonicalForm n r ((a ^ n)⁻¹ * D))
    (htail : u.length < D.toWord.length)
    (c : FreeGroup (Fin m)) (hc : IsPrimitive c) (hcrel : c ^ n ∈ relators n (r + 1))
    (hcoreMark : (List.replicate 45 c.toWord).flatten <:+:
      FreeGroup.reduceCyclically U.toWord)
    (d : FreeGroup (Fin m)) (hd : IsPrimitive d)
    (hdcyc : FreeGroup.IsCyclicallyReduced d.toWord) (hdrel : d ^ n ∈ relators n (r + 1))
    (Jd : ℕ) (z : List (Fin m × Bool))
    (hzperiod : z <:+: (List.replicate Jd d.toWord).flatten)
    (hzU : z <:+: U.toWord) (hzlarge : (198 : ℚ) * d.toWord.length < (z.length : ℚ)) :
    ∃ C : FreeGroup (Fin m), RankGreedySplicingHypotheses m n r (by omega) U C D := by
  obtain ⟨C, K₀, M₀, W, Z, hfamily, hC, hCnon⟩ :=
    exists_rank_periodic_family_of_normalized_relator_turn m n hm hn hbound r
      (hprev r le_rfl).toRankHypotheses a D U hmark.relator hDnon hU
  have hperiodic : ∃ K M₀ : ℕ, ∃ W Z : FreeGroup (Fin m),
      ∀ M, M₀ ≤ M → (rankCanonicalForm n r (U ^ M)).toWord =
        W.toWord ++ (List.replicate (M - K) C.toWord).flatten ++ Z.toWord :=
    ⟨K₀, M₀, W, Z, hfamily⟩
  refine ⟨C, hperiodic, ?_⟩
  exact short_complement_periodic_family_paired_cut_cost m n hm hn hbound r hr
    triangles hprev hcore B A hB hnon X Y L u R N a J hmark hshort
    k b hb hbshort hdecomp hk cut D hDsource hposition hD hDnon hprefix
    U hU htail c hc hcrel hcoreMark d hd hdcyc hdrel Jd z hzperiod hzU hzlarge
    C hperiodic hC hCnon

end ART
