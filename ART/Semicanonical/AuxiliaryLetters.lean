module

public import ART.Rank.ShortWords
public import ART.Semicanonical.AuxiliaryInverseClasses
public import ART.Semicanonical.AuxiliaryLetterInterface

/-! # Actual positive generators and their signed auxiliary classes -/

@[expose] public section

namespace ART

theorem rank_auxiliary_letter_domain {m : ℕ} (n s : ℕ) (hbound : 557 ≤ n)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (x : Fin m × Bool) :
    FreeGroup.mk [x] ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61) (FreeGroup.mk [x]) := by
  have hword : (FreeGroup.mk [x]).toWord = [x] := by
    rw [FreeGroup.toWord_mk,
      FreeGroup.IsReduced.reduce_eq FreeGroup.IsCyclicallyReduced.singleton.isReduced]
  have hnQ : (557 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  constructor
  · apply canonicalWords_of_short_word_upto n (s - 1) triangles hprev
    rw [hword, List.length_singleton]
    norm_num only [Nat.cast_one]
    linarith only [hnQ]
  · apply not_hasLargeRankPower_of_word_length_le n s
    rw [hword, List.length_singleton]
    norm_num only [Nat.cast_one]
    linarith only [hnQ]

theorem exists_rank_auxiliary_signed_generators (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 557 ≤ n) (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (hletters : ∀ x : Fin m × Bool, FreeGroup.mk [x] ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61) (FreeGroup.mk [x])) :
    ∃ generators : Fin m → RankAuxiliaryClass m n s, ∀ x : Fin m × Bool,
      cond x.2 (generators x.1) (rankAuxiliaryInv n s (generators x.1)) =
        rankAuxiliaryClassOf n s ⟨FreeGroup.mk [x], hletters x⟩ := by
  let generators : Fin m → RankAuxiliaryClass m n s := fun i =>
    rankAuxiliaryClassOf n s ⟨FreeGroup.mk [(i, true)], hletters (i, true)⟩
  refine ⟨generators, ?_⟩
  rintro ⟨i, bit⟩
  cases bit with
  | true => rfl
  | false =>
    change rankAuxiliaryInv n s
      (rankAuxiliaryClassOf n s ⟨FreeGroup.mk [(i, true)], hletters (i, true)⟩) = _
    apply rankAuxiliaryInv_classOf_of_previous m n hm hn hbound s hs hprev
    rw [FreeGroup.inv_mk]
    rfl

theorem rank_auxiliary_letter_lambda_bound {m : ℕ} (n s : ℕ)
    (hbound : 557 ≤ n) (x : Fin m × Bool) :
    ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) (FreeGroup.mk [x]) := by
  apply not_hasLargeRankPower_of_word_length_le n s
  rw [FreeGroup.toWord_mk,
    FreeGroup.IsReduced.reduce_eq FreeGroup.IsCyclicallyReduced.singleton.isReduced,
    List.length_singleton]
  have hnQ : (557 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  norm_num only [Nat.cast_one]
  linarith only [hnQ]

/-- Even an independently selected family satisfying collection has the
actual signed-letter classes. This is derived from the one-letter fold and
the separately proved left-unit law, rather than assumed as coherence. -/
theorem RankAuxiliaryLetterCollectionHypotheses.signed_classOf {m n s : ℕ}
    {hOne : (1 : FreeGroup (Fin m)) ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower (m := m) n s ((n : ℚ) / 2 + 61) 1}
    {generators : Fin m → RankAuxiliaryClass m n s}
    (h : RankAuxiliaryLetterCollectionHypotheses m n s hOne generators)
    (hunit : ∀ a, rankAuxiliaryMul n s (rankAuxiliaryOne n s hOne) a = a)
    (x : Fin m × Bool)
    (hdomain : FreeGroup.mk [x] ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61) (FreeGroup.mk [x]))
    (hsmall : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) (FreeGroup.mk [x])) :
    cond x.2 (generators x.1) (rankAuxiliaryInv n s (generators x.1)) =
      rankAuxiliaryClassOf n s ⟨FreeGroup.mk [x], hdomain⟩ := by
  have hword : (FreeGroup.mk [x]).toWord = [x] := by
    rw [FreeGroup.toWord_mk,
      FreeGroup.IsReduced.reduce_eq FreeGroup.IsCyclicallyReduced.singleton.isReduced]
  have hcollect := h.collects ⟨FreeGroup.mk [x], hdomain⟩ hsmall
  simpa only [hword, List.foldl_cons, List.foldl_nil, hunit] using hcollect

end ART
