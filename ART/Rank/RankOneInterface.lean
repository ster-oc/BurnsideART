module

public import ART.Rank.Definitions
public import ART.Rank.RankOneRepresentatives
public import ART.Parameters

/-!
# The elementary rank-one interface and its proved consequences

The pending predicate equation and choice law specify the deferred objects at rank one. The
representation, image, and quotient correspondence have independent proofs in
`RankOneNormalForms`, `RankOneBalancedWords`, and `RankOneRepresentatives`.
No implementation of a new definition is supplied here. Unique balanced
representatives are proved to exist before the choice law is used.
-/

@[expose] public section

namespace ART

/-- Basic obligation: the rank-one canonical-word predicate is the bounded
signed-run predicate. Its equivalence with the image of balanced normalization
is proved independently, rather than assumed in this defining equation. -/
theorem canonicalWords_one_iff {m : ℕ} (n : ℕ) (hn : Odd n)
    (x : FreeGroup (Fin m)) :
    x ∈ canonicalWords n 1 ↔
      ∀ i b k, List.replicate k (i, b) <:+: x.toWord → k ≤ n / 2 := by
  have _ := hn
  rfl

/-- Basic obligation: the deferred function selects the unique balanced
representative of each rank-one coset. Its existence and uniqueness premise is
explicit; no algorithm or representation is chosen by this law. -/
theorem rankCanonicalForm_one_spec {m : ℕ} (n : ℕ) (hn : Odd n)
    (hex : ∀ x : FreeGroup (Fin m), ∃! y : FreeGroup (Fin m),
      (∀ i b k, List.replicate k (i, b) <:+: y.toWord → k ≤ n / 2) ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, relators n i)) y =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, relators n i)) x)
    (x : FreeGroup (Fin m)) :
    (∀ i b k, List.replicate k (i, b) <:+: (rankCanonicalForm n 1 x).toWord → k ≤ n / 2) ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, relators n i))
        (rankCanonicalForm n 1 x) =
          QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, relators n i)) x := by
  have _ := hn
  rw [rankCanonicalForm, StageRaw.normal_succ_union]
  exact Classical.epsilon_spec ((hex x).exists)

/-- Unique balanced representatives identify the deferred rank-one output
with the existing coproduct expression. This is a proved correspondence, not
a defining equation or a chosen implementation of the deferred function. -/
theorem rankCanonicalForm_one {m : ℕ} (n : ℕ) (hn : Odd n)
    (x : FreeGroup (Fin m)) :
    rankCanonicalForm n 1 x =
      ((Monoid.CoprodI.Word.equiv
        (FreeGroup.lift (fun i : Fin m => Monoid.CoprodI.of (i := i)
          (Multiplicative.ofAdd (1 : ZMod n))) x)).toList.map
            (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod := by
  obtain ⟨y, hy, huniq⟩ := RankOneRepresentatives.existsUnique_balanced_representative m n hn x
  have hchosen := rankCanonicalForm_one_spec n hn
    (RankOneRepresentatives.existsUnique_balanced_representative m n hn) x
  have hexplicit :
      (∀ i b k, List.replicate k (i, b) <:+:
        (((Monoid.CoprodI.Word.equiv
          (FreeGroup.lift (fun i : Fin m => Monoid.CoprodI.of (i := i)
            (Multiplicative.ofAdd (1 : ZMod n))) x)).toList.map
              (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod).toWord → k ≤ n / 2) ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, relators n i))
        (((Monoid.CoprodI.Word.equiv
          (FreeGroup.lift (fun i : Fin m => Monoid.CoprodI.of (i := i)
            (Multiplicative.ofAdd (1 : ZMod n))) x)).toList.map
              (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod) =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, relators n i)) x := by
    let : NeZero n := ⟨by obtain ⟨k, hk⟩ := hn; omega⟩
    exact ⟨RankOneNormalForms.signed_run_length_le_balanced_prod n _,
      RankOneRepresentatives.balanced_normalForm_preserves_coset m n x⟩
  exact (huniq _ hchosen).trans (huniq _ hexplicit).symm

/-- IH 1 at rank one, using the proved two-way bounded-run correspondence. -/
theorem rankOne_image (m n : ℕ) (hn : Odd n) :
    canonicalWords (m := m) n 1 = Set.range (rankCanonicalForm n 1) := by
  have hfun := funext (rankCanonicalForm_one (m := m) n hn)
  rw [hfun, RankOneRepresentatives.range_balanced_normalForms_eq m n hn]
  ext x
  exact canonicalWords_one_iff n hn x

/-- IH 6 at rank one: a bounded-run word is recovered by its quotient normal
form, by the independently proved reverse representation theorem. -/
theorem rankOne_fixed {m : ℕ} (n : ℕ) (hn : Odd n)
    (x : FreeGroup (Fin m)) (hx : x ∈ canonicalWords n 1) :
    rankCanonicalForm n 1 x = x := by
  rw [rankCanonicalForm_one n hn]
  exact RankOneBalancedWords.balanced_prod_image_eq n hn _
    (fun _ => FreeGroup.lift_apply_of) x ((canonicalWords_one_iff n hn x).mp hx)

/-- IH 8 at rank one, obtained from the checked quotient comparison and the
injectivity of balanced expansion. -/
theorem rankOne_classify {m : ℕ} (n : ℕ) (hn : Odd n)
    (x y : FreeGroup (Fin m)) :
    rankCanonicalForm n 1 x = rankCanonicalForm n 1 y ↔
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, relators n i)) x =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, relators n i)) y := by
  rw [rankCanonicalForm_one n hn, rankCanonicalForm_one n hn]
  exact RankOneRepresentatives.balanced_normalForm_eq_iff_quotient_eq m n x y

/-- The empty word satisfies the bounded-run condition. -/
theorem one_mem_canonicalWords_one (m n : ℕ) (hn : Odd n) :
    (1 : FreeGroup (Fin m)) ∈ canonicalWords n 1 := by
  apply (canonicalWords_one_iff n hn 1).mpr
  intro i b k hsub
  have hlen := hsub.length_le
  simp only [FreeGroup.toWord_one, List.length_replicate, List.length_nil] at hlen
  omega

/-- IH 9 at rank one: a nonempty literal subword of a balanced word cannot
vanish in the cyclic free product. The subword remains balanced and is fixed
by its independently classified normal form. -/
theorem rankOne_subword_ne_one {m : ℕ} (n : ℕ) (hn : Odd n)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n 1)
    (b : FreeGroup (Fin m)) (hb : b ≠ 1) (hsub : b.toWord <:+: A.toWord) :
    b ∉ Subgroup.normalClosure (⋃ i ≤ 1, relators n i) := by
  have hbcan : b ∈ canonicalWords n 1 := by
    apply (canonicalWords_one_iff n hn b).mpr
    intro i c k hrun
    exact (canonicalWords_one_iff n hn A).mp hA i c k (hrun.trans hsub)
  intro hmem
  have hq : QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, relators n i)) b =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, relators n i)) 1 := by
    rw [map_one]
    exact (QuotientGroup.eq_one_iff b).mpr hmem
  have heq := (rankOne_classify n hn b 1).mpr hq
  rw [rankOne_fixed n hn b hbcan,
    rankOne_fixed n hn 1 (one_mem_canonicalWords_one m n hn)] at heq
  exact hb heq

/-- IH 4 at rank one: a run exceeding the balanced bound would already be a
large rank-one fractional-power occurrence at the smaller immediate threshold. -/
theorem rankOne_immediate {m : ℕ} (n : ℕ) (hn : Odd n)
    (x : FreeGroup (Fin m))
    (hsmall : ¬HasLargeRankPower n 1 ((n : ℚ) / 2 - 5 * 15 - 2) x) :
    x ∈ canonicalWords n 1 := by
  apply (canonicalWords_one_iff n hn x).mpr
  intro i b k hrun
  by_contra hk
  let a : FreeGroup (Fin m) := FreeGroup.mk [(i, b)]
  have haword : a.toWord = [(i, b)] := by
    rw [FreeGroup.toWord_mk]
    exact FreeGroup.IsCyclicallyReduced.singleton.isReduced.reduce_eq
  have halen : a.toWord.length = 1 := by rw [haword]; rfl
  have haprim := isPrimitive_of_length_eq_one a halen
  have hacyc : FreeGroup.IsCyclicallyReduced a.toWord := by
    rw [haword]
    exact FreeGroup.IsCyclicallyReduced.singleton
  have hhalf : (n : ℚ) / 2 < (k : ℚ) := by
    apply (div_lt_iff₀ (by norm_num : (0 : ℚ) < 2)).mpr
    have hnat : n < k * 2 := by omega
    exact_mod_cast hnat
  have hthreshold : (n : ℚ) / 2 - 5 * 15 - 2 ≤ (n : ℚ) / 2 :=
    (sub_le_self _ (by norm_num : (0 : ℚ) ≤ 2)).trans
      (sub_le_self _ (by norm_num : (0 : ℚ) ≤ 5 * 15))
  apply hsmall
  apply (hasLargeRankPower_iff n 1 _ x).mpr
  refine ⟨a, haprim, hacyc,
    (mem_relators_one_iff n (a ^ n)).mpr ⟨a, halen, rfl⟩,
    k, List.replicate k (i, b), ?_, hrun, ?_⟩
  · rw [haword, List.flatten_replicate_singleton]
  · rw [halen, Nat.cast_one, mul_one, List.length_replicate]
    exact hthreshold.trans_lt hhalf

end ART
