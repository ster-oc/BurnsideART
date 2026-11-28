module

public import ART.Semicanonical.AuxiliaryEndpointInterface
public import ART.Rank.SuccessorInterface
public import ART.Semicanonical.PreparationHighLinkedFork
public import ART.Semicanonical.PreparationLinkedCompletion

/-! # One bounded comparison point for a left-input seam change -/

@[expose] public section

namespace ART

/-- Higher: complete the same two actual left-input seam histories
to one small endpoint by directed high turns. Equality and an input turn
retain their supplied histories; no inverse path is asserted as a field. -/
theorem exists_rank_auxiliary_left_input_small_common_completion (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 557 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A A' B D E : FreeGroup (Fin m))
    (hsource : A = A' ∨
      (IsRankTurnAtLeast n s 140 A A' ∧ IsRankTurnAtLeast n s 140 A' A))
    (hD : RankAuxiliaryPreparedEndpointHypotheses m n s A B D)
    (hE : RankAuxiliaryPreparedEndpointHypotheses m n s A' B E) :
    ∃ H : FreeGroup (Fin m), H ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61) H ∧
      Relation.ReflTransGen (IsRankTurnAtLeast n s 140) D H ∧
      Relation.ReflTransGen (IsRankTurnAtLeast n s 140) E H := by
  have hcores : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hnQ : (557 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  have finish (C C' : FreeGroup (Fin m))
      (hCD : Relation.ReflTransGen (IsRankTurnAtLeast n s ((n : ℚ) / 2 + 30)) C D)
      (hCE : Relation.ReflTransGen (IsRankTurnAtLeast n s ((n : ℚ) / 2 + 30)) C' E)
      (hfork : ∃ Z : FreeGroup (Fin m), Z ∈ canonicalWords n (s - 1) ∧
        ¬HasLargeRankPower n s ((n : ℚ) - 123) Z ∧
        Relation.ReflTransGen (IsRankTurnAtLeast n s 140) Z C ∧
        Relation.ReflTransGen (IsRankTurnAtLeast n s 140) Z C') :
      ∃ H : FreeGroup (Fin m), H ∈ canonicalWords n (s - 1) ∧
        ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61) H ∧
        Relation.ReflTransGen (IsRankTurnAtLeast n s 140) D H ∧
        Relation.ReflTransGen (IsRankTurnAtLeast n s 140) E H := by
    obtain ⟨Z, hZ, hsmallZ, hZC, hZC'⟩ := hfork
    have hCD' : Relation.ReflTransGen (IsRankTurnAtLeast n s 140) C D :=
      Relation.ReflTransGen.mono (fun _ _ ht =>
        ht.mono_threshold (by linarith only [hnQ])) _ _ hCD
    have hCE' : Relation.ReflTransGen (IsRankTurnAtLeast n s 140) C' E :=
      Relation.ReflTransGen.mono (fun _ _ ht =>
        ht.mono_threshold (by linarith only [hnQ])) _ _ hCE
    have hDE := high_turn_chain_of_two_high_chains_to_small_endpoint m n hm hn hbound s
      (by omega) hcores Z D E hZ hsmallZ hE.bounded (hZC.trans hCD') (hZC'.trans hCE')
    exact ⟨E, hE.canonical, hE.bounded, hDE, Relation.ReflTransGen.refl⟩
  rcases hsource with heq | hturn
  · subst A'
    obtain ⟨p, q, X, C, L, Q, R, U, V, hprepared, hCD⟩ := hD.history
    obtain ⟨p', q', X', C', L', Q', R', U', V', hprepared', hCE⟩ := hE.history
    apply finish C C' hCD hCE
    exact
      exists_common_bounded_fork_of_product_preparations hm hn hbound (by omega) hcores
        ((n : ℚ) / 2 + 92) (by linarith only [hnQ]) le_rfl
        hD.left_bounded hD.right_bounded hprepared hprepared'
  · obtain ⟨hAA', _hA'A⟩ := hturn
    obtain ⟨_hcan, L₀, u, R₀, a, K, hmax, ha, hu, hmeasure, hA'⟩ :=
      (isRankTurnAtLeast_iff n s 140 A A').mp hAA'
    obtain ⟨p, q, X, C, L, Q, R, U, V, hprepared, hCD⟩ := hD.history
    obtain ⟨p', q', X', C', L', Q', R', U', V', hprepared', hCE⟩ := hE.history
    obtain ⟨d₁, d₂, d₃, hreal⟩ := hprepared.old_triangle
    by_cases hshort : (u.take (p.toWord.length - L₀.length)).length < 31 * a.toWord.length
    · apply finish C C' hCD hCE
      have hlong : 61 * a.toWord.length ≤ u.length := by
        have hle : (61 : ℚ) * a.toWord.length ≤ (u.length : ℚ) :=
          (mul_le_mul_of_nonneg_right (by norm_num : (61 : ℚ) ≤ 140)
            (Nat.cast_nonneg _)).trans hmeasure
        exact_mod_cast hle
      have hlink := isRankTurnAtLeast_product_of_short_retained_prefix m n hm hn hbound s
        (by omega) hcores A A' B p q X d₁ d₂ d₃ a hD.left hD.right hreal ha
          L₀ u R₀ K hmax hu hlong hshort hA'
      obtain ⟨Z, hZ, hsmallZ, hZC', hZC⟩ :=
        exists_common_bounded_fork_of_high_linked_preparations hm hn hbound (by omega) hcores
          ((n : ℚ) / 2 + 92) (by linarith only [hnQ]) le_rfl
          hE.left_bounded hE.right_bounded hprepared' hprepared hlink
      exact ⟨Z, hZ, hsmallZ, hZC, hZC'⟩
    · have hlink := isRankTurnAtLeast_product_of_retained_prefix
        m n hm hn hbound s (by omega) hcores A A' B p q X d₁ d₂ d₃ a
        hreal ha L₀ u R₀ K hmax hu (by omega) hA'
      exact exists_small_common_completion_of_linked_product_preparations
        hm hn hbound (by omega) hcores ((n : ℚ) / 2 + 92)
        (by linarith only [hnQ]) le_rfl
        hD.left_bounded hD.right_bounded hE.left_bounded hE.right_bounded
        hprepared hprepared' hlink hD.canonical hE.canonical hD.bounded hE.bounded
        (Relation.ReflTransGen.mono
          (fun _ _ ht => ht.mono_threshold (by linarith only [hnQ])) _ _ hCD)
        (Relation.ReflTransGen.mono
          (fun _ _ ht => ht.mono_threshold (by linarith only [hnQ])) _ _ hCE)

end ART
