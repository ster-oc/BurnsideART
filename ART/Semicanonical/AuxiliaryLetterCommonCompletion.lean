module

public import ART.Semicanonical.AuxiliaryProductInterface
public import ART.Rank.SuccessorInterface
public import ART.Semicanonical.PreparationHighHistoryFork
public import ART.Semicanonical.AuxiliaryLetterProduct
public import ART.Semicanonical.Refinement
public import ART.Semicanonical.HighChainCompletion
public import ART.Turns.AppendLetterTransport

/-! # The bounded fork where the two actual letter seam histories separate -/

@[expose] public section

namespace ART

/-- Higher: complete the two actual appended-letter seam histories to
one small old-canonical endpoint. This chooses one controlled completion;
it makes no claim about arbitrary prescribed refinement endpoints or bands
along the unbounded prefixes of the selected histories. -/
theorem exists_rank_appended_preparations_small_common_completion (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 557 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A B : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61) X})
    (hA : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) A.val)
    (hB : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) B.val)
    (x : Fin m × Bool) (hx : FreeGroup.mk [x] ∈ canonicalWords n (s - 1))
    (p q X C L Q R U V p' q' X' C' L' Q' R' U' V' : FreeGroup (Fin m))
    (hprepared : RankPreparedProductHypotheses m n s ((n : ℚ) / 2 + 92)
      A.val B.val p q X C L Q R U V)
    (hprepared' : RankPreparedProductHypotheses m n s ((n : ℚ) / 2 + 92)
      A.val (rankCanonicalForm n (s - 1) (B.val * FreeGroup.mk [x]))
      p' q' X' C' L' Q' R' U' V') :
    ∃ H : FreeGroup (Fin m), H ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61) H ∧
      Relation.ReflTransGen (IsRankTurnAtLeast n s 140)
        (rankCanonicalForm n (s - 1) (C * FreeGroup.mk [x])) H ∧
      Relation.ReflTransGen (IsRankTurnAtLeast n s 140) C' H := by
  have hcores : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hnQ : (557 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  have hodd := hn
  obtain ⟨k, hk⟩ := hodd
  have hkQ := congrArg (fun v : ℕ => (v : ℚ)) hk
  norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hkQ
  obtain ⟨N, F, _P, _M, _S, hF₀, _hP₀, _hS₀, hFN, _hPN, _hMN, _hSN,
    _hstates, _hfree, hsteps⟩ := hprepared.selected_run
  let G : ℕ → FreeGroup (Fin m) := fun i =>
    rankCanonicalForm n (s - 1) (F i * FreeGroup.mk [x])
  have hstart : rankCanonicalForm n (s - 1)
      (A.val * rankCanonicalForm n (s - 1) (B.val * FreeGroup.mk [x])) = G 0 := by
    dsimp only [G]
    rw [hF₀]
    calc
      _ = rankCanonicalForm n (s - 1) (A.val * (B.val * FreeGroup.mk [x])) :=
        rankCanonicalForm_mul_right (hcores (s - 1) le_rfl) _ _
      _ = rankCanonicalForm n (s - 1) ((A.val * B.val) * FreeGroup.mk [x]) :=
        congrArg (rankCanonicalForm n (s - 1)) (mul_assoc _ _ _).symm
      _ = _ := (rankCanonicalForm_mul_left (hcores (s - 1) le_rfl) _ _).symm
  have hGend : G N = rankCanonicalForm n (s - 1) (C * FreeGroup.mk [x]) := by
    dsimp only [G]
    rw [hFN]
  have hGbound : ¬HasLargeRankPower n s ((n : ℚ) - 123) (G N) := by
    rw [hGend]
    have hboundCx := not_hasLargeRankPower_normalized_mul_letter m n hm hn hbound s
      (by omega) hcores ((n : ℚ) / 2 + 92 + 46) (by linarith only [hnQ])
      C hprepared.canonical hprepared.bounded x hx
    exact fun hlarge => hboundCx (hlarge.mono_threshold (by linarith only [hnQ]))
  have hstepG (i : ℕ) (hi : i < N) :
      IsRankTurnAtLeast n s (k + 122 : ℕ) (G i) (G (i + 1)) := by
    apply rank_turn_append_letter_of_measure m n hm hn hbound s (by omega) hcores
      (k + 122) (by omega) (F i) (F (i + 1))
    · apply (hsteps i hi).measured.mono_threshold
      norm_num only [Nat.cast_add, Nat.cast_ofNat]
      split_ifs <;> linarith only [hnQ, hkQ]
    · exact hx
  have hAsmall : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61) A.val :=
    fun hlarge => hA (hlarge.mono_threshold (by linarith))
  have hBxsmall : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61)
      (rankCanonicalForm n (s - 1) (B.val * FreeGroup.mk [x])) := by
    have hthreshold : (n : ℚ) / 2 + 46 + 15 = (n : ℚ) / 2 + 61 := by ring
    simpa only [hthreshold] using not_hasLargeRankPower_normalized_mul_letter
      m n hm hn hbound s (by omega) hcores ((n : ℚ) / 2 + 46)
      (by linarith only [hnQ]) B.val B.property.1 hB x hx
  obtain ⟨Z, hZ, hsmallZ, hZC', hZG⟩ :=
    exists_bounded_fork_of_preparation_and_high_history hm hn hbound (by omega) hcores
      ((n : ℚ) / 2 + 61) ((n : ℚ) / 2 + 92) ((n : ℚ) - 123) (k + 122 : ℕ)
      (by linarith only [hnQ]) (by linarith only [hnQ]) (by linarith only [hnQ])
      (by norm_num only [Nat.cast_add, Nat.cast_ofNat]; linarith only [hkQ])
      (by norm_num only [Nat.cast_add, Nat.cast_ofNat]; linarith only [hkQ])
      (by linarith only [hnQ]) hAsmall hBxsmall hprepared' G N hstart hGbound hstepG
  obtain ⟨H, hH, hsmallH, hCH⟩ := exists_semicanonical_refinement_chain
    m n hm hn hbound s (by omega) hcores
    ((n : ℚ) / 2 + 30) ((n : ℚ) / 2 + 92 + 46)
    (by linarith) (by linarith) (by linarith only [hnQ])
    C' hprepared'.canonical hprepared'.bounded
  have hHbound : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61) H := by
    have hthreshold : (n : ℚ) / 2 + 30 + 31 = (n : ℚ) / 2 + 61 := by ring
    simpa only [hthreshold] using hsmallH
  have hCH' : Relation.ReflTransGen (IsRankTurnAtLeast n s 140) C' H :=
    Relation.ReflTransGen.mono (fun _ _ ht =>
      ht.2.2.mono_threshold (by linarith only [hnQ])) _ _ hCH
  have hGH := high_turn_chain_of_two_high_chains_to_small_endpoint m n hm hn hbound s
    (by omega) hcores Z (G N) H hZ hsmallZ hHbound hZG (hZC'.trans hCH')
  exact ⟨H, hH, hHbound, by simpa only [hGend] using hGH, hCH'⟩

end ART
