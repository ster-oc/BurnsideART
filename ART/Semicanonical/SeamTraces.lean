module

public import ART.Semicanonical.BoundedFragments
public import ART.Turns.FreeFragments
public import ART.Word.OccurrenceIntersection
public import Mathlib.Tactic.Linarith

/-! # Long occurrences across a bounded product seam -/

@[expose] public section

namespace ART

/-- A sufficiently long fractional occurrence between two bounded contexts
and a q-free middle has sixteen periods in each outside context. The bounds
refer to the actual positioned intersections, including empty-middle cases. -/
theorem bounded_free_middle_occurrence_has_two_long_traces (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 557 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (κ : ℚ) (q : ℕ) (B P S a : FreeGroup (Fin m)) (Q : List (Fin m × Bool))
    (hword : B.toWord = P.toWord ++ Q ++ S.toWord)
    (hP : ¬HasLargeRankPower n r κ P) (hS : ¬HasLargeRankPower n r κ S)
    (hQ : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
      ¬(List.replicate q b.toWord).flatten <:+: Q)
    (L u R : List (Fin m × Bool)) (ha : a ^ n ∈ relators n r) (K : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hocc : B.toWord = L ++ u ++ R)
    (hlarge : (κ + q + 16) * a.toWord.length ≤ (u.length : ℚ)) :
    L.length + 16 * a.toWord.length ≤ P.toWord.length ∧
      P.toWord.length + Q.length + 16 * a.toWord.length ≤ L.length + u.length := by
  have hperiod := hu.isInfix
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr (fun h =>
    (root_properties_of_pow_mem_relators n r (by omega) hr a ha).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h))
  have hthreshold : κ * a.toWord.length < (κ + q + 16) * a.toWord.length :=
    mul_lt_mul_of_pos_right (by have hq := Nat.cast_nonneg (α := ℚ) q; linarith) (Nat.cast_pos.mpr hapos)
  have hleft : P.toWord.length ≤ L.length + u.length := by
    by_contra hnot
    have hsub := isInfix_of_literal_interval_containment B.toWord L u R [] P.toWord
      (Q ++ S.toWord) hocc (by simpa only [List.nil_append, List.append_assoc] using hword)
      (by simp only [List.length_nil]; omega) (by simp only [List.length_nil]; omega)
    have hsmall := rank_fractional_infix_length_le_of_bounded n r (by omega) hr κ P a hP ha K u hsub hperiod
    exact (hthreshold.trans_le hlarge).not_ge hsmall
  have hright : L.length ≤ P.toWord.length + Q.length := by
    by_contra hnot
    have hlen := congrArg List.length hocc
    have hlen' := congrArg List.length hword
    simp only [List.length_append] at hlen hlen'
    have hsub := isInfix_of_literal_interval_containment B.toWord L u R (P.toWord ++ Q)
      S.toWord [] hocc (by simpa only [List.append_nil] using hword)
      (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
    have hsmall := rank_fractional_infix_length_le_of_bounded n r (by omega) hr κ S a hS ha K u hsub hperiod
    exact (hthreshold.trans_le hlarge).not_ge hsmall
  obtain ⟨x, y, z, hpieces, hxP, hyQ, hzS, hxpos, hypos⟩ :=
    exists_positioned_three_intersection B.toWord L u R P.toWord Q S.toWord hocc hword hleft hright
  have hxU : x <:+: u := by rw [hpieces]; exact List.infix_append_left.trans List.infix_append_left
  have hyU : y <:+: u := ⟨x, z, hpieces.symm⟩
  have hzU : z <:+: u := by rw [hpieces]; exact List.infix_append_right
  have hxbound := rank_fractional_infix_length_le_of_bounded n r (by omega) hr κ P a hP ha K x hxP
    (hxU.trans hperiod)
  have hzbound := rank_fractional_infix_length_le_of_bounded n r (by omega) hr κ S a hS ha K z hzS
    (hzU.trans hperiod)
  have hyshort := rank_fractional_infix_length_lt_of_rank_power_free m n hm hn hbound r hr hprev
    a ha q K Q y hQ hyQ (hyU.trans hperiod)
  have hyshortQ : (y.length : ℚ) < (q : ℚ) * a.toWord.length := by exact_mod_cast hyshort
  have hsum : (u.length : ℚ) = (x.length : ℚ) + y.length + z.length := by
    rw [hpieces, List.length_append, List.length_append, Nat.cast_add, Nat.cast_add]
  simp only [add_mul] at hlarge
  have hxlong : 16 * a.toWord.length ≤ x.length := by
    have hq : (16 : ℚ) * a.toWord.length ≤ x.length := by linarith only [hlarge, hsum, hzbound, hyshortQ]
    exact_mod_cast hq
  have hzlong : 16 * a.toWord.length ≤ z.length := by
    have hq : (16 : ℚ) * a.toWord.length ≤ z.length := by linarith only [hlarge, hsum, hxbound, hyshortQ]
    exact_mod_cast hq
  have hulen := congrArg List.length hpieces
  simp only [List.length_append] at hulen
  constructor <;> omega

end ART
