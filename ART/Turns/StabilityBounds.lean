module

public import Mathlib.Tactic.Ring
public import Lean.Elab.Tactic.Omega

/-! # Numerical bounds for losing a neighbour in a stable turn family -/

@[expose] public section

namespace ART

/-- The initial interval [78,n−123] supplies the bounds indexed by any
number k≤2 of interacting neighbours. -/
theorem initial_rank_turn_stability_bounds (n k d u : ℕ) (hk : k ≤ 2)
    (hlo : 78 * d ≤ u) (hhi : u ≤ (n - 123) * d) :
    (16 + 31 * k) * d ≤ u ∧ u ≤ (n - (61 + 31 * k)) * d := by
  constructor
  · exact (Nat.mul_le_mul_right d (by omega : 16 + 31 * k ≤ 78)).trans hlo
  · exact hhi.trans (Nat.mul_le_mul_right d (by omega : n - 123 ≤ n - (61 + 31 * k)))

/-- Removing one interacting neighbour spends at most thirty-one periods
and preserves the bounds indexed by the remaining k−1 neighbours. -/
theorem rank_turn_stability_bounds_after_neighbour (n k d u v : ℕ)
    (hn : 557 ≤ n) (hk : 0 < k) (hk₂ : k ≤ 2)
    (hlo : (16 + 31 * k) * d ≤ u) (hhi : u ≤ (n - (61 + 31 * k)) * d)
    (hchange₁ : u < v + 31 * d) (hchange₂ : v < u + 31 * d) :
    (16 + 31 * (k - 1)) * d ≤ v ∧ v ≤ (n - (61 + 31 * (k - 1))) * d := by
  have hlow : (16 + 31 * k) * d = (16 + 31 * (k - 1)) * d + 31 * d := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have hhigh : (n - (61 + 31 * (k - 1))) * d = (n - (61 + 31 * k)) * d + 31 * d := by
    rw [← Nat.add_mul]
    congr 1
    omega
  rw [hlow] at hlo
  rw [hhigh]
  constructor <;> omega

/-- After paying sixteen complement periods for each of k interacting
neighbours, a middle occurrence satisfying the stable upper bound leaves
q periods whenever q≤31+15k. This gives isolation for every k and strong
isolation (q=45) as soon as k≥1. -/
theorem rank_turn_seed_budget_of_stability (n k d u seed l t q : ℕ)
    (hn : 557 ≤ n) (hk : k ≤ 2)
    (hhi : u ≤ (n - (61 + 31 * k)) * d)
    (hseed : (n - 30) * d < u + seed)
    (hloss : l + t = 16 * k * d) (hq : q ≤ 31 + 15 * k) :
    q * d + l + t ≤ seed := by
  have hsplit : (n - 30) * d = (n - (61 + 31 * k)) * d + (31 + 31 * k) * d := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have hcharge : q * d + l + t ≤ (31 + 31 * k) * d := by
    calc
      q * d + l + t = q * d + (l + t) := by omega
      _ = q * d + 16 * k * d := by rw [hloss]
      _ ≤ (31 + 15 * k) * d + 16 * k * d := Nat.add_le_add_right (Nat.mul_le_mul_right d hq) _
      _ = (31 + 31 * k) * d := by ring
  rw [hsplit] at hseed
  omega

end ART
