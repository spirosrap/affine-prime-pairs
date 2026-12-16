import Reduction729

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

/-- Compute the triangle with the actual shift correlation, before applying CRT. -/
def actualLow (n : ℕ) : ℝ := ∑ j ∈ range (n+1), ∑ k ∈ range (n+1),
  if j+k ≤ n then ctr n j * ctr n k * B n j k else 0

theorem actualLow_eq (n : ℕ) : actualLow n = low n := by
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  by_cases h : j+k ≤ n
  · rw [if_pos h,if_pos h,low_exact h]
  · rw [if_neg h,if_neg h]

theorem actualLow_bound {n : ℕ} (hn : 0 < n) :
    |actualLow n - partialS n| ≤ 32*((n:ℝ)^2 / 2^n) := by
  rw [actualLow_eq]
  exact low_bound hn

theorem actualLow_limit : Tendsto actualLow atTop (𝓝 S) := by
  rw [show actualLow = low from funext actualLow_eq]
  exact low_limit

theorem finite_reduction {n : ℕ} (hn : 0 < n) :
    |normalized n - partialS n - (deleted n + smooth n)| ≤
      32 * ((n:ℝ)^2 / 2^n) + 4 * ((n:ℝ)^2 / 27^n) := by
  have e : normalized n - partialS n - (deleted n + smooth n) =
      (low n - partialS n) - (corr n - normalized n) := by rw [split_exact hn]; ring
  rw [e]
  refine (abs_sub _ _).trans (add_le_add (low_bound hn) ?_)
  rw [abs_of_nonneg (power_error hn).1]
  exact (power_error hn).2

end Twin
