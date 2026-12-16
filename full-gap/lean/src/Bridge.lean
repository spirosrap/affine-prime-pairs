import Excess
import Bulk

noncomputable section
namespace Compare729
open Twin Finset Filter Topology
open scoped Classical

theorem centered_row {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    |∑ k ∈ range (n+1), onHigh n j k| ≤ 42 * Audit.rate (j+n) := by
  have h (k : ℕ) (hk : k ∈ range (n+1)) :=
    onHigh_eq hn hj (Nat.le_of_lt_succ (mem_range.mp hk))
  rw [sum_congr rfl h,sum_sub_distrib,B_sum_right hn,zero_sub,abs_neg]
  exact Edge.row_prefix j n

theorem centered_column {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    |∑ j ∈ range (n+1), onHigh n j k| ≤ 42 * Audit.rate (k+n) := by
  have h (j : ℕ) (hj : j ∈ range (n+1)) :
      onHigh n j k = B n j k - refCoeff k j := by
    rw [onHigh_eq hn (Nat.le_of_lt_succ (mem_range.mp hj)) hk,Twin.ref_symm]
  rw [sum_congr rfl h,sum_sub_distrib,B_sum_left hn,zero_sub,abs_neg]
  exact Edge.row_prefix k n

theorem centered_thin {n j k : ℕ} (hn : 2 ≤ n) (hj : j ≤ n) (hk : k ≤ n)
    (hh : n < j+k) (hs : min j k ≤ 2) :
    |twoSigns n j k| ≤ 31886502 * Edge.ρ^n + 294 * Audit.rate (j+k) := by
  have hp : 0 < n := by omega
  rw [twoSigns_eq hp hj hk hh,discrepancy_eq hp hk,center_reference]
  exact (abs_sub _ _).trans (add_le_add (Edge.thin_bound hn hj hk hh hs)
    (Audit.coeff_bound j k))

theorem terminal_identity {n : ℕ} (hn : 0 < n) :
    terminalTotal n = Audit.remainder n - Audit.high n refCoeff := by
  rw [terminalTotal,signedTest,Audit.remainder,Audit.high,Audit.high,← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_sub_distrib,sum_filter]
  refine sum_congr rfl fun k hk => ?_
  by_cases h : n < j+k
  · rw [if_pos h,onHigh,if_pos h,twoSigns_eq hn (Nat.le_of_lt_succ (mem_range.mp hj))
      (Nat.le_of_lt_succ (mem_range.mp hk)) h,discrepancy_eq hn
      (Nat.le_of_lt_succ (mem_range.mp hk)),center_reference,terminalWeight,mul_sub]
  · rw [if_neg h,onHigh,if_neg h,mul_zero]

theorem bridge_exact {n : ℕ} (hn : 4 ≤ n) :
    allSigned n - Edge.bulk n =
      (allSigned n - terminalTotal n) - Audit.high n refCoeff + Edge.cost n := by
  rw [terminal_identity (by omega : 0 < n),← Edge.two_missing hn]
  ring

theorem bridge_bound {n : ℕ} (hn : 4 ≤ n) :
    |allSigned n - Edge.bulk n| ≤
      4*((n:ℝ)^3 * (101/200:ℝ)^n) + 1176*((n:ℝ)^4 / 6^n) +
      63773004*((n:ℝ)*Edge.ρ^n) := by
  have hp : 0 < n := by omega
  rw [bridge_exact hn]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add (terminal_bound hp)
      (Audit.high_reference_bound hp))) (Edge.cost_bound hn))

theorem bridge_limit :
    Tendsto (fun n => allSigned n - Edge.bulk n) atTop (𝓝 0) := by
  have h := ((terminal_vanish (x := allSigned) (fun _ hn => terminal_bound hn)).sub
    Audit.high_reference_limit).add Edge.bulk_approx
  rw [sub_zero,zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [terminal_identity hn]
  ring

theorem excess_bulk_limit :
    Tendsto (fun n => excessTotal n - Edge.bulk n) atTop (𝓝 0) := by
  have h := bridge_limit.sub excess_difference
  rw [sub_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  ring

end Compare729
