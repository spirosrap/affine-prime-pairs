import Reach
import Interior

noncomputable section
namespace Interior729
open Twin Finset Filter Topology
open scoped Classical

theorem ref_piece_bound {n j k : ℕ} :
    |part n refCoeff j k| ≤ (n:ℝ)^2 * (294 * Audit.rate n) := by
  have hw (i : ℕ) (hi : i < n) : |(i:ℝ)-n| ≤ (n:ℝ) := by
    have h : (i:ℝ) ≤ n := by exact_mod_cast hi.le
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]
  unfold part
  have hr := Audit.rate_pos n
  split
  next h =>
    rw [abs_mul,abs_mul,pow_two]
    exact mul_le_mul (mul_le_mul (hw _ h.2.2.1) (hw _ h.2.2.2) (abs_nonneg _) (by positivity))
      ((Audit.coeff_bound j k).trans
        (mul_le_mul_of_nonneg_left (Audit.rate_anti h.1.le) (by norm_num)))
      (abs_nonneg _) (by positivity)
  next => rw [abs_zero]; positivity

theorem residual_identity {n : ℕ} (hn : 0 < n) :
    Edge.bulk n - Refine.bulk n =
      ∑ j ∈ range (n+1), ∑ k ∈ range (n+1), part n refCoeff j k := by
  rw [Edge.bulk,Refine.bulk,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  unfold part
  split
  next h =>
    rw [twoSigns_eq hn h.2.2.1.le h.2.2.2.le h.1,discrepancy_eq hn h.2.2.2.le,center_reference]
    ring
  next => rw [sub_self]

theorem residual_bound {n : ℕ} (hn : 0 < n) :
    |Edge.bulk n - Refine.bulk n| ≤ 1176 * ((n:ℝ)^4 / 6^n) := by
  rw [residual_identity hn]
  calc
    _ ≤ ∑ _j ∈ range (n+1), ∑ _k ∈ range (n+1), (n:ℝ)^2 * (294 * Audit.rate n) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => ?_)
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => ref_piece_bound)
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
      have h : (n:ℝ)+1 ≤ 2*n := by linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
      have hp := Audit.rate_pos n
      calc
        _ ≤ 2*(n:ℝ)*(2*(n:ℝ)*((n:ℝ)^2 * (294 * Audit.rate n))) := by gcongr
        _ = _ := by unfold Audit.rate; ring

theorem residual_rest_bound {n : ℕ} (hn : 0 < n) :
    |Refine.bulk n - rest n| ≤ 1176 * ((n:ℝ)^4 / 6^n) + 1/((n:ℝ)+1) := by
  refine (abs_sub_le _ (Edge.bulk n) _).trans (add_le_add ?_ (bulk_error hn))
  rw [abs_sub_comm]
  exact residual_bound hn

theorem residual_difference : Tendsto (fun n => Refine.bulk n - rest n) atTop (𝓝 0) := by
  have ha := (tendsto_pow_const_div_const_pow_of_one_lt 4
    (by norm_num : (1:ℝ) < 6)).const_mul 1176
  have h := ha.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [mul_zero,zero_add] at h
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact residual_rest_bound hn

theorem finite_rest {n : ℕ} (hn : 4 ≤ n) :
    |normalized n - partialS n - rest n| ≤
      (9/2)*Audit.rate n + 4*((n:ℝ)^2/27^n) + 63773592*((n:ℝ)*Edge.ρ^n) +
      (1176*((n:ℝ)^4/6^n) + 1/((n:ℝ)+1)) :=
  (abs_sub_le _ (Refine.bulk n) _).trans
    (add_le_add (Refine.finite_bulk hn) (residual_rest_bound (by omega)))

theorem direct_limit :
    Tendsto (fun n => normalized n - partialS n - rest n) atTop (𝓝 0) := by
  simpa using Refine.limit_bulk.add residual_difference

theorem direct_iff : Full ↔ Tendsto rest atTop (𝓝 0) := by
  unfold Full
  constructor
  · intro h
    simpa using (h.sub euler_limit).sub direct_limit
  · intro h
    simpa using (direct_limit.add h).add euler_limit

end Interior729
