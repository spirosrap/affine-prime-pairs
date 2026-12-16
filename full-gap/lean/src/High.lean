import Coefficients

noncomputable section
namespace Audit
open Twin Finset Filter Topology
open scoped Classical

def high (n : ℕ) (T : ℕ → ℕ → ℝ) :=
  ∑ j ∈ range (n+1), ∑ k ∈ range (n+1) with n < j+k,
    ((j:ℝ)-n) * ((k:ℝ)-n) * T j k

def remainder (n : ℕ) := high n (B n)

theorem split_exact {n : ℕ} (hn : 0 < n) :
    corr n - model n = remainder n - high n refCoeff := by
  rw [← centered hn (n:ℝ), model, form,form,remainder,high,high,← sum_sub_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_sub_distrib, ← sum_sub_distrib, sum_filter]
  refine sum_congr rfl fun k _ => ?_
  split
  · rfl
  · next h => rw [low_exact (le_of_not_gt h),sub_self]

theorem high_reference_bound {n : ℕ} (hn : 0 < n) :
    |high n refCoeff| ≤ 1176 * ((n:ℝ)^4 / 6^n) := by
  have w {j : ℕ} (hj : j ∈ range (n+1)) : |(j:ℝ)-n| ≤ n := by
    have h : (j:ℝ) ≤ n := by exact_mod_cast (Nat.lt_succ_iff.mp (mem_range.mp hj))
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) j],
      by linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  unfold high
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range (n+1), ∑ _k ∈ range (n+1), (n:ℝ)*n*(294 * rate n) := by
      refine sum_le_sum fun j hj => ?_
      rw [sum_filter]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
      have hp := rate_pos n
      split
      next h =>
        rw [abs_mul,abs_mul]
        exact mul_le_mul (mul_le_mul (w hj) (w hk) (abs_nonneg _) (by positivity))
          ((coeff_bound j k).trans (mul_le_mul_of_nonneg_left (rate_anti h.le) (by norm_num)))
          (abs_nonneg _) (by positivity)
      next => rw [abs_zero]; positivity
    _ ≤ _ := by
      simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,rate]
      have h : (n:ℝ)+1 ≤ 2*n := by linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
      calc
        _ ≤ 2*(n:ℝ) * (2*n * (n*n*(294 * (1/6^n)))) := by gcongr
        _ = _ := by ring

theorem high_reference_limit : Tendsto (fun n => high n refCoeff) atTop (𝓝 0) := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 4
    (by norm_num : (1:ℝ) < 6)).const_mul 1176
  rw [mul_zero] at ht
  have ht' := ht.neg
  rw [neg_zero] at ht'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht' ht
    ((eventually_gt_atTop 0).mono fun _ h => (abs_le.mp (high_reference_bound h)).1)
    ((eventually_gt_atTop 0).mono fun _ h => (abs_le.mp (high_reference_bound h)).2)

theorem delta_high_bound {n : ℕ} (hn : 0 < n) :
    |Δ n - remainder n| ≤ 4*((n:ℝ)^2 / 27^n) + (9/2)*rate n +
      4/(728*q n) + 1176*((n:ℝ)^4 / 6^n) := by
  have e := split_exact hn
  have hp := power_error hn
  have hm := abs_le.mp (reference_error n)
  have hs := product_tail n
  have ht := abs_le.mp (high_reference_bound hn)
  unfold Δ
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem delta_high_limit : Tendsto (fun n => Δ n - remainder n) atTop (𝓝 0) := by
  have h := ((reference_limit.sub (tendsto_const_nhds (x := S))).sub power_limit).sub
    high_reference_limit
  simp only [sub_self] at h
  refine h.congr' ((eventually_gt_atTop 0).mono fun n hn => ?_)
  dsimp [Δ]
  linarith [split_exact hn]

theorem full_iff_high : Full ↔ Tendsto remainder atTop (𝓝 0) := by
  rw [full_iff_delta]
  constructor
  · intro h
    simpa using h.sub delta_high_limit
  · intro h
    simpa using delta_high_limit.add h

end Audit
