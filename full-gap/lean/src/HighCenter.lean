import Progression

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

theorem ref_symm (j k : ℕ) : refCoeff j k = refCoeff k j := by
  rw [refCoeff,refCoeff,add_comm j k,sum_comm]
  congr 1
  refine sum_congr rfl fun E _ => sum_congr rfl fun D _ => ?_
  have h : IsCoprime D E ↔ IsCoprime E D := ⟨IsCoprime.symm,IsCoprime.symm⟩
  rw [h,mul_comm]

theorem ref_long {n j k : ℕ} (hk : k ≤ n) (hl : n < j+j) :
    |refCoeff j k| ≤ 3*(4/5:ℝ)^n := by
  have hp := q_pos k
  rw [← center_reference,centerBlock,average,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => 3*(4/5:ℝ)^n) ?_).trans_eq ?_)
  · intro E he
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (mu_abs E)).trans ?_
    exact (center_point (by omega) he).trans
      (mul_le_mul_of_nonneg_left (scale_center hk hl.le) (by norm_num))
  · rw [sum_const,nsmul_eq_mul,card_real,mul_comm]

theorem ref_high {n j k : ℕ} (hj : j ≤ n) (hk : k ≤ n) (h : n < j+k) :
    |refCoeff j k| ≤ 3*(4/5:ℝ)^n := by
  by_cases e : k ≤ j
  · exact ref_long hk (by omega)
  · rw [ref_symm]
    exact ref_long hj (by omega)

def triangularHigh (n : ℕ) (g : ℕ → ℕ → ℝ) :=
  ∑ j ∈ range (n+1), ∑ k ∈ range (n+1),
    if n < j+k then ctr n j * ctr n k * g j k else 0

def baseline (n : ℕ) := triangularHigh n refCoeff
def signedHigh (n : ℕ) := triangularHigh n (discrepancy n)

theorem baseline_bound {n : ℕ} (hn : 0 < n) :
    |baseline n| ≤ 12 * ((n:ℝ)^4 * (4/5:ℝ)^n) := by
  let c := (n:ℝ)^2 * (3*(4/5:ℝ)^n)
  have h : |baseline n| ≤ ∑ _ ∈ range (n+1), ∑ _ ∈ range (n+1), c := by
    unfold baseline triangularHigh
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    have a := Nat.le_of_lt_succ (mem_range.mp hj)
    have b' := Nat.le_of_lt_succ (mem_range.mp hk)
    unfold c
    split
    next e =>
      rw [abs_mul,abs_mul,pow_two]
      exact mul_le_mul (mul_le_mul (ctr_le a) (ctr_le b') (abs_nonneg _) (by positivity))
        (ref_high a b' e) (abs_nonneg _) (by positivity)
    next => rw [abs_zero]; positivity
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at h
  have hm : (n:ℝ)+1 ≤ 2*n := by linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
  have hc : 0 ≤ c := by unfold c; positivity
  refine h.trans ?_
  calc
    _ ≤ 2*(n:ℝ) * (2*n*c) := by gcongr
    _ = _ := by unfold c; ring

theorem baseline_limit : Tendsto baseline atTop (𝓝 0) := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one 4
    (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num)).const_mul 12
  rw [mul_zero] at h
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact baseline_bound hn

theorem discrepancy_low {n j k : ℕ} (hn : 0 < n) (h : j+k ≤ n) :
    discrepancy n j k = 0 := by
  rw [discrepancy_eq hn (by omega),low_exact h,center_reference,sub_self]

theorem corr_signedHigh {n : ℕ} (hn : 0 < n) :
    corr n = actualLow n + baseline n + signedHigh n := by
  rw [← centered hn (0.73*n),form,actualLow,baseline,signedHigh,triangularHigh,triangularHigh,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [discrepancy_eq hn h,center_reference]
  unfold ctr
  by_cases e : j+k ≤ n
  · rw [if_pos e,if_neg (not_lt.mpr e),if_neg (not_lt.mpr e),add_zero,add_zero]
  · rw [if_neg e,if_pos (lt_of_not_ge e),if_pos (lt_of_not_ge e)]
    ring

theorem high_comparison_bound {n : ℕ} (hn : 0 < n) :
    |normalized n - partialS n - signedHigh n| ≤
      32*((n:ℝ)^2 / 2^n) + 12*((n:ℝ)^4 * (4/5:ℝ)^n) + 4*((n:ℝ)^2 / 27^n) := by
  have e : normalized n - partialS n - signedHigh n =
      (actualLow n - partialS n + baseline n) - (corr n - normalized n) := by
    rw [corr_signedHigh hn]
    ring
  rw [e]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (actualLow_bound hn) (baseline_bound hn))) ?_)
  rw [abs_of_nonneg (power_error hn).1]
  exact (power_error hn).2

theorem full_iff_signedHigh : Full ↔ Tendsto signedHigh atTop (𝓝 0) := by
  have h := actualLow_limit.add baseline_limit
  rw [add_zero] at h
  have e : corr =ᶠ[atTop] fun n => actualLow n + baseline n + signedHigh n :=
    (eventually_gt_atTop 0).mono fun _ hn => corr_signedHigh hn
  rw [full_iff_corr,tendsto_congr' e]
  constructor
  · intro hs
    simpa using hs.sub h
  · intro hs
    simpa using h.add hs

end Twin
