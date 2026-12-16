import Mixed

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

theorem B_sum_left {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (∑ j ∈ range (n+1), B n j k) = 0 := by
  unfold B block average
  simp only [one_mul,← sum_div]
  rw [sum_comm]
  have h (F : R) (hf : F ∈ M n) :
      (∑ j ∈ range (n+1), b j F * b k (F+1)) = 0 := by
    rw [← sum_mul,row_zero hn hf,zero_mul]
  rw [sum_eq_zero h,zero_div]

theorem B_sum_right {n : ℕ} (hn : 0 < n) (j : ℕ) :
    (∑ k ∈ range (n+1), B n j k) = 0 := by
  unfold B block average
  simp only [one_mul,← sum_div]
  rw [sum_comm]
  have h (F : R) (hf : F ∈ M n) :
      (∑ k ∈ range (n+1), b j F * b k (F+1)) = 0 := by
    rw [← mul_sum,row_zero hn (shift hn hf),mul_zero]
  rw [sum_eq_zero h,zero_div]

theorem ref_sum (n k : ℕ) :
    (∑ j ∈ range (n+1), refCoeff j k) = average k (fun E => μ E * copSum n E) := by
  simp only [← center_reference,centerBlock,average,← sum_div]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun E _ => ?_
  rw [← mul_sum]
  rfl

theorem ref_sum_bound {n k : ℕ} (hk : k ≤ n) :
    |∑ j ∈ range (n+1), refCoeff j k| ≤ (101/200:ℝ)^n := by
  have hq := q_pos k
  rw [ref_sum,average,abs_div,abs_of_pos hq,div_le_iff₀ hq]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (101/200:ℝ)^n) ?_).trans_eq ?_)
  · intro E he
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (mu_abs _)).trans ((copSum_bound he).trans ?_)
    rw [show (101/200:ℝ) = (101/100)/2 by norm_num,div_pow (101/100:ℝ) 2 n]
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 101/100) hk) (by positivity)
  · rw [sum_const,nsmul_eq_mul,card_real,mul_comm]

def onHigh (n j k : ℕ) := if n < j+k then twoSigns n j k else 0

theorem onHigh_eq {n j k : ℕ} (hn : 0 < n) (hj : j ≤ n) (hk : k ≤ n) :
    onHigh n j k = B n j k - refCoeff j k := by
  unfold onHigh
  split
  next h => rw [twoSigns_eq hn hj hk h,discrepancy_eq hn hk,center_reference]
  next h => rw [low_exact (le_of_not_gt h),sub_self]

theorem signed_row_bound {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    |∑ k ∈ range (n+1), onHigh n j k| ≤ (101/200:ℝ)^n := by
  have h (k : ℕ) (hk : k ∈ range (n+1)) :
      onHigh n j k = B n j k - refCoeff k j := by
    rw [onHigh_eq hn hj (Nat.le_of_lt_succ (mem_range.mp hk)),ref_symm]
  rw [sum_congr rfl h,sum_sub_distrib,B_sum_right hn,zero_sub,abs_neg]
  exact ref_sum_bound hj

theorem signed_column_bound {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    |∑ j ∈ range (n+1), onHigh n j k| ≤ (101/200:ℝ)^n := by
  have h (j : ℕ) (hj : j ∈ range (n+1)) :=
    onHigh_eq hn (Nat.le_of_lt_succ (mem_range.mp hj)) hk
  rw [sum_congr rfl h,sum_sub_distrib,B_sum_left hn,zero_sub,abs_neg]
  exact ref_sum_bound hk

theorem extreme_blocks {n : ℕ} (hn : 0 < n) :
    |twoSigns n 1 n| ≤ (101/200:ℝ)^n ∧ |twoSigns n n 1| ≤ (101/200:ℝ)^n := by
  have hm : n ∈ range (n+1) := mem_range.mpr (by omega)
  have h₁ := signed_row_bound hn (show 1 ≤ n from hn)
  have h₂ := signed_column_bound hn (show 1 ≤ n from hn)
  rw [sum_eq_single_of_mem n hm (fun i hi h => by
    rw [mem_range] at hi
    exact if_neg (by omega : ¬ n < 1+i)),onHigh,if_pos (by omega)] at h₁
  rw [sum_eq_single_of_mem n hm (fun i hi h => by
    rw [mem_range] at hi
    exact if_neg (by omega : ¬ n < i+1)),onHigh,if_pos (by omega)] at h₂
  exact ⟨h₁,h₂⟩

end Twin
