import Coefficients

noncomputable section
namespace Edge
open Twin Polynomial Finset Filter Topology
open scoped Classical

theorem ref_symm (j k : ℕ) : refCoeff j k = refCoeff k j := by
  unfold refCoeff
  rw [sum_comm, Nat.add_comm j k]
  congr 1
  refine sum_congr rfl fun E _ => sum_congr rfl fun D _ => ?_
  rw [show IsCoprime D E ↔ IsCoprime E D from ⟨IsCoprime.symm,IsCoprime.symm⟩,mul_comm]

open Audit in
theorem row_prefix (j m : ℕ) :
    |∑ k ∈ range (m+1), refCoeff j k| ≤ 42 * rate (j+m) := by
  simp only [← gram (le_refl j)]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ s ∈ (bag j).powerset, 28 * rate (j+m) * W s ^ 2 := by
      refine sum_le_sum fun s hs => ?_
      have hg : Good s := fun _ h => (bag_spec.mp (mem_powerset.mp hs h)).1
      rw [← mul_sum,← mul_sum,← first_diff,abs_mul,sign,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_mul]
      refine (mul_le_mul (a_bound s hg j) (first_bound s hg m)
        (abs_nonneg _) (by have := rate_pos j; have := W_pos s; positivity)).trans_eq ?_
      rw [rate,rate,rate,pow_add]
      ring
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (total_weight j)
        (by have := rate_pos (j+m); positivity : 0 ≤ 28 * rate (j+m))).trans_eq (by ring)

theorem row_zero_B {n : ℕ} (hn : 0 < n) (j : ℕ) : ∑ k ∈ range (n+1), B n j k = 0 := by
  simp only [B, block, average, one_mul, ← sum_div]
  rw [sum_comm]
  suffices h : ∀ F ∈ M n, (∑ k ∈ range (n+1), b j F * b k (F+1)) = 0 by
    rw [sum_eq_zero h,zero_div]
  intro F hf
  rw [← mul_sum,row_zero hn (shift hn hf), mul_zero]

theorem col_zero_B {n : ℕ} (hn : 0 < n) (k : ℕ) : ∑ j ∈ range (n+1), B n j k = 0 := by
  simp only [B, block, average, one_mul, ← sum_div]
  rw [sum_comm]
  suffices h : ∀ F ∈ M n, (∑ j ∈ range (n+1), b j F * b k (F+1)) = 0 by
    rw [sum_eq_zero h,zero_div]
  intro F hf
  rw [← sum_mul,row_zero hn hf,zero_mul]

def entry (rev : Bool) (n j k : ℕ) := if rev then B n k j else B n j k

theorem high_row {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) (rev : Bool) :
    |∑ k ∈ range (n+1) with n < j+k, entry rev n j k| ≤ 42 * Audit.rate n := by
  have hz : ∑ k ∈ range (n+1), entry rev n j k = 0 := by
    cases rev
    · exact row_zero_B hn j
    · exact col_zero_B hn j
  rw [← sum_filter_add_sum_filter_not _ (fun k => n < j+k)] at hz
  have he : (range (n+1)).filter (fun k => ¬ n < j+k) = range (n-j+1) := by
    ext k
    simp only [mem_filter,mem_range]
    omega
  rw [he] at hz
  have hl : (∑ k ∈ range (n-j+1), entry rev n j k) = ∑ k ∈ range (n-j+1), refCoeff j k := by
    refine sum_congr rfl fun k hk => ?_
    have := mem_range.mp hk
    cases rev
    · exact low_exact (by omega : j+k ≤ n)
    · exact (low_exact (by omega : k+j ≤ n)).trans (ref_symm k j)
  rw [hl] at hz
  rw [eq_neg_of_add_eq_zero_left hz,abs_neg]
  simpa only [Nat.add_sub_of_le hj] using row_prefix j (n-j)

theorem linear_edge {n : ℕ} (hn : 0 < n) (rev : Bool) :
    |entry rev n 1 n| ≤ 42 * Audit.rate n := by
  have he : (range (n+1)).filter (fun k => n < 1+k) = {n} := by
    ext k
    simp only [mem_filter,mem_range,mem_singleton]
    omega
  simpa only [he,sum_singleton] using high_row hn (show 1 ≤ n by omega) rev

end Edge
