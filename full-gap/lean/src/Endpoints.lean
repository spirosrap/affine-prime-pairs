import ClassMean
noncomputable section
namespace Edge
open Twin Polynomial Finset Filter Topology
open scoped Classical

theorem shift_sum {n : ℕ} (hn : 0 < n) (g : R → ℝ) :
    (∑ F ∈ M n, g (F+1)) = ∑ F ∈ M n, g F := by
  apply sum_bij (fun F _ => F+1)
  · intro F hf; exact shift hn hf
  · exact fun _ _ _ _ => add_right_cancel
  · intro F hf
    have h : (1:R).degree < n := by rw [degree_one]; exact_mod_cast hn
    exact ⟨F-1,sub_low hf h,sub_add_cancel _ _⟩
  · intros; rfl

def orientation (rev : Bool) : R := if rev then -1 else 1

theorem orientation_unit (rev : Bool) (D : R) : IsCoprime D (orientation rev) := by
  cases rev
  · exact ⟨0,1,by simp [orientation]⟩
  · exact ⟨0,-1,by simp [orientation]⟩

theorem endpoint_formula {n : ℕ} (hn : 0 < n) (j : ℕ) (rev : Bool) :
    entry rev n j n = (∑ D ∈ M j, μ D * U D (orientation rev) n) / q n := by
  simp only [U,mul_sum]
  rw [sum_comm (s := M j)]
  cases rev
  · change B n j n = _
    rw [B,block,average,← shift_sum hn (fun F =>
      ∑ D ∈ M j, μ D * (if D ∣ orientation false * F-1 then μ F else 0))]
    congr 1
    refine sum_congr rfl fun F hf => ?_
    rw [one_mul,terminal (shift hn hf),b,sum_filter,sum_mul]
    refine sum_congr rfl fun D _ => ?_
    simp only [orientation,Bool.false_eq_true,if_false,one_mul,add_sub_cancel_right,
      ite_mul,zero_mul,mul_ite,mul_zero]
  · change B n n j = _
    rw [B,block,average]
    congr 1
    refine sum_congr rfl fun F hf => ?_
    rw [one_mul,terminal hf,b,sum_filter,mul_sum]
    refine sum_congr rfl fun D _ => ?_
    rw [show orientation true * F - 1 = -(F+1) by simp [orientation]; ring,dvd_neg]
    simp only [mul_ite,mul_zero,mul_comm (μ F),ite_mul,zero_mul]

theorem quadratic_top {n : ℕ} (hn : 0 < n) (rev : Bool) :
    |entry rev n 2 n| ≤ 31886460 * ρ^n := by
  rw [endpoint_formula hn,abs_div,abs_of_pos (q_pos n),div_le_iff₀ (q_pos n)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (D : R) (hd : D ∈ M 2) : |μ D * U D (orientation rev) n| ≤ 60*q n * ρ^n := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (mu_le D)).trans
      (class_bound hd (orientation_unit rev D) n)
  refine (sum_le_sum h).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_real 2,show q 2 = 531441 by norm_num [q]]
  ring

theorem quadratic_next {n : ℕ} (hn : 2 ≤ n) (rev : Bool) :
    |entry rev n 2 (n-1)| ≤ 31886502 * ρ^n := by
  have hn' : 0 < n := by omega
  have h := high_row hn' hn rev
  have e : (range (n+1)).filter (fun k => n < 2+k) = {n-1,n} := by
    ext k
    simp only [mem_filter,mem_range,mem_insert,mem_singleton]
    omega
  rw [e,sum_insert (by simp; omega : n-1 ∉ ({n} : Finset ℕ)),sum_singleton] at h
  have ht := abs_sub (entry rev n 2 (n-1) + entry rev n 2 n) (entry rev n 2 n)
  rw [add_sub_cancel_right] at ht
  linarith [rate_le n, quadratic_top hn' rev]

theorem thin {n j k : ℕ} (hn : 2 ≤ n) (hj : j ≤ 2) (hk : k ≤ n) (h : n < j+k)
    (rev : Bool) : |entry rev n j k| ≤ 31886502 * ρ^n := by
  have hpos := pow_nonneg rho_pos.le n
  have hn' : 0 < n := by omega
  have e : (j = 1 ∧ k = n) ∨ (j = 2 ∧ k = n) ∨ (j = 2 ∧ k = n-1) := by omega
  rcases e with ⟨rfl,he⟩|⟨rfl,he⟩|⟨rfl,he⟩ <;> rw [he]
  · linarith [linear_edge hn' rev,rate_le n]
  · linarith [quadratic_top hn' rev]
  · exact quadratic_next hn rev

theorem thin_bound {n j k : ℕ} (hn : 2 ≤ n) (hj : j ≤ n) (hk : k ≤ n) (h : n < j+k)
    (hs : min j k ≤ 2) : |B n j k| ≤ 31886502 * ρ^n := by
  rcases min_le_iff.mp hs with h1|h1
  · exact thin hn h1 hk h false
  · exact thin hn h1 hj (by omega) true

end Edge
