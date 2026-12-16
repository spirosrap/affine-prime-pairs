import ActualLow

noncomputable section
namespace Twin
open Finset Polynomial
open scoped Classical

theorem lambda_mean {n : ℕ} (hn : 0 < n) : average n Λ = 1 := by
  have h : (∑ j ∈ range (n+1), (j:ℝ) * mass j) = -1 := by
    rw [sum_eq_single_of_mem 1 (mem_range.mpr (by omega))]
    · simp [mass_one]
    · intro j _ hj
      by_cases z : j = 0
      · simp [z]
      · rw [mass_higher (by omega : 1 < j),mul_zero]
  have he : (∑ j ∈ range (n+1), (j:ℝ) * mass j) = -(average n Λ) := by
    calc
      _ = ∑ j ∈ range (n+1), (j:ℝ) * average n (b j) := by
        refine sum_congr rfl fun j hj => ?_
        rw [divisor_mean (Nat.le_of_lt_succ (mem_range.mp hj))]
      _ = _ := by
        unfold average
        simp only [← mul_div_assoc,← sum_div,mul_sum]
        rw [sum_comm,← neg_div,← sum_neg_distrib]
        congr 1
        exact sum_congr rfl fun F hF => by simpa using inversion hn hF 0
  linarith

theorem prime_mass {n : ℕ} (hn : 0 < n) :
    (n:ℝ)*(primes n).card ≤ q n ∧
    q n ≤ (n:ℝ)*(primes n).card + 2*27^n*n := by
  let extra (F : R) := Λ F - if Irreducible F then (n:ℝ) else 0
  have he (F : R) (hf : F ∈ M n) :
      0 ≤ extra F ∧ extra F ≤ if F ∈ powers n then (n:ℝ) else 0 := by
    unfold extra
    split
    next h =>
      rw [lambda_prime (monic_of_mem hf) h,deg_of_mem hf,sub_self]
      split <;> simp
    next h =>
      rw [sub_zero]
      refine ⟨(lambda_bounds hf).1,?_⟩
      split
      next => exact (lambda_bounds hf).2
      next h' => exact (of_not_not (fun e => h' (powers_mem hf h e)) : Λ F = 0).le
  have hq := (div_eq_iff (q_pos n).ne').mp (lambda_mean hn)
  have eq : (∑ F ∈ M n, extra F) = q n - (n:ℝ)*(primes n).card := by
    unfold extra
    rw [sum_sub_distrib,← sum_filter, sum_const,nsmul_eq_mul,hq,one_mul,mul_comm]
    rfl
  have h₀ := sum_nonneg (s := M n) (fun F h => (he F h).1)
  have h₁ := sum_le_sum (s := M n) (fun F h => (he F h).2)
  rw [← sum_filter,sum_const,nsmul_eq_mul] at h₁
  have hb : ((M n).filter fun F => F ∈ powers n).card ≤ 2*27^n :=
    (card_le_card (fun _ h => (mem_filter.mp h).2)).trans (powers_card n)
  have hc : (((M n).filter fun F => F ∈ powers n).card:ℝ) ≤ 2*27^n := by exact_mod_cast hb
  have := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) n)
  constructor <;> linarith

theorem prime_estimate {n : ℕ} (hn : 0 < n) :
    (1:ℝ)/n - 2/27^n ≤ (primes n).card / q n ∧
    (primes n).card / q n ≤ (1:ℝ)/n := by
  have h := prime_mass hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hq : q n = (27:ℝ)^n * 27^n := by rw [← mul_pow,q]; norm_num
  rw [hq] at h ⊢
  constructor <;> field_simp <;> linarith

end Twin
