import Marginal

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

def signedTest (n : ℕ) (g : ℕ → ℕ → ℝ) :=
  ∑ j ∈ range (n+1), ∑ k ∈ range (n+1), g j k * onHigh n j k

def terminalWeight (n j k : ℕ) := ((j:ℝ)-n)*((k:ℝ)-n)
def terminalTotal (n : ℕ) := signedTest n (terminalWeight n)

def excessTotal (n : ℕ) :=
  signedTest n (fun j k => ((j:ℝ)+k-n)^2 / 2)

theorem signedTest_all (n : ℕ) :
    allSigned n = signedTest n (fun j k => ctr n j * ctr n k) := by
  unfold allSigned triangularHigh signedTest onHigh
  simp only [mul_ite_zero]

theorem single_marginal {n : ℕ} (hn : 0 < n) {g a : ℕ → ℝ}
    (hg : ∀ i ≤ n, |g i| ≤ (n:ℝ)^2) (ha : ∀ i ≤ n, |a i| ≤ (101/200:ℝ)^n) :
    |∑ i ∈ range (n+1), g i * a i| ≤ 2*((n:ℝ)^3 * (101/200:ℝ)^n) := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ =>
    (n:ℝ)^2 * (101/200:ℝ)^n) ?_).trans ?_)
  · intro i hi
    have h := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [abs_mul]
    exact mul_le_mul (hg i h) (ha i h) (abs_nonneg _) (sq_nonneg _)
  · rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
    have hh : (n:ℝ)+1 ≤ 2*n := by linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
    exact (mul_le_mul_of_nonneg_right hh (by positivity :
      0 ≤ (n:ℝ)^2 * (101/200:ℝ)^n)).trans_eq (by ring)

theorem separable_bound {n : ℕ} (hn : 0 < n) {g : ℕ → ℕ → ℝ} {a : ℕ → ℝ}
    (ha : ∀ i ≤ n, |a i| ≤ (n:ℝ)^2)
    (he : ∀ j k, g j k = terminalWeight n j k + (a j + a k)) :
    |signedTest n g - terminalTotal n| ≤ 4*((n:ℝ)^3 * (101/200:ℝ)^n) := by
  have h : signedTest n g - terminalTotal n =
      (∑ j ∈ range (n+1), a j * ∑ k ∈ range (n+1), onHigh n j k) +
      (∑ k ∈ range (n+1), a k * ∑ j ∈ range (n+1), onHigh n j k) := by
    simp only [terminalTotal,signedTest,← sum_sub_distrib,mul_sum]
    rw [sum_comm (f := fun k j => a k * onHigh n j k),← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [he]
    ring
  rw [h]
  refine (abs_add_le _ _).trans ((add_le_add
    (single_marginal hn ha (fun _ hj => signed_row_bound hn hj))
    (single_marginal hn ha (fun _ hk => signed_column_bound hn hk))).trans_eq ?_)
  ring

theorem terminal_bound {n : ℕ} (hn : 0 < n) :
    |allSigned n - terminalTotal n| ≤ 4*((n:ℝ)^3 * (101/200:ℝ)^n) := by
  rw [signedTest_all]
  apply separable_bound hn (a := fun i => 0.27*(n:ℝ)*i - 0.23355*(n:ℝ)^2)
  · intro i hi
    have h : (i:ℝ) ≤ n := by exact_mod_cast hi
    rw [abs_le]
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) i]
  · intro j k
    unfold ctr terminalWeight
    ring

theorem excess_bound {n : ℕ} (hn : 0 < n) :
    |excessTotal n - terminalTotal n| ≤ 4*((n:ℝ)^3 * (101/200:ℝ)^n) := by
  apply separable_bound hn (a := fun i => (i:ℝ)^2/2 - (n:ℝ)^2/4)
  · intro i hi
    have h : (i:ℝ) ≤ n := by exact_mod_cast hi
    rw [abs_le]
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) i]
  · intro j k
    unfold terminalWeight
    ring

theorem terminal_vanish {x : ℕ → ℝ}
    (hx : ∀ n : ℕ, 0 < n → |x n - terminalTotal n| ≤ 4*((n:ℝ)^3 * (101/200:ℝ)^n)) :
    Tendsto (fun n => x n - terminalTotal n) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one 3
    (by norm_num : (0:ℝ) ≤ 101/200) (by norm_num)).const_mul 4
  rw [mul_zero] at h
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  exact (eventually_gt_atTop 0).mono fun n hn => hx n hn

theorem excess_difference : Tendsto (fun n => allSigned n - excessTotal n) atTop (𝓝 0) := by
  have h := (terminal_vanish (x := allSigned) (fun _ hn => terminal_bound hn)).sub
    (terminal_vanish (x := excessTotal) (fun _ hn => excess_bound hn))
  simpa using h

theorem full_iff_excess : Full ↔ Tendsto excessTotal atTop (𝓝 0) := by
  rw [full_iff_allSigned,AllSignedCancellation]
  constructor
  · intro h
    simpa using h.sub excess_difference
  · intro h
    simpa using excess_difference.add h

end Twin
