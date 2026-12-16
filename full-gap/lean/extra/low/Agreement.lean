import ActualLow
import Bridge

noncomputable section
namespace Check
open Twin Finset Filter Topology
open scoped Classical

theorem raw_to_low (n : ℕ) : actualLow n = low n := by
  unfold actualLow low
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  split
  next h => rw [low_exact h]
  next => rfl

theorem direct_limit : Tendsto actualLow atTop (𝓝 S) := by
  rw [show actualLow = low from funext raw_to_low]
  exact Audit.low_limit

theorem independent_error {n : ℕ} (hn : 0 < n) :
    |actualLow n - partialS n| ≤
    12*((n:ℝ)^2/6^n) + 1176*((n:ℝ)^4/6^n) := by
  rw [raw_to_low]
  have a := abs_le.mp (Audit.ref73_error hn)
  have b := abs_le.mp (Audit.ref73_tail hn)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem independent_finite {n : ℕ} (hn : 0 < n) :
    |normalized n - partialS n - (deleted n + smooth n)| ≤
    12*((n:ℝ)^2/6^n) + 1176*((n:ℝ)^4/6^n) + 4*((n:ℝ)^2/27^n) := by
  have a := abs_le.mp (independent_error hn)
  rw [raw_to_low] at a
  have b := power_error hn
  have h := Twin.split_exact hn
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem stricter {n : ℕ} (hn : 7 ≤ n) :
    12*((n:ℝ)^2/6^n) + 1176*((n:ℝ)^4/6^n) < 32*((n:ℝ)^2/2^n) := by
  have h : 12+1176*(n:ℝ)^2 < 32*3^n := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      push_cast
      rw [pow_succ (3:ℝ) n]
      have h7 : (7:ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [show (6:ℝ) = 2*3 by norm_num,mul_pow]
  field_simp
  nlinarith [mul_lt_mul_of_pos_right h (sq_pos_of_pos hp)]

theorem to_infinite_product {n : ℕ} (hn : 0 < n) :
    |normalized n - S - (deleted n + smooth n)| ≤
    12*((n:ℝ)^2/6^n) + 1176*((n:ℝ)^4/6^n) + 4*((n:ℝ)^2/27^n) + 4/(728*q n) := by
  have a := abs_le.mp (independent_finite hn)
  have b := Audit.product_tail n
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem zero_fails :
    actualLow 0 = 0 ∧ partialS 0 = 1 ∧ normalized 0 = 0 ∧ deleted 0 = 0 ∧ smooth 0 = 0 ∧
    ¬ (|actualLow 0 - partialS 0| ≤ 32 * ((0:ℝ)^2/2^0)) ∧
    ¬ (|normalized 0 - partialS 0 - (deleted 0 + smooth 0)| ≤
       32*((0:ℝ)^2/2^0) + 4*((0:ℝ)^2/27^0)) := by
  norm_num [actualLow,partialS,normalized,deleted,smooth,remTerm,ctr,
    H,moment,Twin.w,average]

theorem sieved_agreement (δ : ℝ) (n : ℕ) :
    signedSum δ n = Audit.detAvg n (Audit.threshold δ n) := rfl

theorem criterion_agreement : RoughCancellation ↔ Audit.IteratedZero Audit.detAvg := by
  constructor
  · intro h ε hε
    obtain ⟨η,hη,_,h'⟩ := h ε hε
    exact ⟨η,hη,h'⟩
  · intro h ε hε
    obtain ⟨η,hη,h'⟩ := h ε hε
    exact ⟨min η (1/400),lt_min hη (by norm_num),min_le_right _ _,
      fun δ hd he => h' δ hd (lt_min_iff.mp he).1⟩

theorem raw_high (n : ℕ) :
    deleted n + smooth n =
      ∑ j ∈ range (n+1), ∑ k ∈ range (n+1) with n < j+k,
         ctr n j * ctr n k * B n j k := by
  cases n with
  | zero => simp [zero_fails.2.2.2.1,zero_fails.2.2.2.2.1,sum_filter]
  | succ n =>
    have hn : 0 < n+1 := by omega
    have e : deleted (n+1) + smooth (n+1) = corr (n+1) - actualLow (n+1) := by
      rw [Twin.split_exact hn,raw_to_low]; ring
    rw [e,← centered hn (0.73*((n+1:ℕ):ℝ)),actualLow,form,← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_sub_distrib,sum_filter]
    refine sum_congr rfl fun k _ => ?_
    by_cases h : j+k ≤ n+1
    · rw [if_pos h,if_neg (not_lt.mpr h),ctr,ctr,sub_self]
    · rw [if_neg h,if_pos (lt_of_not_ge h),sub_zero]; rfl

theorem centers_agree :
    Tendsto (fun n => (deleted n + smooth n) - Audit.remainder n) atTop (𝓝 0) := by
  have ht := ((Audit.delta_high_limit.add power_limit).sub Audit.low_limit).add
    (tendsto_const_nhds (x := S) (f := atTop (α := ℕ)))
  rw [zero_add,zero_sub,neg_add_cancel] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold Δ
  linarith [Twin.split_exact hn]

end Check
