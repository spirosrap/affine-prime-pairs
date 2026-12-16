import High
import Deletion

noncomputable section
namespace Audit
open Twin Finset Filter Topology
open scoped Classical

def y (s : Finset R) (n : ℕ) := ∑ j ∈ range (n+1), -(ctr n j) * a s j
def ref73 (n : ℕ) := form (range (n+1)) (ctr n) refCoeff

theorem y_shift (s : Finset R) (n : ℕ) :
    y s n = z s n - 0.27*n*(z s (n+1)-z s n) := by
  rw [first_diff, y, z, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by unfold ctr; ring

theorem y_error {n : ℕ} (hn : 0 < n) (s : Finset R) (hg : Good s) :
    |y s n - L s| ≤ 2*(n:ℝ)*rate n * W s := by
  rw [y_shift,sub_right_comm]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (0.27:ℝ)*n)]
  refine (add_le_add (z_error n s hg) (mul_le_mul_of_nonneg_left
    (first_bound s hg n) (by positivity))).trans ?_
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2 := mul_pos (rate_pos n) (W_pos s)
  linarith [mul_le_mul_of_nonneg_right h1 h2.le]

theorem y_square {n : ℕ} (hn : 0 < n) (s : Finset R) (hg : Good s) :
    |sign s * y s n ^ 2 - sign s * L s ^ 2| ≤ 8 * (n:ℝ)^2 * rate n * W s ^ 2 := by
  have h := y_error hn s hg
  have l := L_bound hg
  have hr : rate n ≤ 1 := (rate_anti (Nat.zero_le _)).trans (by norm_num [rate])
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hm := mul_le_mul_of_nonneg_right hr (mul_nonneg (Nat.cast_nonneg n) (W_pos s).le)
  have had : |y s n + L s| ≤ 4*(n:ℝ) * W s := by
    have hl := abs_add_le (y s n - L s) (L s)
    rw [sub_add_cancel] at hl
    exact (abs_add_le _ _).trans (by linarith [mul_le_mul_of_nonneg_right h1 (W_pos s).le])
  rw [← mul_sub,show y s n ^ 2 - L s ^ 2 = (y s n - L s) * (y s n + L s) by ring,
    abs_mul,sign,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_mul]
  exact (mul_le_mul h had (abs_nonneg _) (by have := rate_pos n; have := W_pos s; positivity)).trans_eq
    (by ring)

theorem ref73_sum (n : ℕ) :
    ref73 n = ∑ s ∈ (bag n).powerset, sign s * y s n ^ 2 := by
  have e (s : Finset R) : sign s * y s n ^ 2 =
      ∑ j ∈ range (n+1), ∑ k ∈ range (n+1),
        sign s * ((-ctr n j * a s j) * (-ctr n k * a s k)) := by
    rw [pow_two,y,sum_mul]; simp only [mul_sum]
  simp only [e]
  rw [interchange (bag n).powerset (range (n+1)) (range (n+1))
    (fun s j k => sign s * ((-ctr n j * a s j) * (-ctr n k * a s k)))]
  unfold ref73 form
  refine sum_congr rfl fun j hj => sum_congr rfl fun k _ => ?_
  have h : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [← gram h k,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem ref73_error {n : ℕ} (hn : 0 < n) :
    |ref73 n - partialS n| ≤ 12 * ((n:ℝ)^2 / 6^n) := by
  rw [ref73_sum,← ref_euler,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ s ∈ (bag n).powerset, 8*(n:ℝ)^2 * rate n * W s ^ 2 := by
      exact sum_le_sum fun s hs => y_square hn s
        (fun _ h => (bag_spec.mp (mem_powerset.mp hs h)).1)
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (total_weight n)
        (by have := rate_pos n; positivity : 0 ≤ 8*(n:ℝ)^2 * rate n)).trans_eq ?_
      rw [rate]
      ring

theorem ref73_tail {n : ℕ} (hn : 0 < n) :
    |ref73 n - low n| ≤ 1176 * ((n:ℝ)^4 / 6^n) := by
  unfold ref73 form low
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range (n+1), ∑ _k ∈ range (n+1), (n:ℝ)*n*(294 * rate n) := by
      refine sum_le_sum fun j hj => ?_
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
      have hp := rate_pos n
      split
      next => rw [sub_self,abs_zero]; positivity
      next h =>
        rw [sub_zero,abs_mul,abs_mul]
        exact mul_le_mul (mul_le_mul (ctr_le (Nat.lt_succ_iff.mp (mem_range.mp hj)))
          (ctr_le (Nat.lt_succ_iff.mp (mem_range.mp hk))) (abs_nonneg _) (by positivity))
          ((coeff_bound j k).trans (mul_le_mul_of_nonneg_left
            (rate_anti (le_of_not_ge h)) (by norm_num))) (abs_nonneg _) (by positivity)
    _ ≤ _ := by
      simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,rate]
      have h : (n:ℝ)+1 ≤ 2*n := by linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
      calc
        _ ≤ 2*(n:ℝ) * (2*n * (n*n*(294 * (1/6^n)))) := by gcongr
        _ = _ := by ring

theorem low_bound {n : ℕ} (hn : 0 < n) :
    |low n - S| ≤ 12*((n:ℝ)^2/6^n) + 1176*((n:ℝ)^4/6^n) + 4/(728*q n) := by
  have h1 := abs_le.mp (ref73_error hn)
  have h2 := abs_le.mp (ref73_tail hn)
  have h3 := product_tail n
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem low_limit : Tendsto low atTop (𝓝 S) := by
  have ht := ((tendsto_pow_const_div_const_pow_of_one_lt 2
    (by norm_num : (1:ℝ) < 6)).const_mul 12).add ((tendsto_pow_const_div_const_pow_of_one_lt 4
    (by norm_num : (1:ℝ) < 6)).const_mul 1176)
  rw [mul_zero,mul_zero,add_zero] at ht
  have ht' := ht.neg
  rw [neg_zero] at ht'
  have he : Tendsto (fun n => low n - partialS n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht' ht ?_ ?_
    all_goals
      filter_upwards [eventually_gt_atTop 0] with n hn
      linarith [(abs_le.mp (ref73_error hn)).1,(abs_le.mp (ref73_error hn)).2,
        (abs_le.mp (ref73_tail hn)).1,(abs_le.mp (ref73_tail hn)).2]
  simpa using he.add euler_limit

theorem full_iff_split : Full ↔
    Tendsto (fun n => deleted n + smooth n) atTop (𝓝 0) := by
  rw [full_iff_corr]
  constructor
  · intro h
    have hh := h.sub low_limit
    rw [sub_self] at hh
    exact hh.congr' ((eventually_gt_atTop 0).mono fun n hn =>
      by dsimp; rw [Twin.split_exact hn]; ring)
  · intro h
    have hh := low_limit.add h
    rw [add_zero] at hh
    exact hh.congr' ((eventually_gt_atTop 0).mono fun n hn =>
      by rw [Twin.split_exact hn]; ring)

theorem full_iff_smooth (h : HighDeletion) :
    Full ↔ Tendsto smooth atTop (𝓝 0) := by
  rw [full_iff_split]
  constructor
  · intro ht
    simpa using ht.sub (deletion_limit h)
  · intro ht
    simpa using (deletion_limit h).add ht
end Audit
