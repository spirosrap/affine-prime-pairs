import CoprimePrefix

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

def unitCenter (j : ℕ) (E : R) :=
  ∑ D ∈ M j, if IsCoprime D E then μ D / q j else 0

theorem copSum_step (j : ℕ) (E : R) :
    unitCenter (j+1) E = copSum (j+1) E - copSum j E := by
  rw [copSum,copSum,sum_range_succ,add_sub_cancel_left]
  rfl

theorem center_point {k j : ℕ} (hj : 0 < j) {E : R} (he : E ∈ M k) :
    |unitCenter j E| ≤ 3*((101/100:ℝ)^k / 2^j) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [copSum_step]
  refine (abs_sub _ _).trans ((add_le_add (copSum_bound he) (copSum_bound he)).trans_eq ?_)
  rw [pow_succ]
  field_simp
  ring

theorem scale_center {n j k : ℕ} (hk : k ≤ n) (hj : n ≤ j+j) :
    (101/100:ℝ)^k / 2^j ≤ (4/5:ℝ)^n := by
  have h : ((101/100:ℝ)^k)^2 ≤ (((4/5:ℝ)^n)*2^j)^2 := by
    calc
      _ ≤ ((101/100:ℝ)^n)^2 := by gcongr; norm_num
      _ = ((101/100:ℝ)^2)^n := by rw [← pow_mul,mul_comm,pow_mul]
      _ ≤ ((4/5:ℝ)^2*2)^n := pow_le_pow_left₀ (by positivity) (by norm_num) _
      _ = ((4/5:ℝ)^n)^2 * 2^n := by rw [mul_pow,← pow_mul,mul_comm 2 n,pow_mul]
      _ ≤ _ := by
        rw [mul_pow,← pow_mul (2:ℝ),show j*2 = j+j by omega]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj) (sq_nonneg _)
  rw [div_le_iff₀ (by positivity)]
  exact le_of_sq_le_sq h (by positivity)

theorem center_box {n j k : ℕ} (hn : 0 < n) (hj : j ∈ J n)
    (hk : k ≤ n) {E : R} (he : E ∈ M k) :
    |unitCenter j E| ≤ 3*(4/5:ℝ)^n := by
  have h := J_range hn hj
  exact (center_point (by omega) he).trans
    (mul_le_mul_of_nonneg_left (scale_center hk (by omega)) (by norm_num))

def centerBlock (j k : ℕ) := average k fun E => μ E * unitCenter j E

theorem center_reference (j k : ℕ) : centerBlock j k = refCoeff j k := by
  unfold centerBlock average unitCenter refCoeff
  simp only [mul_sum,sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun D _ => sum_congr rfl fun E _ => ?_
  rw [q_add]
  by_cases hc : IsCoprime D E
  · rw [if_pos hc,if_pos hc]
    ring
  · simp [hc]

theorem centerBlock_bound {n j k : ℕ} (hn : 0 < n) (hj : j ∈ J n)
    (hk : k ≤ n) : |centerBlock j k| ≤ 3*(4/5:ℝ)^n := by
  have hp := q_pos k
  rw [centerBlock,average,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => 3*(4/5:ℝ)^n) ?_).trans_eq ?_)
  · intro E he
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (mu_abs E)).trans (center_box hn hj hk he)
  · rw [sum_const,nsmul_eq_mul,card_real,mul_comm]

def centerTotal (n : ℕ) := form (J n) (w n) centerBlock

theorem centerTotal_bound {n : ℕ} (hn : 0 < n) :
    |centerTotal n| ≤ 3*((n:ℝ)^4 * (4/5:ℝ)^n) := by
  rw [centerTotal,form,← sum_product']
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (g := fun _ => (n:ℝ)^2 * (3*(4/5:ℝ)^n)) ?_).trans ?_)
  · intro p hp
    obtain ⟨hj,hk⟩ := mem_product.mp hp
    have a := J_range hn hj
    have b' := J_range hn hk
    have h (i : ℕ) (hi : i ∈ J n) : |w n i| ≤ n := by
      rw [w_scale hn,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_of_le_one_right (by positivity) (f_bound hi)
    rw [abs_mul,abs_mul,pow_two]
    exact mul_le_mul (mul_le_mul (h _ hj) (h _ hk) (abs_nonneg _) (by positivity))
      (centerBlock_bound hn hj (by omega)) (abs_nonneg _) (by positivity)
  · rw [sum_const,nsmul_eq_mul]
    have hc : ((box n).card:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast box_size hn
    exact (mul_le_mul_of_nonneg_right hc (by positivity :
      0 ≤ (n:ℝ)^2 * (3*(4/5:ℝ)^n))).trans_eq (by ring)

theorem centerTotal_limit : Tendsto centerTotal atTop (𝓝 0) := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one 4
    (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num)).const_mul 3
  rw [mul_zero] at h
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact centerTotal_bound hn

end Twin
