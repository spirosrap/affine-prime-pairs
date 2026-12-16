import Decay

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

theorem R_bound {z m : ℕ} (hz : 0 < z) (h : 8*z ≤ m) :
    |Rmean z m| ≤ 4/(z:ℝ) := by
  have hq := q_pos m
  have he : Rmean z m = ((roughM m z).card:ℝ) / q m := by
    rw [Rmean,average,roughM]
    simp only [rough,sum_boole]
  rw [he,abs_of_nonneg (by positivity),div_le_iff₀ hq]
  exact (rough_count hz h).trans_eq (by ring)

theorem U_bound {z m : ℕ} (hz : 0 < z) (h : z < m) :
    (m:ℝ) * |Umean z m| ≤ 6*(z:ℝ)^2 / (↑(m-z):ℝ)^2 + 1/(z:ℝ)^2 := by
  have hh := cumulative_second hz (m-z)
  have hp : (0:ℝ) < ↑(m-z) := by exact_mod_cast (Nat.sub_pos_of_lt h)
  have hb : cumulative z (m-z) ≤ 6*(z:ℝ)^2 / (↑(m-z):ℝ)^2 :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  have he := abs_le.mp (signed_error hz h.le)
  have hm := (cumulative_bounds z (m-z)).1
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m),← abs_mul,abs_le]
  constructor <;> linarith

theorem large_cut {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/400) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ 0 < cut δ n ∧ 100*cut δ n ≤ n ∧
       (cut δ n:ℝ) ≤ 2*δ*n ∧ 1 ≤ δ*cut δ n := by
  have h1 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (1/δ^2))
  filter_upwards [h1,eventually_gt_atTop 0] with n hn hp
  have h : 1 ≤ (n:ℝ)*δ^2 := (div_le_iff₀ (by positivity)).mp hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hp
  have h' : 1 ≤ δ*n := by
    linarith [mul_le_mul_of_nonneg_right (show δ^2 ≤ δ by nlinarith) hn'.le]
  have hle : δ*n ≤ (cut δ n:ℝ) := Nat.le_ceil _
  have hh : (cut δ n:ℝ) < δ*n+1 := Nat.ceil_lt_add_one (by positivity)
  have h2 : (cut δ n:ℝ) ≤ 2*δ*n := by linarith
  have hl : 100 * (cut δ n:ℝ) ≤ n := by nlinarith
  exact ⟨hp,by exact_mod_cast (show (0:ℝ) < cut δ n by linarith),by exact_mod_cast hl,
    h2,by linarith [mul_le_mul_of_nonneg_left hle hd.le]⟩

theorem U_window {n z j : ℕ} {δ : ℝ} (hd : 0 < δ)
    (hn : 0 < n) (hz : 0 < z) (hl : 100*z ≤ n) (hc : (z:ℝ) ≤ 2*δ*n)
    (he : 1 ≤ δ*z) (hj : j ∈ J n) :
    (n:ℝ) * |Umean z j| ≤ 194*δ^2 := by
  have h := J_range hn hj
  have hm : z < j := by omega
  have h1 : (n:ℝ) ≤ 2*(↑(j-z):ℝ) := by exact_mod_cast (show n ≤ 2*(j-z) by omega)
  have h2 : (n:ℝ) ≤ 2*j := by exact_mod_cast (show n ≤ 2*j by omega)
  have h3 : 1/(z:ℝ)^2 ≤ δ^2 := by
    rw [div_le_iff₀ (by positivity),← mul_pow]
    exact one_le_pow₀ he
  have h4 : (z:ℝ) ≤ 4*δ*(↑(j-z):ℝ) := by
    linarith [mul_le_mul_of_nonneg_left h1 hd.le]
  have hp : 0 < (↑(j-z):ℝ) := by exact_mod_cast (Nat.sub_pos_of_lt hm)
  have h5 : 6*(z:ℝ)^2 / (↑(j-z):ℝ)^2 ≤ 96*δ^2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) z) h4 2]
  linarith [U_bound hz hm,mul_le_mul_of_nonneg_right h2 (abs_nonneg (Umean z j))]

def model (n z j k : ℕ) : ℝ :=
  S * Rmean z (n-j) * Rmean z (n-k) * Umean z j * Umean z k

theorem side_bound {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/400) :
    ∀ᶠ n : ℕ in atTop, ∀ j ∈ J n,
      |Rmean (cut δ n) (n-j) * Umean (cut δ n) j| ≤ 776*δ/(n:ℝ)^2 := by
  filter_upwards [large_cut hd hu] with n hn
  obtain ⟨hp,hz,hl,hc,he⟩ := hn
  intro j hj
  have h := J_range hp hj
  have hu' := U_window hd hp hz hl hc he hj
  have hn' : (0:ℝ) < n := by exact_mod_cast hp
  have hr := R_bound hz (by omega : 8*cut δ n ≤ n-j)
  have hle : δ*n ≤ (cut δ n:ℝ) := Nat.le_ceil _
  rw [abs_mul]
  calc
    _ ≤ 4/(δ*n) * (194*δ^2 / n) :=
      mul_le_mul (hr.trans (by gcongr)) ((le_div_iff₀ hn').mpr (by linarith))
        (abs_nonneg _) (by positivity)
    _ = _ := by field_simp; ring

theorem model_block {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/400) :
    ∀ᶠ n : ℕ in atTop, ∀ j ∈ J n, ∀ k ∈ J n,
      |model n (cut δ n) j k| ≤ 602176*δ^2 / (n:ℝ)^4 := by
  have hs := le_of_tendsto euler_limit (Eventually.of_forall fun m => (partial_bounds m).2)
  filter_upwards [side_bound hd hu] with n hn
  intro j hj k hk
  let w := fun j => Rmean (cut δ n) (n-j) * Umean (cut δ n) j
  have e : model n (cut δ n) j k = S*(w j*w k) := by unfold model w; ring
  rw [e,abs_mul,abs_of_pos S_pos,abs_mul]
  refine (mul_le_of_le_one_left (by positivity) hs).trans ?_
  exact (mul_le_mul (hn j hj) (hn k hk) (abs_nonneg _) (by positivity)).trans_eq
    (by simp only [div_eq_mul_inv,← inv_pow]; ring)

end Twin
