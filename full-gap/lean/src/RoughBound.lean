import RoughCount

noncomputable section
namespace Twin
open Finset Polynomial Filter Topology
open scoped Classical

def counted (z : ℕ) (F A B' : R) : ℝ :=
  if (A ∣ F ∧ B' ∣ F+1) ∧ survivor z F then 1 else 0

theorem majorize {n : ℕ} (hn : 0 < n) (z j k : ℕ) {F : R} (hf : F ∈ M n) :
    |sift z F * (b j F * b k (F+1))| ≤
      ∑ A ∈ roughM (n-j) z, ∑ B' ∈ roughM (n-k) z, counted z F A B' := by
  by_cases h : survivor z F
  · rw [sift,rough,rough,if_pos h.1,if_pos h.2,one_mul,one_mul,abs_mul]
    have a := b_complement (j := j) hf h.1
    have c := b_complement (j := k) (shift hn hf) h.2
    refine (mul_le_mul a c (abs_nonneg _) ((abs_nonneg _).trans a)).trans_eq ?_
    rw [sum_mul_sum]
    refine sum_congr rfl fun A _ => sum_congr rfl fun B' _ => ?_
    by_cases h1 : A ∣ F <;> by_cases h2 : B' ∣ F+1 <;> simp [counted,h,h1,h2]
  · have he : sift z F = 0 := by
      by_cases h1 : Rough z F
      · have h2 : ¬Rough z (F+1) := fun g => h ⟨h1,g⟩
        simp [sift,rough,h2]
      · simp [sift,rough,h1]
    simp [he,counted,h]

theorem sum_counted (z n : ℕ) (A B' : R) :
    (∑ F ∈ M n, counted z F A B') = (((fiber n A B').filter (survivor z)).card : ℝ) := by
  simp only [counted,sum_boole,fiber,filter_filter]

theorem abs_block {n z j k : ℕ} (hn : 0 < n) (hz : 0 < z)
    (ha : 8*z ≤ n-j) (hb : 8*z ≤ n-k) (hl : n-j+(n-k)+8*z ≤ n) :
    |Bz n z j k| ≤ 128 / (z:ℝ)^4 := by
  let a := n-j
  let c := n-k
  let L := n-(a+c)
  have hq : q a * q c * q L = q n := by
    rw [← q_add,← q_add]
    exact congrArg q (Nat.add_sub_of_le (by unfold a c; omega))
  have hp := q_pos L
  have hc := q_pos c
  have h := q_pos n
  rw [Bz,block,average,abs_div,abs_of_pos h]
  apply (div_le_iff₀ h).mpr
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun F hf => majorize hn z j k hf).trans ?_)
  rw [interchange]
  refine (sum_le_sum (g := fun _ => ∑ _ ∈ roughM c z, 8*q L / (z:ℝ)^2) ?_).trans ?_
  · intro A hA
    refine sum_le_sum fun B' hB => ?_
    rw [sum_counted]
    exact rough_pair_count hz hl hA hB
  · rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    calc
      _ ≤ (4*q a/z)*(4*q c/z * (8*q L/(z:ℝ)^2)) := by
        exact mul_le_mul (rough_count hz ha) (mul_le_mul_of_nonneg_right
          (rough_count hz hb) (by positivity)) (by positivity)
          (by have := q_pos a; positivity)
      _ = _ := by rw [← hq]; field_simp; ring

theorem abs_det_block {n z j k : ℕ} (hn : 0 < n) (hz : 0 < z)
    (hj : j ∈ J n) (hk : k ∈ J n) (h : 100*z ≤ n) :
    |detBlock n z j k| ≤ 128 / (z:ℝ)^4 := by
  have hj' := J_range hn hj
  have hk' := J_range hn hk
  rw [← determinant_identity hn (by omega : j ≤ n)]
  exact abs_block hn hz (by omega) (by omega) (by omega)

theorem cp_ten {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/400) :
    ∀ᶠ n : ℕ in atTop, ∀ j ∈ J n, ∀ k ∈ J n,
      |detBlock n (cut δ n) j k| ≤ 128 / (cut δ n:ℝ)^4 := by
  filter_upwards [eventually_ge_atTop 200] with n hn
  have hh : (200:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have h1 := Nat.le_ceil (δ*n)
  have h2 := Nat.ceil_lt_add_one (show 0 ≤ δ*n by positivity)
  have hl : 0 < cut δ n := by
    unfold cut
    exact_mod_cast (lt_of_lt_of_le (show (0:ℝ) < δ*n by positivity) h1)
  have hm : 100 * cut δ n ≤ n := by
    unfold cut
    exact_mod_cast (show 100*(⌈δ*n⌉₊:ℝ) ≤ n by nlinarith)
  exact fun _ hj _ hk => abs_det_block (by omega) hl hj hk hm

end Twin
