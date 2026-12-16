import SquareCover

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

def raw (n z : ℕ) (F : R) := sift z F * (H n F * H n (F+1))
def clean (n z : ℕ) (F : R) := if cleanPair F then raw n z F else 0
def cleanSum (δ : ℝ) (n : ℕ) := average n (clean n (cut δ n))

theorem repeat_point {n z K₀ : ℕ} (hn : 0 < n) (hz : 0 < z) (hl : n ≤ K₀*z)
    {F : R} (hf : F ∈ M n) :
    |raw n z F - clean n z F| ≤
      if F ∈ sqPair n z then ((2:ℝ)^K₀*n)^2 else 0 := by
  have h0 : (0:ℝ) ≤ if F ∈ sqPair n z then ((2:ℝ)^K₀*n)^2 else 0 := by
    split <;> positivity
  by_cases c : cleanPair F
  · rwa [clean,if_pos c,sub_self,abs_zero]
  rw [clean,if_neg c,sub_zero,raw]
  by_cases hr : survivor z F
  · rw [if_pos (sqPair_mem hn hf hr c),sift,rough,rough,if_pos hr.1,if_pos hr.2,one_mul,
      one_mul,abs_mul,pow_two]
    exact mul_le_mul (H_bound hz hl hf hr.1) (H_bound hz hl (shift hn hf) hr.2)
      (abs_nonneg _) (by positivity)
  · have he : sift z F = 0 := by
      by_cases h : Rough z F
      · have g : ¬Rough z (F+1) := fun t => hr ⟨h,t⟩
        simp [sift,rough,g]
      · simp [sift,rough,h]
    rwa [he,zero_mul,abs_zero]

theorem repeat_bound {n z K₀ : ℕ} (hn : 0 < n) (hz : 0 < z) (hz' : z ≤ n)
    (hl : n ≤ K₀*z) :
    average n (fun F => |raw n z F - clean n z F|) ≤
      4 * ((2:ℝ)^K₀*n)^2 / q z := by
  have h := sum_le_sum (s := M n) (fun _ hf => repeat_point hn hz hl hf)
  rw [← sum_filter,sum_const,nsmul_eq_mul] at h
  have hc : ((M n).filter (fun F => F ∈ sqPair n z)).card ≤ 4*729^(n-z) :=
    (card_le_card fun _ hf => (mem_filter.mp hf).2).trans (sqPair_card n z)
  have hc' : (((M n).filter (fun F => F ∈ sqPair n z)).card:ℝ) ≤ 4*q (n-z) := by
    unfold q
    exact_mod_cast hc
  refine (div_le_div_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_right hc'
    (sq_nonneg _))) (q_pos n).le).trans_eq ?_
  have hq : q n = q (n-z) * q z := by rw [← q_add,Nat.sub_add_cancel hz']
  have h1 := q_pos z
  have h2 := q_pos (n-z)
  rw [hq]
  field_simp

theorem clean_error {δ : ℝ} {n K₀ : ℕ} (hn : 0 < n) (hz : 0 < cut δ n)
    (hz' : cut δ n ≤ n) (hl : n ≤ K₀*cut δ n) :
    |signedSum δ n - cleanSum δ n| ≤ 4 * ((2:ℝ)^K₀*n)^2 / q (cut δ n) := by
  refine le_trans ?_ (repeat_bound hn hz hz' hl)
  rw [signed_identity δ hn,cleanSum,average,average,average,← sub_div,← sum_sub_distrib,
    abs_div,abs_of_pos (q_pos n)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (q_pos n).le

theorem cut_atTop {δ : ℝ} (hd : 0 < δ) : Tendsto (cut δ) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (b/δ))] with n hn
  have he := (div_le_iff₀ hd).mp hn
  rw [mul_comm] at he
  exact_mod_cast (he.trans (Nat.le_ceil (δ*n)) : (b:ℝ) ≤ (cut δ n:ℝ))

theorem cut_budget {δ : ℝ} (hd : 0 < δ) (n : ℕ) : n ≤ ⌈1/δ⌉₊*cut δ n := by
  have h := mul_le_mul (Nat.le_ceil (1/δ)) (Nat.le_ceil (δ*n)) (by positivity)
    (by positivity)
  rw [show 1/δ*(δ*n) = (n:ℝ) by field_simp] at h
  exact_mod_cast h

theorem clean_limit {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/400) :
    Tendsto (fun n => signedSum δ n - cleanSum δ n) atTop (𝓝 0) := by
  let K₀ := ⌈1/δ⌉₊
  have h := ((tendsto_pow_const_div_const_pow_of_one_lt 2
    (by norm_num : (1:ℝ) < 729)).comp (cut_atTop hd)).const_mul (4*((2:ℝ)^K₀*K₀)^2)
  rw [mul_zero] at h
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [large_cut hd hu] with n hn
  obtain ⟨hp,hz,hl,_,_⟩ := hn
  have hb : n ≤ K₀*cut δ n := cut_budget hd n
  refine (clean_error hp hz (by omega) hb).trans ?_
  have he : (n:ℝ) ≤ K₀ * (cut δ n:ℝ) := by exact_mod_cast hb
  simp only [Function.comp_apply,q]
  calc
    _ ≤ 4 * ((2:ℝ)^K₀*(K₀*(cut δ n:ℝ)))^2 / 729^(cut δ n) := by gcongr
    _ = _ := by ring

end Twin
