import ShortCorrelation

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

def splitAtDegree (n t : ℕ) := (1000*t - 501*n)/2000

def shortW (n t : ℕ) := shortWeight t (splitAtDegree n t)
def balancedW (n t : ℕ) := balancedWeight t (splitAtDegree n t)

def shortBlock (n t s : ℕ) :=
  shortCross n t (splitAtDegree n t) s (splitAtDegree n s)

def shortTotal (n : ℕ) := form (J n) (w n) (shortBlock n)

theorem split_cut {n t : ℕ} (hn : 100 ≤ n) (ht : t ∈ J n) :
    n/50 ≤ splitAtDegree n t ∧ splitAtDegree n t < t ∧
    n-t + 2*splitAtDegree n t ≤ n/2 ∧ n ≤ 60*(splitAtDegree n t - n/50) := by
  have h := J_range (by omega) ht
  unfold splitAtDegree
  omega

theorem shortBlock_bound {n t s : ℕ} (hn : 100 ≤ n) (ht : t ∈ J n) (hs : s ∈ J n) :
    |shortBlock n t s| ≤ (n:ℝ)^2 / (4:ℝ)^(n/50) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := split_cut hn ht
  obtain ⟨_,h₅,h₆,_⟩ := split_cut hn hs
  have et := J_range (by omega) ht
  have es := J_range (by omega) hs
  refine (shortCross_bound (n := n) (t := t) (s := s) (v := splitAtDegree n s)
    (by omega) (by omega) (by omega) (by omega) (by omega) h₁).trans ?_
  have he : (splitAtDegree n s:ℝ)+1 ≤ n := by exact_mod_cast (show splitAtDegree n s+1 ≤ n by omega)
  rw [div_pow,one_pow,← pow_mul,mul_comm (n/50) 2,pow_mul,show (2:ℝ)^2 = 4 by norm_num,
    ← mul_div_assoc,mul_one]
  gcongr

theorem shortTotal_bound {n : ℕ} (hn : 100 ≤ n) :
    |shortTotal n| ≤ (n:ℝ)^6 / (4:ℝ)^(n/50) := by
  have hp : 0 < n := by omega
  rw [shortTotal,form,← sum_product']
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (g := fun _ => (n:ℝ)^2 * ((n:ℝ)^2 / (4:ℝ)^(n/50))) ?_).trans ?_)
  · intro p h
    obtain ⟨ht,hs⟩ := mem_product.mp h
    have hw (i : ℕ) (hi : i ∈ J n) : |w n i| ≤ n := by
      rw [w_scale hp,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_of_le_one_right (by positivity) (f_bound hi)
    rw [abs_mul,abs_mul,pow_two]
    exact mul_le_mul (mul_le_mul (hw _ ht) (hw _ hs) (abs_nonneg _) (by positivity))
      (by simpa only [pow_two] using shortBlock_bound hn ht hs) (abs_nonneg _) (by positivity)
  · rw [sum_const,nsmul_eq_mul]
    have hc : ((box n).card:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast box_size hp
    exact (mul_le_mul_of_nonneg_right hc (by positivity :
      0 ≤ (n:ℝ)^2 * ((n:ℝ)^2 / (4:ℝ)^(n/50)))).trans_eq (by ring)

theorem shortTotal_limit : Tendsto shortTotal atTop (𝓝 0) := by
  have he : Tendsto (fun n : ℕ => n/50) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (50*b)] with n hn
    omega
  have h := ((tendsto_pow_const_div_const_pow_of_one_lt 6
    (by norm_num : (1:ℝ) < 4)).comp he).const_mul ((100:ℝ)^6)
  rw [mul_zero] at h
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 100] with n hn
  have hh : (n:ℝ) ≤ 100*↑(n/50) := by exact_mod_cast (show n ≤ 100*(n/50) by omega)
  refine (shortTotal_bound hn).trans ?_
  simp only [Function.comp_apply,← mul_div_assoc,← mul_pow]
  gcongr

end Twin
