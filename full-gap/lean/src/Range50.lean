import Mixed

noncomputable section
namespace Interior729
open Twin Finset Filter Topology
open scoped Classical

theorem split_cut50 {n t : ℕ} (hn : 50 ≤ n) (ht : t ∈ J n) :
    n/50 ≤ splitAtDegree n t ∧ splitAtDegree n t < t ∧
    n-t + 2*splitAtDegree n t ≤ n/2 ∧ n ≤ 60*(splitAtDegree n t - n/50) := by
  by_cases big : 100 ≤ n
  · exact Twin.split_cut big ht
  have h := J_range (by omega) ht
  unfold splitAtDegree
  have e : n / 50 = 1 := by omega
  by_cases h60 : n ≤ 60
  · have h2 : 2 ≤ (1000*t-501*n)/2000 :=
      (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
    omega
  by_cases h61 : n = 61
  · omega
  have h3 : 3 ≤ (1000*t-501*n)/2000 :=
    (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  omega

theorem shortBlock_bound50 {n t s : ℕ} (hn : 50 ≤ n) (ht : t ∈ J n) (hs : s ∈ J n) :
    |shortBlock n t s| ≤ (n:ℝ)^2 / (4:ℝ)^(n/50) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := split_cut50 hn ht
  obtain ⟨_,h₅,h₆,_⟩ := split_cut50 hn hs
  have et := J_range (by omega) ht
  have es := J_range (by omega) hs
  refine (shortCross_bound (n := n) (t := t) (s := s) (v := splitAtDegree n s)
    (by omega) (by omega) (by omega) (by omega) (by omega) h₁).trans ?_
  have he : (splitAtDegree n s:ℝ)+1 ≤ n := by exact_mod_cast (show splitAtDegree n s+1 ≤ n by omega)
  rw [div_pow,one_pow,← pow_mul,mul_comm (n/50) 2,pow_mul,show (2:ℝ)^2 = 4 by norm_num,
    ← mul_div_assoc,mul_one]
  gcongr

theorem shortTotal_bound50 {n : ℕ} (hn : 50 ≤ n) :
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
      (by simpa only [pow_two] using shortBlock_bound50 hn ht hs) (abs_nonneg _) (by positivity)
  · rw [sum_const,nsmul_eq_mul]
    have hc : ((box n).card:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast box_size hp
    exact (mul_le_mul_of_nonneg_right hc (by positivity :
      0 ≤ (n:ℝ)^2 * ((n:ℝ)^2 / (4:ℝ)^(n/50)))).trans_eq (by ring)

end Interior729
