import Remove

noncomputable section
namespace Interior729
open Twin Filter Topology
open scoped Classical

theorem fixed_excess (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ j k : ℕ, n ≤ C*(j+k-n) → far n j k := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 10
    (by norm_num : (1:ℝ) < 4)).const_mul ((8*(C:ℝ)+1)^10)
  rw [mul_zero] at h
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))
  filter_upwards [eventually_gt_atTop (C * (4*(N+1)))] with n hn
  intro j k hgap
  let d := depth n j k
  have hd : N+1 ≤ d := by
    by_contra! hsmall
    have low : j+k-n ≤ 4*(N+1) := by unfold d depth at hsmall; omega
    exact hn.not_ge (hgap.trans (Nat.mul_le_mul_left _ low))
  have hpos : 1 ≤ d := by omega
  have hlen : j+k-n ≤ 8*d := by unfold d depth at *; omega
  have len := hgap.trans (Nat.mul_le_mul_left C hlen)
  have hb : (n:ℝ)+1 ≤ (8*(C:ℝ)+1)*d := by
    have h1 : (n:ℝ) ≤ C*(8*(d:ℝ)) := by exact_mod_cast len
    have h2 : (1:ℝ) ≤ d := by exact_mod_cast hpos
    linarith
  have he := hN d (by omega)
  simp only [← mul_div_assoc,← mul_pow] at he
  rw [div_lt_iff₀ (by positivity),one_mul] at he
  exact (pow_le_pow_left₀ (by positivity) hb 10).trans he.le

theorem example_inside :
    (16384:ℕ) < 8352+8352 ∧ (3:ℕ) ≤ 8352 ∧ (8352:ℕ) < 16384 ∧
    far 16384 8352 8352 ∧ 8352 ∉ J 16384 ∧
    ∀ l : ℕ, ¬ (16384-8352+2*depth 16384 8352 8352 ≤ 60*(depth 16384 8352 8352-l)) := by
  have e : depth 16384 8352 8352 = 80 := by decide
  refine ⟨by decide,by decide,by decide,?_,?_,?_⟩
  · norm_num [far,e]
  · intro h
    have := J_range (by decide) h
    omega
  · rw [e]
    intro l
    omega

end Interior729
