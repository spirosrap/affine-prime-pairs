import DivisorAverage

noncomputable section
namespace Interior729
open Twin Polynomial Finset Filter Topology
open scoped Classical

theorem hit_density {n k a e : ℕ} {A E : R} (ha : A ∈ M a) (he : E ∈ M e)
    (hl : a+2*k+e ≤ n) :
    |shortHit n k A E| ≤ (density E / 4^k) / q a := by
  rw [shortHit_eq ha he hl]
  have hp := q_pos (a+e)
  split
  · rw [abs_div,abs_neg,abs_of_nonneg (sq_nonneg _),abs_of_pos hp]
    refine (div_le_div_of_nonneg_right (prefix_sq he) hp.le).trans_eq ?_
    rw [density,deg_of_mem he,q_add]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · rw [abs_zero]
    have := density_pos E
    have := q_pos a
    positivity

theorem partner_density {n t k e : ℕ} (ht : t ≤ n) {E : R} (he : E ∈ M e)
    (hl : 2*k+e ≤ t) :
    |partnerMean n (shortWeight t k) E| ≤ density E / 4^k := by
  rw [partnerMean,shortWeight_hit ht]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ =>
    (density E / 4^k) / q (n-t)) (fun _ ha => hit_density ha he (by omega))).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,card_real,mul_div_cancel₀ _ (q_pos _).ne']

theorem term_density {n t s k v : ℕ} (ht : t ≤ n)
    (hr : 2*k+(n-s+2*v) ≤ t) {A D G : R} (ha : A ∈ M (n-s)) (hd : D ∈ pool v)
    (hg : G ∈ pool v) :
    |μ D * μ G * partnerMean n (shortWeight t k) (A*D*G)| ≤
      density A * density D * density G / 4^k := by
  obtain ⟨md,dd⟩ := mem_pool.mp hd
  obtain ⟨mg,dg⟩ := mem_pool.mp hg
  have hd' : D ∈ M D.natDegree := mem_M.mpr ⟨md,rfl⟩
  have hg' : G ∈ M G.natDegree := mem_M.mpr ⟨mg,rfl⟩
  rw [abs_mul,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ (mu_abs _)
    (abs_nonneg _) (mu_abs _))).trans ?_
  refine (partner_density ht (mul_mem (mul_mem ha hd') hg') (by omega)).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hm := monic_of_mem ha
  exact (density_mul (hm.mul md) mg).trans
    (mul_le_mul_of_nonneg_right (density_mul hm md) (density_pos _).le)

theorem uniform_short {n t s k v : ℕ} (hn : 0 < n) (ht : t ≤ n) (hs : s ≤ n)
    (hr : 2*k+(n-s+2*v) ≤ t) :
    |shortCross n t k s v| ≤ (((n-s:ℕ):ℝ)+1) * ((v:ℝ)+1)^4 / 4^k := by
  rw [shortCross,short_partner_identity hn hs,abs_neg]
  let a := ∑ A ∈ M (n-s), density A
  let b := ∑ D ∈ pool v, density D
  calc
    _ ≤ ∑ A ∈ M (n-s), ∑ D ∈ pool v, ∑ G ∈ pool v,
        density A * density D * density G / 4^k := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ ha => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ hd => ?_)
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ hg => term_density ht hr ha hd hg)
    _ = a * b * b / 4^k := by
      simp only [a,b,← sum_div,← mul_sum,← sum_mul]
    _ ≤ _ := by
      have ha : a ≤ ((n-s:ℕ):ℝ)+1 := faces_mean _
      have hb : b ≤ ((v:ℝ)+1)^2 := pool_mean _
      have hb0 : 0 ≤ b := sum_nonneg fun D _ => (density_pos D).le
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [mul_assoc,← pow_two,show ((v:ℝ)+1)^4 = (((v:ℝ)+1)^2)^2 by ring]
      exact mul_le_mul ha (pow_le_pow_left₀ hb0 hb 2) (sq_nonneg _) (by positivity)

end Interior729
