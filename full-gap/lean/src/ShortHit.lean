import Balanced

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

def oneHit (n k : ℕ) (A E : R) :=
  ∑ D ∈ pool k, μ D * ((fiber n (A*D) E).card : ℝ) / q n

def shortHit (n k : ℕ) (A E : R) :=
  -(∑ D ∈ pool k, μ D * oneHit n k (A*D) E)

theorem copSum_pool (k : ℕ) (E : R) :
    copSum k E = ∑ D ∈ pool k, if IsCoprime D E then μ D / q D.natDegree else 0 := by
  rw [copSum,pool_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun D hd => ?_
  rw [deg_of_mem hd]

theorem oneHit_eq {n k a e : ℕ} {A E : R} (ha : A ∈ M a) (he : E ∈ M e)
    (hl : a+k+e ≤ n) :
    oneHit n k A E = if IsCoprime A E then copSum k E / q (a+e) else 0 := by
  rw [oneHit,copSum_pool,sum_div]
  by_cases hc : IsCoprime A E
  · rw [if_pos hc]
    refine sum_congr rfl fun D hd => ?_
    obtain ⟨hm,h⟩ := mem_pool.mp hd
    have hh : a+D.natDegree+e ≤ n := by omega
    have hd' := mem_M.mpr (show D.Monic ∧ D.natDegree = D.natDegree from ⟨hm,rfl⟩)
    rw [fiber_card (mul_mem ha hd') he hh,IsCoprime.mul_left_iff,and_iff_right hc]
    by_cases c : IsCoprime D E
    · rw [if_pos c,if_pos c]
      have hq : q n = q (n-(a+D.natDegree+e)) * q D.natDegree * q (a+e) := by
        rw [← q_add,← q_add]
        congr 1
        omega
      have hp := q_pos (n-(a+D.natDegree+e))
      have hp' := q_pos D.natDegree
      have hr := q_pos (a+e)
      rw [hq,show ((729^(n-(a+D.natDegree+e)):ℕ):ℝ) =
        q (n-(a+D.natDegree+e)) by simp [q]]
      field_simp
    · simp [c]
  · rw [if_neg hc]
    refine sum_eq_zero fun D hd => ?_
    obtain ⟨hm,h⟩ := mem_pool.mp hd
    have hd' : D ∈ M D.natDegree := mem_M.mpr ⟨hm,rfl⟩
    rw [fiber_card (mul_mem ha hd') he (by omega)]
    simp [IsCoprime.mul_left_iff,hc]

theorem shortHit_eq {n k a e : ℕ} {A E : R} (ha : A ∈ M a) (he : E ∈ M e)
    (hl : a+2*k+e ≤ n) :
    shortHit n k A E = if IsCoprime A E then -(copSum k E)^2 / q (a+e) else 0 := by
  unfold shortHit
  by_cases hc : IsCoprime A E
  · rw [if_pos hc,neg_div,pow_two,mul_div_assoc]
    congr 1
    conv_rhs => lhs; rw [copSum_pool]
    rw [sum_mul]
    refine sum_congr rfl fun D hd => ?_
    obtain ⟨hm,h⟩ := mem_pool.mp hd
    have hd' : D ∈ M D.natDegree := mem_M.mpr ⟨hm,rfl⟩
    rw [oneHit_eq (mul_mem ha hd') he (by omega),IsCoprime.mul_left_iff,and_iff_right hc]
    by_cases h' : IsCoprime D E
    · rw [if_pos h',if_pos h',show a+D.natDegree+e = D.natDegree+(a+e) by omega,q_add]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    · simp [h']
  · rw [if_neg hc,neg_eq_zero]
    refine sum_eq_zero fun D hd => ?_
    obtain ⟨hm,h⟩ := mem_pool.mp hd
    have hd' : D ∈ M D.natDegree := mem_M.mpr ⟨hm,rfl⟩
    rw [oneHit_eq (mul_mem ha hd') he (by omega)]
    simp [IsCoprime.mul_left_iff,hc]

theorem shortHit_bound {n k a e l : ℕ} {A E : R} (ha : A ∈ M a) (he : E ∈ M e)
    (hl : a+2*k+e ≤ n) (h : e ≤ 60*(k-l)) (hl' : l ≤ k) :
    |shortHit n k A E| ≤ (1/(2:ℝ)^l)^2 / q (a+e) := by
  rw [shortHit_eq ha he hl]
  have hp := q_pos (a+e)
  split
  next =>
    rw [abs_div,abs_neg,abs_pow,abs_of_pos hp]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
      (copSum_exponential he h hl') 2) hp.le
  next => rw [abs_zero]; positivity

end Twin
