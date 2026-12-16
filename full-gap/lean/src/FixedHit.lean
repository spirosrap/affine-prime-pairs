import Mixed

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

def oneDegree (n k : ℕ) (A E : R) :=
  ∑ D ∈ M k, μ D * ((fiber n (A*D) E).card : ℝ) / q n

def degreeHit (n i k : ℕ) (A E : R) :=
  (∑ D ∈ M i, μ D * oneDegree n k (A*D) E)

theorem oneDegree_eq {n k a e : ℕ} {A E : R} (ha : A ∈ M a) (he : E ∈ M e)
    (hl : a+k+e ≤ n) :
    oneDegree n k A E = if IsCoprime A E then unitCenter k E / q (a+e) else 0 := by
  rw [oneDegree,unitCenter,sum_div]
  by_cases hc : IsCoprime A E
  · rw [if_pos hc]
    refine sum_congr rfl fun D hd => ?_
    obtain ⟨hm,h⟩ := mem_M.mp hd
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
      rw [show q k = q D.natDegree by rw [h],hq,show ((729^(n-(a+D.natDegree+e)):ℕ):ℝ) =
        q (n-(a+D.natDegree+e)) by simp [q]]
      field_simp
    · simp [c]
  · rw [if_neg hc]
    refine sum_eq_zero fun D hd => ?_
    obtain ⟨hm,h⟩ := mem_M.mp hd
    have hd' : D ∈ M D.natDegree := mem_M.mpr ⟨hm,rfl⟩
    rw [fiber_card (mul_mem ha hd') he (by omega)]
    simp [IsCoprime.mul_left_iff,hc]

theorem degreeHit_eq {n i k a e : ℕ} {A E : R} (ha : A ∈ M a) (he : E ∈ M e)
    (hl : a+i+k+e ≤ n) :
    degreeHit n i k A E = if IsCoprime A E then unitCenter i E * unitCenter k E / q (a+e) else 0 := by
  unfold degreeHit
  by_cases hc : IsCoprime A E
  · rw [if_pos hc,mul_div_assoc]
    conv_rhs => lhs; rw [unitCenter]
    rw [sum_mul]
    refine sum_congr rfl fun D hd => ?_
    obtain ⟨hm,h⟩ := mem_M.mp hd
    have hd' : D ∈ M D.natDegree := mem_M.mpr ⟨hm,rfl⟩
    rw [oneDegree_eq (mul_mem ha hd') he (by omega),IsCoprime.mul_left_iff,and_iff_right hc]
    by_cases h' : IsCoprime D E
    · rw [if_pos h',if_pos h',show a+D.natDegree+e = D.natDegree+(a+e) by omega,q_add,show q i = q D.natDegree by rw [h]]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    · simp [h']
  · rw [if_neg hc]
    refine sum_eq_zero fun D hd => ?_
    obtain ⟨hm,h⟩ := mem_M.mp hd
    have hd' : D ∈ M D.natDegree := mem_M.mpr ⟨hm,rfl⟩
    rw [oneDegree_eq (mul_mem ha hd') he (by omega)]
    simp [IsCoprime.mul_left_iff,hc]


end Twin
