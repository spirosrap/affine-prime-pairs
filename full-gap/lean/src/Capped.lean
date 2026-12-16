import Far

noncomputable section
namespace Twin
open Finset Filter Topology Polynomial
open scoped Classical

theorem oversized_pair {t i j : ℕ} (h : t < i+j) {H' : R} (hh : H' ∈ M t) :
    orderedPart i j H' = 0 := by
  refine sum_eq_zero fun D hd => sum_eq_zero fun G hg => if_neg fun a => ?_
  have he := natDegree_le_of_dvd a (monic_of_mem hh).ne_zero
  rw [deg_of_mem hh,deg_of_mem (mul_mem hd hg)] at he
  exact h.not_ge he

theorem pair_cut_zero {t c : ℕ} (h : t < c+c) {H' : R} (hh : H' ∈ M t) :
    balancedPart t (c-1) H' = 0 := by
  refine sum_eq_zero fun D hd => sum_eq_zero fun G hg => if_neg fun a => ?_
  obtain ⟨d,nd⟩ := mem_sdiff.mp hd
  obtain ⟨g,ng⟩ := mem_sdiff.mp hg
  have md := (mem_pool.mp d).1
  have mg := (mem_pool.mp g).1
  have dd : c-1 < D.natDegree := lt_of_not_ge fun e => nd (mem_pool.mpr ⟨md,e⟩)
  have dg : c-1 < G.natDegree := lt_of_not_ge fun e => ng (mem_pool.mpr ⟨mg,e⟩)
  have he := natDegree_le_of_dvd a (monic_of_mem hh).ne_zero
  rw [deg_of_mem hh,natDegree_mul md.ne_zero mg.ne_zero] at he
  omega

def capBox (c : ℕ) := range c ×ˢ range c
def capLow (t c : ℕ) := (capBox c).filter fun p => p.1+p.2 ≤ t-c
def capHigh (t c : ℕ) := (capBox c).filter fun p => t-c < p.1+p.2

def capQ (t c : ℕ) (H' : R) := -(∑ p ∈ capLow t c, orderedPart p.1 p.2 H')
def capJ (t c : ℕ) (H' : R) := -(∑ p ∈ capHigh t c, orderedPart p.1 p.2 H')

theorem cap_identity {t c : ℕ} (hc : c ≤ t) (h : t < c+c) {H' : R} (hh : H' ∈ M t) :
    μ H' = capQ t c H' + capJ t c H' := by
  have a := balanced_identity (by omega : c-1 < t) hh
  rw [pair_cut_zero h hh,add_zero] at a
  rw [a,shortPart,capQ,capJ,capLow,capHigh,← neg_add]
  simp only [← not_le]
  rw [sum_filter_add_sum_filter_not,capBox,sum_product,pairMu,pool_sum,
    show c-1+1=c by omega]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [pool_sum,orderedPart,pairMu,show c-1+1=c by omega]
  rw [sum_comm]

theorem cap_support {t c : ℕ} (hc : c ≤ t) {p : ℕ × ℕ} (hp : p ∈ capHigh t c)
    {H' D G : R} (hh : H' ∈ M t) (hd : D ∈ M p.1) (hg : G ∈ M p.2)
    (h : D*G ∣ H') :
    ∃ U ∈ M (t-(p.1+p.2)), D*G*U = H' ∧
      p.1 < c ∧ p.2 < c ∧ U.natDegree < c ∧ t-c < p.1+p.2 ∧
      t-c < p.1+U.natDegree ∧ t-c < p.2+U.natDegree := by
  obtain ⟨U,e⟩ := h
  have hu := cofactor hh (mul_mem hd hg) (e.trans (mul_comm _ _))
  refine ⟨U,hu,e.symm,?_⟩
  rw [deg_of_mem hu]
  simp only [capHigh,capBox,mem_filter,mem_product,mem_range] at hp
  omega

end Twin
