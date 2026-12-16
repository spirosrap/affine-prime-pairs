import CapDifference

noncomputable section
namespace Twin
open Finset Filter Topology Polynomial
open scoped Classical

def lowMarks (t c : ℕ) :=
  (capBox (t+1)).filter fun p => p.1+p.2 ≤ t-c

def lowQ (t c : ℕ) (H' : R) := -(∑ p ∈ lowMarks t c, orderedPart p.1 p.2 H')

theorem lowQ_eq {t c : ℕ} (h : t < c+c) (H' : R) :
    lowQ t c H' = capQ t c H' := by
  have e : lowMarks t c = capLow t c := by
    ext p
    rw [mem_capLow h]
    simp only [lowMarks,capBox,mem_filter,mem_product,mem_range]
    omega
  rw [lowQ,e,capQ]

def tripleSum (t c : ℕ) (H' : R) :=
  -(∑ p ∈ capBox c, ∑ D ∈ M p.1, ∑ G ∈ M p.2, ∑ U ∈ M (t-(p.1+p.2)),
    if D*G*U = H' ∧ U.natDegree < c then μ D * μ G else 0)

theorem strict_triples {t c : ℕ} (hc : c ≤ t) {H' : R} (hh : H' ∈ M t) :
    capJ t c H' = tripleSum t c H' := by
  rw [capJ,capHigh,sum_filter,tripleSum,neg_inj]
  refine sum_congr rfl fun p hp => ?_
  have hc0 : p.1 < c := mem_range.mp (mem_product.mp hp).1
  unfold orderedPart pairMu
  by_cases a : t-c < p.1+p.2
  · rw [if_pos a]
    refine sum_congr rfl fun D hd => sum_congr rfl fun G hg => ?_
    by_cases v : D*G ∣ H'
    · obtain ⟨U,eu⟩ := v
      have hu := cofactor hh (mul_mem hd hg) (eu.trans (mul_comm _ _))
      have g : U.natDegree < c := by rw [deg_of_mem hu]; omega
      rw [if_pos (show D*G ∣ H' from ⟨_,eu⟩),sum_eq_single_of_mem U hu,
        if_pos (show D*G*U = H' ∧ U.natDegree < c from ⟨eu.symm,g⟩)]
      intro V _ ne
      refine if_neg fun e => ne ?_
      exact mul_left_cancel₀ (monic_of_mem (mul_mem hd hg)).ne_zero (e.1.trans eu)
    · rw [if_neg v]
      exact (sum_eq_zero fun U _ => if_neg fun e => v ⟨U,e.1.symm⟩).symm
  · rw [if_neg a]
    symm
    refine sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun U hu => ?_
    exact if_neg fun e => a (by have := e.2; rw [deg_of_mem hu] at this; omega)

theorem strict_cap_identity {t c : ℕ} (hc : c ≤ t) (h : t < c+c)
    {H' : R} (hh : H' ∈ M t) :
    μ H' = lowQ t c H' + tripleSum t c H' := by
  rw [lowQ_eq h,← strict_triples hc hh,← cap_identity hc h hh]

end Twin
