import Capped

noncomputable section
namespace Twin
open Finset Filter Topology Polynomial
open scoped Classical

theorem mem_capLow {t c : ℕ} (h : t < c+c) {p : ℕ × ℕ} :
    p ∈ capLow t c ↔ p.1+p.2 ≤ t-c := by
  simp only [capLow,capBox,mem_filter,mem_product,mem_range]
  omega

theorem capJ_zero {t c : ℕ} (hc : c ≤ t) {H' P : R} (hh : H' ∈ M t)
    (hp : Irreducible P) (hdv : P ∣ H') (hdeg : c ≤ P.natDegree) :
    capJ t c H' = 0 := by
  rw [capJ,neg_eq_zero]
  refine sum_eq_zero fun p h => sum_eq_zero fun D hd => sum_eq_zero fun G hg => ?_
  apply ite_eq_right_iff.mpr
  intro dv
  obtain ⟨U,hu,eu,hi,hj,hk,_⟩ := cap_support hc h hh hd hg dv
  rw [← eu] at hdv
  exfalso
  rcases hp.prime.dvd_or_dvd hdv with a|a
  · rcases hp.prime.dvd_or_dvd a with b'|b'
    · have x := natDegree_le_of_dvd b' (monic_of_mem hd).ne_zero
      rw [deg_of_mem hd] at x
      omega
    · have x := natDegree_le_of_dvd b' (monic_of_mem hg).ne_zero
      rw [deg_of_mem hg] at x
      omega
  · have x := natDegree_le_of_dvd a (monic_of_mem hu).ne_zero
    omega

def capWeightQ (t c : ℕ) (F : R) := ∑ H' ∈ M t with H' ∣ F, capQ t c H'
def capWeightJ (t c : ℕ) (F : R) := ∑ H' ∈ M t with H' ∣ F, capJ t c H'

theorem cap_b {t c : ℕ} (hc : c ≤ t) (h : t < c+c) (F : R) :
    b t F = capWeightQ t c F + capWeightJ t c F := by
  rw [b,capWeightQ,capWeightJ,← sum_add_distrib]
  exact sum_congr rfl fun _ hh => cap_identity hc h (mem_filter.mp hh).1

theorem capQ_expand (t c : ℕ) (F : R) :
    capWeightQ t c F = -(∑ p ∈ capLow t c, orderedWeight t p.1 p.2 F) := by
  simp only [capWeightQ,capQ,orderedWeight,sum_neg_distrib]
  rw [sum_comm]

def halfCap (n : ℕ) := (n+1)/2

theorem halfCap_range {n t : ℕ} (hn : 100 ≤ n) (ht : t ∈ J n) :
    halfCap n ≤ t ∧ t < halfCap n + halfCap n ∧
    2*splitAtDegree n t ≤ t - halfCap n ∧ n ≤ halfCap n + halfCap n := by
  have h := J_range (by omega) ht
  have h' := split_cut hn ht
  unfold halfCap
  omega

theorem short_sub_cap {n t : ℕ} (hn : 100 ≤ n) (ht : t ∈ J n) :
    shortPairs n t ⊆ capLow t (halfCap n) := by
  intro p hp
  obtain ⟨_,h,a,_⟩ := halfCap_range hn ht
  rw [mem_capLow h]
  simp only [shortPairs,mem_product,mem_range] at hp
  omega

theorem halfCap_crt {n t s : ℕ} (hn : 100 ≤ n) (ht : t ∈ J n) (hs : s ∈ J n)
    {p r : ℕ × ℕ} (hp : p ∈ capLow t (halfCap n)) (hr : r ∈ capLow s (halfCap n)) :
    p.1+p.2+(n-s+r.1+r.2) ≤ t := by
  obtain ⟨a,b',_,c⟩ := halfCap_range hn ht
  obtain ⟨d,e,_⟩ := halfCap_range hn hs
  rw [mem_capLow b'] at hp
  rw [mem_capLow e] at hr
  have x := J_pair (by omega) ht hs
  omega

end Twin
