import CapExamples

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

def entropyPiece (x y : ℝ) :=
  x * Real.log x - y * Real.log y - (x-y) * Real.log (x-y)

def capRetained (n r s : ℕ) : Prop :=
  let x := frac n r
  let y := frac n s
  3*n < 5*r ∧ r ≤ s ∧ 12167*s < 10500*n ∧
    82505*s < 100000*r ∧ 1000*(r+s) < 1575*n ∧
    -(1/20000:ℝ) < entropyPiece x (1-y) + entropyPiece (1+x) (1-x) - (1-x)*Real.log 27

def region (n : ℕ) :=
  (range (n+1) ×ˢ range (n+1)).filter fun p => capRetained n (min p.1 p.2) (max p.1 p.2)

def capLength (n r : ℕ) :=
  max ((499997*n)/1000000) ((99999*n + 100000*(n-r))/250000)

def jointCap (n r s : ℕ) := n - capLength n (min r s)
def roughDegree (n : ℕ) := ⌈(n:ℝ)^((4:ℝ)/5)⌉₊

theorem jointCap_range {n j k : ℕ} (hn : 100 ≤ n) (hp : (j,k) ∈ region n) :
    let c := jointCap n j k
    c < j ∧ c < k ∧ j < c+c ∧ k < c+c ∧ n-j < c ∧ n-k < c ∧
      10*n < 25*c ∧ 4*n < 100*(j-c) ∧ 4*n < 100*(k-c) := by
  have h := (mem_filter.mp hp).2
  simp only [capRetained] at h
  simp only [jointCap,capLength]
  omega

theorem capLength_tests {n r s : ℕ} (h : capRetained n r s) :
    let l := capLength n r
    100*l < 56*n ∧
    (2000000*l ≤ 999995*n ∨ 200000*(l-(n-r)) + 300000*l ≤ 199998*n) := by
  simp only [capRetained] at h
  simp only [capLength]
  omega

theorem region_size (n : ℕ) : (region n).card ≤ (n+1)^2 := by
  apply (card_filter_le _ _).trans
  rw [card_product,card_range,pow_two]

theorem high_region {n j k : ℕ} (hp : (j,k) ∈ region n) :
    j ≤ n ∧ k ≤ n ∧ n < j+k := by
  simp only [region,mem_filter,mem_product,mem_range,capRetained] at hp
  omega

end Twin
