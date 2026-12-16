import CapWeight

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

theorem swap_ordered (t i j : ℕ) (F : R) : orderedWeight t i j F = orderedWeight t j i F :=
  sum_congr rfl fun D _ => pairMu_symm D _ _

theorem left_mark_bound {n t s : ℕ} (hn : 100 ≤ n) (ht : t ∈ J n) (hs : s ∈ J n)
    {p r : ℕ × ℕ} (h : p.1+p.2+(n-s+r.1+r.2) ≤ t) (hp : p ∉ shortPairs n t) :
    |orderedCross n t s p.1 p.2 r.1 r.2| ≤ 3/2^(n/50) := by
  simp only [shortPairs,mem_product,mem_range] at hp
  by_cases a : splitAtDegree n t < p.1
  · exact single_ordered hn ht hs a h
  have b' : splitAtDegree n t < p.2 := by omega
  have e : orderedCross n t s p.1 p.2 r.1 r.2 = orderedCross n t s p.2 p.1 r.1 r.2 := by
    simp only [orderedCross,swap_ordered t p.1 p.2]
  rw [e]
  exact single_ordered hn ht hs b' (by omega)

def capRectangle (n t s : ℕ) := capLow t (halfCap n) ×ˢ capLow s (halfCap n)
def shortRectangle (n t s : ℕ) := shortPairs n t ×ˢ shortPairs n s
def fringe (n t s : ℕ) := capRectangle n t s \ shortRectangle n t s

theorem fringe_bound {n t s : ℕ} (hn : 100 ≤ n) (ht : t ∈ J n) (hs : s ∈ J n)
    {x : DegreePairs} (hx : x ∈ fringe n t s) :
    |four n t s x| ≤ 3/2^(n/50) := by
  obtain ⟨a,b'⟩ := mem_sdiff.mp hx
  obtain ⟨p,r⟩ := mem_product.mp a
  have h := halfCap_crt hn ht hs p r
  by_cases e : x.1 ∈ shortPairs n t
  · have hr : x.2 ∉ shortPairs n s := fun h' => b' (mem_product.mpr ⟨e,h'⟩)
    have hh := J_pair (by omega) ht hs
    rw [four,ordered_reciprocity (by omega : 0 < n) (by omega : t ≤ n) (by omega : s ≤ n) h]
    exact left_mark_bound hn hs ht (halfCap_crt hn hs ht r p) hr
  · exact left_mark_bound hn ht hs h e

def capCross (n t s : ℕ) :=
  average n fun F => capWeightQ t (halfCap n) F * capWeightQ s (halfCap n) (F+1)

theorem capCross_split {n t s : ℕ} (hn : 100 ≤ n) (ht : t ∈ J n) (hs : s ∈ J n) :
    capCross n t s = (∑ x ∈ fringe n t s, four n t s x) + shortBlock n t s := by
  have a : shortRectangle n t s ⊆ capRectangle n t s := by
    intro x hx
    obtain ⟨p,r⟩ := mem_product.mp hx
    exact mem_product.mpr ⟨short_sub_cap hn ht p,short_sub_cap hn hs r⟩
  have b' : shortBlock n t s = ∑ x ∈ shortRectangle n t s, four n t s x := by
    rw [shortRectangle,pairs_cross]
    change average n (fun F => shortW n t F * shortW n s (F+1)) = _
    simp only [shortPairs_expansion,neg_mul_neg]
  rw [b',fringe,sum_sdiff a,capRectangle,pairs_cross,capCross]
  simp only [capQ_expand,neg_mul_neg]

end Twin
