import InteriorSum

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

def triples (a i j : ℕ) := (M a ×ˢ M i) ×ˢ M j
def markedMod (p : (R × R) × R) := p.1.1 * p.1.2 * p.2
def markedSign (p : (R × R) × R) := μ p.1.2 * μ p.2

theorem markedMod_mem {a i j : ℕ} {p : (R × R) × R} (hp : p ∈ triples a i j) :
    markedMod p ∈ M (a+i+j) := by
  obtain ⟨h,g⟩ := mem_product.mp hp
  exact mul_mem (mul_mem (mem_product.mp h).1 (mem_product.mp h).2) g

theorem ordered_fibers {n t s : ℕ} (hn : 0 < n) (ht : t ≤ n) (hs : s ≤ n)
    (i j d f' : ℕ) :
    orderedCross n t s i j d f' =
    ∑ r ∈ triples (n-s) d f', ∑ p ∈ triples (n-t) i j,
      markedSign r * markedSign p * ((fiber n (markedMod p) (markedMod r)).card : ℝ) / q n := by
  rw [orderedCross,ordered_partner_identity hn hs]
  simp only [partnerMean,orderedWeight_hit ht,degreeHit,oneDegree,triples,sum_product,
    markedSign,markedMod,mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem ordered_reciprocity {n t s i j d f' : ℕ} (hn : 0 < n) (ht : t ≤ n) (hs : s ≤ n)
    (h : i+j+(n-s+d+f') ≤ t) :
    orderedCross n t s i j d f' = orderedCross n s t d f' i j := by
  rw [ordered_fibers hn ht hs,ordered_fibers hn hs ht,sum_comm]
  refine sum_congr rfl fun p hp => sum_congr rfl fun r hr => ?_
  have a := markedMod_mem hp
  have b' := markedMod_mem hr
  rw [fiber_card a b' (by omega),fiber_card b' a (by omega),add_comm (n-s+d+f'),
    show IsCoprime (markedMod p) (markedMod r) ↔ IsCoprime (markedMod r) (markedMod p) from
      ⟨IsCoprime.symm,IsCoprime.symm⟩,mul_comm (markedSign r)]

end Twin
