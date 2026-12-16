import OrderedReciprocity

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

abbrev DegreePairs := (ℕ × ℕ) × (ℕ × ℕ)
def shortPairs (n t : ℕ) :=
  range (splitAtDegree n t + 1) ×ˢ range (splitAtDegree n t + 1)

def shortLong (n t s : ℕ) := shortPairs n t ×ˢ longPairs n s
def longShort (n t s : ℕ) := longPairs n t ×ˢ shortPairs n s

def mixSum (n t s : ℕ) (g : DegreePairs → ℝ) :=
  -(∑ x ∈ shortLong n t s, g x) - (∑ x ∈ longShort n t s, g x) +
    ∑ x ∈ marks n t s, g x

def kept (n t s : ℕ) (x : DegreePairs) := if inside n t s x then four n t s x else 0
def overflow (n t s : ℕ) (x : DegreePairs) := if inside n t s x then 0 else four n t s x

def coveredBlock (n t s : ℕ) := mixSum n t s (kept n t s)
def outsideBlock (n t s : ℕ) := mixSum n t s (overflow n t s)
def coveredTotal (n : ℕ) := form (J n) (w n) (coveredBlock n)
def outsideTotal (n : ℕ) := form (J n) (w n) (outsideBlock n)

theorem shortPairs_expansion (n t : ℕ) (F : R) :
    shortW n t F = -(∑ p ∈ shortPairs n t, orderedWeight t p.1 p.2 F) := by
  have h (H' : R) : shortPart (splitAtDegree n t) H' =
      -(∑ p ∈ shortPairs n t, orderedPart p.1 p.2 H') := by
    rw [shortPart,pairMu,pool_sum,shortPairs,sum_product]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp only [pool_sum,orderedPart,pairMu]
    rw [sum_comm]
  simp only [shortW,shortWeight,h,orderedWeight,sum_neg_distrib]
  rw [sum_comm]

theorem pairs_cross (n t s : ℕ) (P Q : Finset (ℕ × ℕ)) :
    (∑ x ∈ P ×ˢ Q, four n t s x) =
    average n fun F => (∑ p ∈ P, orderedWeight t p.1 p.2 F) *
      (∑ r ∈ Q, orderedWeight s r.1 r.2 (F+1)) := by
  simp only [four,orderedCross,average,← sum_div]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_product,sum_mul_sum]

theorem mixSum_expansion (n t s : ℕ) :
    mixedBlock n t s = mixSum n t s (four n t s) := by
  rw [mixSum,shortLong,longShort,marks,pairs_cross,pairs_cross,pairs_cross]
  simp only [mixedBlock,average,shortPairs_expansion,balancedW_expansion,neg_mul,mul_neg,
    sum_add_distrib,sum_neg_distrib,add_div,neg_div,sub_eq_add_neg]

theorem mixed_split (n t s : ℕ) :
    mixedBlock n t s = coveredBlock n t s + outsideBlock n t s := by
  have h : four n t s = fun x => kept n t s x + overflow n t s x := by
    funext x
    unfold kept overflow
    split <;> simp
  rw [mixSum_expansion,h,coveredBlock,outsideBlock]
  simp only [mixSum,sum_add_distrib]
  ring

theorem mixed_split_total (n : ℕ) :
    mixedTotal n = coveredTotal n + outsideTotal n := by
  rw [mixedTotal,coveredTotal,outsideTotal,form,form,form,← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [mixed_split,mul_add]

end Twin
