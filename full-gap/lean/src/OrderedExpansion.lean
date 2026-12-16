import OrderedBound

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

def longDegrees (n t : ℕ) := (range (t+1)).filter fun i => splitAtDegree n t < i
def longPairs (n t : ℕ) := longDegrees n t ×ˢ longDegrees n t
def marks (n t s : ℕ) := longPairs n t ×ˢ longPairs n s

theorem long_union (n t : ℕ) :
    pool t \ pool (splitAtDegree n t) = (longDegrees n t).biUnion M := by
  ext D
  rw [mem_sdiff,mem_pool,mem_pool,mem_biUnion]
  constructor
  · rintro ⟨⟨m,d⟩,h⟩
    have he : splitAtDegree n t < D.natDegree := lt_of_not_ge fun a => h ⟨m,a⟩
    exact ⟨_,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le d),he⟩,mem_M.mpr ⟨m,rfl⟩⟩
  · rintro ⟨i,hi,hd⟩
    obtain ⟨a,b'⟩ := mem_filter.mp hi
    rw [mem_range] at a
    rw [deg_of_mem hd]
    exact ⟨⟨monic_of_mem hd,by omega⟩,fun e => (not_le.mpr b') e.2⟩

theorem long_sum (n t : ℕ) (g : R → ℝ) :
    (∑ D ∈ pool t \ pool (splitAtDegree n t), g D) =
      ∑ i ∈ longDegrees n t, ∑ D ∈ M i, g D := by
  rw [long_union]
  apply sum_biUnion
  intro i _ j _ h
  exact disjoint_left.mpr fun _ a b' => h ((deg_of_mem a).symm.trans (deg_of_mem b'))

theorem balancedPart_expansion (n t : ℕ) (H' : R) :
    balancedPart t (splitAtDegree n t) H' =
      ∑ p ∈ longPairs n t, orderedPart p.1 p.2 H' := by
  rw [balancedPart,pairMu,long_sum,longPairs,sum_product]
  refine sum_congr rfl fun i _ => ?_
  simp only [long_sum,orderedPart,pairMu]
  rw [sum_comm]

theorem balancedW_expansion (n t : ℕ) (F : R) :
    balancedW n t F = ∑ p ∈ longPairs n t, orderedWeight t p.1 p.2 F := by
  simp only [balancedW,balancedWeight,balancedPart_expansion,orderedWeight]
  rw [sum_comm]

def four (n t s : ℕ) (x : (ℕ × ℕ) × (ℕ × ℕ)) :=
  orderedCross n t s x.1.1 x.1.2 x.2.1 x.2.2

theorem long_expansion (n t s : ℕ) :
    average n (fun F => balancedW n t F * balancedW n s (F+1)) =
      ∑ x ∈ marks n t s, four n t s x := by
  have h (F : R) : balancedW n t F * balancedW n s (F+1) =
      ∑ x ∈ marks n t s, orderedWeight t x.1.1 x.1.2 F * orderedWeight s x.2.1 x.2.2 (F+1) := by
    rw [balancedW_expansion,balancedW_expansion,marks,sum_product,sum_mul_sum]
  simp only [average,h,four,orderedCross,← sum_div]
  rw [sum_comm]

def inside (n t s : ℕ) (x : (ℕ × ℕ) × (ℕ × ℕ)) : Prop :=
  x.1.1+x.1.2+(n-s+x.2.1+x.2.2) ≤ t

def crtMarks (n t s : ℕ) := (marks n t s).filter (inside n t s)

def withinBlock (n t s : ℕ) := ∑ x ∈ crtMarks n t s, four n t s x

def restBlock (n t s : ℕ) :=
  (average n fun F => shortW n t F * balancedW n s (F+1) +
    balancedW n t F * shortW n s (F+1)) +
  ∑ x ∈ marks n t s with ¬ inside n t s x, four n t s x

theorem mixed_refined (n t s : ℕ) :
    mixedBlock n t s = withinBlock n t s + restBlock n t s := by
  have h : mixedBlock n t s =
      (average n fun F => shortW n t F * balancedW n s (F+1) +
        balancedW n t F * shortW n s (F+1)) +
      average n (fun F => balancedW n t F * balancedW n s (F+1)) := by
    rw [mixedBlock,average,average,average,sum_add_distrib,add_div]
  rw [h,long_expansion,withinBlock,crtMarks,restBlock,
    ← sum_filter_add_sum_filter_not (marks n t s) (inside n t s) (four n t s)]
  ring

end Twin
