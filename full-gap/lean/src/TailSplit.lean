import TailRow

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

def rowPast (rev : Bool) (n t s : ℕ) (r : ℕ × ℕ) (i : ℕ) :=
  ∑ j ∈ longDegrees n t, past rev n t s i j r.1 r.2

def rowFit (n t s : ℕ) (r : ℕ × ℕ) (i : ℕ) : Prop :=
  i + splitAtDegree n t + (n-s+r.1+r.2) ≤ t

def tailPart (rev : Bool) (n t s : ℕ) (P : Finset (ℕ × ℕ)) :=
  ∑ r ∈ P, ∑ i ∈ longDegrees n t with rowFit n t s r i, rowPast rev n t s r i

def farPart (rev : Bool) (n t s : ℕ) (P : Finset (ℕ × ℕ)) :=
  ∑ r ∈ P, ∑ i ∈ longDegrees n t with ¬rowFit n t s r i, rowPast rev n t s r i

def tailBlock (n t s : ℕ) :=
  -tailPart true n s t (shortPairs n t) - tailPart false n t s (shortPairs n s) +
    tailPart false n t s (longPairs n s)

def farBlock (n t s : ℕ) :=
  -farPart true n s t (shortPairs n t) - farPart false n t s (shortPairs n s) +
    farPart false n t s (longPairs n s)

def tailTotal (n : ℕ) := form (J n) (w n) (tailBlock n)
def farTotal (n : ℕ) := form (J n) (w n) (farBlock n)

theorem past_left (n t s : ℕ) (P : Finset (ℕ × ℕ)) :
    (∑ x ∈ longPairs n t ×ˢ P, overflow n t s x) =
      tailPart false n t s P + farPart false n t s P := by
  rw [sum_product,sum_comm,tailPart,farPart,← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [longPairs,sum_product,sum_filter_add_sum_filter_not]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i+j+(n-s+r.1+r.2) ≤ t <;> simp [overflow,inside,h,past,oriented,four]

theorem past_right {n t s : ℕ} (ht : t ≤ n) (hs : s ≤ n) (P : Finset (ℕ × ℕ)) :
    (∑ x ∈ P ×ˢ longPairs n s, overflow n t s x) =
      tailPart true n s t P + farPart true n s t P := by
  rw [sum_product,tailPart,farPart,← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [longPairs,sum_product,sum_filter_add_sum_filter_not]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have h : inside n t s (r,i,j) ↔ i+j+(n-t+r.1+r.2) ≤ s := by
    simp only [inside]
    omega
  rw [overflow,h]
  by_cases a : i+j+(n-t+r.1+r.2) ≤ s <;> simp [a,past,oriented,four]

theorem outside_split {n t s : ℕ} (ht : t ≤ n) (hs : s ≤ n) :
    outsideBlock n t s = tailBlock n t s + farBlock n t s := by
  rw [outsideBlock,mixSum,shortLong,longShort,marks,past_right ht hs,past_left,past_left,
    tailBlock,farBlock]
  ring

theorem outside_split_total (n : ℕ) :
    outsideTotal n = tailTotal n + farTotal n := by
  rw [outsideTotal,tailTotal,farTotal,form,form,form,← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun s hs => ?_
  have h (i : ℕ) (hi : i ∈ J n) := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)
  rw [outside_split (h _ ht) (h _ hs),mul_add]

end Twin
