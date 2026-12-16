import Residues

noncomputable section
namespace Edge
open Twin Polynomial Finset
open scoped Classical

theorem V_total (D r : R) {n : ℕ} (hn : 0 < n) :
    ∑ j ∈ range (n+1), V D r n j = 0 := by
  unfold V
  rw [sum_comm]
  refine sum_eq_zero fun F hf => ?_
  by_cases h : D ∣ r*F-1 <;> simp [h,row_zero hn hf]

theorem V_low {D r : R} {n d j : ℕ} (hd : D ∈ M d) (hr : IsCoprime D r) (hl : j+d ≤ n) :
    V D r n j = ∑ E ∈ M j, μ E * (if IsCoprime D E then q (n-j-d) else 0) := by
  rw [V_expand D r (by omega : j ≤ n)]
  refine sum_congr rfl fun E _ => ?_
  have e : IsCoprime D (r*E) ↔ IsCoprime D E :=
    ⟨IsCoprime.of_mul_right_right,hr.mul_right⟩
  rw [← e, ← class_count hd (show d ≤ n-j by omega), mul_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [show r*(A*E) = r*E*A by ring]
  simp only [mul_ite,mul_one,mul_zero]

theorem V_top (D r : R) (n : ℕ) : V D r n n = U D r n := by
  refine sum_congr rfl fun F hf => ?_
  rw [terminal hf]

def lines (D : R) := (M 1).filter (IsCoprime D)

theorem V_next (D r : R) (n : ℕ) :
    V D r (n+1) n = ∑ P ∈ lines D, U D (r*P) n := by
  rw [V_expand D r (Nat.le_succ n),show n.succ - n = 1 by omega,sum_comm]
  symm
  refine (sum_subset (filter_subset _ _) ?_).trans ?_
  · intro P hp hx
    have h : ¬ IsCoprime D P := fun e => hx (mem_filter.mpr ⟨hp,e⟩)
    refine sum_eq_zero fun E _ => if_neg ?_
    intro e
    exact h (unit_of_inv e).of_mul_right_right
  · refine sum_congr rfl fun P _ => sum_congr rfl fun E _ => ?_
    rw [mul_assoc]

def diff (D r t : R) (n : ℕ) := U D r n - U D t n

theorem recurrence {D r t : R} (hd : D ∈ M 2) (hr : IsCoprime D r)
    (ht : IsCoprime D t) (m : ℕ) :
    diff D r t (m+2) = -∑ P ∈ lines D, diff D (r*P) (t*P) (m+1) := by
  have e := congrArg₂ (· - ·) (V_total D r (show 0 < m+2 by omega)) (V_total D t (by omega : 0 < m+2))
  have h : ∑ j ∈ range (m+1), V D r (m+2) j = ∑ j ∈ range (m+1), V D t (m+2) j := by
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    rw [V_low hd hr (by omega : j+2 ≤ m+2),V_low hd ht (by omega : j+2 ≤ m+2)]
  rw [sum_range_succ,sum_range_succ,sum_range_succ (V D t (m+2)),
    sum_range_succ (V D t (m+2)),h,V_top,V_top,V_next,V_next] at e
  unfold diff
  rw [sum_sub_distrib]
  linarith

def pairs (D : R) := lines D ×ˢ lines D
def walk (r : R) (p : R × R) := r*(p.1*p.2)

theorem walk_unit {D r : R} {p : R × R} (hr : IsCoprime D r) (hp : p ∈ pairs D) :
    IsCoprime D (walk r p) := by
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  exact hr.mul_right (((mem_filter.mp ha).2).mul_right (mem_filter.mp hb).2)

theorem two_step {D r t : R} (hd : D ∈ M 2) (hr : IsCoprime D r)
    (ht : IsCoprime D t) (m : ℕ) :
    diff D r t (m+3) = (∑ p ∈ pairs D, U D (walk r p) (m+1)) -
      (∑ p ∈ pairs D, U D (walk t p) (m+1)) := by
  rw [recurrence hd hr ht (m+1),← sum_sub_distrib,pairs,sum_product,← neg_inj,neg_neg,
    ← sum_neg_distrib]
  refine sum_congr rfl fun P hp => ?_
  have h := (mem_filter.mp hp).2
  rw [recurrence hd (hr.mul_right h) (ht.mul_right h)]
  simp only [diff,walk,mul_assoc]

end Edge
