import Strip

noncomputable section
namespace Twin
open Finset
open scoped Classical

def conv (u v : ℕ → ℝ) (n : ℕ) := ∑ j ∈ range (n+1), u j * v (n-j)
def delta0 (n : ℕ) : ℝ := if n = 0 then 1 else 0
def Dseq (u : ℕ → ℝ) (n : ℕ) := n * u n

theorem conv_comm (u v : ℕ → ℝ) : conv u v = conv v u := by
  funext n
  unfold conv
  rw [← sum_range_reflect (fun i => u i * v (n-i))]
  refine sum_congr rfl fun j hj => ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [Nat.add_sub_cancel,Nat.sub_sub_self h,mul_comm]

theorem conv_assoc (u v w : ℕ → ℝ) : conv (conv u v) w = conv u (conv v w) := by
  funext n
  unfold conv
  simp only [sum_mul,mul_sum]
  let a := fun i j => u i * v j * w (n-(i+j))
  calc
    _ = ∑ m ∈ range (n+1), ∑ i ∈ range (m+1), a i (m-i) := by
      refine sum_congr rfl fun m _ => sum_congr rfl fun i hi => ?_
      unfold a
      rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
    _ = _ := by
      rw [sum_range_diag_flip]
      refine sum_congr rfl fun i hi => ?_
      rw [show n+1-i = n-i+1 by have := mem_range.mp hi; omega]
      refine sum_congr rfl fun j _ => ?_
      unfold a
      rw [Nat.sub_sub,mul_assoc]

theorem conv_unit (u : ℕ → ℝ) : conv delta0 u = u := by
  funext n
  simp [conv,delta0,ite_mul]

theorem conv_linear (u v w : ℕ → ℝ) : conv (u+v) w = conv u w + conv v w := by
  funext n
  simp only [conv,Pi.add_apply,add_mul,sum_add_distrib]

theorem conv_minus (u v : ℕ → ℝ) : conv (-u) v = -conv u v := by
  funext n
  simp [conv,sum_neg_distrib]

theorem conv_zero (u : ℕ → ℝ) : conv 0 u = 0 := by
  funext n
  simp [conv]

theorem D_conv (u v : ℕ → ℝ) :
    Dseq (conv u v) = conv (Dseq u) v + conv u (Dseq v) := by
  funext n
  simp only [Dseq,conv,Pi.add_apply,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hi))]
  ring

theorem D_unit : Dseq delta0 = 0 := by
  funext n
  by_cases h : n = 0 <;> simp [h,Dseq,delta0]

theorem D_inverse {u v ℓ : ℕ → ℝ} (h : conv u v = delta0) (hl : conv u (Dseq v) = ℓ) :
    Dseq u = -conv ℓ u := by
  have he := D_conv u v
  rw [h,D_unit,hl] at he
  have he' := congrArg (fun x => conv x u) he
  dsimp only at he'
  rw [conv_zero,conv_linear,conv_assoc,conv_comm v u,h,conv_comm (Dseq u),conv_unit] at he'
  exact eq_neg_of_add_eq_zero_left he'.symm

end Twin
