import SignedMean

noncomputable section
namespace Twin
open Finset
open scoped Classical

def ones (_ : ℕ) := (1:ℝ)
def positiveSeq (i : ℕ) : ℝ := if i = 0 then 0 else 1
def Vmean (z : ℕ) := positiveSeq + (-Lmean z)
def cumulative (z : ℕ) := conv ones (Umean z)

theorem D_ones : Dseq ones = conv positiveSeq ones := by
  funext n
  rw [conv,sum_range_succ']
  simp [positiveSeq,ones,Dseq]

theorem cumulative_sum (z n : ℕ) :
    cumulative z n = ∑ j ∈ range (n+1), Umean z j := by
  rw [cumulative,conv_comm,conv]
  simp [ones]

theorem cumulative_zero (z : ℕ) : cumulative z 0 = 1 := by
  simp [cumulative_sum,U_zero]

theorem cumulative_recurrence (z : ℕ) :
    Dseq (cumulative z) = conv (Vmean z) (cumulative z) := by
  rw [cumulative,D_conv,D_ones,signed_recurrence,Vmean,conv_linear,
    conv_assoc,conv_minus,conv_comm ones (-conv (Lmean z) (Umean z)),
    conv_minus,conv_assoc,conv_comm (Umean z) ones]

theorem V_bounds (z i : ℕ) : 0 ≤ Vmean z i ∧ Vmean z i ≤ 1 := by
  by_cases h : i = 0
  · simp [h,Vmean,L_zero,positiveSeq]
  have hb := L_bounds (Nat.pos_of_ne_zero h) z
  simp only [Vmean,Pi.add_apply,Pi.neg_apply,positiveSeq,if_neg h]
  constructor <;> linarith

theorem cumulative_step (z n : ℕ) :
    (n:ℝ) * cumulative z n =
      ∑ i ∈ range n, Vmean z (i+1) * cumulative z (n-(i+1)) := by
  change Dseq (cumulative z) n = _
  rw [cumulative_recurrence,conv,sum_range_succ']
  simp [Vmean,positiveSeq,L_zero]

theorem cumulative_bounds (z n : ℕ) : 0 ≤ cumulative z n ∧ cumulative z n ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 0
    · simp [h,cumulative_zero]
    have hp : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero h
    have hb (i : ℕ) (_hi : i ∈ range n) :
        0 ≤ Vmean z (i+1) * cumulative z (n-(i+1)) ∧
          Vmean z (i+1) * cumulative z (n-(i+1)) ≤ 1 := by
      have e := ih (n-(i+1)) (by omega)
      exact ⟨mul_nonneg (V_bounds _ _).1 e.1,mul_le_one₀ (V_bounds _ _).2 e.1 e.2⟩
    constructor
    · apply le_of_mul_le_mul_left _ hp
      rw [mul_zero,cumulative_step]
      exact sum_nonneg fun i hi => (hb i hi).1
    · apply le_of_mul_le_mul_left _ hp
      rw [cumulative_step,mul_one]
      exact (sum_le_sum fun i hi => (hb i hi).2).trans_eq (by simp)

theorem U_abs (z n : ℕ) : |Umean z n| ≤ 1 := by
  cases n with
  | zero => simp [U_zero]
  | succ n =>
    have he : Umean z (n+1) = cumulative z (n+1) - cumulative z n := by
      rw [cumulative_sum,cumulative_sum,sum_range_succ,add_sub_cancel_left]
    rw [he,abs_le]
    have h := cumulative_bounds z n
    have h' := cumulative_bounds z (n+1)
    constructor <;> linarith

theorem exp_slack {d : ℕ} (h : 0 < d) :
    2*(d:ℝ)^3 ≤ (27/2:ℝ)^d := by
  induction d, h using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    have hp : (1:ℝ) ≤ d := by exact_mod_cast hd
    have he := pow_le_pow_left₀ (by positivity : 0 ≤ (d:ℝ)+1)
      (show (d:ℝ)+1 ≤ 2*d by linarith) 3
    rw [pow_succ (27/2:ℝ),Nat.cast_add,Nat.cast_one]
    linarith [show 0 ≤ (d:ℝ)^3 by positivity]

theorem V_decay {d z : ℕ} (hz : 0 < z) (h : z ≤ d) :
    (d:ℝ)^2 * Vmean z d ≤ (1/2:ℝ)^d := by
  have hd := hz.trans_le h
  have he : Vmean z d = 1-Lmean z d := by
    simp [Vmean,positiveSeq,hd.ne',sub_eq_add_neg]
  rw [he]
  refine (mul_le_mul_of_nonneg_left (L_loss hz h) (sq_nonneg _)).trans ?_
  have hs := exp_slack hd
  rw [div_pow] at hs ⊢
  rw [one_pow]
  rw [le_div_iff₀ (by positivity)] at hs
  field_simp
  linarith

end Twin
