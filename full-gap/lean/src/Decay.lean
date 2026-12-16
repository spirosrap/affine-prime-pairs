import Cumulative

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

theorem half_sum (n : ℕ) : ∑ i ∈ range n, (1/2:ℝ)^(i+1) ≤ 1 := by
  have h : (∑ i ∈ range n, (1/2:ℝ)^(i+1)) = 1-(1/2:ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [sum_range_succ,ih,pow_succ]; ring
  rw [h]
  exact sub_le_self _ (by positivity)

theorem head_sum (n z : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    (∑ i ∈ range n, ((if i < z then c else 0) + (1/2:ℝ)^(i+1))) ≤ z*c+1 := by
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ hc) (half_sum n)
  exact_mod_cast (card_le_card (show (range n).filter (fun i => i < z) ⊆ range z from
    fun _ h => mem_range.mpr (mem_filter.mp h).2)).trans_eq (card_range z)

theorem V_sums {z : ℕ} (hz : 0 < z) (n : ℕ) :
    (∑ i ∈ range n, Vmean z (i+1)) ≤ 2*z ∧
    (∑ i ∈ range n, ((↑(i+1)):ℝ)*Vmean z (i+1)) ≤ 2*(z:ℝ)^2 := by
  have he (i : ℕ) :
      Vmean z (i+1) ≤ (if i < z then 1 else 0) + (1/2:ℝ)^(i+1) ∧
      (↑(i+1):ℝ)*Vmean z (i+1) ≤ (if i < z then (z:ℝ) else 0) + (1/2:ℝ)^(i+1) := by
    have h := V_bounds z (i+1)
    by_cases hi : i < z
    · rw [if_pos hi,if_pos hi]
      have h' : (↑(i+1):ℝ) ≤ z := by exact_mod_cast hi
      have hq : 0 ≤ (1/2:ℝ)^(i+1) := by positivity
      exact ⟨h.2.trans (le_add_of_nonneg_right hq),
        (mul_le_of_le_one_right (by positivity) h.2).trans
          (h'.trans (le_add_of_nonneg_right hq))⟩
    · rw [if_neg hi,if_neg hi,zero_add]
      have h' := V_decay hz (show z ≤ i+1 by omega)
      have hx : (1:ℝ) ≤ ↑(i+1) := by exact_mod_cast (show 1 ≤ i+1 by omega)
      have hb : (↑(i+1):ℝ)*Vmean z (i+1) ≤ (1/2:ℝ)^(i+1) :=
        (mul_le_mul_of_nonneg_right (by nlinarith : (↑(i+1):ℝ) ≤ (↑(i+1):ℝ)^2) h.1).trans h'
      exact ⟨(le_mul_of_one_le_left h.1 hx).trans hb,hb⟩
  have h : (1:ℝ) ≤ z := by exact_mod_cast hz
  constructor
  · exact (sum_le_sum fun i _ => (he i).1).trans ((head_sum n z 1 zero_le_one).trans
      (by linarith))
  · exact (sum_le_sum fun i _ => (he i).2).trans ((head_sum n z z (by positivity)).trans
      (by nlinarith))

theorem cumulative_first {z : ℕ} (hz : 0 < z) (n : ℕ) :
    (n:ℝ) * cumulative z n ≤ 2*z := by
  rw [cumulative_step]
  exact (sum_le_sum fun i _ => mul_le_of_le_one_right (V_bounds z (i+1)).1
    (cumulative_bounds z (n-(i+1))).2).trans (V_sums hz n).1

theorem cumulative_second {z : ℕ} (hz : 0 < z) (n : ℕ) :
    (n:ℝ)^2 * cumulative z n ≤ 6*(z:ℝ)^2 := by
  rw [pow_two,mul_assoc,cumulative_step,mul_sum]
  calc
    _ ≤ ∑ i ∈ range n, ((↑(i+1):ℝ)*Vmean z (i+1) + Vmean z (i+1)*(2*z)) := by
      refine sum_le_sum fun i hi => ?_
      have hx := (V_bounds z (i+1)).1
      have h := mul_le_mul_of_nonneg_left (cumulative_first hz (n-(i+1))) hx
      rw [Nat.cast_sub (show i+1 ≤ n from mem_range.mp hi)] at h
      have h' := mul_le_mul_of_nonneg_left (cumulative_bounds z (n-(i+1))).2
        (show 0 ≤ (↑(i+1):ℝ)*Vmean z (i+1) by positivity)
      linarith
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_mul]
      have h := V_sums hz n
      linarith [mul_le_mul_of_nonneg_right h.1 (by positivity : 0 ≤ 2*(z:ℝ))]

theorem main_signed_sum {n z : ℕ} (hz : 0 < z) (hn : z ≤ n) :
    (n:ℝ)*Umean z n + cumulative z (n-z) =
      ∑ i ∈ range (n+1), if z ≤ i then (1-Lmean z i)*Umean z (n-i) else 0 := by
  have h : cumulative z (n-z) =
      ∑ i ∈ range (n+1), if z ≤ i then Umean z (n-i) else 0 := by
    rw [cumulative_sum,← sum_filter]
    apply sum_bij (fun i _ => n-i)
    · intro i hi
      rw [mem_range] at hi
      rw [mem_filter,mem_range]
      omega
    · intro i hi j hj e
      rw [mem_range] at hi hj
      omega
    · intro i hi
      rw [mem_filter,mem_range] at hi
      exact ⟨n-i,mem_range.mpr (by omega),by omega⟩
    · intro i hi
      rw [mem_range] at hi
      rw [Nat.sub_sub_self (by omega)]
  change Dseq (Umean z) n + _ = _
  rw [signed_recurrence,Pi.neg_apply,conv,h,← sum_neg_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases e : z ≤ i
  · rw [if_pos e,if_pos e]
    ring
  · simp [e,Lambda_support (lt_of_not_ge e)]

theorem signed_error {n z : ℕ} (hz : 0 < z) (hn : z ≤ n) :
    |(n:ℝ)*Umean z n + cumulative z (n-z)| ≤ 1/(z:ℝ)^2 := by
  rw [main_signed_sum hz hn,le_div_iff₀ (by positivity),mul_comm]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (sq_nonneg _)).trans ?_
  rw [sum_range_succ',if_neg (by omega : ¬z ≤ 0),abs_zero,add_zero,mul_sum]
  refine le_trans ?_ (half_sum n)
  apply sum_le_sum
  intro j _
  generalize j+1 = i
  split
  next h =>
    have hv := V_decay hz h
    have hi := hz.trans_le h
    have he : 1-Lmean z i = Vmean z i := by
      simp [Vmean,positiveSeq,hi.ne',sub_eq_add_neg]
    rw [he,abs_mul,abs_of_nonneg (V_bounds _ _).1]
    have hm := mul_le_of_le_one_right (V_bounds z i).1 (U_abs z (n-i))
    have hi' : (z:ℝ) ≤ i := by exact_mod_cast h
    exact (mul_le_mul (pow_le_pow_left₀ (by positivity) hi' 2) hm
      (mul_nonneg (V_bounds _ _).1 (abs_nonneg _)) (sq_nonneg _)).trans hv
  next => rw [abs_zero,mul_zero]; positivity

end Twin
