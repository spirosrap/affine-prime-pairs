import Outside

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

theorem marked_zero {t i : ℕ} (hi : i < t) {H' : R} (hh : H' ∈ M t) :
    (∑ j ∈ range (t+1), orderedPart i j H') = 0 := by
  have h : M i ⊆ pool t := fun D hd =>
    mem_pool.mpr ⟨monic_of_mem hd,(deg_of_mem hd).trans_le hi.le⟩
  have nh : H' ∉ M i := fun a => hi.ne ((deg_of_mem a).symm.trans (deg_of_mem hh))
  have he := pairMu_pool hh h
  rw [if_neg nh] at he
  rw [← he,pairMu]
  simp only [orderedPart,pairMu,pool_sum]
  rw [sum_comm]

theorem orderedWeight_zero {t i : ℕ} (hi : i < t) (F : R) :
    (∑ j ∈ range (t+1), orderedWeight t i j F) = 0 := by
  unfold orderedWeight
  rw [sum_comm]
  exact sum_eq_zero fun _ hh => marked_zero hi (mem_filter.mp hh).1

theorem ordered_row (n s d f' : ℕ) {t i : ℕ} (hi : i < t) :
    (∑ j ∈ range (t+1), orderedCross n t s i j d f') = 0 := by
  simp only [orderedCross,average,← sum_div]
  rw [sum_comm]
  simp only [← sum_mul,orderedWeight_zero hi,zero_mul,sum_const_zero,zero_div]

theorem ordered_column (n t i j : ℕ) {s d : ℕ} (hd : d < s) :
    (∑ f' ∈ range (s+1), orderedCross n t s i j d f') = 0 := by
  simp only [orderedCross,average,← sum_div]
  rw [sum_comm]
  simp only [← mul_sum,orderedWeight_zero hd,mul_zero,sum_const_zero,zero_div]

theorem center_unit (j : ℕ) (E : R) : |unitCenter j E| ≤ 1 := by
  rw [unitCenter]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (g := fun _ => 1 / q j) ?_).trans_eq ?_)
  · intro D _
    have h := q_pos j
    split
    next =>
      rw [abs_div,abs_of_pos h]
      exact div_le_div_of_nonneg_right (mu_abs D) h.le
    next => rw [abs_zero]; positivity
  · rw [sum_const,nsmul_eq_mul,card_real,mul_one_div,div_self (q_pos j).ne']

end Twin
