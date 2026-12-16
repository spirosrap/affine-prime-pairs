import MarkRow

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

theorem singleHit_bound {n a i j e l : ℕ} {A E : R} (ha : A ∈ M a) (he : E ∈ M e)
    (hcrt : a+i+j+e ≤ n) (hi : 0 < i)
    (h₁ : e ≤ 60*(i-l)) (h₃ : l ≤ i) :
    |degreeHit n i j A E| ≤ (3/(2:ℝ)^l) / q (a+e) := by
  rw [degreeHit_eq ha he hcrt]
  have hp := q_pos (a+e)
  split
  next =>
    rw [abs_div,abs_of_pos hp,abs_mul]
    exact div_le_div_of_nonneg_right
      ((mul_le_of_le_one_right (abs_nonneg _) (center_unit j E)).trans (long_center he hi h₁ h₃)) hp.le
  next => rw [abs_zero]; positivity

theorem single_partner {n t i j e l : ℕ} (ht : t ≤ n) {E : R} (he : E ∈ M e)
    (hcrt : i+j+e ≤ t) (hi : 0 < i)
    (h₁ : e ≤ 60*(i-l)) (h₃ : l ≤ i) :
    |partnerMean n (orderedWeight t i j) E| ≤ (3/(2:ℝ)^l) / q e := by
  rw [partnerMean,orderedWeight_hit ht]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun _ ha =>
    singleHit_bound ha he (by omega : n-t+i+j+e ≤ n) hi h₁ h₃)).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,card_real,q_add]
  have hq := q_pos (n-t)
  have hq' := q_pos e
  field_simp

theorem singleCross_bound {n t s i j d f' l : ℕ} (hn : 0 < n) (ht : t ≤ n) (hs : s ≤ n)
    (hcrt : i+j+(n-s+d+f') ≤ t) (hi : 0 < i)
    (h₁ : n-s+d+f' ≤ 60*(i-l)) (h₃ : l ≤ i) :
    |orderedCross n t s i j d f'| ≤ (3/(2:ℝ)^l) := by
  let c := (3/(2:ℝ)^l) / q (n-s+d+f')
  rw [orderedCross,ordered_partner_identity hn hs]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (g := fun _ => ∑ _ ∈ M d, ∑ _ ∈ M f', c) ?_).trans_eq ?_)
  · intro B' hb
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun D hd => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun G hg => ?_)
    rw [abs_mul,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (mul_le_one₀ (mu_abs _) (abs_nonneg _) (mu_abs _))).trans
        (single_partner ht (mul_mem (mul_mem hb hd) hg) hcrt hi h₁ h₃)
  · simp only [sum_const,nsmul_eq_mul,card_real]
    unfold c
    rw [q_add,q_add]
    have hq := q_pos (n-s)
    have hd := q_pos d
    have hf := q_pos f'
    field_simp

theorem single_ordered {n t s i j d f' : ℕ} (hn : 100 ≤ n) (ht : t ∈ J n) (hs : s ∈ J n)
    (hi : splitAtDegree n t < i)
    (hcrt : i+j+(n-s+d+f') ≤ t) :
    |orderedCross n t s i j d f'| ≤ 3/(2:ℝ)^(n/50) := by
  have h := split_cut hn ht
  have h' := J_range (by omega) ht
  have h'' := J_range (by omega) hs
  exact singleCross_bound (n := n) (t := t) (s := s) (i := i) (j := j)
    (d := d) (f' := f') (l := n/50) (by omega) (by omega) (by omega) hcrt
    (by omega) (by omega) (by omega)

end Twin
