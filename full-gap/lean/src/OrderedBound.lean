import OrderedSwitch

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

theorem long_center {i e l : ℕ} {E : R} (he : E ∈ M e) (hi : 0 < i)
    (hu : e ≤ 60*(i-l)) (hl : l ≤ i) :
    |unitCenter i E| ≤ 3 / 2^l := by
  have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 101/100) hu
  rw [pow_mul] at h
  have h' := h.trans (pow_le_pow_left₀ (by positivity)
    (by norm_num : (101/100:ℝ)^60 ≤ 2) (i-l))
  refine (center_point hi he).trans ((mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right h' (by positivity : 0 ≤ (2:ℝ)^i))
    (by norm_num : (0:ℝ) ≤ 3)).trans_eq ?_)
  rw [← mul_div_assoc,div_eq_div_iff (by positivity) (by positivity),mul_assoc,← pow_add,
    Nat.sub_add_cancel hl]

theorem degreeHit_bound {n a i j e l : ℕ} {A E : R} (ha : A ∈ M a) (he : E ∈ M e)
    (hcrt : a+i+j+e ≤ n) (hi : 0 < i) (hj : 0 < j)
    (h₁ : e ≤ 60*(i-l)) (h₂ : e ≤ 60*(j-l)) (h₃ : l ≤ i) (h₄ : l ≤ j) :
    |degreeHit n i j A E| ≤ (3/(2:ℝ)^l)^2 / q (a+e) := by
  rw [degreeHit_eq ha he hcrt]
  have hp := q_pos (a+e)
  split
  next =>
    rw [abs_div,abs_of_pos hp,abs_mul,pow_two]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (long_center he hi h₁ h₃) (long_center he hj h₂ h₄) (abs_nonneg _)
        (by positivity)) hp.le
  next => rw [abs_zero]; positivity

theorem ordered_partner {n t i j e l : ℕ} (ht : t ≤ n) {E : R} (he : E ∈ M e)
    (hcrt : i+j+e ≤ t) (hi : 0 < i) (hj : 0 < j)
    (h₁ : e ≤ 60*(i-l)) (h₂ : e ≤ 60*(j-l)) (h₃ : l ≤ i) (h₄ : l ≤ j) :
    |partnerMean n (orderedWeight t i j) E| ≤ (3/(2:ℝ)^l)^2 / q e := by
  rw [partnerMean,orderedWeight_hit ht]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun _ ha =>
    degreeHit_bound ha he (by omega : n-t+i+j+e ≤ n) hi hj h₁ h₂ h₃ h₄)).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,card_real,q_add]
  have hq := q_pos (n-t)
  have hq' := q_pos e
  field_simp

def orderedCross (n t s i j d f' : ℕ) :=
  average n fun F => orderedWeight t i j F * orderedWeight s d f' (F+1)

theorem orderedCross_bound {n t s i j d f' l : ℕ} (hn : 0 < n) (ht : t ≤ n) (hs : s ≤ n)
    (hcrt : i+j+(n-s+d+f') ≤ t) (hi : 0 < i) (hj : 0 < j)
    (h₁ : n-s+d+f' ≤ 60*(i-l)) (h₂ : n-s+d+f' ≤ 60*(j-l)) (h₃ : l ≤ i) (h₄ : l ≤ j) :
    |orderedCross n t s i j d f'| ≤ (3/(2:ℝ)^l)^2 := by
  let c := (3/(2:ℝ)^l)^2 / q (n-s+d+f')
  rw [orderedCross,ordered_partner_identity hn hs]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (g := fun _ => ∑ _ ∈ M d, ∑ _ ∈ M f', c) ?_).trans_eq ?_)
  · intro B' hb
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun D hd => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun G hg => ?_)
    rw [abs_mul,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (mul_le_one₀ (mu_abs _) (abs_nonneg _) (mu_abs _))).trans
        (ordered_partner ht (mul_mem (mul_mem hb hd) hg) hcrt hi hj h₁ h₂ h₃ h₄)
  · simp only [sum_const,nsmul_eq_mul,card_real]
    unfold c
    rw [q_add,q_add]
    have hq := q_pos (n-s)
    have hd := q_pos d
    have hf := q_pos f'
    field_simp

theorem interior_ordered {n t s i j d f' : ℕ} (hn : 100 ≤ n) (ht : t ∈ J n) (hs : s ∈ J n)
    (hi : splitAtDegree n t < i) (hj : splitAtDegree n t < j)
    (hcrt : i+j+(n-s+d+f') ≤ t) :
    |orderedCross n t s i j d f'| ≤ 9/(4:ℝ)^(n/50) := by
  have h := split_cut hn ht
  have h' := J_range (by omega) ht
  have h'' := J_range (by omega) hs
  refine (orderedCross_bound (n := n) (t := t) (s := s) (i := i) (j := j)
    (d := d) (f' := f') (l := n/50) (by omega) (by omega) (by omega) hcrt
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans_eq ?_
  rw [div_pow,← pow_mul,mul_comm (n/50) 2,pow_mul]
  norm_num

end Twin
