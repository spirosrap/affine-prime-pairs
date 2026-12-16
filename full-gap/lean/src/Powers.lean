import Constant
import Inversion

noncomputable section
namespace Twin
open Finset Polynomial Filter Topology
open scoped Classical

def powers (n : ℕ) : Finset R :=
  (range (n/2+1)).biUnion fun d => (M d).image (fun P => P^(n/d))
def exceptional (n : ℕ) : Finset R :=
  powers n ∪ (powers n).image (fun G => G-1)

theorem powers_mem {n : ℕ} {F : R} (hf : F ∈ M n)
    (hnp : ¬Irreducible F) (h : Λ F ≠ 0) : F ∈ powers n := by
  obtain ⟨P,e,hp,hd,he,rfl⟩ := composite_power hf hnp h
  exact mem_biUnion.mpr ⟨P.natDegree,mem_range.mpr (by omega),
    mem_image.mpr ⟨P,hp,by rw [he]⟩⟩

theorem geom_card (d : ℕ) : (∑ i ∈ range (d+1), (729:ℕ)^i) ≤ 2*729^d := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [sum_range_succ, pow_succ]
    omega

theorem powers_card (n : ℕ) : (powers n).card ≤ 2*27^n := by
  unfold powers
  refine card_biUnion_le.trans ((sum_le_sum (g := fun d => (729:ℕ)^d) ?_).trans
    ((geom_card _).trans ?_))
  · intro d _
    exact card_image_le.trans_eq (card_M d)
  · rw [show (729:ℕ) = 27^2 by decide, ← pow_mul]
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (by omega))

theorem exceptional_card (n : ℕ) : (exceptional n).card ≤ 4*27^n := by
  refine (card_union_le _ _).trans ?_
  have h : ((powers n).image (fun G => G-1)).card ≤ 2*27^n :=
    card_image_le.trans (powers_card n)
  have := powers_card n
  omega

def corr (n : ℕ) : ℝ := average n fun F => Λ F * Λ (F+1)
def pointErr (n : ℕ) (F : R) : ℝ :=
  Λ F * Λ (F+1) - (if Irreducible F ∧ Irreducible (F+1) then (n:ℝ)^2 else 0)

theorem point_bound {n : ℕ} (hn : 0 < n) {F : R} (hf : F ∈ M n) :
    0 ≤ pointErr n F ∧ pointErr n F ≤ (if F ∈ exceptional n then (n:ℝ)^2 else 0) := by
  have hg := shift hn hf
  have hf' := lambda_bounds hf
  have hg' := lambda_bounds hg
  unfold pointErr
  split
  next h =>
    rw [lambda_prime (monic_of_mem hf) h.1, lambda_prime (monic_of_mem hg) h.2,
      deg_of_mem hf, deg_of_mem hg, pow_two, sub_self]
    split <;> simp [mul_self_nonneg]
  next h =>
    rw [sub_zero]
    refine ⟨mul_nonneg hf'.1 hg'.1,?_⟩
    split
    next => rw [pow_two]; exact mul_le_mul hf'.2 hg'.2 hg'.1 (by positivity)
    next hnot =>
      suffices Λ F * Λ (F+1) = 0 from this.le
      by_contra hne
      have h₁ := left_ne_zero_of_mul hne
      have h₂ := right_ne_zero_of_mul hne
      by_cases i : Irreducible F
      · have j : ¬Irreducible (F+1) := fun g => h ⟨i,g⟩
        exact hnot (mem_union_right _ (mem_image.mpr ⟨_,powers_mem hg j h₂,add_sub_cancel_right _ _⟩))
      · exact hnot (mem_union_left _ (powers_mem hf i h₁))

theorem error_eq (n : ℕ) : corr n - normalized n = (∑ F ∈ M n, pointErr n F) / q n := by
  unfold corr average normalized pointErr
  rw [sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,← sub_div]
  unfold N pairs
  rw [mul_comm ((n:ℝ)^2)]

theorem power_error {n : ℕ} (hn : 0 < n) :
    0 ≤ corr n - normalized n ∧ corr n - normalized n ≤ 4*((n:ℝ)^2 / 27^n) := by
  rw [error_eq]
  refine ⟨div_nonneg (sum_nonneg (fun _ h => (point_bound hn h).1)) (q_pos n).le,?_⟩
  have hb := sum_le_sum (s := M n) (fun _ h => (point_bound hn h).2)
  rw [← sum_filter,sum_const,nsmul_eq_mul] at hb
  have hc : ((M n).filter (fun F => F ∈ exceptional n)).card ≤ 4*27^n :=
    (card_le_card (fun _ h => (mem_filter.mp h).2)).trans (exceptional_card n)
  have hc' : (((M n).filter fun F => F ∈ exceptional n).card : ℝ) ≤ 4*(27:ℝ)^n :=
    by exact_mod_cast hc
  refine (div_le_div_of_nonneg_right (hb.trans (mul_le_mul_of_nonneg_right hc'
    (sq_nonneg _))) (q_pos n).le).trans ?_
  rw [q,show (729:ℝ) = 27^2 by norm_num, ← pow_mul, mul_comm 2 n, pow_mul]
  exact le_of_eq (by field_simp)

theorem power_limit : Tendsto (fun n => corr n - normalized n) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 2
    (by norm_num : (1:ℝ) < 27)).const_mul 4
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    ((eventually_gt_atTop 0).mono fun _ hn => (power_error hn).1)
    ((eventually_gt_atTop 0).mono fun _ hn => (power_error hn).2)

theorem full_iff_corr : Full ↔ Tendsto corr atTop (𝓝 S) := by
  constructor
  · intro h
    simpa using power_limit.add (show Tendsto normalized atTop (𝓝 S) from h)
  · intro h
    simpa [Full] using h.sub power_limit

end Twin
