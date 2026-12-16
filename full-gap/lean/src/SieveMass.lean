import PrimeCount

noncomputable section
namespace Twin
open Finset Polynomial
open scoped Classical

def width (two : Bool) : ℝ := if two then 2 else 1
def prob (two : Bool) (P : R) := width two * r P
def target (two : Bool) (z : ℕ) : ℝ :=
  if two then (z:ℝ) * (z+1) / 2 else z
def total (two : Bool) (s : Finset R) := ∏ P ∈ s, (1+prob two P)

theorem width_bounds (t : Bool) : 1 ≤ width t ∧ width t ≤ 2 := by cases t <;> norm_num [width]
theorem prob_pos (t : Bool) (P : R) : 0 < prob t P := by
  have h : 0 < width t := by linarith [(width_bounds t).1]
  unfold prob r q
  positivity

theorem prob_lt {P : R} (t : Bool) (h : Irreducible P) : prob t P < 1 := by
  have hr := r_small h.natDegree_pos
  unfold prob
  nlinarith [width_bounds t]

theorem target_pos {z : ℕ} (hz : 0 < z) (t : Bool) : 0 < target t z := by
  cases t <;> simp [target] <;> positivity

theorem target_rec {z : ℕ} (hz : 0 < z) (t : Bool) :
    target t z * (1+width t / z) = target t (z+1) := by
  have hp : (0:ℝ) < z := by exact_mod_cast hz
  cases t <;> simp [target,width] <;> field_simp
  ring

theorem total_layer {i : ℕ} (hi : 0 < i) (t : Bool) :
    (1 + width t / i)*(1 - 4/(27:ℝ)^i) ≤ total t (primes i) := by
  have h := (prime_estimate hi).1
  have hw := width_bounds t
  have hp : (0:ℝ) < width t := by linarith
  have hc : total t (primes i) = (1+width t / q i)^(primes i).card := by
    rw [total,← prod_const]
    refine prod_congr rfl fun P hP => ?_
    rw [prob,r,deg_of_mem (mem_primes.mp hP).1]
    ring
  rw [hc]
  have hq := q_pos i
  refine le_trans ?_ (one_add_mul_le_pow (by linarith [show 0 < width t / q i by positivity]) _)
  have h' := mul_le_mul_of_nonneg_left h hp.le
  have h'' := mul_le_mul_of_nonneg_right hw.2 (show (0:ℝ) ≤ 2/27^i by positivity)
  have hx : 0 ≤ width t / i * (4/(27:ℝ)^i) := by positivity
  simp only [div_eq_mul_inv] at h' h'' hx ⊢
  linarith

def safety (m : ℕ) : ℝ := 1-4/26+4/(26*27^m)
theorem safety_bounds (m : ℕ) : 1/2 ≤ safety m ∧ safety m ≤ 1 := by
  have h : (1:ℝ) ≤ 27^m := one_le_pow₀ (by norm_num)
  have he : 4/(26*(27:ℝ)^m) ≤ 4/26 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  unfold safety
  constructor <;> linarith [show (0:ℝ) < 4/(26*27^m) by positivity]

theorem total_bound (t : Bool) (m : ℕ) :
    safety m * target t (m+1) ≤ total t (allPrimes m) := by
  induction m with
  | zero => cases t <;> norm_num [safety,target,total,allPrimes]
  | succ m ih =>
    have hp : 0 < m+1 := by omega
    have split : total t (allPrimes (m+1)) =
        total t (allPrimes m) * total t (primes (m+1)) := by
      unfold total allPrimes
      rw [prod_biUnion (ps_disjoint (m+1)),prod_range_succ,prod_biUnion (ps_disjoint m)]
    have hs := safety_bounds m
    have ht := target_pos hp t
    have hw : 0 < width t := by linarith [width_bounds t]
    have h27 : (27:ℝ) ≤ 27^(m+1) := by
      rw [pow_succ]; exact le_mul_of_one_le_left (by norm_num) (one_le_pow₀ (by norm_num))
    have hx : (0:ℝ) ≤ 1-4/27^(m+1) := by
      rw [sub_nonneg,div_le_one (by positivity)]
      linarith
    have he : safety (m+1) = safety m - 4/27^(m+1) := by
      unfold safety
      rw [pow_succ]
      field_simp
      ring
    have hs' : safety (m+1) ≤ safety m * (1-4/27^(m+1)) := by
      rw [he]
      linarith [mul_le_mul_of_nonneg_right hs.2 (show (0:ℝ) ≤ 4/27^(m+1) by positivity)]
    rw [split,← target_rec hp]
    calc
      _ ≤ safety m * (1-4/27^(m+1)) * (target t (m+1) * (1+width t / ↑(m+1))) :=
        mul_le_mul_of_nonneg_right hs' (by positivity)
      _ = safety m * target t (m+1) * ((1+width t / ↑(m+1))*(1-4/27^(m+1))) := by ring
      _ ≤ _ := mul_le_mul ih (total_layer hp t) (by positivity)
        ((mul_nonneg (by linarith : 0 ≤ safety m) ht.le).trans ih)

end Twin
