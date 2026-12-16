import SignedDeterminant
import DeletionEdges
import High

noncomputable section
namespace Refine
open Twin Finset Filter Topology
open scoped Classical

/-- Keep the exact domain of the worker's signed residual. -/
def cell (n j k : ℕ) := if n < j+k then twoSigns n j k else 0

theorem cell_eq {n j k : ℕ} (hn : 0 < n) (hj : j ≤ n) (hk : k ≤ n) :
    cell n j k = B n j k - refCoeff j k := by
  unfold cell
  split
  next h => rw [twoSigns_eq hn hj hk h,discrepancy_eq hn hk,center_reference]
  next h => rw [low_exact (le_of_not_gt h),sub_self]

def oriented (rev : Bool) (n j k : ℕ) := if rev then cell n k j else cell n j k

theorem row_identity {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) (rev : Bool) :
    (∑ k ∈ range (n+1), oriented rev n j k) = -∑ k ∈ range (n+1), refCoeff j k := by
  have h : (∑ k ∈ range (n+1), oriented rev n j k) =
      ∑ k ∈ range (n+1), (Edge.entry rev n j k - refCoeff j k) := by
    refine sum_congr rfl fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (mem_range.mp hk)
    cases rev
    · exact cell_eq hn hj hk'
    · change cell n k j = B n k j - refCoeff j k
      rw [cell_eq hn hk' hj,Twin.ref_symm k j]
  rw [h,sum_sub_distrib]
  have hz : ∑ k ∈ range (n+1), Edge.entry rev n j k = 0 := by
    cases rev
    · exact Edge.row_zero_B hn j
    · exact Edge.col_zero_B hn j
  rw [hz,zero_sub]

theorem row_bound {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) (rev : Bool) :
    |∑ k ∈ range (n+1), oriented rev n j k| ≤ 42 * Audit.rate (j+n) := by
  rw [row_identity hn hj,abs_neg]
  exact Edge.row_prefix _ _

def signed (n : ℕ) (c : ℝ) := form (range (n+1)) (fun j => (j:ℝ)-c) (cell n)

def reference (n : ℕ) (c : ℝ) := form (range (n+1)) (fun j => (j:ℝ)-c) refCoeff

theorem center_eq (n : ℕ) : signed n (0.73*n) = allSigned n := by
  unfold signed form allSigned triangularHigh ctr
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [cell,mul_ite,mul_zero]

theorem signed_eq {n : ℕ} (hn : 0 < n) (c : ℝ) :
    signed n c = corr n - reference n c := by
  rw [← centered hn c,reference,signed,form,form,form,← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [cell_eq hn (Nat.lt_succ_iff.mp (mem_range.mp hj)) (Nat.lt_succ_iff.mp (mem_range.mp hk)),
    mul_sub]

def Z (s : Finset R) (n : ℕ) (c : ℝ) :=
  ∑ j ∈ range (n+1), (c-j) * Audit.a s j

open Audit in
theorem ref_sum (n : ℕ) (c : ℝ) :
    reference n c = ∑ s ∈ (bag n).powerset, sign s * Z s n c ^ 2 := by
  have e (s : Finset R) : sign s * Z s n c ^ 2 =
      ∑ j ∈ range (n+1), ∑ k ∈ range (n+1),
        sign s * (((c-j) * a s j) * ((c-k) * a s k)) := by
    rw [pow_two,Z,sum_mul]; simp only [mul_sum]
  simp only [e]
  rw [interchange (bag n).powerset (range (n+1)) (range (n+1))
    (fun s j k => sign s * (((c-j) * a s j) * ((c-k) * a s k)))]
  unfold reference form
  refine sum_congr rfl fun j hj => sum_congr rfl fun k _ => ?_
  have h : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [← gram h k,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

def fac (n : ℕ) (c : ℝ) : ℝ := (1+2*|c-n|)*Audit.rate n

theorem fac_pos (n : ℕ) (c : ℝ) : 0 < fac n c := by
  unfold fac
  have := Audit.rate_pos n
  positivity

open Audit in
theorem Z_bound {s : Finset R} (hg : Good s) (n : ℕ) (c : ℝ) :
    |Z s n c - L s| ≤ fac n c * W s := by
  have e : Z s n c - L s = (z s n - L s) + (c-n)*(z s (n+1)-z s n) := by
    rw [first_diff,show Z s n c = z s n + (c-n)*(∑ i ∈ range (n+1), a s i) by
      rw [Z,z,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring]
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add (z_error n s hg)
    (mul_le_mul_of_nonneg_left (first_bound s hg n) (abs_nonneg _))).trans_eq (by unfold fac; ring)

theorem fac_le {n : ℕ} {c : ℝ} (hc : |c-n| ≤ (n:ℝ)) : fac n c ≤ 1 := by
  have h (m : ℕ) : 1 + 2*(m:ℝ) ≤ 6^m := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [pow_succ,Nat.cast_succ]
      linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [fac,Audit.rate,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
  linarith [h n]

open Audit in
theorem ref_error {n : ℕ} {c : ℝ} (hc : |c-n| ≤ (n:ℝ)) :
    |reference n c - partialS n| ≤ (9/2) * fac n c := by
  rw [ref_sum,← ref_euler,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ s ∈ (bag n).powerset, 3 * fac n c * W s ^ 2 := by
      refine sum_le_sum fun s hs => ?_
      have hg : Good s := fun _ h => (bag_spec.mp (mem_powerset.mp hs h)).1
      have h := Z_bound hg n c
      have l := L_bound hg
      have hm := mul_le_mul_of_nonneg_right (fac_le hc) (W_pos s).le
      have ha : |Z s n c + L s| ≤ 3 * W s := by
        have hl := abs_add_le (Z s n c - L s) (L s)
        rw [sub_add_cancel] at hl
        exact (abs_add_le _ _).trans (by linarith)
      rw [← mul_sub,show Z s n c ^ 2 - L s ^ 2 = (Z s n c - L s) * (Z s n c + L s) by ring,
        abs_mul,sign,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_mul]
      exact (mul_le_mul h ha (abs_nonneg _) (mul_nonneg (fac_pos _ _).le (W_pos _).le)).trans_eq
        (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (total_weight n)
        (by have := fac_pos n c; positivity : 0 ≤ 3 * fac n c)).trans_eq (by ring)

theorem signed_error {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : |c-n| ≤ (n:ℝ)) :
    |normalized n - partialS n - signed n c| ≤
      9/2 * fac n c + 4*((n:ℝ)^2/27^n) := by
  rw [signed_eq hn,show normalized n - partialS n - (corr n - reference n c) =
    (reference n c - partialS n) - (corr n - normalized n) by ring]
  refine (abs_sub _ _).trans (add_le_add (ref_error hc) ?_)
  rw [abs_of_nonneg (power_error hn).1]
  exact (power_error hn).2

theorem sharpened {n : ℕ} (hn : 0 < n) :
    |normalized n - partialS n - allSigned n| ≤
      9/2 * ((1 + 0.54*(n:ℝ)) / 6^n) + 4*((n:ℝ)^2/27^n) := by
  have h : (0:ℝ) ≤ n := by positivity
  have he : |0.73*(n:ℝ)-n| = 0.27*n := by rw [abs_of_nonpos (by linarith)]; ring
  rw [← center_eq]
  refine (signed_error hn (c := 0.73*n) (by rw [he];linarith)).trans_eq ?_
  rw [fac,he,Audit.rate]
  ring

end Refine
