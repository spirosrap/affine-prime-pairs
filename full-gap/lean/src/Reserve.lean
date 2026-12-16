import Reference

noncomputable section
namespace Twin
open Polynomial Finset
open scoped Classical

def u (P : R) := r P * (2:ℝ)^P.natDegree
def reserve (T : Finset R) := ∑ P ∈ T, (u P)^2
def base (T : Finset R) := ∏ P ∈ T, localFactor P.natDegree
def scale (n a b' : ℕ) := 16*(n:ℝ)^2*2^(a+b')
def err (n : ℕ) (U T : Finset R) (L : ℝ) (a b' : ℕ) :=
  (2:ℝ)^n * (evalRef n U T a b' - L)

theorem u_pos (P : R) : 0 < u P := by unfold u r q; positivity

theorem u_small {P : R} (hp : 0 < P.natDegree) : u P ≤ 1/8 := by
  have h : u P = (2/729:ℝ)^P.natDegree := by
    rw [u,r,q,div_pow,one_div,div_eq_mul_inv,mul_comm]
  rw [h]
  exact (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2/729) (by norm_num) hp).trans
    (by norm_num)

theorem r_small {P : R} (hp : 0 < P.natDegree) : 0 < r P ∧ r P ≤ 1/8 := by
  have h : 0 < r P := by unfold r q; positivity
  exact ⟨h,(le_mul_of_one_le_right h.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans
    (u_small hp)⟩

theorem local_eq {P : R} (hp : 0 < P.natDegree) :
    localFactor P.natDegree = 1 - (r P)^2/(1-r P)^2 := by
  have h := r_small hp
  have h1 : 0 < 1-r P := by linarith
  rw [local_density hp, show 2/q P.natDegree = 2*r P by unfold r; ring,
    show 1/q P.natDegree = r P from rfl]
  field_simp
  ring

theorem base_all (n : ℕ) : base (allPrimes n) = partialS n := by
  rw [base,allPrimes,prod_biUnion (ps_disjoint n)]
  refine prod_congr rfl fun i _ => prod_congr rfl fun P hp => ?_
  rw [deg_of_mem (mem_primes.mp hp).1]

theorem base_bounds {T : Finset R} {n : ℕ} (ht : T ⊆ allPrimes n) :
    0 ≤ base T ∧ base T ≤ 1 := by
  have h (P : R) (hp : P ∈ T) : 0 ≤ localFactor P.natDegree ∧ localFactor P.natDegree ≤ 1 := by
    have h' := (mem_all.mp (ht hp)).2.1.natDegree_pos
    have hr := r_small h'
    have hs : 0 < 1-r P := by linarith
    rw [local_eq h']
    exact ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by nlinarith)),
      sub_le_self _ (by positivity)⟩
  exact ⟨prod_nonneg fun P hP => (h P hP).1,
    prod_le_one (fun P hP => (h P hP).1) (fun P hP => (h P hP).2)⟩

theorem reserve_layer (i : ℕ) :
    (∑ P ∈ primes (i+1), (u P)^2) ≤ (4/729:ℝ)^(i+1) := by
  have hc : ((primes (i+1)).card:ℝ) ≤ q (i+1) := by
    rw [← card_real]
    exact_mod_cast card_filter_le (M (i+1)) Irreducible
  calc
    _ = ((primes (i+1)).card:ℝ) * (1 / q (i+1) * 2^(i+1))^2 := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun P hp => by rw [u,r,deg_of_mem (mem_primes.mp hp).1]
    _ ≤ q (i+1) * (1 / q (i+1) * 2^(i+1))^2 :=
      mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = _ := by
      rw [q,div_pow,show (4:ℝ) = 2^2 by norm_num,← pow_mul,mul_comm 2 (i+1),pow_mul]
      field_simp

theorem small_geom (n : ℕ) :
    (∑ i ∈ range n, (4/729:ℝ)^(i+1)) ≤ (1-(4/729:ℝ)^n)*4/725 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,pow_succ]
    linarith

theorem reserve_small {n : ℕ} {T : Finset R} (ht : T ⊆ allPrimes n) :
    reserve T ≤ 1/4 := by
  have hu : reserve T ≤ reserve (allPrimes n) :=
    sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => sq_nonneg _)
  refine hu.trans ?_
  rw [reserve,allPrimes,sum_biUnion (ps_disjoint n)]
  refine (sum_le_sum fun i _ => reserve_layer i).trans ((small_geom n).trans ?_)
  linarith [show 0 ≤ (4/729:ℝ)^n by positivity]

theorem test_bound (n x y : ℕ) : |test n x y| ≤ (n:ℝ)^2 := by
  unfold test
  split
  next h =>
    rw [abs_mul,pow_two]
    exact mul_le_mul (ctr_le (by omega)) (ctr_le (by omega)) (abs_nonneg _) (by positivity)
  next => rw [abs_zero]; positivity

theorem base_error {n : ℕ} (hn : 0 < n) (a c : ℕ) :
    |err n (allPrimes n) ∅ 1 a c| ≤ scale n a c := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (1:ℝ) ≤ (n:ℝ)^2 := by nlinarith
  unfold err scale
  by_cases h : a+c+2 ≤ n
  · rw [eval_empty_exact h,sub_self,mul_zero,abs_zero]
    positivity
  have p : (2:ℝ)^n ≤ 2^(a+c+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_succ] at p
  have hb : |evalRef n (allPrimes n) ∅ a c - 1| ≤ 5*(n:ℝ)^2 := by
    rw [eval_empty hn,abs_le]
    have A := abs_le.mp (test_bound n a c)
    have B' := abs_le.mp (test_bound n a (c+1))
    have C := abs_le.mp (test_bound n (a+1) c)
    have D := abs_le.mp (test_bound n (a+1) (c+1))
    constructor <;> linarith
  rw [abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^n)]
  refine (mul_le_mul p hb (abs_nonneg _) (by positivity)).trans ?_
  nlinarith [show 0 ≤ (n:ℝ)^2 * 2^(a+c) by positivity]

end Twin
