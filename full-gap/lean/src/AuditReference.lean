import EdgeDecay

noncomputable section
namespace Audit
open Twin Polynomial Finset Filter Topology
open scoped Classical

theorem bag_disj (n : ℕ) :
    (↑(range n) : Set ℕ).PairwiseDisjoint (fun i => primes (i+1)) := by
  intro i _ j _ h
  apply disjoint_left.mpr
  intro P hi hj
  exact h (Nat.succ.inj ((deg_of_mem (mem_primes.mp hi).1).symm.trans
    (deg_of_mem (mem_primes.mp hj).1)))

theorem bag_sq (n : ℕ) : (∑ P ∈ bag n, w P ^ 2) ≤ 1/3 := by
  rw [bag,sum_biUnion (bag_disj n)]
  calc
    _ ≤ ∑ i ∈ range n, (1:ℝ)/4^(i+1) := by
      refine sum_le_sum fun i _ => ?_
      have hc : ((primes (i+1)).card : ℝ) ≤ q (i+1) := by
        rw [← card_real]; exact_mod_cast card_filter_le (M (i+1)) Irreducible
      calc
        _ = ∑ _ ∈ primes (i+1), ((1:ℝ)/54^(i+1))^2 := sum_congr rfl fun _ h => by
          rw [w,deg_of_mem (mem_primes.mp h).1]
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          refine (mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ) ≤ (1/54^(i+1))^2)).trans ?_
          rw [q, div_pow,one_pow,← pow_mul,mul_comm (i+1) 2,pow_mul,
            show (54:ℝ)^2 = 729*4 by norm_num,mul_pow]
          exact le_of_eq (by field_simp)
    _ ≤ _ := by
      have e : (∑ i ∈ range n, (1:ℝ)/4^(i+1)) = (1-1/4^n)/3 := by
        induction n with
        | zero => norm_num
        | succ n ih =>
          rw [sum_range_succ,ih,pow_succ]
          field_simp
          ring
      rw [e]
      gcongr
      exact sub_le_self _ (by positivity)

theorem elementary_prod (t : Finset R) :
    (∏ P ∈ t, (1+w P^2)) * (1 - ∑ P ∈ t, w P^2) ≤ 1 := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert P s hp ih =>
    rw [prod_insert hp,sum_insert hp,mul_comm (1+w P^2),mul_assoc]
    refine (mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ => by positivity)).trans ih
    have h : 0 ≤ ∑ Q ∈ s, w Q^2 := sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [mul_nonneg (sq_nonneg (w P)) h,sq_nonneg (w P^2)]

theorem total_weight (n : ℕ) :
    (∑ s ∈ (bag n).powerset, W s ^ 2) ≤ 3/2 := by
  simp only [W,← prod_pow,← prod_one_add]
  have hp : 0 ≤ ∏ P ∈ bag n, (1+w P^2) := prod_nonneg fun _ _ => by positivity
  nlinarith [elementary_prod (bag n),mul_le_mul_of_nonneg_left (bag_sq n) hp]

theorem ref_euler (n : ℕ) :
    (∑ s ∈ (bag n).powerset, sign s * L s ^ 2) = partialS n := by
  calc
    _ = ∏ P ∈ bag n, (1 + (-1) * ell P^2) := by
      rw [prod_one_add]
      exact sum_congr rfl fun s _ => by rw [prod_mul_distrib,prod_pow,prod_const]; rfl
    _ = _ := by
      rw [bag,prod_biUnion (bag_disj n),partialS]
      refine prod_congr rfl fun i _ => prod_congr rfl fun P h => ?_
      rw [ell,deg_of_mem (mem_primes.mp h).1,localFactor,div_pow]
      ring

theorem square_bound (n : ℕ) (s : Finset R) (hg : Good s) :
    |sign s * z s n ^ 2 - sign s * L s ^ 2| ≤ 3 * rate n * W s ^ 2 := by
  have h := z_error n s hg
  have l := L_bound hg
  have hr : rate n ≤ 1 := (rate_anti (Nat.zero_le _)).trans (by norm_num [rate])
  have hm := mul_le_mul_of_nonneg_right hr (W_pos s).le
  have add : |z s n + L s| ≤ 3 * W s := by
    have hl := abs_add_le (z s n - L s) (L s)
    rw [sub_add_cancel] at hl
    exact (abs_add_le _ _).trans (by linarith)
  rw [← mul_sub,show z s n ^ 2 - L s ^ 2 = (z s n - L s) * (z s n + L s) by ring,abs_mul,sign,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_mul]
  exact (mul_le_mul h add (abs_nonneg _) (mul_nonneg (rate_pos _).le (W_pos _).le)).trans_eq
    (by ring)

theorem reference_error (n : ℕ) : |model n - partialS n| ≤ (9/2) * rate n := by
  rw [model_sum,← ref_euler,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ s ∈ (bag n).powerset, 3 * rate n * W s ^ 2 := by
      exact sum_le_sum fun s hs => square_bound n s
        (fun _ h => (bag_spec.mp (mem_powerset.mp hs h)).1)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (total_weight n)
        (by have := rate_pos n; positivity : 0 ≤ 3 * rate n)).trans_eq (by ring)

theorem reference_limit : Tendsto model atTop (𝓝 S) := by
  have ht : Tendsto (fun n : ℕ => (9/2) * rate n) atTop (𝓝 0) := by
    simpa [rate,one_div,inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/6)
        (by norm_num)).const_mul (9/2)
  have he : Tendsto (fun n => model n - partialS n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using ht.neg : Tendsto (fun n => -((9/2)*rate n)) atTop (𝓝 0)) ht
      (fun n => (abs_le.mp (reference_error n)).1)
      (fun n => (abs_le.mp (reference_error n)).2)
  simpa using he.add euler_limit

end Audit
