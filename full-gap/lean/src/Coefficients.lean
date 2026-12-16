import AuditReference

noncomputable section
namespace Audit
open Twin Polynomial Finset Filter Topology
open scoped Classical

theorem first_diff (s : Finset R) (j : ℕ) :
    z s (j+1) - z s j = ∑ i ∈ range (j+1), a s i := by
  unfold z
  rw [sum_range_succ,sub_self,zero_mul,add_zero,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  push_cast
  ring

theorem first_bound (s : Finset R) (hg : Good s) (j : ℕ) :
    |z s (j+1) - z s j| ≤ 2 * rate j * W s := by
  rw [← sub_sub_sub_cancel_right (z s (j+1)) (z s j) (L s)]
  refine (abs_sub _ _).trans ((add_le_add (z_error _ s hg) (z_error _ s hg)).trans ?_)
  linarith [mul_le_mul_of_nonneg_right (rate_anti (Nat.le_succ j)) (W_pos s).le]

theorem a_bound (s : Finset R) (hg : Good s) (j : ℕ) :
    |a s j| ≤ 14 * rate j * W s := by
  cases j with
  | zero =>
    have h := first_bound s hg 0
    rw [first_diff,sum_range_one] at h
    linarith [mul_pos (rate_pos 0) (W_pos s)]
  | succ j =>
    have eq : a s (j+1) = (z s (j+1+1) - z s (j+1)) - (z s (j+1) - z s j) := by
      rw [first_diff,first_diff,sum_range_succ,add_sub_cancel_left]
    rw [eq]
    refine (abs_sub _ _).trans ((add_le_add (first_bound s hg _) (first_bound s hg j)).trans ?_)
    have e : rate j = 6 * rate (j+1) := by unfold rate; rw [pow_succ]; field_simp
    rw [e]
    exact le_of_eq (by ring)

theorem coeff_bound (j k : ℕ) : |refCoeff j k| ≤ 294 * rate (j+k) := by
  rw [← gram (le_refl j) k]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ s ∈ (bag j).powerset, 196 * rate (j+k) * W s ^ 2 := by
      refine sum_le_sum fun s hs => ?_
      have hg : Good s := fun _ h => (bag_spec.mp (mem_powerset.mp hs h)).1
      rw [abs_mul,sign,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_mul]
      refine (mul_le_mul (a_bound s hg j) (a_bound s hg k)
        (abs_nonneg _) (by have := rate_pos j; have := W_pos s; positivity)).trans_eq ?_
      rw [rate,rate,rate,pow_add]
      ring
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (total_weight j)
        (by have := rate_pos (j+k); positivity : 0 ≤ 196 * rate (j+k))).trans_eq (by ring)

theorem product_tail (n : ℕ) :
    0 ≤ partialS n - S ∧ partialS n - S ≤ 4 / (728*q n) := by
  have h : ∀ m, n ≤ m →
      partialS n - partialS m ≤ 4 / (728*q n) - 4 / (728*q m) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have h1 := (partial_bounds m).2
      have hq := q_pos m
      have hp : 0 ≤ partialS m := by linarith [partial_lower m]
      have step : partialS (m+1) = partialS m * layer (m+1) := prod_range_succ _ _
      have eq : 4/(728*q m) - 4/q (m+1) = 4/(728*q (m+1)) := by
        rw [q_add, show q 1 = 729 by norm_num [q]]
        field_simp
        ring
      rw [step]
      linarith [mul_le_mul_of_nonneg_left (layer_bounds m).1 hp,
        mul_le_mul_of_nonneg_right h1 (show 0 ≤ 4/q (m+1) from
          div_nonneg (by norm_num) (q_pos _).le)]
  have ht : Tendsto (fun m => partialS n - partialS m) atTop (𝓝 (partialS n - S)) :=
    tendsto_const_nhds.sub euler_limit
  constructor
  · exact ge_of_tendsto ht ((eventually_ge_atTop n).mono fun _ hm =>
      sub_nonneg.mpr (partial_antitone hm))
  · refine le_of_tendsto ht ((eventually_ge_atTop n).mono fun m hm => ?_)
    exact (h m hm).trans (sub_le_self _ (by have := q_pos m; positivity))

end Audit
