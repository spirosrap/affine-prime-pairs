import Oscillation

noncomputable section
namespace Edge
open Twin Polynomial Finset
open scoped Classical

def totalU (D : R) (n : ℕ) := ∑ E ∈ M n, if IsCoprime D E then μ E else 0

theorem supp_size {d : ℕ} {D : R} (hd : D ∈ M d) : (supp D).card ≤ d := by
  have hm := monic_of_mem hd
  have h := natDegree_le_of_dvd (rad_dvd hm (Subset.refl (supp D))) hm.ne_zero
  rw [(all_rad (all_supp hd le_rfl)).2.1,deg_of_mem hd] at h
  refine le_trans ?_ h
  simpa using (sum_le_sum (s := supp D) (f := fun _ => 1) (g := fun P => P.natDegree)
    fun P hp => ((mem_supp hm).mp hp).2.1.natDegree_pos)

open Audit in
theorem total_formula {d : ℕ} {D : R} (hd : D ∈ M d) (n : ℕ) :
    totalU D n / q n = ∑ s ∈ (supp D).powerset, sign s * a s n := by
  unfold totalU a
  simp only [← mul_div_assoc,← sum_div,mul_sum]
  rw [sum_comm (s := (supp D).powerset)]
  congr 1
  refine sum_congr rfl fun E he => ?_
  have h : ((supp D).powerset.filter fun s => s ⊆ supp E) = (supp D ∩ supp E).powerset := by
    ext
    simp only [mem_filter,mem_powerset,subset_inter_iff]
  have e : (∑ s ∈ (supp D).powerset, sign s * face s E) =
      (∑ s ∈ (supp D ∩ supp E).powerset, sign s) * μ E := by
    rw [← h,sum_mul,sum_filter]
    simp only [face,mul_ite,mul_zero]
  rw [e]
  split
  next hc => simp [(coprime_iff (monic_of_mem hd) (monic_of_mem he)).mp hc,sign]
  next hc =>
    have hn := nonempty_iff_ne_empty.mpr (mt (coprime_iff (monic_of_mem hd) (monic_of_mem he)).mpr hc)
    have hz : ∑ s ∈ (supp D ∩ supp E).powerset, sign s = 0 := by
      simpa [mark,sign] using constant_zero hn 1
    rw [hz,zero_mul]

theorem rate_le (n : ℕ) : Audit.rate n ≤ ρ^n := by
  rw [Audit.rate,← one_pow n (M := ℝ),← div_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num [ρ]) n

open Audit in
theorem total_bound {d : ℕ} {D : R} (hd : D ∈ M d) (n : ℕ) :
    |totalU D n| ≤ (2:ℝ)^d * (14 * rate n) * q n := by
  rw [← div_le_iff₀ (q_pos n),← abs_of_pos (q_pos n), ← abs_div,total_formula hd]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (s : Finset R) (hs : s ∈ (supp D).powerset) :
      |sign s * a s n| ≤ 14 * rate n := by
    have hg : Good s := fun _ hp => (bag_spec.mp (in_bag hd le_rfl (mem_powerset.mp hs hp))).1
    rw [abs_mul,sign,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    refine (a_bound s hg n).trans (mul_le_of_le_one_right
      (by have := rate_pos n; positivity) ?_)
    exact prod_le_one (fun _ _ => by unfold Audit.w; positivity)
      (fun _ _ => by unfold Audit.w; exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul,card_powerset]
  push_cast
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (supp_size hd))
    (by have := rate_pos n; positivity)

def units (D : R) := (M 2).filter (IsCoprime D)

theorem unit_count {D : R} (hd : D ∈ M 2) : 1 ≤ ((units D).card:ℝ) := by
  have h : D+1 ∈ units D := by
    refine mem_filter.mpr ⟨shift (by decide) hd,?_⟩
    exact ⟨-1,1,by ring⟩
  exact_mod_cast (card_pos.mpr ⟨_,h⟩ : 0 < (units D).card)

theorem classes_total {D : R} (hd : D ∈ M 2) (n : ℕ) :
    ∑ r ∈ units D, U D r n = totalU D n := by
  have h : (∑ r ∈ units D, U D r n) = ∑ r ∈ M 2, U D r n := by
    refine sum_subset (filter_subset _ _) fun r hr hx => ?_
    refine sum_eq_zero fun E _ => if_neg ?_
    intro he
    exact hx (mem_filter.mpr ⟨hr,unit_of_inv he⟩)
  rw [h]
  unfold U totalU
  rw [sum_comm]
  refine sum_congr rfl fun E _ => ?_
  have e := congrArg (fun x => μ E * x) (class_count hd le_rfl E)
  simpa only [q,Nat.sub_self,pow_zero,mul_ite,mul_one,mul_zero,mul_sum,mul_comm E] using e

theorem class_bound {D r : R} (hd : D ∈ M 2) (hr : IsCoprime D r) (n : ℕ) :
    |U D r n| ≤ 60 * q n * ρ^n := by
  have h : |(units D).card * U D r n - totalU D n| ≤ (units D).card * scaleB n := by
    have e : ((units D).card:ℝ)*U D r n = ∑ _ ∈ units D, U D r n := by simp
    rw [e,← classes_total hd,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    exact (sum_le_sum fun _ ht => oscillation hd n hr (mem_filter.mp ht).2).trans_eq (by simp [units])
  have h' := abs_add_le ((units D).card * U D r n - totalU D n) (totalU D n)
  rw [sub_add_cancel,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at h'
  have hb : |totalU D n| ≤ 56 * q n * ρ^n := by
    refine (total_bound hd n).trans ?_
    have := q_pos n
    linarith [mul_le_mul_of_nonneg_left (rate_le n) this.le]
  have h'' := hb.trans (le_mul_of_one_le_left (by have := rho_pos; have := q_pos n; positivity)
    (unit_count hd))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (units D).card from lt_of_lt_of_le zero_lt_one (unit_count hd))
  exact h'.trans ((add_le_add h h'').trans_eq (by unfold scaleB; ring))

end Edge
