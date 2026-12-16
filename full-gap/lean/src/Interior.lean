import Translate

noncomputable section
namespace Refine
open Twin Finset Filter Topology
open scoped Classical

theorem thin_residual {n j k : ℕ} (hn : 2 ≤ n) (hj : j ≤ n) (hk : k ≤ n)
    (h : n < j+k) (hs : min j k ≤ 2) :
    |twoSigns n j k| ≤ 31886796 * Edge.ρ^n := by
  have hn' : 0 < n := by omega
  rw [twoSigns_eq hn' hj hk h,discrepancy_eq hn' hk,center_reference]
  have h1 := Edge.thin_bound hn hj hk h hs
  have h2 := Audit.coeff_bound j k
  have h3 := (Audit.rate_anti h.le).trans (Edge.rate_le n)
  exact (abs_sub _ _).trans (by linarith)

-- The finite bookkeeping is specialized from the earlier two_missing lemma.
def bulk (n : ℕ) : ℝ :=
  ∑ j ∈ range (n+1), ∑ k ∈ range (n+1),
    if n < j+k ∧ 3 ≤ min j k ∧ j < n ∧ k < n then
      ((j:ℝ)-n)*((k:ℝ)-n)*twoSigns n j k else 0

def cost (n : ℕ) := ((n:ℝ)-2) * (twoSigns n 2 (n-1) + twoSigns n (n-1) 2)

theorem two_missing {n : ℕ} (hn : 4 ≤ n) :
    signed n n - bulk n = cost n := by
  let X := ((n:ℝ)-2) * twoSigns n 2 (n-1)
  let Y := ((n:ℝ)-2) * twoSigns n (n-1) 2
  have h2 : 2 ∈ range (n+1) := mem_range.mpr (by omega)
  have ht : n-1 ∈ range (n+1) := mem_range.mpr (by omega)
  have hcost : cost n = ∑ j ∈ range (n+1), ∑ k ∈ range (n+1),
      ((if j = 2 then (if k = n-1 then X else 0) else 0) +
      (if j = n-1 then (if k = 2 then Y else 0) else 0)) := by
    simp only [sum_add_distrib]
    have q1 (j : ℕ) : (∑ k ∈ range (n+1), if j = 2 then (if k = n-1 then X else 0) else 0) =
        if j = 2 then X else 0 := by by_cases e : j = 2 <;> simp [e,ht]
    have q2 (j : ℕ) : (∑ k ∈ range (n+1), if j = n-1 then (if k = 2 then Y else 0) else 0) =
        if j = n-1 then Y else 0 := by by_cases e : j = n-1 <;> simp [e,h2]
    simp only [q1,q2]
    simp [h2,ht,cost,mul_add,X,Y]
  rw [hcost,show signed n n = Audit.high n (twoSigns n) by
    unfold signed form Audit.high
    refine sum_congr rfl fun j _ => ?_
    rw [sum_filter]
    refine sum_congr rfl fun k _ => ?_
    rw [cell,mul_ite,mul_zero], Audit.high,bulk,← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  have hj' := mem_range.mp hj
  have hk' := mem_range.mp hk
  have hc : ((n-1:ℕ):ℝ) = (n:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  by_cases h : j = 2 ∧ k = n-1
  · obtain ⟨rfl,rfl⟩ := h
    rw [if_pos (by omega : n < 2 + (n-1)), if_neg (by omega : ¬ (n < 2+(n-1) ∧
      3 ≤ min 2 (n-1) ∧ 2 < n ∧ n-1 < n))]
    simp [X,hc,show 2 ≠ n-1 by omega]
  by_cases h' : j = n-1 ∧ k = 2
  · obtain ⟨rfl,rfl⟩ := h'
    rw [if_pos (by omega : n < n-1+2), if_neg (by omega : ¬ (n < n-1+2 ∧
      3 ≤ min (n-1) 2 ∧ n-1 < n ∧ 2 < n))]
    simp [Y,hc,show n-1 ≠ 2 by omega]
  rw [← ite_and,← ite_and,if_neg h,if_neg h',zero_add]
  by_cases e : j = n
  · subst j; simp
  by_cases f : k = n
  · subst k; simp
  have eq : (n < j+k ∧ 3 ≤ min j k ∧ j < n ∧ k < n) ↔ n < j+k := by omega
  by_cases hhi : n < j+k
  · rw [if_pos hhi,if_pos (eq.mpr hhi),sub_self]
  · rw [if_neg hhi,if_neg (mt eq.mp hhi),sub_self]


theorem cost_bound {n : ℕ} (hn : 4 ≤ n) :
    |cost n| ≤ 63773592 * ((n:ℝ) * Edge.ρ^n) := by
  have h : (4:ℝ) ≤ n := by exact_mod_cast hn
  rw [cost,abs_mul]
  have h1 : |twoSigns n 2 (n-1)| ≤ 31886796 * Edge.ρ^n :=
    thin_residual (by omega) (by omega) (by omega) (by omega) (by omega)
  have h2 : |twoSigns n (n-1) 2| ≤ 31886796 * Edge.ρ^n :=
    thin_residual (by omega) (by omega) (by omega) (by omega) (by omega)
  refine (mul_le_mul (show |(n:ℝ)-2| ≤ n from abs_le.mpr (by constructor <;> linarith))
    ((abs_add_le _ _).trans (add_le_add h1 h2)) (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem finite_bulk {n : ℕ} (hn : 4 ≤ n) :
    |normalized n - partialS n - bulk n| ≤
      (9/2)*Audit.rate n + 4*((n:ℝ)^2/27^n) + 63773592*((n:ℝ)*Edge.ρ^n) := by
  have h := signed_error (show 0 < n by omega) (c := (n:ℝ)) (by simp)
  simp only [fac,sub_self,abs_zero,mul_zero,add_zero,one_mul] at h
  rw [show normalized n - partialS n - bulk n =
    (normalized n - partialS n - signed n n) + (signed n n - bulk n) by ring]
  refine (abs_add_le _ _).trans (add_le_add h ?_)
  rw [two_missing hn]
  exact cost_bound hn

theorem limit_bulk : Tendsto (fun n => normalized n - partialS n - bulk n) atTop (𝓝 0) := by
  have ha : Tendsto (fun n : ℕ => (9:ℝ)/2 * Audit.rate n) atTop (𝓝 0) := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/6)
      (by norm_num)).const_mul (9/2)
    simpa [Audit.rate,div_pow] using ht
  have hb := (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ)<27)).const_mul 4
  have hc := (tendsto_pow_const_mul_const_pow_of_lt_one 1 Edge.rho_pos.le Edge.rho_lt).const_mul 63773592
  have ht := (ha.add hb).add hc
  simp only [pow_one,mul_zero,add_zero] at ht
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 4] with n hn
  exact finite_bulk hn

theorem full_iff_interior : Full ↔ Tendsto bulk atTop (𝓝 0) := by
  unfold Full
  constructor
  · intro h
    simpa using (h.sub euler_limit).sub limit_bulk
  · intro h
    simpa using (limit_bulk.add h).add euler_limit

theorem interior_iff : AllSignedCancellation ↔ Tendsto bulk atTop (𝓝 0) :=
  full_iff_allSigned.symm.trans full_iff_interior

end Refine
