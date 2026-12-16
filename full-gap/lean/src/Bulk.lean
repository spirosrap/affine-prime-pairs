import High
import DeletionEdges

noncomputable section
namespace Edge
open Twin Finset Filter Topology
open scoped Classical

def bulk (n : ℕ) : ℝ :=
  ∑ j ∈ range (n+1), ∑ k ∈ range (n+1),
    if n < j+k ∧ 3 ≤ min j k ∧ j < n ∧ k < n then
      ((j:ℝ)-n)*((k:ℝ)-n)*B n j k else 0

def cost (n : ℕ) := ((n:ℝ)-2) * (B n 2 (n-1) + B n (n-1) 2)

theorem two_missing {n : ℕ} (hn : 4 ≤ n) :
    Audit.remainder n - bulk n = cost n := by
  let X := ((n:ℝ)-2) * B n 2 (n-1)
  let Y := ((n:ℝ)-2) * B n (n-1) 2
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
  rw [hcost,Audit.remainder,Audit.high,bulk,← sum_sub_distrib]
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
    |cost n| ≤ 63773004 * ((n:ℝ) * ρ^n) := by
  have h : (4:ℝ) ≤ n := by exact_mod_cast hn
  rw [cost,abs_mul]
  have h1 : |B n 2 (n-1)| ≤ 31886502 * ρ^n := quadratic_next (by omega) false
  have h2 : |B n (n-1) 2| ≤ 31886502 * ρ^n := quadratic_next (by omega) true
  refine (mul_le_mul (show |(n:ℝ)-2| ≤ n from abs_le.mpr (by constructor <;> linarith))
    ((abs_add_le _ _).trans (add_le_add h1 h2)) (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem bulk_approx : Tendsto (fun n => Audit.remainder n - bulk n) atTop (𝓝 0) := by
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 1 rho_pos.le rho_lt).const_mul 63773004
  simp only [pow_one,mul_zero] at ht
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 4] with n hn
  simp only [Function.comp_apply,two_missing hn]
  exact cost_bound hn

theorem full_iff_bulk : Full ↔ Tendsto bulk atTop (𝓝 0) := by
  rw [Audit.full_iff_high]
  constructor
  · intro h
    simpa using h.sub bulk_approx
  · intro h
    simpa using bulk_approx.add h

end Edge
