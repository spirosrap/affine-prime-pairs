import Counting
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Rat
open Filter
open scoped Topology
namespace Gaps
noncomputable section

theorem degree_error (k : ℕ) :
    (728/729:ℝ)^k = ((2:ℝ)^k)^(-Real.logb 2 (729/728)) := by
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm,
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
  norm_num

variable {K : Type} [Field K] [Fintype K]

def δ (hq : Fintype.card K = 729) (H : Set K) := (solve hq).choose (Good H)

theorem delta_bounds (hq : Fintype.card K = 729) (H : Set K) :
    0 ≤ δ hq H ∧ δ hq H ≤ 1 := (solve hq).choose_spec.bounds _

variable [CharP K 3]

/-- (1), including the denominator, with the error written over the rationals. -/
theorem eq1 (hq : Fintype.card K = 729) (H : Set K) (k : ℕ) (hk : 1 ≤ k) :
    (Family K k).ncard = 729^(k+1) ∧
    0 ≤ (N H k : ℚ) / 729^(k+1) - δ hq H ∧
    (N H k : ℚ) / 729^(k+1) - δ hq H ≤ (728/729:ℚ)^k := by
  rw [ratio hq H hk]
  exact ⟨denominator hq hk,finite_error hq (solve hq).choose_spec k (Good H)⟩

theorem limiting (hq : Fintype.card K = 729) (H : Set K) :
    Tendsto (fun k : ℕ => (N H k : ℚ)/729^(k+1)) atTop (𝓝 (δ hq H)) := by
  have hu : Tendsto (fun k : ℕ => δ hq H + (728/729:ℚ)^k) atTop (𝓝 (δ hq H)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := δ hq H) (f := (atTop : Filter ℕ))).add
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℚ) ≤ 728/729) (by norm_num))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact (eventually_ge_atTop 1).mono fun k hk => sub_nonneg.mp (eq1 hq H k hk).2.1
  · filter_upwards [eventually_ge_atTop 1] with k hk
    linarith [(eq1 hq H k hk).2.2]

/-- (2), simultaneous for all shifts in H. No sign restriction beyond j²=-1. -/
theorem eq2 (hq : Fintype.card K = 729) {w j : K} (hw : w^91 = 1) (hj : j^2 = -1)
    {H : Set K} (hh : H ⊆ pattern w j) :
    (1/729:ℚ)^49 ≤ δ hq H ∧ ∀ k : ℕ, 49 ≤ k → 729^(k+1-49) ≤ N H k := by
  obtain ⟨r,hr,hlock⟩ := locks49 hq hj hw hh
  have lo : (1/729:ℚ)^49 ≤ δ hq H := by
    simpa only [hr,δ] using (solve hq).choose_spec.lower hlock
  refine ⟨lo, ?_⟩
  intro k hk
  have h := lo.trans (sub_nonneg.mp (eq1 hq H k (by omega)).2.1)
  have h' := (le_div_iff₀ (by positivity : (0:ℚ) < 729^(k+1))).mp h
  have p : (729:ℚ)^(k+1-49) ≤ (N H k : ℚ) := by
    rw [pow_sub₀ _ (by norm_num) (by omega),mul_comm, ← inv_pow, ← one_div]
    exact h'
  exact_mod_cast p

end
end Gaps
