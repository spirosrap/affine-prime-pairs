import Separation

noncomputable section
namespace Apart
open Twin Finset Filter Topology
open scoped Classical

def exceptional (δ τ : ℝ) (n : ℕ) :=
  (box n).filter (fun p => τ < (n:ℝ)^2 * |gap δ n p|)

def LocalLimit (δ : ℝ) : Prop := ∀ τ : ℝ, 0 < τ → negligible (exceptional δ τ)

def mass (δ : ℝ) (n : ℕ) := ∑ p ∈ box n, |gap δ n p|

theorem scale_exact (δ : ℝ) (n : ℕ) (p : ℕ × ℕ) :
    (n:ℝ)^2 * |gap δ n p| = (n:ℝ)^4 *
    |detBlock n (cut δ n) p.1 p.2 - model n (cut δ n) p.1 p.2| := by
  rw [gap,abs_mul,abs_of_nonneg (sq_nonneg _)]
  ring

theorem comparison_mass {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/400) :
    ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, 0 < τ →
    mass δ n ≤ τ + C δ * ((exceptional δ τ n).card / (n:ℝ)^2) := by
  filter_upwards [gap_bound hd hu,eventually_gt_atTop 0] with n hg hn
  intro τ ht
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hc : 0 < C δ := by unfold C; positivity
  have he : mass δ n ≤ ∑ p ∈ box n, (τ/(n:ℝ)^2 +
      if τ < (n:ℝ)^2 * |gap δ n p| then C δ / (n:ℝ)^2 else 0) := by
    refine sum_le_sum fun p hp => ?_
    split
    next => exact (hg p hp).trans (le_add_of_nonneg_left (by positivity))
    next h =>
      rw [add_zero,le_div_iff₀ (by positivity),mul_comm]
      exact le_of_not_gt h
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul] at he
  refine he.trans (add_le_add ?_ ?_)
  · have e : ((box n).card:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast box_size hn
    exact (mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ τ/(n:ℝ)^2)).trans_eq (by field_simp)
  · unfold exceptional
    exact le_of_eq (by ring)

theorem local_mass {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/400) (h : LocalLimit δ) :
    Tendsto (mass δ) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have ha : 0 < ε/2 := by positivity
  have ht := (h _ ha).const_mul (C δ)
  rw [mul_zero] at ht
  filter_upwards [comparison_mass hd hu,ht.eventually (gt_mem_nhds ha)] with n hn hb
  have hp : 0 ≤ mass δ n := sum_nonneg fun _ _ => abs_nonneg _
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hp]
  exact (hn _ ha).trans_lt (by linarith)

theorem mass_local {δ : ℝ} (h : Tendsto (mass δ) atTop (𝓝 0)) : LocalLimit δ := by
  intro τ ht
  have hh := h.div_const τ
  rw [zero_div] at hh
  unfold negligible
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h' : (0:ℝ) < n := by exact_mod_cast hn
  have e : ∑ _ ∈ exceptional δ τ n, τ ≤ (n:ℝ)^2 * mass δ n := by
    unfold mass
    rw [mul_sum]
    refine (sum_le_sum (s := exceptional δ τ n) (g := fun p => (n:ℝ)^2*|gap δ n p|)
      (fun _ hp => (mem_filter.mp hp).2.le)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  rw [sum_const,nsmul_eq_mul] at e
  rw [div_le_div_iff₀ (by positivity) ht,mul_comm (mass δ n)]
  exact e

theorem local_cells {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/400) (h : LocalLimit δ) :
    CellLimits δ := by
  intro m _ c _ _ _
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (local_mass hd hu h)
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  exact Eventually.of_forall fun n => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _))

end Apart
