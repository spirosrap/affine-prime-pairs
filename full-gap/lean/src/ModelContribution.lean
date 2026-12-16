import Comparison

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

def weight (n : ℕ) (p : ℕ × ℕ) : ℝ := f (frac n p.1) * f (frac n p.2)
def predicted (δ : ℝ) (n : ℕ) (p : ℕ × ℕ) : ℝ :=
  (n:ℝ)^2 * (weight n p * model n (cut δ n) p.1 p.2)
def gap (δ : ℝ) (n : ℕ) (p : ℕ × ℕ) : ℝ :=
  (n:ℝ)^2 * (detBlock n (cut δ n) p.1 p.2 - model n (cut δ n) p.1 p.2)
def integrate (δ : ℝ) (g : ℕ → ℕ × ℕ → ℝ) (n : ℕ) :=
  ∑ p ∈ box n, g n p * gap δ n p
def prediction (δ : ℝ) (n : ℕ) := ∑ p ∈ box n, predicted δ n p

theorem comparison_identity (δ : ℝ) (n : ℕ) :
    signedSum δ n = integrate δ weight n + prediction δ n := by
  rw [box_sum,integrate,prediction,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  unfold term gap predicted weight
  ring

theorem weight_le {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ box n) : |weight n p| ≤ 1 := by
  obtain ⟨hj,hk⟩ := mem_product.mp hp
  rw [weight,abs_mul]
  exact mul_le_one₀ (f_bound hj) (abs_nonneg _) (f_bound hk)

theorem box_majorant {n : ℕ} (hn : 0 < n) (g : ℕ × ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ p ∈ box n, |g p| ≤ c/(n:ℝ)^2) :
    (∑ p ∈ box n, |g p|) ≤ c := by
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have he : ((box n).card:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast box_size hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ c/(n:ℝ)^2)).trans_eq
    (by field_simp)

theorem model_total {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/400) :
    ∀ᶠ n : ℕ in atTop, (∑ p ∈ box n, |predicted δ n p|) ≤ 602176*δ^2 := by
  filter_upwards [eventually_gt_atTop 0,model_block hd hu] with n hn h
  apply box_majorant hn _ (by positivity)
  intro p hp
  obtain ⟨hj,hk⟩ := mem_product.mp hp
  rw [predicted,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _)]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  calc
    _ ≤ (n:ℝ)^2 * (1 * (602176*δ^2/(n:ℝ)^4)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (weight_le hp) (h _ hj _ hk)
        (abs_nonneg _) zero_le_one) (sq_nonneg _)
    _ = _ := by field_simp

theorem gap_bound {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/400) :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ box n,
      |gap δ n p| ≤ (128/δ^4 + 602176*δ^2) / (n:ℝ)^2 := by
  filter_upwards [eventually_gt_atTop 0,model_block hd hu,cp_ten hd hu] with n hn h e
  intro p hp
  obtain ⟨hj,hk⟩ := mem_product.mp hp
  have hl : δ*n ≤ (cut δ n:ℝ) := Nat.le_ceil _
  have h' : (0:ℝ) < n := by exact_mod_cast hn
  have a := (e _ hj _ hk).trans (show 128/(cut δ n:ℝ)^4 ≤ 128/(δ*n)^4 by gcongr)
  rw [gap,abs_mul,abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ (n:ℝ)^2*(128/(δ*n)^4 + 602176*δ^2/(n:ℝ)^4) :=
      mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add a (h _ hj _ hk))) (sq_nonneg _)
    _ = _ := by field_simp

/-- Sufficient at arbitrarily small fixed positive deltas. -/
def weighted_comparison : Prop := ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ δ < η ∧
  Tendsto (integrate δ weight) atTop (𝓝 0)

theorem comparison_suffices (h : weighted_comparison) : SubsequenceCancellation := by
  intro ε he η hη
  obtain ⟨δ,hd,hb,hc⟩ := h (min η (min (1/400) (ε/1204352))) (by positivity)
  obtain ⟨hu,hv⟩ := lt_min_iff.mp hb
  obtain ⟨hδ,hε⟩ := lt_min_iff.mp hv
  refine ⟨δ,hd,hu,?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hc (ε/2) (by positivity),model_total hd hδ] with n hn ht
  rw [Real.dist_eq,sub_zero] at hn
  have h' : |prediction δ n| ≤ 602176*δ^2 := (abs_sum_le_sum_abs _ _).trans ht
  rw [comparison_identity]
  exact (abs_add_le _ _).trans_lt (by nlinarith)

end Twin
