import ModelContribution

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

theorem bump_bound (u : ℝ) : |bump u| ≤ |u| := by
  by_cases h : 0 < u
  · have he := Real.add_one_le_exp (1/u)
    rw [bump,if_pos h,abs_of_pos (Real.exp_pos _),abs_of_pos h,neg_div,Real.exp_neg,
      inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have hh := mul_le_mul_of_nonneg_right he h.le
    rw [add_mul,div_mul_cancel₀ _ h.ne'] at hh
    linarith
  · simp [bump,h]

theorem bump_continuous : Continuous bump := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases lt_trichotomy x 0 with h | h | h
  · have e : (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝 x] bump := by
      filter_upwards [gt_mem_nhds h] with y hy
      exact (if_neg (not_lt.mpr (le_of_lt hy)) : bump y = 0).symm
    exact continuousAt_const.congr_of_eventuallyEq e.symm
  · subst x
    rw [Metric.continuousAt_iff]
    intro ε he
    refine ⟨ε,he,?_⟩
    intro y hy
    rw [Real.dist_eq,sub_zero] at hy
    rw [Real.dist_eq,show bump 0 = 0 by simp [bump],sub_zero]
    exact (bump_bound y).trans_lt hy
  · have e : (fun u : ℝ => Real.exp (-1/u)) =ᶠ[𝓝 x] bump := by
      filter_upwards [lt_mem_nhds h] with y hy
      exact (if_pos hy : bump y = Real.exp (-1/y)).symm
    have hc : ContinuousAt (fun u : ℝ => Real.exp (-1/u)) x :=
      Real.continuous_exp.continuousAt.comp
        (continuousAt_const.div continuousAt_id h.ne')
    exact hc.congr_of_eventuallyEq e.symm

theorem step_continuous : Continuous step := by
  apply bump_continuous.div (bump_continuous.add
    (bump_continuous.comp (continuous_const.sub continuous_id)))
  intro x
  change bump x + bump (1-x) ≠ 0
  have hb (y : ℝ) : 0 ≤ bump y := by unfold bump; split <;> positivity
  have hp (y : ℝ) (h : 0 < y) : 0 < bump y := by
    rw [bump,if_pos h]
    exact Real.exp_pos _
  by_cases h : 0 < x
  · exact (add_pos_of_pos_of_nonneg (hp x h) (hb _)).ne'
  · exact (add_pos_of_nonneg_of_pos (hb _) (hp _ (by linarith : 0 < 1-x))).ne'

theorem f_continuous : Continuous f := by
  have hw : Continuous window :=
    (step_continuous.comp ((continuous_id.sub continuous_const).mul continuous_const)).mul
      (step_continuous.comp ((continuous_const.sub continuous_id).mul continuous_const))
  exact (continuous_id.sub continuous_const).mul hw

def idx (m : ℕ) (x : ℝ) := ⌊x*m⌋₊
def sample (m : ℕ) (x : ℝ) := f (frac m (idx m x))
def gridWeight (m n : ℕ) (p : ℕ × ℕ) :=
  sample m (frac n p.1) * sample m (frac n p.2)

theorem idx_range {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    idx m x < m := by
  rw [idx,Nat.floor_lt (by positivity)]
  exact mul_lt_of_lt_one_left (by positivity) hx'

theorem frac_box {n j : ℕ} (hj : j ∈ J n) :
    0 ≤ frac n j ∧ frac n j < 1 := by
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hj
  constructor <;> linarith

theorem sample_range {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ frac m (idx m x) ∧ frac m (idx m x) ≤ x ∧ x < frac m (idx m x)+1/m := by
  have h : (0:ℝ) < m := by exact_mod_cast hm
  unfold frac idx
  rw [← add_div,div_le_iff₀ h,lt_div_iff₀ h]
  exact ⟨by positivity,Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩

theorem f_unit {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) : |f x| ≤ 1 := by
  have hb := window_bounds x
  rw [f,abs_mul,abs_of_nonneg hb.1]
  exact mul_le_one₀ (abs_le.mpr (by constructor <;> linarith [h.1,h.2])) hb.1 hb.2

theorem uniform_grid (ε : ℝ) (he : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∀ n, ∀ p ∈ box n,
      |weight n p - gridWeight (1000*m) n p| ≤ ε := by
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Set.Icc (0:ℝ) 1) f_continuous.continuousOn
  obtain ⟨ρ,hρ,H⟩ := Metric.uniformContinuousOn_iff.mp huc (ε/2) (by positivity)
  obtain ⟨m,hm⟩ := exists_nat_gt (1/ρ)
  have hp : 0 < m := by exact_mod_cast (show (0:ℝ) < m by exact lt_trans (by positivity) hm)
  let l := 1000*m
  have hl : 0 < l := by unfold l; omega
  have hr : 1/(l:ℝ) < ρ := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hρ] at hm
    have hml : (m:ℝ) ≤ l := by exact_mod_cast (show m ≤ l by unfold l; omega)
    linarith [mul_le_mul_of_nonneg_left hml hρ.le]
  have one {n j : ℕ} (hj : j ∈ J n) :
      |f (frac n j) - sample l (frac n j)| ≤ ε/2 ∧ |sample l (frac n j)| ≤ 1 := by
    have h := frac_box hj
    have e := sample_range hl h.1
    have hb : frac l (idx l (frac n j)) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨e.1,e.2.1.trans h.2.le⟩
    have ha := H _ ⟨h.1,h.2.le⟩ _ hb (by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr e.2.1)]
      linarith [e.2.2])
    rw [Real.dist_eq] at ha
    exact ⟨ha.le,f_unit hb⟩
  refine ⟨m,hp,?_⟩
  intro n p h
  obtain ⟨hj,hk⟩ := mem_product.mp h
  have e := one hj
  have g := one hk
  let x := frac n p.1
  let y := frac n p.2
  change |f x*f y - sample l x*sample l y| ≤ _
  rw [show f x*f y - sample l x*sample l y =
    (f x-sample l x)*f y + sample l x*(f y-sample l y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have h1 := mul_le_mul e.1 (f_bound hk) (abs_nonneg _) (by positivity)
  have h2 := mul_le_mul e.2 g.1 (abs_nonneg _) zero_le_one
  exact (add_le_add h1 h2).trans (by linarith)

end Twin
