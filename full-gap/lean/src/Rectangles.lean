import Sampling

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

def bucket (m n : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (idx m (frac n p.1),idx m (frac n p.2))
def cells (m : ℕ) := range m ×ˢ range m
def height (m : ℕ) (c : ℕ × ℕ) := f (frac m c.1) * f (frac m c.2)
def cellSum (δ : ℝ) (m : ℕ) (c : ℕ × ℕ) (n : ℕ) :=
  ∑ p ∈ box n with bucket m n p = c, gap δ n p

theorem mem_cell {m n : ℕ} (hm : 0 < m) {p : ℕ × ℕ} (h : p ∈ box n) :
    bucket m n p ∈ cells m := by
  obtain ⟨a,b⟩ := mem_product.mp h
  exact mem_product.mpr
    ⟨mem_range.mpr (idx_range hm (frac_box a).1 (frac_box a).2),
     mem_range.mpr (idx_range hm (frac_box b).1 (frac_box b).2)⟩

theorem grid_interval {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : 0 ≤ x) (i : ℕ) :
    idx m x = i ↔ frac m i ≤ x ∧ x < frac m (i+1) := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  rw [idx,Nat.floor_eq_iff (by positivity),frac,frac,div_le_iff₀ hp,lt_div_iff₀ hp,
    Nat.cast_add,Nat.cast_one]

theorem support_f {x : ℝ} (h : f x ≠ 0) : 0.599 < x ∧ x < 0.864 := by
  constructor
  · by_contra! e
    apply h
    rw [f,window,step_zero (by linarith),zero_mul,mul_zero]
  · by_contra! e
    apply h
    rw [f,window,step_zero (u := (0.864-x)*1000) (by linarith),mul_zero,mul_zero]

def interior (m i : ℕ) := 0.599 < frac m i ∧ frac m (i+1) ≤ 0.864

theorem active_cell {m i : ℕ} (hm : 0 < m) (hi : f (frac (1000*m) i) ≠ 0) :
    interior (1000*m) i := by
  obtain ⟨a,b⟩ := support_f hi
  refine ⟨a,?_⟩
  have h : (0:ℝ) < ↑(1000*m:ℕ) := by positivity
  rw [frac,div_lt_iff₀ h] at b
  rw [frac,div_le_iff₀ h]
  push_cast at b ⊢
  have he : i < 864*m := by exact_mod_cast (show (i:ℝ) < 864*m by linarith)
  have hh : (i:ℝ)+1 ≤ 864*m := by exact_mod_cast (show i+1 ≤ 864*m by omega)
  linarith

theorem grid_identity (δ : ℝ) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    integrate δ (gridWeight m) n = ∑ c ∈ cells m, height m c * cellSum δ m c n := by
  have h := sum_fiberwise_of_maps_to (s := box n) (t := cells m) (g := bucket m n)
    (fun _ hp => mem_cell hm hp) (fun p => gridWeight m n p * gap δ n p)
  rw [integrate,← h]
  refine sum_congr rfl fun c _ => ?_
  rw [cellSum,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [← (mem_filter.mp hp).2]
  rfl

/-- A countable grid subfamily of CP (10a), for one fixed real δ. -/
def CellLimits (δ : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ c ∈ cells (1000*m),
    interior (1000*m) c.1 → interior (1000*m) c.2 →
    Tendsto (cellSum δ (1000*m) c) atTop (𝓝 0)

def RectangleComparison : Prop := ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ δ < η ∧ CellLimits δ

theorem fixed_grid {δ : ℝ} (h : CellLimits δ) {m : ℕ} (hm : 0 < m) :
    Tendsto (integrate δ (gridWeight (1000*m))) atTop (𝓝 0) := by
  let l := 1000*m
  have ht (c : ℕ × ℕ) (hc : c ∈ cells l) :
      Tendsto (fun n => height l c * cellSum δ l c n) atTop (𝓝 0) := by
    by_cases e : height l c = 0
    · simp [e]
    · obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp e
      have hv := (h m hm c hc (active_cell hm h₁) (active_cell hm h₂)).const_mul (height l c)
      rw [mul_zero] at hv
      exact hv
  have hh := tendsto_finset_sum (a := fun _ => (0:ℝ)) (cells l) ht
  rw [sum_const_zero] at hh
  exact hh.congr' (Eventually.of_forall fun n => (grid_identity δ
    (show 0 < l by unfold l; omega) n).symm)

theorem grid_approximation {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/400)
    {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∀ᶠ n in atTop,
      |integrate δ weight n - integrate δ (gridWeight (1000*m)) n| ≤ ε := by
  let c := 128/δ^4 + 602176*δ^2
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨m,hm,hw⟩ := uniform_grid (ε/c) (by positivity)
  refine ⟨m,hm,?_⟩
  filter_upwards [gap_bound hd hu,eventually_gt_atTop 0] with n h hn
  rw [integrate,integrate,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (box_majorant hn _ he.le ?_)
  intro p hp
  rw [← sub_mul,abs_mul]
  calc
    _ ≤ (ε/c)*(c/(n:ℝ)^2) :=
      mul_le_mul (hw n p hp) (h p hp) (abs_nonneg _) (by positivity)
    _ = _ := by field_simp

theorem rectangular_limit {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/400) (h : CellLimits δ) :
    Tendsto (integrate δ weight) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨m,hm,hs⟩ := grid_approximation hd hu (show 0 < ε/2 by positivity)
  filter_upwards [hs,Metric.tendsto_nhds.mp (fixed_grid h hm) (ε/2) (by positivity)]
    with n hn hh
  rw [Real.dist_eq,sub_zero] at hh ⊢
  have ht := abs_add_le (integrate δ weight n - integrate δ (gridWeight (1000*m)) n)
    (integrate δ (gridWeight (1000*m)) n)
  rw [sub_add_cancel] at ht
  linarith

theorem rectangles_suffice (h : RectangleComparison) : weighted_comparison := by
  intro η hη
  obtain ⟨δ,hd,hu,hc⟩ := h (min η (1/400)) (by positivity)
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hu
  exact ⟨δ,hd,ha,rectangular_limit hd hb hc⟩

theorem conditional_rectangles (hd : HighDeletion) (ht : SmallFactorTail)
    (hc : RectangleComparison) : Full :=
  conditional_subsequence hd ht (comparison_suffices (rectangles_suffice hc))

end Twin
