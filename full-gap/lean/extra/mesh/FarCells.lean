import Separation

noncomputable section
namespace Apart
open Twin Finset Filter Topology
open scoped Classical

-- Adapted from the sampling proof in the audited source. Keep all sufficiently fine grids.
theorem fine_grid (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ n, ∀ p ∈ box n,
      |weight n p - gridWeight (1000*m) n p| ≤ ε := by
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Set.Icc (0:ℝ) 1) f_continuous.continuousOn
  obtain ⟨ρ,hρ,H⟩ := Metric.uniformContinuousOn_iff.mp huc (ε/2) (by positivity)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (1/ρ))] with m hm
  change 1/ρ < (m:ℝ) at hm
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


def FarLimits (δ : ℝ) (m : ℕ) := ∀ c ∈ cells (1000*m), far c →
    Twin.interior (1000*m) c.1 → Twin.interior (1000*m) c.2 →
    Tendsto (cellSum δ (1000*m) c) atTop (𝓝 0)

def SparseGrids (δ : ℝ) : Prop := ∀ M : ℕ, ∃ m : ℕ, M < m ∧ FarLimits δ m

def Separated : Prop := ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ δ < η ∧ SparseGrids δ

theorem follows {δ : ℝ} (h : CellLimits δ) : SparseGrids δ := by
  intro M
  obtain ⟨m,hm⟩ := exists_gt M
  refine ⟨m,hm,?_⟩
  intro c hc _ a b
  exact h m (by omega) c hc a b

theorem sampled_identity (δ : ℝ) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    integrate δ (sampled m) n =
      ∑ c ∈ cells m, (if far c then height m c else 0) * cellSum δ m c n := by
  have h := sum_fiberwise_of_maps_to (s := box n) (t := cells m) (g := bucket m n)
    (fun _ hp => mem_cell hm hp) (fun p => sampled m n p * gap δ n p)
  rw [integrate,← h]
  refine sum_congr rfl fun c _ => ?_
  rw [cellSum,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [← (mem_filter.mp hp).2]
  rfl

theorem sampled_limit {δ : ℝ} {m : ℕ} (hm : 0 < m) (h : FarLimits δ m) :
    Tendsto (integrate δ (sampled (1000*m))) atTop (𝓝 0) := by
  let l := 1000*m
  have ht (c : ℕ × ℕ) (hc : c ∈ cells l) :
      Tendsto (fun n => (if far c then height l c else 0) * cellSum δ l c n) atTop (𝓝 0) := by
    by_cases hf : far c
    · by_cases e : height l c = 0
      · simp [hf,e]
      obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp e
      have hv := (h c hc hf (active_cell hm ha) (active_cell hm hb)).const_mul (height l c)
      simpa only [if_pos hf,mul_zero] using hv
    · simp [hf]
  have hh := tendsto_finset_sum (a := fun _ => (0:ℝ)) (cells l) ht
  rw [sum_const_zero] at hh
  exact hh.congr' (Eventually.of_forall fun n => (sampled_identity δ
    (show 0 < l by unfold l; omega) n).symm)

theorem approx {δ ε : ℝ} (hd : 0 < δ) (hu : δ < 1/400) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    |integrate δ weight n - integrate δ (sampled (1000*m)) n| ≤ ε := by
  have hc : 0 < C δ := by unfold C; positivity
  have small := (tendsto_const_div_atTop_nhds_zero_nat (5*C δ)).eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < ε/2))
  filter_upwards [fine_grid (ε/2/C δ) (by positivity),small,eventually_gt_atTop 0] with m hw hsm hm
  have hs : 5*C δ/(↑(1000*m:ℕ):ℝ) ≤ ε/2 := by
    refine le_trans ?_ (le_of_lt hsm)
    change 5*C δ/(↑(1000*m:ℕ):ℝ) ≤ 5*C δ/(m:ℝ)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast (show m ≤ 1000*m by omega))
  filter_upwards [near_bound hd hu,gap_bound hd hu,eventually_ge_atTop (1000*m)]
    with n hb hg hn
  have hn' : 0 < n := by omega
  have hl := (hb (1000*m) (by omega) hn).trans hs
  have ha : |integrate δ weight n - integrate δ (gridWeight (1000*m)) n| ≤ ε/2 := by
    rw [integrate,integrate,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (box_majorant hn' _ (by positivity) ?_)
    intro p hp
    rw [← sub_mul,abs_mul]
    have e : |gap δ n p| ≤ C δ/(n:ℝ)^2 := hg p hp
    exact (mul_le_mul (hw n p hp) e (abs_nonneg _) (by positivity)).trans_eq (by field_simp)
  have ht := abs_add_le (integrate δ weight n - integrate δ (gridWeight (1000*m)) n)
    (integrate δ (gridWeight (1000*m)) n - integrate δ (sampled (1000*m)) n)
  rw [sub_add_sub_cancel] at ht
  linarith

theorem sparse_limit {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/400) (h : SparseGrids δ) :
    Tendsto (integrate δ weight) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨M,hM⟩ := eventually_atTop.1 (approx hd hu (show 0 < ε/2 by positivity))
  obtain ⟨m,hm,hc⟩ := h M
  have ht := sampled_limit (show 0 < m by omega) hc
  filter_upwards [hM m hm.le,Metric.tendsto_nhds.mp ht (ε/2) (by positivity)] with n ha hb
  rw [Real.dist_eq,sub_zero] at hb ⊢
  have hh := abs_add_le (integrate δ weight n - integrate δ (sampled (1000*m)) n)
    (integrate δ (sampled (1000*m)) n)
  rw [sub_add_cancel] at hh
  linarith

theorem sufficient (h : Separated) : weighted_comparison := by
  intro η hη
  obtain ⟨δ,hd,hu,hc⟩ := h (min η (1/400)) (by positivity)
  obtain ⟨a,b⟩ := lt_min_iff.mp hu
  exact ⟨δ,hd,a,sparse_limit hd b hc⟩

theorem conditional (hd : HighDeletion) (ht : SmallFactorTail) (h : Separated) : Full :=
  conditional_subsequence hd ht (comparison_suffices (sufficient h))

end Apart
