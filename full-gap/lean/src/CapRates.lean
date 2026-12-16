import CapWeighted

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

def fifthRate (n : ℕ) := (n:ℝ)^(-(1/5:ℝ))

def FifthBound (g : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, |g n| ≤ C * fifthRate n

def UniformTenth (g : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ p ∈ region n, |g n p.1 p.2| ≤ C / (n:ℝ)^10

def CapTransfer : Prop := FifthBound transferError
def CapLeftProgression : Prop := UniformTenth lowLeft
def CapRightProgression : Prop := UniformTenth lowRight
def CapCrossEstimate : Prop := UniformTenth lowBoth
def CappedCancellation : Prop := Tendsto cappedTotal atTop (𝓝 0)

theorem fifth_limit : Tendsto fifthRate atTop (𝓝 0) := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine (Real.tendsto_exp_atBot.comp
    (h.atTop_mul_const_of_neg (by norm_num : -(1/5:ℝ) < 0))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (Real.rpow_def_of_pos (by positivity : (0:ℝ) < n) _).symm

theorem fifth_tendsto {g : ℕ → ℝ} (h : FifthBound g) : Tendsto g atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := h
  have hv := fifth_limit.const_mul C
  rw [mul_zero] at hv
  exact (tendsto_zero_iff_abs_tendsto_zero g).mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
      (Eventually.of_forall fun _ => abs_nonneg _) hc)

theorem tenth_weighted {g : ℕ → ℕ → ℕ → ℝ} (h : UniformTenth g) :
    FifthBound (weightedRegion g) := by
  obtain ⟨C,hc,he⟩ := h
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,he] with n hn hb
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ha : (n:ℝ)^((1:ℝ)/5) ≤ (n:ℝ)^6 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
  refine (weightedRegion_bound hn (by positivity : 0 ≤ C/(n:ℝ)^10) hb).trans ?_
  rw [fifthRate,Real.rpow_neg hp.le,← div_eq_mul_inv]
  calc
    _ = (4*C)/(n:ℝ)^6 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) ha

theorem capped_rate (ht : CapTransfer) (hl : CapLeftProgression)
    (hr : CapRightProgression) (hc : CapCrossEstimate) :
    FifthBound (fun n => Δ n - cappedTotal n) := by
  obtain ⟨A,a,ha⟩ := ht
  obtain ⟨B',b',hb⟩ := tenth_weighted hl
  obtain ⟨C,c,hc'⟩ := tenth_weighted hr
  obtain ⟨D,d,hd⟩ := tenth_weighted hc
  refine ⟨A+B'+C+D,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 100,ha,hb,hc',hd] with n hn u v x y
  rw [capped_balance hn,add_sub_cancel_right,add_mul,add_mul,add_mul]
  exact (abs_sub _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add u v)) x)) y)

theorem full_iff_capped (ht : CapTransfer) (hl : CapLeftProgression)
    (hr : CapRightProgression) (hc : CapCrossEstimate) :
    Full ↔ CappedCancellation := by
  have h := fifth_tendsto (capped_rate ht hl hr hc)
  rw [full_iff_delta,CappedCancellation]
  constructor
  · intro hh
    simpa using hh.sub h
  · intro hh
    simpa using h.add hh

end Twin
