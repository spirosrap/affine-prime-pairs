import LowLimit

noncomputable section
namespace Twin
open Filter Topology

/-- The exact two contributions still needed in combination, with no analytic premises. -/
theorem full_iff_high :
    Full ↔ Tendsto (fun n => deleted n + smooth n) atTop (𝓝 0) := by
  have e : corr =ᶠ[atTop] (fun n => low n + (deleted n + smooth n)) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [split_exact hn,add_assoc]
  rw [full_iff_corr,tendsto_congr' e]
  constructor
  · intro h
    simpa using h.sub low_limit
  · intro h
    simpa using low_limit.add h

theorem full_iff_smooth (hd : HighDeletion) :
    Full ↔ Tendsto smooth atTop (𝓝 0) :=
  full_iff_smooth_of_limits low_limit hd

theorem full_iff_rough (hd : HighDeletion) (ht : SmallFactorTail) :
    Full ↔ RoughCancellation :=
  (full_iff_smooth hd).trans (smooth_iff_rough ht)

/-- Diagnostic implication, all three premises remain obligations. -/
theorem conditional_full (hd : HighDeletion) (ht : SmallFactorTail)
    (hc : RoughCancellation) : Full := (full_iff_rough hd ht).mpr hc

theorem conditional_subsequence (hd : HighDeletion) (ht : SmallFactorTail)
    (hc : SubsequenceCancellation) : Full :=
  (full_iff_smooth hd).mpr (smooth_from_subsequence ht hc)

end Twin
