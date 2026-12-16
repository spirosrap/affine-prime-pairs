import ShortDecay

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

def mixedBlock (n t s : ℕ) := average n fun F =>
  shortW n t F * balancedW n s (F+1) +
  balancedW n t F * shortW n s (F+1) +
  balancedW n t F * balancedW n s (F+1)

def mixedTotal (n : ℕ) := form (J n) (w n) (mixedBlock n)

theorem mixed_identity {n t s : ℕ} (hn : 100 ≤ n) (ht : t ∈ J n) (hs : s ∈ J n) :
    B n t s = shortBlock n t s + mixedBlock n t s := by
  rw [B,block,shortBlock,shortCross,mixedBlock,average,average,average,← add_div,← sum_add_distrib]
  refine congrArg (fun x : ℝ => x / q n) ?_
  refine sum_congr rfl fun F _ => ?_
  rw [b_balanced (split_cut hn ht).2.1,b_balanced (split_cut hn hs).2.1]
  unfold shortW balancedW
  ring

theorem smooth_mixed {n : ℕ} (hn : 100 ≤ n) :
    smooth n = shortTotal n + mixedTotal n := by
  have h : smooth n = form (J n) (w n) (B n) := by
    rw [form_restrict]
    unfold B
    rw [form_block]
    simp only [smooth,H,one_mul]
  rw [h,shortTotal,mixedTotal,form,form,form,← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun s hs => ?_
  rw [mixed_identity hn ht hs,mul_add]

theorem mixed_error {n : ℕ} (hn : 100 ≤ n) :
    |normalized n - partialS n - (deleted n + mixedTotal n)| ≤
      32*((n:ℝ)^2 / 2^n) + 4*((n:ℝ)^2 / 27^n) + (n:ℝ)^6 / (4:ℝ)^(n/50) := by
  have h := (abs_add_le _ _).trans (add_le_add (finite_reduction (by omega : 0 < n))
    (shortTotal_bound hn))
  rw [smooth_mixed hn] at h
  convert h using 2
  ring

theorem full_iff_mixed_high :
    Full ↔ Tendsto (fun n => deleted n + mixedTotal n) atTop (𝓝 0) := by
  have e : (fun n => deleted n + smooth n) =ᶠ[atTop]
      (fun n => deleted n + mixedTotal n + shortTotal n) := by
    filter_upwards [eventually_ge_atTop 100] with n hn
    rw [smooth_mixed hn]
    ring
  rw [full_iff_high,tendsto_congr' e]
  constructor
  · intro h
    simpa using h.sub shortTotal_limit
  · intro h
    simpa using h.add shortTotal_limit

def MixedCancellation : Prop := Tendsto mixedTotal atTop (𝓝 0)

theorem full_iff_mixed (hd : HighDeletion) : Full ↔ MixedCancellation := by
  rw [full_iff_mixed_high,MixedCancellation]
  constructor
  · intro h
    simpa using h.sub (deletion_limit hd)
  · intro h
    simpa using (deletion_limit hd).add h

end Twin
