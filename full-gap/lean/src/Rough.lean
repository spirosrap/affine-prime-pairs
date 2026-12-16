import Deletion

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

def cut (δ : ℝ) (n : ℕ) : ℕ := ⌈δ*n⌉₊
def signedSum (δ : ℝ) (n : ℕ) : ℝ :=
  (n:ℝ)^2 * form (J n) (fun j => f (frac n j)) (detBlock n (cut δ n))

def discarded (δ : ℝ) (n : ℕ) (F : R) :=
  (1 - sift (cut δ n) F) * (H n F * H n (F+1))

theorem signed_identity (δ : ℝ) {n : ℕ} (hn : 0 < n) :
    signedSum δ n = average n (fun F => sift (cut δ n) F * (H n F * H n (F+1))) := by
  have he : signedSum δ n = form (J n) (w n) (Bz n (cut δ n)) := by
    unfold signedSum form
    simp only [mul_sum]
    refine sum_congr rfl fun j hj => sum_congr rfl fun k _ => ?_
    have h := (mem_filter.mp hj).1
    rw [determinant_identity hn (Nat.le_of_lt_succ (mem_range.mp h)), w_scale hn, w_scale hn]
    ring
  rw [he,form_restrict]
  exact form_block n _ _ _

theorem tail_identity (δ : ℝ) {n : ℕ} (hn : 0 < n) :
    smooth n - signedSum δ n = average n (discarded δ n) := by
  rw [signed_identity δ hn,smooth,average,average,average,← sub_div,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun F _ => ?_
  unfold discarded
  ring

theorem abs_tail_bound (δ : ℝ) {n : ℕ} (hn : 0 < n) :
    |smooth n - signedSum δ n| ≤ average n (fun F => |discarded δ n F|) := by
  rw [tail_identity δ hn,average,abs_div,abs_of_pos (q_pos n)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (q_pos n).le

/-- CP (7). H already includes the factor n. A common constant is essential. -/
def SmallFactorTail : Prop := ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1/400 →
  ∀ᶠ n in atTop, average n (fun F => |discarded δ n F|) ≤ C*δ

/-- CP (9) in epsilon form. The inner threshold may depend on the fixed δ. -/
def RoughCancellation : Prop := ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ η ≤ 1/400 ∧
  ∀ δ : ℝ, 0 < δ → δ < η → ∀ᶠ n in atTop, |signedSum δ n| < ε

/-- Even arbitrarily small good fixed cutoffs would suffice. -/
def SubsequenceCancellation : Prop := ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η →
  ∃ δ : ℝ, 0 < δ ∧ δ < η ∧ ∀ᶠ n in atTop, |signedSum δ n| < ε

theorem rough_subsequence (h : RoughCancellation) : SubsequenceCancellation := by
  intro ε hε η hη
  obtain ⟨u,hu,_,h'⟩ := h ε hε
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min hu hη)
  exact ⟨d,hd,(lt_min_iff.mp hd').2,h' d hd (lt_min_iff.mp hd').1⟩

theorem smooth_from_subsequence (ht : SmallFactorTail) (hc : SubsequenceCancellation) :
    Tendsto smooth atTop (𝓝 0) := by
  obtain ⟨C,hC,ht⟩ := ht
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨d,hd,hu,hs⟩ := hc (ε/2) (by positivity) (min (1/400) (ε/2/C)) (by positivity)
  obtain ⟨hb,hb'⟩ := lt_min_iff.mp hu
  have ha := (lt_div_iff₀ hC).mp hb'
  filter_upwards [eventually_gt_atTop 0,ht d hd hb,hs] with n hn ht' hc'
  rw [Real.dist_eq, sub_zero]
  have he := (abs_tail_bound d hn).trans ht'
  have hi := abs_add_le (smooth n - signedSum d n) (signedSum d n)
  rw [sub_add_cancel] at hi
  linarith

theorem rough_from_smooth (ht : SmallFactorTail) (h : Tendsto smooth atTop (𝓝 0)) :
    RoughCancellation := by
  obtain ⟨C,hC,ht⟩ := ht
  intro ε he
  refine ⟨min (1/400) (ε/2/C),by positivity,min_le_left _ _,?_⟩
  intro d hd hu
  obtain ⟨hb,hb'⟩ := lt_min_iff.mp hu
  have ha := (lt_div_iff₀ hC).mp hb'
  filter_upwards [eventually_gt_atTop 0,ht d hd hb,
    Metric.tendsto_nhds.mp h (ε/2) (by positivity)] with n hn ht' hh
  rw [Real.dist_eq, sub_zero] at hh
  have hi := abs_sub (smooth n) (smooth n - signedSum d n)
  rw [sub_sub_cancel] at hi
  linarith [(abs_tail_bound d hn).trans ht']

theorem smooth_iff_rough (ht : SmallFactorTail) :
    Tendsto smooth atTop (𝓝 0) ↔ RoughCancellation :=
  ⟨rough_from_smooth ht,fun h => smooth_from_subsequence ht (rough_subsequence h)⟩

theorem full_iff_smooth_of_limits (hl : Tendsto low atTop (𝓝 S)) (hd : HighDeletion) :
    Full ↔ Tendsto smooth atTop (𝓝 0) := by
  have e : corr =ᶠ[atTop] (fun n => low n + deleted n + smooth n) :=
    (eventually_gt_atTop 0).mono (fun _ h => split_exact h)
  rw [full_iff_corr,tendsto_congr' e]
  have h := hl.add (deletion_limit hd)
  rw [add_zero] at h
  constructor
  · intro ht
    simpa using ht.sub h
  · intro ht
    simpa using h.add ht

end Twin
