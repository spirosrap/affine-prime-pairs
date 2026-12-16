import MixedEstimate

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

theorem coveredTotal_bound {n : ℕ} (hn : 100 ≤ n) :
    |coveredTotal n| ≤ 27*((n:ℝ)^8 / (4:ℝ)^(n/50)) := by
  have hp : 0 < n := by omega
  rw [coveredTotal,form,← sum_product']
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ =>
    (n:ℝ)^2 * ((n:ℝ)^4 * (27/(4:ℝ)^(n/50)))) ?_).trans ?_)
  · intro p h
    obtain ⟨ht,hs⟩ := mem_product.mp h
    have hw (i : ℕ) (hi : i ∈ J n) : |w n i| ≤ n := by
      rw [w_scale hp,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_of_le_one_right (by positivity) (f_bound hi)
    rw [abs_mul,abs_mul,pow_two]
    exact mul_le_mul (mul_le_mul (hw _ ht) (hw _ hs) (abs_nonneg _) (by positivity))
      (covered_bound hn ht hs) (abs_nonneg _) (by positivity)
  · rw [sum_const,nsmul_eq_mul]
    have hc : ((box n).card:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast box_size hp
    exact (mul_le_mul_of_nonneg_right hc (by positivity :
      0 ≤ (n:ℝ)^2 * ((n:ℝ)^4 * (27/(4:ℝ)^(n/50))))).trans_eq (by ring)

theorem coveredTotal_limit : Tendsto coveredTotal atTop (𝓝 0) := by
  have he : Tendsto (fun n : ℕ => n/50) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (50*b)] with n hn
    omega
  have h := ((tendsto_pow_const_div_const_pow_of_one_lt 8
    (by norm_num : (1:ℝ) < 4)).comp he).const_mul (27*(100:ℝ)^8)
  rw [mul_zero] at h
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 100] with n hn
  have hh : (n:ℝ) ≤ 100*↑(n/50) := by exact_mod_cast (show n ≤ 100*(n/50) by omega)
  refine (coveredTotal_bound hn).trans ?_
  simp only [Function.comp_apply,mul_assoc,← mul_div_assoc,← mul_pow]
  gcongr

theorem full_iff_outside :
    Full ↔ Tendsto (fun n => deleted n + outsideTotal n) atTop (𝓝 0) := by
  have e : (fun n => deleted n + mixedTotal n) =
      (fun n => deleted n + outsideTotal n + coveredTotal n) := by
    funext n
    rw [mixed_split_total]
    ring
  rw [full_iff_mixed_high,e]
  constructor
  · intro h
    simpa using h.sub coveredTotal_limit
  · intro h
    simpa using h.add coveredTotal_limit

theorem outside_error {n : ℕ} (hn : 100 ≤ n) :
    |normalized n - partialS n - (deleted n + outsideTotal n)| ≤
      32*((n:ℝ)^2 / 2^n) + 4*((n:ℝ)^2 / 27^n) + (n:ℝ)^6 / (4:ℝ)^(n/50) +
        27*((n:ℝ)^8 / (4:ℝ)^(n/50)) := by
  have h := (abs_add_le _ _).trans (add_le_add (mixed_error hn) (coveredTotal_bound hn))
  rw [mixed_split_total] at h
  convert h using 2
  ring

def OutsideCancellation : Prop := Tendsto outsideTotal atTop (𝓝 0)

theorem full_iff_outside_of_deletion (hd : HighDeletion) : Full ↔ OutsideCancellation := by
  rw [full_iff_outside,OutsideCancellation]
  constructor
  · intro h
    simpa using h.sub (deletion_limit hd)
  · intro h
    simpa using (deletion_limit hd).add h

end Twin
