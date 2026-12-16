import TailEstimate

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

theorem tailTotal_bound {n : ℕ} (hn : 100 ≤ n) :
    |tailTotal n| ≤ 9*((n:ℝ)^8 / (2:ℝ)^(n/50)) := by
  have hp : 0 < n := by omega
  rw [tailTotal,form,← sum_product']
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ =>
    (n:ℝ)^2 * ((n:ℝ)^4 * (9/(2:ℝ)^(n/50)))) ?_).trans ?_)
  · intro p h
    obtain ⟨ht,hs⟩ := mem_product.mp h
    have hw (i : ℕ) (hi : i ∈ J n) : |w n i| ≤ n := by
      rw [w_scale hp,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_of_le_one_right (by positivity) (f_bound hi)
    rw [abs_mul,abs_mul,pow_two]
    exact mul_le_mul (mul_le_mul (hw _ ht) (hw _ hs) (abs_nonneg _) (by positivity))
      (tailBlock_bound hn ht hs) (abs_nonneg _) (by positivity)
  · rw [sum_const,nsmul_eq_mul]
    have hc : ((box n).card:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast box_size hp
    exact (mul_le_mul_of_nonneg_right hc (by positivity :
      0 ≤ (n:ℝ)^2 * ((n:ℝ)^4 * (9/(2:ℝ)^(n/50))))).trans_eq (by ring)

theorem tailTotal_limit : Tendsto tailTotal atTop (𝓝 0) := by
  have he : Tendsto (fun n : ℕ => n/50) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (50*b)] with n hn
    omega
  have h := ((tendsto_pow_const_div_const_pow_of_one_lt 8
    (by norm_num : (1:ℝ) < 2)).comp he).const_mul (9*(100:ℝ)^8)
  rw [mul_zero] at h
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 100] with n hn
  have hh : (n:ℝ) ≤ 100*↑(n/50) := by exact_mod_cast (show n ≤ 100*(n/50) by omega)
  refine (tailTotal_bound hn).trans ?_
  simp only [Function.comp_apply,mul_assoc,← mul_div_assoc,← mul_pow]
  gcongr

theorem full_iff_far :
    Full ↔ Tendsto (fun n => deleted n + farTotal n) atTop (𝓝 0) := by
  have e : (fun n => deleted n + outsideTotal n) =
      (fun n => deleted n + farTotal n + tailTotal n) := by
    funext n
    rw [outside_split_total]
    ring
  rw [full_iff_outside,e]
  constructor
  · intro h
    simpa using h.sub tailTotal_limit
  · intro h
    simpa using h.add tailTotal_limit

theorem far_error {n : ℕ} (hn : 100 ≤ n) :
    |normalized n - partialS n - (deleted n + farTotal n)| ≤
      32*((n:ℝ)^2 / 2^n) + 4*((n:ℝ)^2 / 27^n) + (n:ℝ)^6 / (4:ℝ)^(n/50) +
        27*((n:ℝ)^8 / (4:ℝ)^(n/50)) + 9*((n:ℝ)^8 / (2:ℝ)^(n/50)) := by
  have h := (abs_add_le _ _).trans (add_le_add (outside_error hn) (tailTotal_bound hn))
  rw [outside_split_total] at h
  convert h using 2
  ring

def FarCancellation : Prop := Tendsto farTotal atTop (𝓝 0)

theorem full_iff_far_of_deletion (hd : HighDeletion) : Full ↔ FarCancellation := by
  rw [full_iff_far,FarCancellation]
  constructor
  · intro h
    simpa using h.sub (deletion_limit hd)
  · intro h
    simpa using (deletion_limit hd).add h

theorem tail_example {m : ℕ} (hm : 0 < m) :
    let n := 10000*m
    let t := 6800*m
    let i := 896*m
    let j := 1000*m
    t ∈ J n ∧ ((i,j),(i,i)) ∈ marks n t t ∧
      ¬ inside n t t ((i,j),(i,i)) ∧ rowFit n t t (i,i) i ∧
      ((j,j),(j,j)) ∈ marks n t t ∧ ¬ rowFit n t t (j,j) j ∧
      i+j ≤ t ∧ j+j ≤ t := by
  have h := strip_example hm
  dsimp only
  refine ⟨h.1,?_,?_,?_,h.2.2.1,?_,by omega,by omega⟩ <;>
    simp only [rowFit,inside,marks,longPairs,mem_product,longDegrees,mem_filter,mem_range,
      splitAtDegree] <;> omega

end Twin
