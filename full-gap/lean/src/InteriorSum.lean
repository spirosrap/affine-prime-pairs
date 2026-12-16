import OrderedExpansion

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

theorem marks_card {n t s : ℕ} (hn : 0 < n) (ht : t ∈ J n) (hs : s ∈ J n) :
    (crtMarks n t s).card ≤ n^4 := by
  have h (a : ℕ) (ha : a ∈ J n) : (longPairs n a).card ≤ n*n := by
    have hr := J_range hn ha
    have he : (longDegrees n a).card ≤ n := (card_filter_le _ _).trans
      ((card_range _).trans_le (by omega))
    rw [longPairs,card_product]
    exact Nat.mul_le_mul he he
  refine (card_filter_le _ _).trans ?_
  rw [marks,card_product,show n^4 = n*n*(n*n) by ring]
  exact Nat.mul_le_mul (h _ ht) (h _ hs)

theorem within_bound {n t s : ℕ} (hn : 100 ≤ n) (ht : t ∈ J n) (hs : s ∈ J n) :
    |withinBlock n t s| ≤ (n:ℝ)^4 * (9/(4:ℝ)^(n/50)) := by
  rw [withinBlock]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (g := fun _ => 9/(4:ℝ)^(n/50)) ?_).trans ?_)
  · intro x hx
    obtain ⟨a,b'⟩ := mem_filter.mp hx
    obtain ⟨u,v⟩ := mem_product.mp (mem_product.mp a).1
    exact interior_ordered hn ht hs (mem_filter.mp u).2 (mem_filter.mp v).2 b'
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast marks_card (by omega : 0 < n) ht hs) (by positivity)

def withinTotal (n : ℕ) := form (J n) (w n) (withinBlock n)
def restTotal (n : ℕ) := form (J n) (w n) (restBlock n)

theorem mixed_partition (n : ℕ) :
    mixedTotal n = withinTotal n + restTotal n := by
  rw [mixedTotal,withinTotal,restTotal,form,form,form,← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [mixed_refined,mul_add]

theorem withinTotal_bound {n : ℕ} (hn : 100 ≤ n) :
    |withinTotal n| ≤ 9*((n:ℝ)^8 / (4:ℝ)^(n/50)) := by
  have hp : 0 < n := by omega
  rw [withinTotal,form,← sum_product']
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ =>
    (n:ℝ)^2 * ((n:ℝ)^4 * (9/(4:ℝ)^(n/50)))) ?_).trans ?_)
  · intro p h
    obtain ⟨ht,hs⟩ := mem_product.mp h
    have hw (i : ℕ) (hi : i ∈ J n) : |w n i| ≤ n := by
      rw [w_scale hp,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_of_le_one_right (by positivity) (f_bound hi)
    rw [abs_mul,abs_mul,pow_two]
    exact mul_le_mul (mul_le_mul (hw _ ht) (hw _ hs) (abs_nonneg _) (by positivity))
      (within_bound hn ht hs) (abs_nonneg _) (by positivity)
  · rw [sum_const,nsmul_eq_mul]
    have hc : ((box n).card:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast box_size hp
    exact (mul_le_mul_of_nonneg_right hc (by positivity :
      0 ≤ (n:ℝ)^2 * ((n:ℝ)^4 * (9/(4:ℝ)^(n/50))))).trans_eq (by ring)

theorem withinTotal_limit : Tendsto withinTotal atTop (𝓝 0) := by
  have he : Tendsto (fun n : ℕ => n/50) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (50*b)] with n hn
    omega
  have h := ((tendsto_pow_const_div_const_pow_of_one_lt 8
    (by norm_num : (1:ℝ) < 4)).comp he).const_mul (9*(100:ℝ)^8)
  rw [mul_zero] at h
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 100] with n hn
  have hh : (n:ℝ) ≤ 100*↑(n/50) := by exact_mod_cast (show n ≤ 100*(n/50) by omega)
  refine (withinTotal_bound hn).trans ?_
  simp only [Function.comp_apply,mul_assoc,← mul_div_assoc,← mul_pow]
  gcongr

theorem full_iff_rest :
    Full ↔ Tendsto (fun n => deleted n + restTotal n) atTop (𝓝 0) := by
  have e : (fun n => deleted n + mixedTotal n) =
      (fun n => deleted n + restTotal n + withinTotal n) := by
    funext n
    rw [mixed_partition]
    ring
  rw [full_iff_mixed_high,e]
  constructor
  · intro h
    simpa using h.sub withinTotal_limit
  · intro h
    simpa using h.add withinTotal_limit

theorem strip_example {m : ℕ} (hm : 0 < m) :
    6800*m ∈ J (10000*m) ∧
    ((896*m,896*m),(896*m,896*m)) ∈ crtMarks (10000*m) (6800*m) (6800*m) ∧
    ((1000*m,1000*m),(1000*m,1000*m)) ∈ marks (10000*m) (6800*m) (6800*m) ∧
    ¬ inside (10000*m) (6800*m) (6800*m) ((1000*m,1000*m),(1000*m,1000*m)) := by
  have h : frac (10000*m) (6800*m) = 0.68 := by
    unfold frac
    push_cast
    field_simp
    norm_num
  simp only [J,mem_filter,mem_range,h,crtMarks,marks,longPairs,mem_product,longDegrees,
    inside,splitAtDegree]
  norm_num
  omega

end Twin
