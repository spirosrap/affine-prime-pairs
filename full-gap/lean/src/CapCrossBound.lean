import CapRates

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

theorem fringe_size {n t s : ℕ} :
    (fringe n t s).card ≤ n^4 := by
  have h (i : ℕ) : (capLow i (halfCap n)).card ≤ n*n := by
    apply (card_filter_le _ _).trans
    rw [capBox,card_product,card_range]
    have hh : halfCap n ≤ n := by unfold halfCap; omega
    exact Nat.mul_le_mul hh hh
  apply (card_le_card sdiff_subset).trans
  rw [capRectangle,card_product,show n^4 = n*n*(n*n) by ring]
  exact Nat.mul_le_mul (h t) (h s)

theorem capCross_bound {n t s : ℕ} (hn : 100 ≤ n) (ht : t ∈ J n) (hs : s ∈ J n) :
    |capCross n t s| ≤ (n:ℝ)^4 * (3/2^(n/50)) + (n:ℝ)^2/4^(n/50) := by
  rw [capCross_split hn ht hs]
  refine (abs_add_le _ _).trans (add_le_add ?_ (shortBlock_bound hn ht hs))
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (g := fun _ => 3/(2:ℝ)^(n/50)) (fun _ h => fringe_bound hn ht hs h)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (fringe_size (n := n) (t := t) (s := s))) (by positivity)

theorem capCross_weighted {n : ℕ} (hn : 100 ≤ n) :
    |weightedRegion capCross n| ≤
      4*(n:ℝ)^4 * ((n:ℝ)^4 * (3/2^(n/50)) + (n:ℝ)^2/4^(n/50)) := by
  have hp : 0 < n := by omega
  refine weightedRegion_bound hp (by positivity) ?_
  intro p hp'
  obtain ⟨a,b'⟩ := region_window hp hp'
  exact capCross_bound hn a b'

theorem capCross_weighted_limit : Tendsto (weightedRegion capCross) atTop (𝓝 0) := by
  have ha : Tendsto (fun n : ℕ => n/50) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (50*b)] with n hn
    omega
  have hb := ((tendsto_pow_const_div_const_pow_of_one_lt 8
    (by norm_num : (1:ℝ) < 2)).comp ha).const_mul (12*(100:ℝ)^8)
  have hc := ((tendsto_pow_const_div_const_pow_of_one_lt 6
    (by norm_num : (1:ℝ) < 4)).comp ha).const_mul (4*(100:ℝ)^6)
  have hd := hb.add hc
  rw [mul_zero,mul_zero,zero_add] at hd
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 100] with n hn
  have hh : (n:ℝ) ≤ 100*↑(n/50) := by exact_mod_cast (show n ≤ 100*(n/50) by omega)
  refine (capCross_weighted hn).trans ?_
  simp only [Function.comp_apply]
  calc
    _ = 12*((n:ℝ)^8 / 2^(n/50)) + 4*((n:ℝ)^6 / 4^(n/50)) := by ring
    _ ≤ 12*((100*↑(n/50):ℝ)^8 / 2^(n/50)) +
          4*((100*↑(n/50):ℝ)^6 / 4^(n/50)) := by gcongr
    _ = _ := by ring

end Twin
