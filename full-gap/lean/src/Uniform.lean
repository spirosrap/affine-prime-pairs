import Strip

noncomputable section
namespace Review
open Twin Finset Filter Topology
open scoped Classical

theorem uniform_block {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/400)
    {n : ℕ} (hn : 134 ≤ n) {j k : ℕ} (hj : j ∈ J n) (hk : k ∈ J n) :
    |detBlock n (cut δ n) j k| ≤ 128 / (cut δ n:ℝ)^4 := by
  have h : (134:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n:ℝ) := by linarith
  have hlo : 0 < cut δ n := Nat.ceil_pos.mpr (by positivity)
  have hhi : 100 * cut δ n ≤ n := by
    unfold cut
    have he := Nat.ceil_lt_add_one (show 0 ≤ δ*n by positivity)
    exact_mod_cast (show 100*(⌈δ*n⌉₊:ℝ) ≤ n by
      linarith [mul_lt_mul_of_pos_right hu hpos])
  exact abs_det_block (by omega) hlo hj hk hhi

def mass (δ : ℝ) (n : ℕ) (E : Finset (ℕ × ℕ)) :=
  ∑ p ∈ box n ∩ E, |term δ n p|

theorem uniform_mass {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/400)
    {n : ℕ} (hn : 134 ≤ n) (E : Finset (ℕ × ℕ)) :
    mass δ n E ≤ 128 * (E.card / (δ^4 * (n:ℝ)^2)) := by
  have h : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have bound (p : ℕ × ℕ) (hp : p ∈ box n ∩ E) :
      |term δ n p| ≤ 128 / (δ^4 * (n:ℝ)^2) := by
    obtain ⟨hj,hk⟩ := mem_product.mp (mem_inter.mp hp).1
    have hf := mul_le_one₀ (f_bound hj) (abs_nonneg _) (f_bound hk)
    rw [← abs_mul] at hf
    have hl : δ*n ≤ (cut δ n:ℝ) := Nat.le_ceil _
    rw [term,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ (n:ℝ)^2 * (1 * (128/(cut δ n:ℝ)^4)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hf (uniform_block hd hu hn hj hk)
          (abs_nonneg _) zero_le_one) (sq_nonneg _)
      _ ≤ (n:ℝ)^2 * (1 * (128/(δ*n)^4)) := by gcongr
      _ = 128 / (δ^4 * (n:ℝ)^2) := by field_simp
  refine (sum_le_sum bound).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hc : ((box n ∩ E).card : ℝ) ≤ E.card := by exact_mod_cast card_le_card inter_subset_right
  exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 128/(δ^4 * (n:ℝ)^2))).trans_eq
    (by ring)

theorem variable_limit {d : ℕ → ℝ} {E : ℕ → Finset (ℕ × ℕ)}
    (hd : ∀ᶠ n in atTop, 0 < d n ∧ d n < 1/400)
    (he : Tendsto (fun n => ((E n).card:ℝ) / ((d n)^4 * (n:ℝ)^2)) atTop (𝓝 0)) :
    Tendsto (fun n => mass (d n) n (E n)) atTop (𝓝 0) := by
  have h := he.const_mul 128
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun n => sum_nonneg fun _ _ => abs_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 134,hd] with n hn hx
  exact uniform_mass hx.1 hx.2 hn (E n)

set_option maxHeartbeats 800000 in
theorem strip_L1 {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/400)
    {n : ℕ} (hn : 134 ≤ n) :
    mass δ n (strip δ n) ≤ 256*δ^2 + (128/δ^4)/(n:ℝ) := by
  have hn' : 0 < n := by omega
  have h : (0:ℝ) < n := by exact_mod_cast hn'
  have hc : ((strip δ n).card:ℝ) ≤ (n:ℝ)*(2*(⌊δ^6*n⌋₊:ℝ)+1) := by
    have hx := Nat.cast_le (α := ℝ) |>.mpr (band_count hn' ⌊δ^6*n⌋₊)
    push_cast at hx
    exact hx
  have h2 := Nat.floor_le (show 0 ≤ δ^6*n by positivity)
  have h3 : ((strip δ n).card:ℝ) ≤ (n:ℝ)*(2*(δ^6*n)+1) := hc.trans (by gcongr)
  refine (uniform_mass hd hu hn (strip δ n)).trans ?_
  calc
    _ ≤ 128*((n:ℝ)*(2*(δ^6*n)+1)/(δ^4*(n:ℝ)^2)) := by gcongr
    _ = _ := by field_simp; ring

end Review
