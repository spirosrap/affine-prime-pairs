import Rectangles

noncomputable section
namespace Apart
open Twin Finset Filter Topology
open scoped Classical

def far (c : ℕ × ℕ) := c.1+1 < c.2 ∨ c.2+1 < c.1
def near (m n : ℕ) := (box n).filter fun p => ¬far (bucket m n p)

theorem close_index {m n j k : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : idx m (frac n j) ≤ idx m (frac n k)+1) :
    j ≤ k + ⌊(2:ℝ) / m * n⌋₊ := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have x := ((grid_interval hm (show 0 ≤ frac n j by unfold frac; positivity) _).mp rfl).2
  have y := ((grid_interval hm (show 0 ≤ frac n k by unfold frac; positivity) _).mp rfl).1
  have h' : (idx m (frac n j) : ℝ) ≤ idx m (frac n k) + (1:ℝ) := by exact_mod_cast h
  have e : frac n j - frac n k ≤ (2:ℝ)/m := by
    have f (i : ℕ) : frac m i = (i:ℝ)/m := rfl
    rw [f,lt_div_iff₀ hm',Nat.cast_add,Nat.cast_one] at x
    rw [f,div_le_iff₀ hm'] at y
    rw [le_div_iff₀ hm',sub_mul]
    linarith
  by_cases hj : k ≤ j
  · have d : j-k ≤ ⌊(2:ℝ)/m*n⌋₊ := by
      apply Nat.le_floor
      rw [Nat.cast_sub hj]
      rw [frac,frac,← sub_div,div_le_iff₀ hn'] at e
      exact e
    omega
  · omega

theorem band_inclusion {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    near m n ⊆ band n ⌊(2:ℝ)/m*n⌋₊ := by
  intro p hp
  obtain ⟨hx,h⟩ := mem_filter.mp hp
  rw [far,bucket] at h
  exact mem_filter.mpr ⟨hx,close_index hm hn (not_lt.mp (fun v => h (Or.inr v))),
    close_index hm hn (not_lt.mp (fun v => h (Or.inl v)))⟩

theorem near_count {m n : ℕ} (hm : 0 < m) (hn : m ≤ n) :
    ((near m n).card:ℝ) ≤ 5 / (m:ℝ) * (n:ℝ)^2 := by
  have h : 0 < n := by omega
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have he : (m:ℝ) ≤ n := by exact_mod_cast hn
  have e := (card_le_card (band_inclusion hm h)).trans (band_count h _)
  have e' := Nat.cast_le (α := ℝ) |>.mpr e
  push_cast at e'
  refine e'.trans ?_
  have hf := Nat.floor_le (show 0 ≤ (2:ℝ)/m*n by positivity)
  calc
    _ ≤ (n:ℝ)*(2*(2/(m:ℝ)*n)+1) := by gcongr
    _ ≤ 5 / (m:ℝ) * (n:ℝ)^2 := by
      field_simp
      linarith

def sampled (m n : ℕ) (p : ℕ × ℕ) :=
  if far (bucket m n p) then gridWeight m n p else 0

theorem sample_le {m n : ℕ} (hm : 0 < m) {p : ℕ × ℕ} (hp : p ∈ box n) :
    |gridWeight m n p| ≤ 1 := by
  have h {j : ℕ} (hj : j ∈ J n) : |sample m (frac n j)| ≤ 1 := by
    have a := frac_box hj
    have b := sample_range hm a.1
    exact f_unit ⟨b.1,b.2.1.trans a.2.le⟩
  rw [gridWeight,abs_mul]
  exact mul_le_one₀ (h (mem_product.mp hp).1) (abs_nonneg _) (h (mem_product.mp hp).2)

def C (δ : ℝ) := 128/δ^4 + 602176*δ^2

theorem near_bound {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/400) :
    ∀ᶠ n : ℕ in atTop, ∀ m, 0 < m → m ≤ n →
    |integrate δ (gridWeight m) n - integrate δ (sampled m) n| ≤ 5*C δ/m := by
  filter_upwards [gap_bound hd hu] with n h
  intro m hm hn
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hc : 0 < C δ := by unfold C; positivity
  have he : integrate δ (gridWeight m) n - integrate δ (sampled m) n =
      ∑ p ∈ near m n, gridWeight m n p * gap δ n p := by
    rw [integrate,integrate,← sum_sub_distrib,near,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases e : far (bucket m n p) <;> simp [sampled,e]
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have b (p) (hp : p ∈ near m n) : |gridWeight m n p * gap δ n p| ≤ C δ/(n:ℝ)^2 := by
    have e := (mem_filter.mp hp).1
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sample_le hm e)).trans (h p e)
  refine (sum_le_sum b).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (near_count hm hn) (by positivity : 0 ≤ C δ/(n:ℝ)^2)).trans_eq
    (by field_simp)

end Apart
