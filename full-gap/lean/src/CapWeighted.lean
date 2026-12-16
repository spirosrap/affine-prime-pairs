import CapBracket

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

def weightedRegion (g : ℕ → ℕ → ℕ → ℝ) (n : ℕ) :=
  (n:ℝ)^2 * ∑ p ∈ region n, f (frac n p.1) * f (frac n p.2) * g n p.1 p.2

def cappedTotal (n : ℕ) := weightedRegion triplesBlock n
def rawTotal (n : ℕ) := weightedRegion rawBlock n

theorem capped_exact {n : ℕ} (hn : 100 ≤ n) :
    cappedTotal n = rawTotal n - weightedRegion lowLeft n -
      weightedRegion lowRight n + weightedRegion lowBoth n := by
  unfold cappedTotal rawTotal weightedRegion
  rw [← mul_sub,← mul_sub,← mul_add,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  refine congrArg (fun x : ℝ => (n:ℝ)^2*x) (sum_congr rfl fun p hp => ?_)
  rw [triples_block_eq hn hp,mul_add,mul_sub,mul_sub]

def transferError (n : ℕ) := Δ n - rawTotal n

theorem capped_balance {n : ℕ} (hn : 100 ≤ n) :
    Δ n = transferError n + weightedRegion lowLeft n + weightedRegion lowRight n -
      weightedRegion lowBoth n + cappedTotal n := by
  rw [transferError,capped_exact hn]
  ring

theorem region_window {n j k : ℕ} (hn : 0 < n) (hp : (j,k) ∈ region n) :
    j ∈ J n ∧ k ∈ J n := by
  obtain ⟨a,b',_⟩ := high_region hp
  have h := (mem_filter.mp hp).2
  simp only [capRetained] at h
  have hw (i : ℕ) (hi : i ≤ n) (lo : 599*n < 1000*i) (up : 1000*i < 864*n) :
      i ∈ J n := by
    have hr : (0:ℝ) < n := by exact_mod_cast hn
    have l : 599*(n:ℝ) < 1000*i := by exact_mod_cast lo
    have u : 1000*(i:ℝ) < 864*n := by exact_mod_cast up
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),
      (lt_div_iff₀ hr).mpr (by linarith),(div_lt_iff₀ hr).mpr (by linarith)⟩
  exact ⟨hw _ a (by omega) (by omega),hw _ b' (by omega) (by omega)⟩

theorem weightedRegion_bound {g : ℕ → ℕ → ℕ → ℝ} {n : ℕ} (hn : 0 < n)
    {v : ℝ} (hv : 0 ≤ v) (h : ∀ p ∈ region n, |g n p.1 p.2| ≤ v) :
    |weightedRegion g n| ≤ 4*(n:ℝ)^4*v := by
  rw [weightedRegion,abs_mul,abs_of_nonneg (sq_nonneg _)]
  have hr : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (g := fun _ => v) ?_)) (sq_nonneg _)).trans ?_
  · intro p hp
    obtain ⟨a,b'⟩ := region_window hn hp
    rw [abs_mul,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (mul_le_one₀ (f_bound a) (abs_nonneg _) (f_bound b'))).trans (h p hp)
  · rw [sum_const,nsmul_eq_mul]
    have hc : ((region n).card:ℝ) ≤ (2*(n:ℝ))^2 := by
      have he : ((region n).card:ℝ) ≤ ((n:ℝ)+1)^2 := by exact_mod_cast region_size n
      exact he.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hv)
      (sq_nonneg _)).trans_eq (by ring)

end Twin
