import Window

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

/-- Required decay only outside the plateau, CP §§2–3. -/
def HighDeletion : Prop := ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
  ∀ᶠ n : ℕ in atTop, ∀ j ≤ n, ∀ k ≤ n, n < j+k →
    ¬ (middle n j ∧ middle n k) → |B n j k| ≤ r^n

theorem ctr_le {j n : ℕ} (h : j ≤ n) : |ctr n j| ≤ (n:ℝ) := by
  have hj : (j:ℝ) ≤ n := by exact_mod_cast h
  unfold ctr
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]

theorem rem_bound {n j k : ℕ} (hj : j ≤ n) (hk : k ≤ n)
    {t : ℝ} (ht : 0 ≤ t)
    (h : n < j+k → ¬ (middle n j ∧ middle n k) → |B n j k| ≤ t) :
    |remTerm n j k| ≤ (n:ℝ)^2 * t := by
  unfold remTerm
  split
  next hl =>
    by_cases e : middle n j ∧ middle n k
    · rw [w_middle e.1,w_middle e.2,sub_self,zero_mul,abs_zero]
      positivity
    have h1 := window_bounds (frac n j)
    have h2 := window_bounds (frac n k)
    have h3 : |1-window (frac n j)*window (frac n k)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [mul_nonneg h1.1 h2.1,mul_le_one₀ h1.2 h2.1 h2.2]
    rw [abs_mul]
    apply mul_le_mul _ (h hl e) (abs_nonneg _) (sq_nonneg _)
    rw [show ctr n j * ctr n k - w n j * w n k =
      ctr n j * ctr n k * (1-window (frac n j)*window (frac n k)) by unfold w; ring,
      abs_mul,abs_mul,pow_two]
    exact (mul_le_of_le_one_right (by positivity) h3).trans
      (mul_le_mul (ctr_le hj) (ctr_le hk) (abs_nonneg _) (by positivity))
  next => rw [abs_zero]; positivity

theorem deleted_bound {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ j ≤ n, ∀ k ≤ n, n < j+k →
      ¬ (middle n j ∧ middle n k) → |B n j k| ≤ t) :
    |deleted n| ≤ 4 * ((n:ℝ)^4 * t) := by
  have hs : |deleted n| ≤
      ∑ _ ∈ range (n+1), ∑ _ ∈ range (n+1), (n:ℝ)^2 * t := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    have a := Nat.le_of_lt_succ (mem_range.mp hj)
    have b' := Nat.le_of_lt_succ (mem_range.mp hk)
    exact rem_bound a b' ht (h j a k b')
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hs
  have hm : (n:ℝ)+1 ≤ 2*n := by linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
  refine hs.trans ?_
  calc
    _ ≤ 2*(n:ℝ) * (2*n * ((n:ℝ)^2*t)) := by gcongr
    _ = _ := by ring

theorem deletion_limit (h : HighDeletion) : Tendsto deleted atTop (𝓝 0) := by
  obtain ⟨r,hr,h1,hb⟩ := h
  have he := (tendsto_pow_const_mul_const_pow_of_lt_one 4 hr h1).const_mul 4
  rw [mul_zero] at he
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1,hb] with n hn h'
  exact deleted_bound hn (pow_nonneg hr _) h'

end Twin
