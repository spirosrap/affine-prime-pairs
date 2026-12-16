import Endpoints
noncomputable section
namespace Edge
open Twin Finset Filter Topology
open scoped Classical

def σ : ℝ := (1+ρ)/2
theorem sigma_pos : 0 < σ := by norm_num [σ,ρ]
theorem sigma_lt : σ < 1 := by norm_num [σ,ρ]

theorem thin_eventually : ∀ᶠ n : ℕ in atTop, ∀ j ≤ n, ∀ k ≤ n, n < j+k →
    min j k ≤ 2 → |B n j k| ≤ σ^n := by
  have h : ρ/σ < 1 := by norm_num [σ,ρ]
  have e := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg rho_pos.le sigma_pos.le) h).const_mul 31886502
  rw [mul_zero] at e
  filter_upwards [eventually_ge_atTop 2,e.eventually (gt_mem_nhds zero_lt_one)] with n hn he
  intro j hj k hk hh hs
  refine (thin_bound hn hj hk hh hs).trans ?_
  change (31886502:ℝ) * (ρ/σ)^n < 1 at he
  rw [div_pow,← mul_div_assoc,div_lt_iff₀ (pow_pos sigma_pos n),one_mul] at he
  exact he.le

def interiorDeletion : Prop := ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
  ∀ᶠ n : ℕ in atTop, ∀ j ≤ n, ∀ k ≤ n, n < j+k → 3 ≤ min j k →
    ¬ (middle n j ∧ middle n k) → |B n j k| ≤ r^n

theorem deletion_iff : HighDeletion ↔ interiorDeletion := by
  constructor
  · rintro ⟨r,hr,h1,h⟩
    refine ⟨r,hr,h1,?_⟩
    filter_upwards [h] with n hn
    exact fun j hj k hk hh _ => hn j hj k hk hh
  · rintro ⟨r,hr,h1,h⟩
    refine ⟨max r σ,hr.trans (le_max_left _ _),max_lt h1 sigma_lt,?_⟩
    filter_upwards [h,thin_eventually] with n hn he
    intro j hj k hk hh hw
    by_cases hs : min j k ≤ 2
    · exact (he j hj k hk hh hs).trans (pow_le_pow_left₀ sigma_pos.le (le_max_right _ _) n)
    · exact (hn j hj k hk hh (by omega) hw).trans (pow_le_pow_left₀ hr (le_max_left _ _) n)

end Edge
