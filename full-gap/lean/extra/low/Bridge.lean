import AuditLowLimit

noncomputable section
namespace Audit
open Twin Polynomial Finset Filter Topology
open scoped Classical

theorem oversized_E {D E : R} {k n : ℕ} (hn : 0 < n)
    (he : E ∈ M k) (hk : n < k) : fiber n D E = ∅ := by
  apply eq_empty_of_forall_notMem
  intro F h
  obtain ⟨hf,_,d⟩ := mem_filter.mp h
  have hg := shift hn hf
  have e := natDegree_le_of_dvd d (monic_of_mem hg).ne_zero
  rw [deg_of_mem he,deg_of_mem hg] at e
  exact hk.not_ge e

theorem oversized_det {D E : R} {j k n : ℕ} (hn : 0 < n) (hj : j ≤ n)
    (hd : D ∈ M j) (he : E ∈ M k) (hk : n < k) : detSet n j k D E = ∅ := by
  have e := fiber_det hn hj hd he (fun _ => 1)
  simp [oversized_E (D := D) hn he hk] at e
  apply card_eq_zero.mp
  exact_mod_cast e.symm

theorem oversized_block {n j k : ℕ} (hn : 0 < n) (hj : j ≤ n) (hk : n < k) (u : ℕ) :
    Bz n u j k = 0 ∧ detBlock n u j k = 0 := by
  have e : Bz n u j k = 0 := by
    rw [Bz,block_fibers,sum_eq_zero,zero_div]
    exact fun D _ => sum_eq_zero fun E he => by rw [oversized_E hn he hk,sum_empty]
  exact ⟨e,(determinant_identity hn hj k u).symm.trans e⟩

theorem no_prime_mark {n j : ℕ} {F : R} (hn : 0 < n) (hj : j ∈ J n)
    (hf : F ∈ M n) (hi : Irreducible F) : b j F = 0 := by
  have h := J_pair hn hj hj
  refine sum_eq_zero fun D hd => ?_
  obtain ⟨hd',A,ha⟩ := mem_filter.mp hd
  rcases hi.isUnit_or_isUnit ha with d | a'
  · have e := deg_of_mem hd'
    rw [(monic_of_mem hd').eq_one_of_isUnit d,natDegree_one] at e
    omega
  · have hh := cofactor hf hd' (ha.trans (mul_comm D A))
    have e := deg_of_mem hh
    rw [(monic_of_mem hh).eq_one_of_isUnit a',natDegree_one] at e
    omega

theorem prime_H_zero {n : ℕ} {F : R} (hn : 0 < n) (hf : F ∈ M n)
    (hi : Irreducible F) : H n F = 0 := by
  unfold H moment
  refine sum_eq_zero fun j hj => ?_
  by_cases h : j ∈ J n
  · rw [no_prime_mark hn h hf hi,mul_zero]
  · rw [w_out hj h,zero_mul]

theorem window_eventually : ∀ᶠ n : ℕ in atTop, ∃ j ∈ J n, middle n j ∧ Twin.w n j ≠ 0 := by
  filter_upwards [eventually_ge_atTop 20] with n hn
  let j := 7*n/10
  have a : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1 : (6:ℝ)*n ≤ 10*j := by exact_mod_cast (show 6*n ≤ 10*j by unfold j; omega)
  have h2 : 10*(j:ℝ) ≤ 7*n := by exact_mod_cast (show 10*j ≤ 7*n by unfold j; omega)
  have lo : 0.6 ≤ frac n j := (le_div_iff₀ a).mpr (by linarith)
  have hi : frac n j ≤ 0.7 := (div_le_iff₀ a).mpr (by linarith)
  have hm : middle n j := ⟨lo,by linarith⟩
  refine ⟨j,mem_filter.mpr ⟨mem_range.mpr (by unfold j; omega),by linarith,by linarith⟩, hm,?_⟩
  rw [w_middle hm,ctr]
  linarith

def detAvg (n u : ℕ) := (n:ℝ)^2 * form (J n) (fun j => f (frac n j)) (detBlock n u)
def roughAvg (n u : ℕ) := average n (fun F => sift u F * (H n F * H n (F+1)))

theorem det_formula {n : ℕ} (hn : 0 < n) (u : ℕ) : detAvg n u = roughAvg n u := by
  have e : roughAvg n u = form (J n) (Twin.w n) (Bz n u) := by
    rw [form_restrict]
    unfold Bz
    rw [form_block]
    rfl
  rw [e,detAvg,form,form,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [mul_sum, w_scale hn]
  refine sum_congr rfl fun k _ => ?_
  rw [w_scale hn,determinant_identity hn (J_pair hn hj hj).2.1.le]
  ring

theorem smooth_det {n : ℕ} (hn : 0 < n) : smooth n = detAvg n 0 := by
  have e (F : R) : Rough 0 F := fun _ _ _ _ => Nat.zero_le _
  rw [det_formula hn]
  simp [smooth,roughAvg,sift,rough,e]

theorem full_iff_combined_det : Full ↔
    Tendsto (fun n => deleted n + detAvg n 0) atTop (𝓝 0) := by
  rw [full_iff_split]
  have e : (fun n => deleted n + smooth n) =ᶠ[atTop] (fun n => deleted n + detAvg n 0) :=
    (eventually_gt_atTop 0).mono fun _ hn => congrArg (_ + ·) (smooth_det hn)
  exact tendsto_congr' e

def smallMass (n u : ℕ) := average n (fun F =>
    |H n F * H n (F+1)| * (1 - sift u F))

theorem rough_difference {n : ℕ} (hn : 0 < n) (u : ℕ) :
    |smooth n - detAvg n u| ≤ smallMass n u := by
  rw [det_formula hn, smooth,roughAvg,smallMass,average,average,average,← sub_div,abs_div,
    abs_of_pos (q_pos n),← sum_sub_distrib]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun F _ => ?_)) (q_pos n).le
  unfold sift rough
  split_ifs <;> simp

def threshold (δ : ℝ) (n : ℕ) := ⌈δ * n⌉₊

/-- First choose a small positive real parameter. Only then let n tend to infinity. -/
def IteratedZero (g : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ δ : ℝ, 0 < δ → δ < ρ →
    ∀ᶠ n : ℕ in atTop, |g n (threshold δ n)| < ε

theorem smooth_iff_sieved (tail : IteratedZero smallMass) :
    Tendsto smooth atTop (𝓝 0) ↔ IteratedZero detAvg := by
  rw [Metric.tendsto_nhds]
  simp only [Real.dist_eq,sub_zero]
  constructor
  · intro h ε he
    obtain ⟨ρ,hρ,ht⟩ := tail (ε/2) (half_pos he)
    refine ⟨ρ,hρ,fun δ hd hδ => ?_⟩
    filter_upwards [eventually_gt_atTop 0,ht δ hd hδ,h (ε/2) (half_pos he)] with n hn h1 h2
    have h3 := (rough_difference hn (threshold δ n)).trans (le_abs_self _)
    have h4 := abs_sub (smooth n) (smooth n - detAvg n (threshold δ n))
    rw [sub_sub_cancel] at h4
    linarith
  · intro h ε he
    obtain ⟨ρ,hρ,ht⟩ := tail (ε/2) (half_pos he)
    obtain ⟨σ,hσ,hs⟩ := h (ε/2) (half_pos he)
    let δ := min ρ σ / 2
    have hd : 0 < δ := half_pos (lt_min hρ hσ)
    have hl : δ < min ρ σ := half_lt_self (lt_min hρ hσ)
    filter_upwards [eventually_gt_atTop 0,ht δ hd (lt_min_iff.mp hl).1,hs δ hd
      (lt_min_iff.mp hl).2] with n hn h1 h2
    have h3 := (rough_difference hn (threshold δ n)).trans (le_abs_self _)
    have h4 := abs_add_le (smooth n - detAvg n (threshold δ n)) (detAvg n (threshold δ n))
    rw [sub_add_cancel] at h4
    linarith

theorem full_iff_sieved_det (hd : HighDeletion) (tail : IteratedZero smallMass) :
    Full ↔ IteratedZero detAvg := (full_iff_smooth hd).trans (smooth_iff_sieved tail)

end Audit
