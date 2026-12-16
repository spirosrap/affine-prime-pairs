import RoughBound

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

def box (n : ℕ) := (J n) ×ˢ (J n)
def term (δ : ℝ) (n : ℕ) (p : ℕ × ℕ) : ℝ :=
  (n:ℝ)^2 * (f (frac n p.1) * f (frac n p.2) * detBlock n (cut δ n) p.1 p.2)

def negligible (E : ℕ → Finset (ℕ × ℕ)) : Prop :=
  Tendsto (fun n => ((E n).card:ℝ) / (n:ℝ)^2) atTop (𝓝 0)
def diagonal (n : ℕ) := (J n).image (fun j => (j,j))
def omitted (δ : ℝ) (E : ℕ → Finset (ℕ × ℕ)) (n : ℕ) :=
  ∑ p ∈ box n ∩ E n, term δ n p
def retained (δ : ℝ) (E : ℕ → Finset (ℕ × ℕ)) (n : ℕ) :=
  ∑ p ∈ box n \ E n, term δ n p

theorem box_sum (δ : ℝ) (n : ℕ) : signedSum δ n = ∑ p ∈ box n, term δ n p := by
  rw [box,sum_product]
  simp only [signedSum,form,term,mul_sum]

theorem box_split (δ : ℝ) (E : ℕ → Finset (ℕ × ℕ)) (n : ℕ) :
    omitted δ E n + retained δ E n = signedSum δ n := by
  rw [box_sum]
  exact sum_inter_add_sum_diff _ _ _

theorem J_card {n : ℕ} (hn : 0 < n) : (J n).card ≤ n := by
  have hs : J n ⊆ range n := by
    intro j hj
    have h := J_range hn hj
    rw [mem_range]
    omega
  exact (card_le_card hs).trans_eq (card_range n)

theorem box_size {n : ℕ} (hn : 0 < n) : (box n).card ≤ n^2 := by
  rw [box,card_product,pow_two]
  exact Nat.mul_le_mul (J_card hn) (J_card hn)

theorem f_bound {n j : ℕ} (hj : j ∈ J n) : |f (frac n j)| ≤ 1 := by
  obtain ⟨_,a,b'⟩ := mem_filter.mp hj
  have h := window_bounds (frac n j)
  rw [f,abs_mul,abs_of_nonneg h.1]
  exact mul_le_one₀ (abs_le.mpr (by constructor <;> linarith)) h.1 h.2

theorem term_bound {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/400) :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ box n, |term δ n p| ≤ (128/δ^4)/(n:ℝ)^2 := by
  filter_upwards [eventually_gt_atTop 0,cp_ten hd hu] with n hn h
  intro p hp
  obtain ⟨hj,hk⟩ := mem_product.mp hp
  have hf : |f (frac n p.1) * f (frac n p.2)| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (f_bound hj) (abs_nonneg _) (f_bound hk)
  have hl : δ*n ≤ (cut δ n:ℝ) := Nat.le_ceil _
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [term,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ (n:ℝ)^2 * (1 * (128/(cut δ n:ℝ)^4)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hf (h _ hj _ hk) (abs_nonneg _) zero_le_one)
        (sq_nonneg _)
    _ ≤ (n:ℝ)^2 * (1 * (128/(δ*n)^4)) := by gcongr
    _ = _ := by field_simp

theorem exception_bound {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/400) :
    ∀ᶠ n : ℕ in atTop, ∀ E : Finset (ℕ × ℕ),
      (∑ p ∈ box n ∩ E, |term δ n p|) ≤ (128/δ^4) * (E.card / (n:ℝ)^2) := by
  filter_upwards [term_bound hd hu] with n h
  intro E
  refine (sum_le_sum (fun p hp => h p (mem_inter.mp hp).1)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hc : ((box n ∩ E).card : ℝ) ≤ E.card := by exact_mod_cast card_le_card inter_subset_right
  exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 128/δ^4/(n:ℝ)^2)).trans_eq
    (by ring)

theorem exception_limit {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/400)
    {E : ℕ → Finset (ℕ × ℕ)} (he : negligible E) :
    Tendsto (omitted δ E) atTop (𝓝 0) := by
  unfold negligible at he
  have h := he.const_mul (128/δ^4)
  rw [mul_zero] at h
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall (fun _ => abs_nonneg _)) ?_
  filter_upwards [exception_bound hd hu] with n hn
  exact (abs_sum_le_sum_abs _ _).trans (hn (E n))

theorem diagonal_card {n : ℕ} (hn : 0 < n) : (diagonal n).card ≤ n :=
  card_image_le.trans (J_card hn)

theorem diagonal_negligible : negligible diagonal := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat 1) (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hc : ((diagonal n).card : ℝ) ≤ n := by exact_mod_cast diagonal_card hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  exact (div_le_div_of_nonneg_right hc (sq_nonneg (n:ℝ))).trans_eq (by field_simp)

theorem diagonal_limit {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/400) :
    Tendsto (omitted δ diagonal) atTop (𝓝 0) :=
  exception_limit hd hu diagonal_negligible

/-- E may depend on δ. The decay in n need only hold separately for each fixed δ. -/
def RemainingCancellation (E : ℝ → ℕ → Finset (ℕ × ℕ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ η ≤ 1/400 ∧
    ∀ δ : ℝ, 0 < δ → δ < η → ∀ᶠ n in atTop, |retained δ (E δ) n| < ε

theorem discard_iff {E : ℝ → ℕ → Finset (ℕ × ℕ)}
    (hs : ∀ δ : ℝ, 0 < δ → δ < 1/400 → negligible (E δ)) :
    RoughCancellation ↔ RemainingCancellation E := by
  have helper (δ ε : ℝ) (hd : 0 < δ) (hu : δ < 1/400) (he : 0 < ε) :
      ∀ᶠ n in atTop, |omitted δ (E δ) n| < ε/2 := by
    simpa only [Real.dist_eq,sub_zero] using Metric.tendsto_nhds.mp
      (exception_limit hd hu (hs δ hd hu)) (ε/2) (by positivity)
  constructor
  · intro h ε he
    obtain ⟨η,hη,hb,hx⟩ := h (ε/2) (by positivity)
    refine ⟨η,hη,hb,?_⟩
    intro δ hd hu
    filter_upwards [helper δ ε hd (hu.trans_le hb) he,hx δ hd hu] with n ha hc
    have h' := abs_sub (signedSum δ n) (omitted δ (E δ) n)
    rw [← box_split δ (E δ) n,add_sub_cancel_left] at h'
    rw [← box_split δ (E δ) n] at hc
    linarith
  · intro h ε he
    obtain ⟨η,hη,hb,hx⟩ := h (ε/2) (by positivity)
    refine ⟨η,hη,hb,?_⟩
    intro δ hd hu
    filter_upwards [helper δ ε hd (hu.trans_le hb) he,hx δ hd hu] with n ha hc
    rw [← box_split δ (E δ) n]
    exact (abs_add_le _ _).trans_lt (by linarith)

theorem full_iff_off_diagonal (hd : HighDeletion) (ht : SmallFactorTail) :
    Full ↔ RemainingCancellation (fun _ => diagonal) :=
  (full_iff_rough hd ht).trans (discard_iff (fun _ _ _ => diagonal_negligible))

end Twin
