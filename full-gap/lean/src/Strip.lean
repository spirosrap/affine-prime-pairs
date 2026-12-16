import Exceptional

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

def band (n h : ℕ) : Finset (ℕ × ℕ) :=
  (box n).filter fun p => p.1 ≤ p.2+h ∧ p.2 ≤ p.1+h
def strip (δ : ℝ) (n : ℕ) := band n ⌊δ^6*n⌋₊

theorem band_count {n : ℕ} (hn : 0 < n) (h : ℕ) :
    (band n h).card ≤ n*(2*h+1) := by
  have hc : (band n h).card ≤ ((J n) ×ˢ range (2*h+1)).card := by
    apply card_le_card_of_injOn (fun p : ℕ × ℕ => (p.1,p.2+h-p.1))
    · intro p hp
      obtain ⟨hs,a,b'⟩ := mem_filter.mp hp
      exact mem_product.mpr ⟨(mem_product.mp hs).1,mem_range.mpr (by dsimp only; omega)⟩
    · rintro ⟨i,j⟩ hij ⟨k,l⟩ hkl e
      have a := (mem_filter.mp hij).2
      have b' := (mem_filter.mp hkl).2
      simp only [Prod.mk.injEq] at e ⊢
      dsimp only at a b'
      omega
  rw [card_product,card_range] at hc
  exact hc.trans (Nat.mul_le_mul_right _ (J_card hn))

set_option maxHeartbeats 800000 in
theorem strip_bound {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/400) :
    ∀ᶠ n : ℕ in atTop, |omitted δ (strip δ) n| ≤
      256*δ^2 + (128/δ^4)/(n:ℝ) := by
  filter_upwards [eventually_gt_atTop 0,exception_bound hd hu] with n hn he
  have h : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : ((strip δ n).card:ℝ) ≤ (n:ℝ)*(2*(⌊δ^6*n⌋₊:ℝ)+1) := by
    unfold strip
    have hx := Nat.cast_le (α := ℝ) |>.mpr (band_count hn ⌊δ^6*n⌋₊)
    push_cast at hx
    exact hx
  have h2 := Nat.floor_le (show 0 ≤ δ^6*n by positivity)
  have h3 : ((strip δ n).card:ℝ) ≤ (n:ℝ)*(2*(δ^6*n)+1) :=
    h1.trans (by gcongr)
  refine (abs_sum_le_sum_abs _ _).trans ((he (strip δ n)).trans ?_)
  calc
    _ ≤ 128/δ^4 * ((n:ℝ)*(2*(δ^6*n)+1) / (n:ℝ)^2) := by gcongr
    _ = _ := by field_simp; ring

theorem strip_small (ε : ℝ) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/400 ∧
      ∀ δ : ℝ, 0 < δ → δ < η → ∀ᶠ n in atTop, |omitted δ (strip δ) n| < ε := by
  refine ⟨min (1/400) (ε/512),by positivity,min_le_left _ _,?_⟩
  intro δ hd hu
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hu
  have hx : 256*δ^2 < ε/2 := by nlinarith
  have h := (tendsto_const_div_atTop_nhds_zero_nat (128/δ^4)).eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < ε/2))
  filter_upwards [strip_bound hd h1,h] with n hb hn
  exact hb.trans_lt (by linarith)

theorem strip_iff : RoughCancellation ↔ RemainingCancellation strip := by
  constructor
  · intro h ε he
    obtain ⟨u,hu,hb,h'⟩ := h (ε/2) (by positivity)
    obtain ⟨v,hv,_,hs⟩ := strip_small (ε/2) (by positivity)
    refine ⟨min u v,lt_min hu hv,(min_le_left _ _).trans hb,?_⟩
    intro δ hd hx
    obtain ⟨a,b'⟩ := lt_min_iff.mp hx
    filter_upwards [h' δ hd a,hs δ hd b'] with n hn hm
    have ht := abs_sub (signedSum δ n) (omitted δ (strip δ) n)
    rw [← box_split δ (strip δ) n,add_sub_cancel_left] at ht
    rw [← box_split δ (strip δ) n] at hn
    linarith
  · intro h ε he
    obtain ⟨u,hu,hb,h'⟩ := h (ε/2) (by positivity)
    obtain ⟨v,hv,_,hs⟩ := strip_small (ε/2) (by positivity)
    refine ⟨min u v,lt_min hu hv,(min_le_left _ _).trans hb,?_⟩
    intro δ hd hx
    obtain ⟨a,b'⟩ := lt_min_iff.mp hx
    filter_upwards [h' δ hd a,hs δ hd b'] with n hn hm
    rw [← box_split δ (strip δ) n]
    exact (abs_add_le _ _).trans_lt (by linarith)

theorem full_iff_outside_strip (hd : HighDeletion) (ht : SmallFactorTail) :
    Full ↔ RemainingCancellation strip := (full_iff_rough hd ht).trans strip_iff

end Twin
