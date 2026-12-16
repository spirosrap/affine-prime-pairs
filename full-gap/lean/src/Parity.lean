import ComplementSign

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

def ParityCancellation : Prop := ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ η ≤ 1/400 ∧
  ∀ δ : ℝ, 0 < δ → δ < η → ∀ᶠ n in atTop, |paritySum δ n| < ε

theorem parity_iff : RoughCancellation ↔ ParityCancellation := by
  constructor
  · intro h ε he
    obtain ⟨η,ha,hb,hc⟩ := h (ε/2) (by positivity)
    refine ⟨η,ha,hb,?_⟩
    intro δ hd hu
    filter_upwards [hc δ hd hu,Metric.tendsto_nhds.mp (parity_limit hd (hu.trans_le hb))
      (ε/2) (by positivity)] with n hn hm
    rw [Real.dist_eq,sub_zero] at hm
    have h' := abs_sub (signedSum δ n) (signedSum δ n - paritySum δ n)
    rw [sub_sub_cancel] at h'
    linarith
  · intro h ε he
    obtain ⟨η,ha,hb,hc⟩ := h (ε/2) (by positivity)
    refine ⟨η,ha,hb,?_⟩
    intro δ hd hu
    filter_upwards [hc δ hd hu,Metric.tendsto_nhds.mp (parity_limit hd (hu.trans_le hb))
      (ε/2) (by positivity)] with n hn hm
    rw [Real.dist_eq,sub_zero] at hm
    have h' := abs_add_le (signedSum δ n - paritySum δ n) (paritySum δ n)
    rw [sub_add_cancel] at h'
    linarith

theorem full_iff_parity (hd : HighDeletion) (ht : SmallFactorTail) :
    Full ↔ ParityCancellation := (full_iff_rough hd ht).trans parity_iff

end Twin
