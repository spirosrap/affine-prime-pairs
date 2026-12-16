import HighCenter

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

def determinantHit (n j k : ℕ) (D E : R) : Prop :=
  ∃ A ∈ M (n-j), ∃ B' ∈ M (n-k), B'*E - A*D = 1

theorem hit_iff {n j k : ℕ} {D E : R} :
    determinantHit n j k D E ↔ (detSet n j k D E).Nonempty := by
  constructor
  · rintro ⟨A,ha,B',hb,h⟩
    exact ⟨(A,B'),det_spec.mpr ⟨⟨ha,hb⟩,h⟩⟩
  · rintro ⟨⟨A,B'⟩,h⟩
    obtain ⟨⟨ha,hb⟩,e⟩ := det_spec.mp h
    exact ⟨A,ha,B',hb,e⟩

theorem hit_count {n j k : ℕ} (hn : 0 < n) (hj : j ≤ n) (h : n < j+k)
    {D E : R} (hd : D ∈ M j) (he : E ∈ M k) :
    ((fiber n D E).card:ℝ) = if determinantHit n j k D E then 1 else 0 := by
  have hc : ((fiber n D E).card:ℝ) = ((detSet n j k D E).card:ℝ) := by
    simpa using fiber_det hn hj hd he (fun _ => 1)
  by_cases e : determinantHit n j k D E
  · have hp := card_pos.mpr (hit_iff.mp e)
    have hl : 0 < (fiber n D E).card := by
      have h' : (0:ℝ) < (fiber n D E).card := hc.symm ▸ (by exact_mod_cast hp :
        (0:ℝ) < (detSet n j k D E).card)
      exact_mod_cast h'
    obtain ⟨F,hF⟩ := card_pos.mp hl
    have h1 : (fiber n D E).card = 1 := by
      apply card_eq_one.mpr
      refine ⟨F,?_⟩
      ext G
      rw [mem_singleton]
      exact ⟨fun hG => fiber_unique hd he h hG hF,fun a => a.symm ▸ hF⟩
    rw [if_pos e,h1,Nat.cast_one]
  · rw [if_neg e,hc,not_nonempty_iff_eq_empty.mp (mt hit_iff.mpr e),card_empty,Nat.cast_zero]

def residual (n j k : ℕ) (D E : R) : ℝ :=
  (if determinantHit n j k D E then 1 / q n else 0) -
  (if IsCoprime D E then 1 / q (j+k) else 0)

def twoSigns (n j k : ℕ) :=
  ∑ D ∈ M j, ∑ E ∈ M k, μ D * μ E * residual n j k D E

theorem twoSigns_eq {n j k : ℕ} (hn : 0 < n) (hj : j ≤ n) (hk : k ≤ n) (h : n < j+k) :
    twoSigns n j k = discrepancy n j k := by
  rw [discrepancy_eq hn hk,center_reference,B,block_fibers,refCoeff,twoSigns]
  simp only [sum_div,← sum_sub_distrib]
  refine sum_congr rfl fun D hd => sum_congr rfl fun E he => ?_
  rw [sum_const,nsmul_eq_mul,hit_count hn hj h hd he,residual]
  split_ifs <;> ring

def allSigned (n : ℕ) := triangularHigh n (twoSigns n)

theorem allSigned_eq {n : ℕ} (hn : 0 < n) : allSigned n = signedHigh n := by
  rw [allSigned,signedHigh,triangularHigh,triangularHigh]
  refine sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
  split
  next h =>
    rw [twoSigns_eq hn (Nat.le_of_lt_succ (mem_range.mp hj))
      (Nat.le_of_lt_succ (mem_range.mp hk)) h]
  next => rfl

theorem determinant_error {n : ℕ} (hn : 0 < n) :
    |normalized n - partialS n - allSigned n| ≤
      32*((n:ℝ)^2 / 2^n) + 12*((n:ℝ)^4 * (4/5:ℝ)^n) + 4*((n:ℝ)^2 / 27^n) := by
  rw [allSigned_eq hn]
  exact high_comparison_bound hn

def AllSignedCancellation : Prop := Tendsto allSigned atTop (𝓝 0)

theorem full_iff_allSigned : Full ↔ AllSignedCancellation := by
  have e : allSigned =ᶠ[atTop] signedHigh :=
    (eventually_gt_atTop 0).mono fun _ h => allSigned_eq h
  rw [AllSignedCancellation,tendsto_congr' e,full_iff_signedHigh]

end Twin
