import Excess

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

def shiftedWeight (n j k : ℕ) : ℝ :=
  ((j:ℝ)+k-n-1)*((j:ℝ)+k-n-2)/2

def deepTotal (n : ℕ) :=
  ∑ j ∈ range (n+1), ∑ k ∈ range (n+1),
    if n+3 ≤ j+k then shiftedWeight n j k * twoSigns n j k else 0

theorem deep_support {n j k : ℕ} (hj : j ≤ n) (hk : k ≤ n) (h : n+3 ≤ j+k) :
    3 ≤ j ∧ 3 ≤ k := by omega

theorem deep_eq (n : ℕ) :
    deepTotal n = signedTest n (shiftedWeight n) := by
  rw [deepTotal,signedTest]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  unfold onHigh
  by_cases h : n+3 ≤ j+k
  · rw [if_pos h,if_pos (by omega)]
  rw [if_neg h]
  by_cases e : n < j+k
  · rw [if_pos e]
    rcases (show j+k = n+1 ∨ j+k = n+2 by omega) with a|a
    · have hh : (j:ℝ)+k = n+1 := by exact_mod_cast a
      rw [shiftedWeight,hh]
      ring
    · have hh : (j:ℝ)+k = n+2 := by exact_mod_cast a
      rw [shiftedWeight,hh]
      ring
  · rw [if_neg e,mul_zero]

theorem deep_bound {n : ℕ} (hn : 0 < n) :
    |deepTotal n - terminalTotal n| ≤ 4*((n:ℝ)^3 * (101/200:ℝ)^n) := by
  rw [deep_eq]
  apply separable_bound hn
    (a := fun i => (i:ℝ)^2/2 - (n:ℝ)^2/4 - 3*i/2 + 3*n/4 + 1/2)
  · intro i hi
    by_cases e : n = 1
    · rcases (show i = 0 ∨ i = 1 by omega) with h|h <;> norm_num [e,h]
    have h : (i:ℝ) ≤ n := by exact_mod_cast hi
    have hp : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    rw [abs_le]
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) i]
  · intro j k
    unfold shiftedWeight terminalWeight
    ring

theorem deep_difference : Tendsto (fun n => allSigned n - deepTotal n) atTop (𝓝 0) := by
  have h := (terminal_vanish (x := allSigned) (fun _ hn => terminal_bound hn)).sub
    (terminal_vanish (x := deepTotal) (fun _ hn => deep_bound hn))
  simpa using h

theorem full_iff_deep : Full ↔ Tendsto deepTotal atTop (𝓝 0) := by
  rw [full_iff_allSigned,AllSignedCancellation]
  constructor
  · intro h
    simpa using h.sub deep_difference
  · intro h
    simpa using deep_difference.add h

end Twin
