import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.ComputeDegree

/-! §§4.1 and 4.3. The fixed field L is represented by the equation x^27 = x.
No table of field operations, irreducibility assertion or orbit data is assumed. -/
namespace Gaps
variable {K : Type} [Field K] [CharP K 3]

theorem three_zero : (3 : K) = 0 := by
  simpa using CharP.cast_eq_zero K 3

theorem two_ne_zero : (2 : K) ≠ 0 := by
  have h := three_zero (K := K)
  intro e
  apply one_ne_zero (α := K)
  linear_combination h - e

theorem cube (x y : K) : (x + y)^3 = x^3 + y^3 := by
  linear_combination (x*y*(x+y)) * (three_zero (K := K))

theorem bar_add (x y : K) : (x+y)^27 = x^27 + y^27 := by
  rw [show 27 = 3*3*3 by decide, pow_mul, pow_mul, cube, cube, cube]
  simp only [pow_mul]

set_option maxHeartbeats 1600000 in
theorem norm364 (x j : K) (hx : (x^3-x)^2 = 1) (hj : j^2 = -1) :
    (x+j)^364 = -1 := by
  have fx : x^27 = x := by grind only
  have fj : j^27 = -j := by grind only
  have hh : (x+j)^28 = x^2+1 := by
    rw [pow_succ, bar_add, fx, fj]
    linear_combination -hj
  rw [show 364 = 28*13 by decide, pow_mul, hh]
  grind only

theorem common_nonsquare [Fintype K] (hq : Fintype.card K = 729)
    (x j : K) (hx : (x^3-x)^2 = 1) (hj : j^2 = -1) :
    ¬ IsSquare (x+j) := by
  have h := norm364 x j hx hj
  rintro ⟨y, hy⟩
  rw [hy, ← pow_two, ← pow_mul] at h
  by_cases e : y = 0
  · simp [e] at h
  have h' := FiniteField.pow_card_sub_one_eq_one y e
  rw [hq] at h'
  have eq : (1 : K) = -1 := h'.symm.trans h
  exact two_ne_zero (K := K) (by linear_combination eq)

-- A₃(z) = z³-z vanishes exactly on the prime subfield.
def A (x : K) := x^3-x

omit [CharP K 3] in
theorem prime_iff (x : K) : A x = 0 ↔ x = 0 ∨ x = 1 ∨ x = -1 := by
  rw [A, show x^3-x = x*(x-1)*(x+1) by ring]
  simp [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, or_assoc]

def U (a u : K) : Prop := ∃ s j : K, A s = 0 ∧ j^2 = -1 ∧ u = a+s+j
def E₀ (a t : K) : Prop := A t = 0 ∨ ∃ s, A s = 0 ∧ t = a+s

theorem eq6 [Fintype K] (hq : Fintype.card K = 729) {a u t : K}
    (ha : A a = 1) (hu : U a u) (ht : E₀ a t) : ¬ IsSquare (u+t) := by
  obtain ⟨s,j,hs,hj,rfl⟩ := hu
  rw [show a+s+j+t = a+s+t+j by ring]
  apply common_nonsquare hq _ _ _ hj
  rcases ht with h | ⟨r,hr,rfl⟩
  · unfold A at *
    rw [cube, cube]
    grind only
  · unfold A at *
    rw [cube, cube, cube]
    grind only

end Gaps
