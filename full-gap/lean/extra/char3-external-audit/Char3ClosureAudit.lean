import Mathlib.Algebra.Group.Irreducible.Defs
import Mathlib.Algebra.Polynomial.Degree.Definitions
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Du–Shen–Wang, §3: independent check of the arithmetic cover

Checks the rational inequalities in Proposition 3.3 and §3's case split.
The analytic estimates and the normalized counting identity are **inputs**,
not proved here. This file does not prove the twin-prime asymptotic.
Source: 429349613/fq-char3-two-point-chowla at cd60063b8fe9579b0aba6f0d2b992882d8637dd3.
-/

namespace Char3ClosureAudit

def Row (u v : ℚ) : Prop :=
  0 ≤ u ∧ u ≤ v ∧ v ≤ 1/2 ∧ 1-u-v ≥ 1/972 ∧ 2-5*v+u ≥ 1/486

def Reflection (u v : ℚ) : Prop :=
  17/50 ≤ u ∧ u ≤ v ∧ v ≤ 11/20 ∧
  2*v+3*u-2 ≥ 1/270 ∧ 4*v+3*u-3 ≥ 1/270 ∧
  9*v+2*u-5 ≥ 1/270 ∧ 1-3*v+2*u ≥ 1/270

/-- §3, Step 2: even the boundary is in the union of the two regions. -/
theorem highTriangleCover {u v : ℚ}
    (hu : 10/27 ≤ u) (huv : u ≤ v) (hv : v ≤ 11/20) :
    Row u v ∨ Reflection u v := by
  by_cases h : 1/486 ≤ 2-5*v+u
  · left
    have hv' : v ≤ 971/1944 := by linarith
    exact ⟨by linarith, huv, by linarith, by linarith, h⟩
  · right
    have hv' : 1151/2430 ≤ v := by linarith
    exact ⟨by linarith, huv, hv, by linarith, by linarith,
      by linarith, by linarith⟩

/-- §3, Step 1b: the reflected rectangle meets all four strict margins. -/
theorem lowRectangle {u v : ℚ} (hu : 17/50 ≤ u) (hu' : u ≤ 10/27)
    (hv : 1/2 ≤ v) (hv' : v ≤ 11/20) : Reflection u v := by
  exact ⟨hu, by linarith, hv', by linarith, by linarith,
    by linarith, by linarith⟩

/-- §3, Step 1: the low–low square is in the single-row region. -/
theorem lowSquare {u v : ℚ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 10/27) :
    Row u v := by
  exact ⟨hu, huv, by linarith, by linarith, by linarith⟩

/-- §3, Steps 1a–1b: check the displayed positive deletion margins. -/
theorem deletionMargins (u : ℚ) (hu' : u ≤ 10/27) :
    (u ≤ 17/50 → (61/200 : ℚ) + 2*u ≤ 1-3/200) ∧
    (17/50 ≤ u → (41/162 : ℚ) + 2*u ≤ 1-1/162 ∧
      5*(41/162 : ℚ)-u ≤ 2-1874/2025) := by
  constructor
  · intro h
    linarith
  · intro h
    exact ⟨by linarith, by linarith⟩

/-- Proposition 3.3: exact length algebra, before rounding degrees. -/
theorem cubicLengths (m Δ : ℚ) :
    let d := (2*m - 3*Δ)/30
    let aP := m/2-d
    let ell := Δ-m/2+2*d
    let S := d+2*aP
    m-S=d ∧ aP+ell-Δ=d ∧ aP-3*ell=23*d ∧ S-6*ell=47*d ∧
      Δ-2*ell=m/3+6*d := by
  dsimp
  constructor
  · linarith
  · exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- An explicit interface: cancellation of the upper region follows from
the two region estimates, which are hypotheses, not axioms. This theorem
does not sum the error uniformly over the polynomial degree boxes. -/
theorem highTriangle_of_estimates (Vanishes : ℚ → ℚ → Prop)
    (singleRow : ∀ u v, Row u v → Vanishes u v)
    (reflection : ∀ u v, Reflection u v → Vanishes u v)
    {u v : ℚ} (hu : 10/27 ≤ u) (huv : u ≤ v) (hv : v ≤ 11/20) :
    Vanishes u v := by
  rcases highTriangleCover hu huv hv with h | h
  · exact singleRow u v h
  · exact reflection u v h

/-- The exact object meant by "the q=729, shift-one count." Here F is
any field of size 729 at the point of application. -/
noncomputable def pairCount (F : Type*) [Field F] (n : ℕ) : ℕ :=
  Set.ncard {P : Polynomial F | P.Monic ∧ P.natDegree = n ∧
    Irreducible P ∧ Irreducible (P + 1)}

/-- The manuscript's specialization has no identical-pair correction:
with slope 1 the second polynomial is P+1, never P. -/
theorem noCoincidentShiftOne {F : Type*} [Field F] (P : Polynomial F) :
    P + 1 ≠ P := by
  intro h
  have hh : P + 1 = P + 0 := by simpa only [add_zero] using h
  exact one_ne_zero (add_left_cancel hh)

/-- Prop. 3.3: on an affine monic chart, the restricted linear map has
a prescribed right-hand side from the leading monomial, not necessarily zero.
Here `lead` denotes that monomial and `low` the vector of lower coefficients. -/
theorem affine_rhs {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (lead low : A) :
    f (lead + low) = 0 ↔ f low = -(f lead) := by
  rw [map_add]
  constructor
  · intro h
    have h' : f low + f lead = 0 := by simpa [add_comm] using h
    exact eq_neg_iff_add_eq_zero.mpr h'
  · intro h
    rw [h, add_neg_cancel]

#print axioms affine_rhs
#print axioms highTriangleCover
#print axioms cubicLengths
#print axioms highTriangle_of_estimates
#print axioms noCoincidentShiftOne

end Char3ClosureAudit
