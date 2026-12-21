import OddTwin.Core.Basic
import Mathlib.Tactic.Ring

/-! Full-period branch of the filtered reflection transfer, independently of
the analytic cancellation estimates. This is the congruence after a sieve term
has been opened and the exact coprimality mask has supplied a unit multiplier. -/

open Polynomial OddTwin

namespace ReflectionSievePeriod

variable {F : Type*} [Field F]

/-- Polynomial division identifies each monic full-period residue fiber with
the monic quotients of degree equal to the length of the excess interval. -/
noncomputable def monicFullPeriodEquiv {Q r : F[X]} {j : ℕ}
    (hQ : Q.Monic) (hr : r.degree < Q.degree) (hj : Q.natDegree ≤ j) :
    {J : M F j // J.val %ₘ Q = r} ≃ M F (j - Q.natDegree) where
  toFun J := ⟨J.val.val /ₘ Q, by
    have hJm := J.val.property.1
    have hJd := J.val.property.2
    refine ⟨?_, ?_⟩
    · have hd : Q.degree ≤ J.val.val.degree := by
        rw [degree_eq_natDegree hQ.ne_zero, degree_eq_natDegree hJm.ne_zero, hJd]
        exact WithBot.coe_le_coe.mpr hj
      unfold Monic
      rw [leadingCoeff_divByMonic_of_monic hQ hd]
      exact hJm
    · rw [natDegree_divByMonic _ hQ, hJd]⟩
  invFun W := by
    have hWm := W.property.1
    have hWd := W.property.2
    have hprod := hQ.mul hWm
    have hlt : r.degree < (Q * W.val).degree := hr.trans_le (by
      rw [degree_eq_natDegree hQ.ne_zero, degree_eq_natDegree hprod.ne_zero,
        hQ.natDegree_mul hWm]
      exact WithBot.coe_le_coe.mpr (Nat.le_add_right _ _))
    have hsumm := hprod.add_of_right hlt
    have hsumd : (r + Q * W.val).natDegree = j := by
      rw [natDegree_add_eq_right_of_degree_lt hlt, hQ.natDegree_mul hWm, hWd,
        Nat.add_sub_of_le hj]
    exact ⟨⟨r + Q * W.val, ⟨hsumm, hsumd⟩⟩,
      (div_modByMonic_unique W.val r hQ ⟨rfl, hr⟩).2⟩
  left_inv J := by
    apply Subtype.ext
    apply Subtype.ext
    change r + Q * (J.val.val /ₘ Q) = J.val.val
    exact (congrArg (fun p : F[X] => p + Q * (J.val.val /ₘ Q)) J.property.symm).trans
      (modByMonic_add_div J.val.val Q)
  right_inv W := by
    apply Subtype.ext
    change (r + Q * W.val) /ₘ Q = W.val
    exact (div_modByMonic_unique W.val r hQ ⟨rfl, hr⟩).1

/-- At and above the modulus degree every reduced residue occurs exactly the
same number of times. In particular equality gives one monic lift. -/
theorem card_monicFullPeriod [Fintype F] {Q r : F[X]} {j : ℕ}
    (hQ : Q.Monic) (hr : r.degree < Q.degree) (hj : Q.natDegree ≤ j) :
    Nat.card {J : M F j // J.val %ₘ Q = r} =
      Fintype.card F ^ (j - Q.natDegree) := by
  classical
  rw [Nat.card_congr (monicFullPeriodEquiv hQ hr hj), Nat.card_eq_fintype_card, card_M]

/-- If (bA=1\bmod Q), the opened-sieve condition (Q\mid AJ-1) is exactly
one residue class in (J), including the case where the modulus is 1. -/
theorem openedSieveCongruence {Q A b J : F[X]} (hunit : Q ∣ b * A - 1) :
    Q ∣ A * J - 1 ↔ Q ∣ J - b := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := hunit
    refine ⟨b * x - y * J, ?_⟩
    calc
      J - b = b * (A * J - 1) - (b * A - 1) * J := by ring
      _ = Q * (b * x - y * J) := by rw [hx, hy]; ring
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := hunit
    refine ⟨A * x + y, ?_⟩
    calc
      A * J - 1 = A * (J - b) + (b * A - 1) := by ring
      _ = Q * (A * x + y) := by rw [hx, hy]; ring

/-- Convert the actual filtered congruence to a reduced-residue constraint. -/
theorem openedSieveCongruence_remainder {Q A b J : F[X]} (hQ : Q.Monic)
    (hunit : Q ∣ b * A - 1) :
    Q ∣ A * J - 1 ↔ J %ₘ Q = b %ₘ Q := by
  rw [openedSieveCongruence hunit]
  constructor
  · exact modByMonic_eq_of_dvd_sub hQ
  · intro hr
    refine ⟨J /ₘ Q - b /ₘ Q, ?_⟩
    calc
      J - b = (J %ₘ Q + Q * (J /ₘ Q)) -
          (b %ₘ Q + Q * (b /ₘ Q)) := by rw [modByMonic_add_div, modByMonic_add_div]
      _ = Q * (J /ₘ Q - b /ₘ Q) := by rw [hr]; ring

/-- The full-period multiplicity for the actual shift-one equation
(Q\mid A J-1), given the unit condition on the fixed multiplier. -/
theorem card_openedSieveFullPeriod [Fintype F] {Q A b : F[X]} {j : ℕ}
    (hQ : Q.Monic) (hunit : Q ∣ b * A - 1) (hj : Q.natDegree ≤ j) :
    Nat.card {J : M F j // Q ∣ A * J.val - 1} =
      Fintype.card F ^ (j - Q.natDegree) := by
  classical
  let e : {J : M F j // Q ∣ A * J.val - 1} ≃
      {J : M F j // J.val %ₘ Q = b %ₘ Q} :=
    { toFun := fun J => ⟨J.val, (openedSieveCongruence_remainder hQ hunit).mp J.property⟩
      invFun := fun J => ⟨J.val, (openedSieveCongruence_remainder hQ hunit).mpr J.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, card_monicFullPeriod hQ (degree_modByMonic_lt b hQ) hj]

/-- Sieve-opened congruences with a nonunit multiplier have no solutions.
For unit multipliers the count is the full-period count, with no chosen inverse
and no extra residue-dependent multiplicity. -/
theorem card_openedSieveFullPeriod_exact [Fintype F] {Q A : F[X]} {j : ℕ}
    (hQ : Q.Monic) (hj : Q.natDegree ≤ j) :
    Nat.card {J : M F j // Q ∣ A * J.val - 1} =
      @ite ℕ (IsCoprime Q A) (Classical.propDecidable _)
        (Fintype.card F ^ (j - Q.natDegree)) 0 := by
  classical
  by_cases h : IsCoprime Q A
  · rw [ite_eq_left h]
    obtain ⟨u, b, hab⟩ := h
    have hunit : Q ∣ b * A - 1 := ⟨-u, by
      calc
        b * A - 1 = b * A - (u * Q + b * A) := by rw [hab]
        _ = Q * (-u) := by ring⟩
    exact card_openedSieveFullPeriod hQ hunit hj
  · rw [ite_eq_right h]
    have hempty : IsEmpty {J : M F j // Q ∣ A * J.val - 1} := ⟨fun J => by
      obtain ⟨u, hu⟩ := J.property
      apply h
      refine ⟨-u, J.val.val, ?_⟩
      calc
        (-u) * Q + J.val.val * A = A * J.val.val - Q * u := by ring
        _ = A * J.val.val - (A * J.val.val - 1) := by rw [← hu]
        _ = 1 := by ring⟩
    exact Nat.card_eq_zero.mpr (Or.inl hempty)

#print axioms card_openedSieveFullPeriod
#print axioms card_openedSieveFullPeriod_exact

end ReflectionSievePeriod
