import Field729
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.Linarith

/-! §2.2. Use the translated outer polynomial Q(X+c) and the inner X².
This puts the critical value in the constant coefficient of a minimal polynomial. -/
namespace Gaps
open Polynomial IntermediateField
variable {K : Type} [Field K] [Fintype K]

theorem square_norm (hq : Fintype.card K = 729)
    {E : Type} [Field E] [Algebra K E] [FiniteDimensional K E] (z : E) :
    IsSquare (Algebra.norm K z) ↔ IsSquare z := by
  letI : Finite E := Module.finite_of_finite K
  letI := Fintype.ofFinite E
  by_cases hz : z = 0
  · simp [hz, Algebra.norm_zero]
  have hd : 728 ∣ Fintype.card E - 1 := by
    rw [Module.card_eq_pow_finrank (K := K), hq]
    exact Nat.sub_one_dvd_pow_sub_one 729 _
  obtain ⟨m, hm⟩ := hd
  have hn : Fintype.card E = 728*m+1 := by have := Fintype.card_pos (α := E); omega
  have hk : ringChar K ≠ 2 := by rw [Ne, FiniteField.even_card_iff_char_two,hq]; decide
  have he : ringChar E ≠ 2 := by rw [Ne, FiniteField.even_card_iff_char_two]; omega
  rw [FiniteField.isSquare_iff hk (Algebra.norm_ne_zero_iff.mpr hz),
      FiniteField.isSquare_iff he hz, ← (algebraMap K E).injective.eq_iff,
      map_one, map_pow, FiniteField.algebraMap_norm_eq_pow, ← pow_mul,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hq]
  have e : ((Fintype.card E - 1)/(729-1)) * (729/2) = Fintype.card E/2 := by omega
  rw [e]

theorem sign_square (hq : Fintype.card K = 729) (n : ℕ) (c : K) :
    IsSquare ((-1)^n*c) ↔ IsSquare c := by
  have hk : ringChar K ≠ 2 := by rw [Ne, FiniteField.even_card_iff_char_two,hq]; decide
  by_cases hc : c = 0
  · simp [hc]
  rw [FiniteField.isSquare_iff hk (mul_ne_zero (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero)) hc),
      FiniteField.isSquare_iff hk hc, mul_pow, ← pow_mul, Nat.mul_comm n, pow_mul]
  norm_num [hq]

omit [Fintype K] in
theorem unit_of_comp_sq {p : K[X]} (hu : IsUnit (p.comp (X^2))) : IsUnit p := by
  have hd := natDegree_eq_zero_of_isUnit hu
  rw [natDegree_comp, natDegree_X_pow] at hd
  have he := eq_C_of_natDegree_eq_zero (show p.natDegree = 0 by omega)
  rwa [he, C_comp, ← he] at hu

omit [Fintype K] in
theorem outer_irred {p : K[X]} (hi : Irreducible (p.comp (X^2))) : Irreducible p := by
  constructor
  · intro hu
    exact hi.not_isUnit (hu.map (compRingHom (X^2)))
  · intro a b hab
    exact (hi.isUnit_or_isUnit (by rw [hab,mul_comp])).imp unit_of_comp_sq unit_of_comp_sq

theorem comp_sq_iff (hq : Fintype.card K = 729) {p : K[X]} (pm : p.Monic)
    (pd : 0 < p.natDegree) :
    Irreducible (p.comp (X^2)) ↔ Irreducible p ∧ ¬ IsSquare (p.coeff 0) := by
  constructor
  · intro hi
    have hp := outer_irred hi
    letI : Fact (Irreducible p) := ⟨hp⟩
    let b := AdjoinRoot.powerBasis hp.ne_zero
    letI := b.finite
    refine ⟨hp, fun hs => ?_⟩
    have hsq : IsSquare b.gen := by
      rw [← square_norm hq, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,
          sign_square hq, AdjoinRoot.powerBasis_gen, AdjoinRoot.minpoly_root hp.ne_zero,
          pm, inv_one, map_one, mul_one]
      exact hs
    obtain ⟨y,hy⟩ := hsq
    have he : p.comp (X^2) = minpoly K y := by
      apply minpoly.eq_of_irreducible_of_monic hi _ (pm.comp (monic_X_pow _) (by simp))
      rw [aeval_comp, map_pow, aeval_X, pow_two, ← hy]
      change aeval (AdjoinRoot.root p) p = 0
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    have hn := minpoly.natDegree_le (K := K) y
    rw [← he, natDegree_comp, natDegree_X_pow, b.finrank, AdjoinRoot.powerBasis_dim] at hn
    omega
  · rintro ⟨hp,hn⟩
    apply Polynomial.irreducible_comp pm (monic_X_pow _) hp
    intro E _ _ x hx
    have hix : IsIntegral K x := by
      by_contra h
      exact hp.ne_zero (hx.symm.trans (minpoly.eq_zero h))
    let b := adjoin.powerBasis hix
    letI := b.finite
    have ns : ¬ IsSquare b.gen := by
      rw [← square_norm hq, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,
          sign_square hq, adjoin.powerBasis_gen, minpoly_gen, hx]
      exact hn
    rw [Polynomial.map_pow, map_X, X_pow_sub_C_irreducible_iff_of_prime Nat.prime_two]
    intro y hy
    exact ns ⟨y, by rw [← pow_two, hy]; rfl⟩

omit [Fintype K] in
theorem translate_iff (p : K[X]) (c : K) : Irreducible (taylor c p) ↔ Irreducible p :=
  MulEquiv.irreducible_iff (x := p) (taylorEquiv c)

theorem critical_step (hq : Fintype.card K = 729) {p : K[X]} (pm : p.Monic)
    (pd : 0 < p.natDegree) (c : K) :
    Irreducible (p.comp (X^2+C c)) ↔ Irreducible p ∧ ¬ IsSquare (eval c p) := by
  have hm : (taylor c p).Monic := by rw [Monic, leadingCoeff_taylor]; exact pm
  have e : (taylor c p).comp (X^2) = p.comp (X^2+C c) := by
    rw [taylor_apply, comp_assoc, add_comp, X_comp, C_comp]
  rw [← e, comp_sq_iff hq hm (by rw [natDegree_taylor]; exact pd), taylor_coeff_zero,
      translate_iff]

end Gaps
