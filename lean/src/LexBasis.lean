import LexProgram
import Orbit

/-! The coefficient model is proved bijective for *every* allowed root pair.
The identities in this file connect its executable arithmetic to the field. -/
namespace Gaps.Deterministic
open Finset
variable {K : Type} [Field K] [CharP K 3]

def digit (K : Type) [Field K] [CharP K 3] := ZMod.castHom (dvd_refl 3) K
def readT (a : K) (x : T) : K :=
  digit K x.1 + digit K x.2.1 * a + digit K x.2.2 * a^2
def decode (a i : K) (v : V) : K := readT a v.1 + i * readT a v.2

theorem readT_zero (a : K) : readT a 0 = 0 := by simp [readT]
theorem readT_add (a : K) (x y : T) : readT a (x+y) = readT a x + readT a y := by
  simp only [readT, Prod.fst_add, Prod.snd_add, map_add]
  ring
theorem readT_neg (a : K) (x : T) : readT a (-x) = -readT a x := by
  simp only [readT, Prod.fst_neg, Prod.snd_neg, map_neg]
  ring
theorem readT_sub (a : K) (x y : T) : readT a (x-y) = readT a x - readT a y := by
  rw [sub_eq_add_neg, readT_add, readT_neg, sub_eq_add_neg]

theorem digit_cube (x : ZMod 3) : (digit K x)^3 = digit K x := by
  rw [← map_pow, show x^3 = x from (by revert x; decide)]

theorem readT_cube (a : K) (x : T) : (readT a x)^3 = readT (a^3) x := by
  simp only [readT, cube, mul_pow, digit_cube]
  ring

variable {a i : K}

theorem readT_fixed (ha : A a = 1) (x : T) : (readT a x)^27 = readT a x := by
  have h : a^27 = a := by unfold A at ha; grind only
  rw [show 27 = 3*3*3 by decide, pow_mul, pow_mul, readT_cube, readT_cube, readT_cube,
    ← pow_mul, ← pow_mul]
  exact congrArg (fun t => readT t x) h

/-- Equality at a implies equality at a+1 and a+2 by Frobenius.
The second finite difference recovers twice the leading coefficient. -/
theorem readT_inj (ha : A a = 1) : Function.Injective (readT a) := by
  intro x y e
  have h : a^3 = a+1 := by unfold A at ha; linear_combination ha
  have h' : (a+1)^3 = a+1+1 := by rw [cube, h, one_pow]
  have e₁ := congrArg (fun z : K => z^3) e
  simp only [readT_cube, h] at e₁
  have e₂ := congrArg (fun z : K => z^3) e₁
  simp only [readT_cube, h'] at e₂
  unfold readT at e e₁ e₂
  have z : digit K x.2.2 = digit K y.2.2 := by
    apply mul_left_cancel₀ (two_ne_zero (K := K))
    linear_combination e₂ - 2*e₁ + e
  rw [z] at e e₁
  have b : digit K x.2.1 = digit K y.2.1 := by linear_combination e₁ - e
  rw [b] at e
  have c : digit K x.1 = digit K y.1 := by linear_combination e
  have inj : Function.Injective (digit K) := ZMod.castHom_injective K
  exact Prod.ext (inj c) (Prod.ext (inj b) (inj z))

theorem bar_decode (ha : A a = 1) (hi : i^2 = -1) (v : V) :
    (decode a i v)^27 = readT a v.1 - i * readT a v.2 := by
  have h : i^27 = -i := by grind only
  rw [decode, bar_add, mul_pow, h, readT_fixed ha, readT_fixed ha, neg_mul, sub_eq_add_neg]

theorem decode_conj (ha : A a = 1) (hi : i^2 = -1) (v : V) :
    decode a i (conj v) = (decode a i v)^27 := by
  rw [bar_decode ha hi]
  simp [decode, conj, readT_neg, sub_eq_add_neg]

omit [CharP K 3] in
theorem i_ne (hi : i^2 = -1) : i ≠ 0 := by intro e; simp [e] at hi

theorem decode_inj (ha : A a = 1) (hi : i^2 = -1) : Function.Injective (decode a i) := by
  intro v w h
  have e := congrArg (fun z : K => z^27) h
  simp only [bar_decode ha hi] at e
  unfold decode at h
  apply Prod.ext
  · apply readT_inj ha
    apply mul_left_cancel₀ (two_ne_zero (K := K))
    linear_combination h + e
  · apply readT_inj ha
    apply mul_left_cancel₀ (i_ne hi)
    apply mul_left_cancel₀ (two_ne_zero (K := K))
    linear_combination h - e

theorem basis [Fintype K] (hq : Fintype.card K = 729) (ha : A a = 1) (hi : i^2 = -1) :
    Function.Bijective (decode a i) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨decode_inj ha hi, ?_⟩
  simp [V, T, Fintype.card_prod, ZMod.card, hq]

theorem readT_times (ha : A a = 1) (x y : T) :
    readT a (times x y) = readT a x * readT a y := by
  unfold A at ha
  simp only [times, readT, map_add, map_mul]
  linear_combination -(digit K x.2.1 * digit K y.2.2 + digit K x.2.2 * digit K y.2.1 +
    a * digit K x.2.2 * digit K y.2.2) * ha

theorem decode_quad (ha : A a = 1) (hi : i^2 = -1) (b : T) (v : V) :
    decode a i (quad b v) = f (readT a b) (decode a i v) := by
  simp only [decode, quad, readT_add, readT_sub, readT_times ha, f]
  linear_combination -(readT a v.2)^2 * hi

theorem paper_letter (ha : A a = 1) (hi : i^2 = -1) (v : V) :
    readT a (cancelReal v) = -((decode a i v)^2 + ((decode a i v)^27)^2) / 2 := by
  rw [eq_div_iff (two_ne_zero (K := K)), bar_decode ha hi, decode, cancelReal, readT_sub,
    readT_times ha, readT_times ha]
  linear_combination 2 * (readT a v.2)^2 * hi

end Gaps.Deterministic
