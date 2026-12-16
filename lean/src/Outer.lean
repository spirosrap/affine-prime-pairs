import Orbit
namespace Gaps
open Polynomial
variable {K : Type} [Field K] [CharP K 3]

/-- The precise congruence proposed as a replacement for the table in §4.3. -/
theorem orbit_dvd :
    (X^27-X : K[X]) ∣ (B₀ X)^3 - B₀ X - (X^3-X)^26 := by
  let p := (X^27-X : K[X])
  have hp : p.degree = 27 := by unfold p; compute_degree!
  letI := AdjoinRoot.nontrivial p (by rw [hp]; decide)
  letI : CharP (AdjoinRoot p) 3 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 3)).2
    (by rw [← map_natCast (AdjoinRoot.of p), CharP.cast_eq_zero K 3, map_zero])
  have hx : (AdjoinRoot.mk p X)^27 = AdjoinRoot.mk p X := by
    rw [← sub_eq_zero, ← map_pow, ← map_sub]
    exact AdjoinRoot.mk_self
  apply AdjoinRoot.mk_eq_zero.mp
  rw [map_sub, sub_eq_zero]
  simpa only [p, B₀, map_sub, map_pow, map_one, map_add] using
    orbit_identity (AdjoinRoot.mk p X) hx

def L (x : K) := x^27 = x

theorem A_L (x : K) (hx : L x) : L (A x) := by
  unfold A L at *
  rw [sub_eq_add_neg, bar_add, ← pow_mul, Nat.mul_comm, pow_mul, hx,
    show (-x)^27 = -(x^27) by ring, hx]

theorem small_image {a : K} (ha : A a = 1) (x : K) (hx : L x) : E₀ a (B₀ x) := by
  have h : A (B₀ x) = (A x)^26 := orbit_identity x hx
  by_cases e : A x = 0
  · left; rw [h, e]; exact zero_pow (by decide)
  have h1 : (A x)^26 = 1 := by
    apply mul_right_cancel₀ e
    rw [← pow_succ, one_mul]
    exact A_L x hx
  rw [h1] at h
  right
  refine ⟨B₀ x - a, ?_, by ring⟩
  unfold A at *
  rw [sub_eq_add_neg (B₀ x) a, cube]
  linear_combination h - ha

theorem eq7 [Fintype K] (hq : Fintype.card K = 729) {a u : K}
    (ha : A a = 1) (hu : U a u) (x : K) (hx : L x) :
    ¬ IsSquare (word (outer u) x) := by
  rw [outer_eval, add_comm]
  exact eq6 hq ha hu (small_image ha x hx)

end Gaps
