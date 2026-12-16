import Field729

/-! A polynomial certificate for the orbit calculation in §4.3. -/
namespace Gaps
open Polynomial
variable {R : Type} [CommRing R]

def f (c x : R) := x^2+c

/-- The list is read from the outside in. -/
def word : List R → R → R
  | [], x => x
  | c :: t, x => f c (word t x)

def outer (u : R) := [u,0,-1,-1,-1,1]

def B₀ (x : R) := (((((x^2+1)^2-1)^2-1)^2-1)^2)^2

theorem outer_eval (u x : R) : word (outer u) x = B₀ x + u := by
  simp [outer, word, f, B₀, sub_eq_add_neg]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem orbit_identity [CharP R 3] (x : R) (hx : x^27 = x) :
    (B₀ x)^3 - B₀ x = (x^3-x)^26 := by
  unfold B₀
  grind (ringSteps := 100000) only

end Gaps
