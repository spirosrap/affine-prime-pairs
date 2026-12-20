import Lean

/-!
# Adjacent-degree cancellation, finite fiber interface

A fixed expanded label has a primitive direction with determinant degree
'd0' and two nonzero numerator degrees 'v', 'v''. An unmasked monic
multiplier of degree 'f' changes the three degrees by 'f', and the
fiber multiplicity is q^f. This file checks the cancellation and finite
assembly from that interface. It does not prove the polynomial
congruence-to-fiber reduction, a sieve bound, or an asymptotic estimate.

The centered caps below are multiplied by q^a; the pair therefore uses
a common rescaling by q^(2a). Other signed label weights are arbitrary.

Application to (81)/(82), after the signed Ramanujan divisor expansion:
fix (C,C',Z,Z',R,R') and the complement and smooth-marker weights. The
equations are D R = C' Y (mod C) and D R' = -C Y' (mod C'). In the degree
ranges of the upper test cell, a cross difference D1 Y2 - D2 Y1 has
degree below J = deg C, so divisibility by C makes it zero. The primed
equation gives the analogous identity. Divide the common triple gcd
and choose the primitive determinant monic. The two ratios then agree
across solutions, and Bezout on the primitive triple makes the common
rational multiplier a polynomial. Its leading coefficient must be 1.
Conversely it preserves the expanded equations and shifts all three
degrees together. The masks of the expanded label, unlike the original
numerator mask, do not restrict the multiplier. These are the arithmetic
steps supplying the interface; they are reasoned on paper, not encoded
as polynomial equations in this file.

When the inversion cutoff changes the labels, finite_pair applies only
to the common labels. The identity abel keeps the final positive term;
other cutoffs and any discarded ranges require separate arguments.
-/

namespace Q729.AdjacentDegree

/-- Strict fine cap minus strict coarse cap, rescaled by q^a. -/
def cap (q : Int) (a : Nat) (v i : Int) : Int :=
  (if v < i then q^a else 0) - (if v < i + (a : Int) then 1 else 0)

theorem cap_shift (q : Int) (a : Nat) (v i : Int) :
    cap q a (v + 1) (i + 1) = cap q a v i := by
  unfold cap
  have hf : (v + 1 < i + 1) = (v < i) := propext (by omega)
  have hc : (v + 1 < (i + 1) + (a : Int)) = (v < i + (a : Int)) :=
    propext (by omega)
  simp only [hf, hc]

structure Label where
  d0 : Nat
  v : Nat
  v' : Nat
  i : Int
  i' : Int
  weight : Int

/-- Contribution of all monic multipliers at precisely degree f. -/
def atMultiplier (q : Int) (a : Nat) (l : Label) (f : Nat)
    (i i' : Int) : Int :=
  q^f * (l.weight * cap q a ((l.v : Int) + (f : Int)) i
                * cap q a ((l.v' : Int) + (f : Int)) i')

theorem successor_pair (q : Int) (a : Nat) (l : Label) (f : Nat)
    (i i' : Int) :
    atMultiplier q a l (f + 1) (i + 1) (i' + 1) =
      q * atMultiplier q a l f i i' := by
  unfold atMultiplier
  simp only [Int.natCast_succ, ← Int.add_assoc, cap_shift, Int.pow_succ]
  ac_rfl

def fiber (q : Int) (a : Nat) (l : Label) (d : Nat) (i i' : Int) : Int :=
  if l.d0 ≤ d then atMultiplier q a l (d - l.d0) i i' else 0

/-- The adjacent pair retains exactly the primitive direction at the upper
degree. The lower cap is shifted on both legs, including coarse-only legs. -/
theorem fiber_pair (q : Int) (a : Nat) (l : Label) (d : Nat) :
    fiber q a l (d + 1) (l.i + 1) (l.i' + 1) -
      q * fiber q a l d l.i l.i' =
    if l.d0 = d + 1 then atMultiplier q a l 0 (l.i + 1) (l.i' + 1) else 0 := by
  by_cases h : l.d0 ≤ d
  · have hu : l.d0 ≤ d + 1 := by omega
    have he : l.d0 ≠ d + 1 := by omega
    have hs : d + 1 - l.d0 = (d - l.d0) + 1 := by omega
    simp [fiber, h, hu, he, hs, successor_pair]
  · by_cases he : l.d0 = d + 1
    · have hh : ¬ d + 1 ≤ d := by omega
      simp [fiber, he, hh]
    · have hu : ¬ l.d0 ≤ d + 1 := by omega
      simp [fiber, h, hu, he]

/-- Sum over the same labels at both levels, with their signed weights. -/
theorem finite_pair (q : Int) (a d : Nat) (ls : List Label) :
    (ls.map (fun l => fiber q a l (d + 1) (l.i + 1) (l.i' + 1))).sum -
      q * (ls.map (fun l => fiber q a l d l.i l.i')).sum =
    (ls.map (fun l =>
      if l.d0 = d + 1 then atMultiplier q a l 0 (l.i + 1) (l.i' + 1) else 0)).sum := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    simp only [List.map_cons, List.sum_cons, Int.mul_add]
    have h := fiber_pair q a l d
    omega

/-- One way to assemble a truncated inversion window without losing the last
positive term. A row stores the term and its transferred (unscaled) child. -/
def paired (q : Int) (rows : List (Int × Int)) : Int :=
  (rows.map (fun r => r.1 - q * r.2)).sum

theorem boundary (q terminal : Int) (rows : List (Int × Int)) :
    paired q rows + terminal =
      (rows.map Prod.fst).sum + terminal - q * (rows.map Prod.snd).sum := by
  induction rows with
  | nil => simp [paired]
  | cons r rs ih =>
    simp only [paired, List.map_cons, List.sum_cons, Int.mul_add] at *
    omega

-- Monic coefficient strings are freely chosen below the leading 1.
-- Recursively multiplying by q counts those options without enumeration.
def monicCount (q : Nat) : Nat → Nat
  | 0 => 1
  | f + 1 => monicCount q f * q

theorem monicCount_eq (q f : Nat) : monicCount q f = q^f := by
  induction f with
  | zero => rfl
  | succ f ih => simp [monicCount, ih, Nat.pow_succ]

/-- Sum over 0 ≤ e ≤ E of Y(e,e) − q Y(e,e−1), with the negative
index absent at e = 0. -/
def inversion (q : Int) (Y : Nat → Nat → Int) : Nat → Int
  | 0 => Y 0 0
  | E + 1 => inversion q Y E + (Y (E + 1) (E + 1) - q * Y (E + 1) E)

/-- Sum over 0 ≤ j < E of Y(j,j) − q Y(j+1,j). -/
def transfer (q : Int) (Y : Nat → Nat → Int) : Nat → Int
  | 0 => 0
  | E + 1 => transfer q Y E + (Y E E - q * Y (E + 1) E)

theorem abel (q : Int) (Y : Nat → Nat → Int) (E : Nat) :
    inversion q Y E = transfer q Y E + Y E E := by
  induction E with
  | zero => simp [inversion, transfer]
  | succ E ih =>
      simp only [inversion, transfer, ih]
      omega

#print axioms abel
#print axioms monicCount_eq
#print axioms fiber_pair
#print axioms finite_pair
#print axioms boundary

end Q729.AdjacentDegree
