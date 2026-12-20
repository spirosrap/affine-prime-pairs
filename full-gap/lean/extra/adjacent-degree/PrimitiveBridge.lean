import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finite.GaloisField

/-! The polynomial part of the adjacent inversion-degree cancellation.
The congruence system is the fixed-label system *after* expanding the
two Ramanujan sums. No original numerator/lift coprimality condition
is dropped in this file; that expansion is a separate step. -/

namespace Q729.PrimitiveBridge
open Polynomial
noncomputable section

variable {F : Type*} [Field F]

structure Triple (F : Type*) [Field F] where
  d : F[X]
  y : F[X]
  z : F[X]

def scale (a : F[X]) (u : Triple F) : Triple F :=
  ⟨a * u.d, a * u.y, a * u.z⟩

def Sol (C C' R R' : F[X]) (u : Triple F) : Prop :=
  (C ∣ u.d * R - C' * u.y) ∧ (C' ∣ u.d * R' + C * u.z)

def Prim (u : Triple F) : Prop :=
  ∃ a b c : F[X], a*u.d + b*u.y + c*u.z = 1

def Cap (d i j : Nat) (u : Triple F) : Prop :=
  u.d.Monic ∧ u.y ≠ 0 ∧ u.z ≠ 0 ∧
  u.d.natDegree ≤ d ∧ u.y.natDegree < i ∧ u.z.natDegree < j

theorem scale_sol {C C' R R' a : F[X]} {u : Triple F} (h : Sol C C' R R' u) :
    Sol C C' R R' (scale a u) := by
  have h1 : (a*u.d)*R-C'*(a*u.y) = a*(u.d*R-C'*u.y) := by ring
  have h2 : (a*u.d)*R'+C*(a*u.z) = a*(u.d*R'+C*u.z) := by ring
  exact ⟨h1.symm ▸ dvd_mul_of_dvd_right h.1 a, h2.symm ▸ dvd_mul_of_dvd_right h.2 a⟩

/-- A cap is rectangular; the degree loss applies on each numerator leg. -/
theorem cross {C C' R R' : F[X]} {d i j : Nat} {u v : Triple F}
    (hc : Prime C) (hc' : Prime C') (hn : ¬ C ∣ C') (hn' : ¬ C' ∣ C)
    (hb : d+i ≤ C.natDegree) (hb' : d+j ≤ C'.natDegree)
    (hu : Sol C C' R R' u) (hv : Sol C C' R R' v)
    (huc : Cap d i j u) (hvc : Cap d i j v) :
    u.d*v.y = v.d*u.y ∧ u.d*v.z = v.d*u.z := by
  have ha : C ∣ C'*(u.d*v.y-v.d*u.y) := by
    have h : C ∣ u.d*(v.d*R-C'*v.y) - v.d*(u.d*R-C'*u.y) :=
      dvd_sub (dvd_mul_of_dvd_right hv.1 _) (dvd_mul_of_dvd_right hu.1 _)
    convert dvd_neg.mpr h using 1; ring
  have ha' : C' ∣ C*(u.d*v.z-v.d*u.z) := by
    have h : C' ∣ u.d*(v.d*R'+C*v.z) - v.d*(u.d*R'+C*u.z) :=
      dvd_sub (dvd_mul_of_dvd_right hv.2 _) (dvd_mul_of_dvd_right hu.2 _)
    convert h using 1; ring
  have b1 (A B : F[X]) (hA : A.natDegree ≤ d) (hB : B.natDegree < i) :
      (A*B).natDegree < C.natDegree :=
    natDegree_mul_le.trans_lt (by omega)
  have b2 (A B : F[X]) (hA : A.natDegree ≤ d) (hB : B.natDegree < j) :
      (A*B).natDegree < C'.natDegree :=
    natDegree_mul_le.trans_lt (by omega)
  exact ⟨sub_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt ((hc.dvd_mul.mp ha).resolve_left hn)
      ((natDegree_sub_le _ _).trans_lt (max_lt (b1 _ _ huc.2.2.2.1 hvc.2.2.2.2.1)
        (b1 _ _ hvc.2.2.2.1 huc.2.2.2.2.1)))),
    sub_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt ((hc'.dvd_mul.mp ha').resolve_left hn')
      ((natDegree_sub_le _ _).trans_lt (max_lt (b2 _ _ huc.2.2.2.1 hvc.2.2.2.2.2)
        (b2 _ _ hvc.2.2.2.1 huc.2.2.2.2.2))))⟩

theorem scale_of_cross {u v : Triple F} (hp : Prim u) (hd : u.d ≠ 0)
    (hy : u.d*v.y = v.d*u.y) (hz : u.d*v.z = v.d*u.z) :
    ∃! a : F[X], v = scale a u := by
  obtain ⟨a,b,c,h⟩ := hp
  let m := a*v.d+b*v.y+c*v.z
  have hm : m*u.d = v.d := by
    calc
      m*u.d = a*(u.d*v.d)+b*(u.d*v.y)+c*(u.d*v.z) := by dsimp [m]; ring
      _ = a*(u.d*v.d)+b*(v.d*u.y)+c*(v.d*u.z) := by rw [hy,hz]
      _ = (a*u.d+b*u.y+c*u.z)*v.d := by ring
      _ = v.d := by rw [h,one_mul]
  have hdy : u.d*v.y = u.d*(m*u.y) := by rw [hy, ← hm]; ring
  have hdz : u.d*v.z = u.d*(m*u.z) := by rw [hz, ← hm]; ring
  have hY := mul_left_cancel₀ hd hdy
  have hZ := mul_left_cancel₀ hd hdz
  refine ⟨m, ?_, ?_⟩
  · cases v
    simp only [scale, Triple.mk.injEq] at *
    exact ⟨hm.symm, hY, hZ⟩
  · intro n hn
    have hn' := congrArg Triple.d hn
    change v.d = n*u.d at hn'
    exact mul_right_cancel₀ hd (hn'.symm.trans hm.symm)


variable [DecidableEq F]

/-- A nonempty reference triple has a monic common divisor whose quotient
has an explicit three-variable Bézout identity, including repeated factors. -/
theorem primitive_factor (u : Triple F) (h : u.d.Monic) :
    ∃ (g : F[X]) (v : Triple F), g.Monic ∧ v.d.Monic ∧ Prim v ∧ u = scale g v := by
  let k := EuclideanDomain.gcd u.y u.z
  let b := EuclideanDomain.gcd u.d k
  let g := normalize b
  have hb : b ≠ 0 := fun hx => h.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp hx).1
  have hg : g.Monic := monic_normalize hb
  have hgD : g ∣ u.d := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left _ _)
  have hgK : g ∣ k := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right _ _)
  obtain ⟨D,hD⟩ := hgD
  obtain ⟨Y,hY⟩ := hgK.trans (EuclideanDomain.gcd_dvd_left u.y u.z)
  obtain ⟨Z,hZ⟩ := hgK.trans (EuclideanDomain.gcd_dvd_right u.y u.z)
  let A := EuclideanDomain.gcdA u.d k
  let B := EuclideanDomain.gcdB u.d k
  let U := EuclideanDomain.gcdA u.y u.z
  let V := EuclideanDomain.gcdB u.y u.z
  have hb' : b = u.d*A+(u.y*U+u.z*V)*B := by
    calc
      b = u.d*A+k*B := EuclideanDomain.gcd_eq_gcd_ab _ _
      _ = u.d*A+(u.y*U+u.z*V)*B :=
        congrArg (fun v => u.d*A+v*B) (EuclideanDomain.gcd_eq_gcd_ab u.y u.z)
  let w : F[X] := ↑(normUnit b)
  have hgw : g = b*w := normalize_apply b
  have hbez : A*w*D+(U*B*w)*Y+(V*B*w)*Z = 1 := by
    apply mul_left_cancel₀ hg.ne_zero
    calc
      g*(A*w*D+(U*B*w)*Y+(V*B*w)*Z) =
        ((g*D)*A+((g*Y)*U+(g*Z)*V)*B)*w := by ring
      _ = g*1 := by rw [← hD, ← hY, ← hZ, ← hb', ← hgw, mul_one]
  refine ⟨g, ⟨D,Y,Z⟩, hg, hg.of_mul_monic_left (hD ▸ h), ⟨A*w,U*B*w,V*B*w,hbez⟩, ?_⟩
  cases u
  simpa only [scale, Triple.mk.injEq] using And.intro hD (And.intro hY hZ)

omit [DecidableEq F] in
/-- Removing the common factor preserves the expanded congruences.
The degree bound ensures neither prime divides that factor. -/
theorem unscale_sol {C C' R R' g : F[X]} {v : Triple F}
    (hc : Prime C) (hc' : Prime C') (hg : g ≠ 0)
    (hd : g.natDegree < C.natDegree) (hd' : g.natDegree < C'.natDegree)
    (hs : Sol C C' R R' (scale g v)) : Sol C C' R R' v := by
  have h1 : g*(v.d*R-C'*v.y) = (g*v.d)*R-C'*(g*v.y) := by ring
  have h2 : g*(v.d*R'+C*v.z) = (g*v.d)*R'+C*(g*v.z) := by ring
  exact ⟨(hc.dvd_mul.mp (h1.symm ▸ hs.1)).resolve_left
      (fun h => hg (eq_zero_of_dvd_of_natDegree_lt h hd)),
    (hc'.dvd_mul.mp (h2.symm ▸ hs.2)).resolve_left
      (fun h => hg (eq_zero_of_dvd_of_natDegree_lt h hd'))⟩

omit [DecidableEq F] in
theorem left_cap_of_scaled {d i j : Nat} {g : F[X]} {v : Triple F}
    (hg : g.Monic) (hs : Cap d i j (scale g v)) : Cap d i j v := by
  obtain ⟨hD,hY,hZ,hd,hi,hj⟩ := hs
  have hmd : v.d.Monic := hg.of_mul_monic_left hD
  have hy : v.y ≠ 0 := fun e => hY (by simp [scale,e])
  have hz : v.z ≠ 0 := fun e => hZ (by simp [scale,e])
  change (g*v.d).natDegree ≤ d at hd
  change (g*v.y).natDegree < i at hi
  change (g*v.z).natDegree < j at hj
  rw [hg.natDegree_mul hmd] at hd
  rw [hg.natDegree_mul' hy] at hi
  rw [hg.natDegree_mul' hz] at hj
  exact ⟨hmd,hy,hz,by omega,by omega,by omega⟩

/-- A nonempty capped congruence solution set has a primitive monic
direction, and each solution arises from a unique monic multiplier. -/
theorem family {C C' R R' : F[X]} {d i j : Nat} {u : Triple F}
    (hc : Prime C) (hc' : Prime C') (hn : ¬ C ∣ C') (hn' : ¬ C' ∣ C)
    (hb : d+i ≤ C.natDegree) (hb' : d+j ≤ C'.natDegree)
    (hus : Sol C C' R R' u) (huc : Cap d i j u) :
    ∃ v : Triple F, Sol C C' R R' v ∧ Cap d i j v ∧ Prim v ∧
      ∀ w : Triple F, Sol C C' R R' w → Cap d i j w →
        ∃! g : F[X], g.Monic ∧ w = scale g v := by
  obtain ⟨g,v,hgm,hvm,hvp,e⟩ := primitive_factor u huc.1
  rw [e] at huc hus
  have hvc := left_cap_of_scaled hgm huc
  have hgd : g.natDegree ≤ d := by
    have h := huc.2.2.2.1
    change (g*v.d).natDegree ≤ d at h
    rw [hgm.natDegree_mul hvm] at h
    omega
  have hvs := unscale_sol hc hc' hgm.ne_zero (by have := hvc.2.2.2.2.1; omega)
    (by have := hvc.2.2.2.2.2; omega) hus
  refine ⟨v,hvs,hvc,hvp,?_⟩
  intro w hws hwc
  obtain ⟨hy,hz⟩ := cross hc hc' hn hn' hb hb' hvs hws hvc hwc
  obtain ⟨a,hea,huniq⟩ := scale_of_cross hvp hvm.ne_zero hy hz
  have haa : w.d = a*v.d := congrArg Triple.d hea
  have ham : a.Monic := hvm.of_mul_monic_right (haa ▸ hwc.1)
  exact ⟨a,⟨ham,hea⟩,fun z hz => huniq z hz.2⟩

def AtDegree (C C' R R' : F[X]) (d i j k : Nat) :=
  { w : Triple F // Sol C C' R R' w ∧ Cap d i j w ∧ w.d.natDegree = k }

omit [DecidableEq F] in
theorem cap_scale {g : F[X]} {v : Triple F} {d i j : Nat}
    (hg : g.Monic) (hD : v.d.Monic) (hY : v.y ≠ 0) (hZ : v.z ≠ 0)
    (hd : g.natDegree+v.d.natDegree ≤ d)
    (hi : g.natDegree+v.y.natDegree < i)
    (hj : g.natDegree+v.z.natDegree < j) :
    Cap d i j (scale g v) := by
  refine ⟨hg.mul hD, mul_ne_zero hg.ne_zero hY, mul_ne_zero hg.ne_zero hZ, ?_, ?_, ?_⟩
  · change (g*v.d).natDegree ≤ d
    rwa [hg.natDegree_mul hD]
  · change (g*v.y).natDegree < i
    rwa [hg.natDegree_mul' hY]
  · change (g*v.z).natDegree < j
    rwa [hg.natDegree_mul' hZ]

/-- Exact fiber bijection, not just an upper bound on the number of lifts. -/
def fiberEquiv {C C' R R' : F[X]} {d i j f : Nat} {v : Triple F}
    (hc : Prime C) (hc' : Prime C') (hn : ¬ C ∣ C') (hn' : ¬ C' ∣ C)
    (hb : d+i ≤ C.natDegree) (hb' : d+j ≤ C'.natDegree)
    (hvs : Sol C C' R R' v) (hvc : Cap d i j v) (hp : Prim v)
    (hd : f+v.d.natDegree ≤ d) (hi : f+v.y.natDegree < i)
    (hj : f+v.z.natDegree < j) :
    {g : F[X] // g.Monic ∧ g.natDegree = f} ≃
      AtDegree C C' R R' d i j (f+v.d.natDegree) := by
  apply Equiv.ofBijective (f := fun g => ⟨scale g.1 v, scale_sol hvs,
    cap_scale g.2.1 hvc.1 hvc.2.1 hvc.2.2.1
      (by simpa [g.2.2] using hd) (by simpa [g.2.2] using hi)
      (by simpa [g.2.2] using hj),
    (g.2.1.natDegree_mul hvc.1).trans (by rw [g.2.2])⟩)
  constructor
  · intro a b hab
    apply Subtype.ext
    apply mul_right_cancel₀ hvc.1.ne_zero
    exact congrArg (fun t : AtDegree C C' R R' d i j (f+v.d.natDegree) => t.1.d) hab
  · intro w
    obtain ⟨hy,hz⟩ := cross hc hc' hn hn' hb hb' hvs w.2.1 hvc w.2.2.1
    obtain ⟨a,e,_⟩ := scale_of_cross hp hvc.1.ne_zero hy hz
    have ed : w.1.d = a*v.d := congrArg Triple.d e
    have am : a.Monic := hvc.1.of_mul_monic_right (ed ▸ w.2.2.1.1)
    have ex := w.2.2.2
    rw [ed, am.natDegree_mul hvc.1] at ex
    refine ⟨⟨a,am,by omega⟩, ?_⟩
    exact Subtype.ext e.symm

omit [DecidableEq F] in
/-- Counting monic multipliers uses their free coefficients. -/
theorem monic_card [Fintype F] (f : Nat) :
    Nat.card {g : F[X] // g.Monic ∧ g.natDegree = f} = (Fintype.card F)^f := by
  let e := (monicEquivDegreeLT (R := F) f).trans (degreeLTEquiv F f).toEquiv
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

omit [DecidableEq F] in
theorem fiber_card [Fintype F] {C C' R R' : F[X]} {d i j f : Nat} {v : Triple F}
    (hc : Prime C) (hc' : Prime C') (hn : ¬ C ∣ C') (hn' : ¬ C' ∣ C)
    (hb : d+i ≤ C.natDegree) (hb' : d+j ≤ C'.natDegree)
    (hvs : Sol C C' R R' v) (hvc : Cap d i j v) (hp : Prim v)
    (hd : f+v.d.natDegree ≤ d) (hi : f+v.y.natDegree < i)
    (hj : f+v.z.natDegree < j) :
    Nat.card (AtDegree C C' R R' d i j (f+v.d.natDegree)) = (Fintype.card F)^f := by
  rw [← Nat.card_congr (fiberEquiv hc hc' hn hn' hb hb' hvs hvc hp hd hi hj)]
  exact monic_card f

omit [DecidableEq F] in
/-- An arbitrary determinant slice, including an empty slice below the
primitive degree or after either shifted numerator cap fails. -/
theorem fiber_card_total [Fintype F] {C C' R R' : F[X]} {d i j k : Nat} {v : Triple F}
    (hc : Prime C) (hc' : Prime C') (hn : ¬ C ∣ C') (hn' : ¬ C' ∣ C)
    (hb : d+i ≤ C.natDegree) (hb' : d+j ≤ C'.natDegree)
    (hvs : Sol C C' R R' v) (hvc : Cap d i j v) (hp : Prim v) :
    Nat.card (AtDegree C C' R R' d i j k) =
    if v.d.natDegree ≤ k ∧ k ≤ d ∧
       (k-v.d.natDegree)+v.y.natDegree < i ∧
       (k-v.d.natDegree)+v.z.natDegree < j
    then (Fintype.card F)^(k-v.d.natDegree) else 0 := by
  classical
  split_ifs with h
  · obtain ⟨hk,hd,hi,hj⟩ := h
    have e : k-v.d.natDegree+v.d.natDegree = k := by omega
    have H := fiber_card hc hc' hn hn' hb hb' hvs hvc hp
      (f := k-v.d.natDegree) (by omega) hi hj
    simpa only [e] using H
  · have he : IsEmpty (AtDegree C C' R R' d i j k) := ⟨fun w => by
      obtain ⟨hy,hz⟩ := cross hc hc' hn hn' hb hb' hvs w.2.1 hvc w.2.2.1
      obtain ⟨g,e,_⟩ := scale_of_cross hp hvc.1.ne_zero hy hz
      have ed : w.1.d = g*v.d := congrArg Triple.d e
      have ey : w.1.y = g*v.y := congrArg Triple.y e
      have ez : w.1.z = g*v.z := congrArg Triple.z e
      have gm : g.Monic := hvc.1.of_mul_monic_right (ed ▸ w.2.2.1.1)
      have dE := w.2.2.2
      have dB := w.2.2.1.2.2.2.1
      have yB := w.2.2.1.2.2.2.2.1
      have zB := w.2.2.1.2.2.2.2.2
      rw [ed, gm.natDegree_mul hvc.1] at dE dB
      rw [ey, gm.natDegree_mul' hvc.2.1] at yB
      rw [ez, gm.natDegree_mul' hvc.2.2.1] at zB
      exact h ⟨by omega, by omega, by omega, by omega⟩⟩
    exact Nat.card_eq_zero.mpr (Or.inl he)


omit [DecidableEq F] in
theorem monic_scale_primitive {g : F[X]} {v : Triple F} (hg : g.Monic)
    (hp : Prim (scale g v)) : g = 1 := by
  obtain ⟨a,b,c,h⟩ := hp
  have hd : g ∣ (1 : F[X]) := ⟨a*v.d+b*v.y+c*v.z, by
    change a*(g*v.d)+b*(g*v.y)+c*(g*v.z) = 1 at h
    rw [← h]
    ring⟩
  exact hg.eq_one_of_isUnit (isUnit_of_dvd_one hd)

omit [DecidableEq F] in
/-- Distinct monic prime centers of equal degree satisfy both nondivision conditions. -/
theorem distinct_centers {C C' : F[X]} (hC : C.Monic) (hC' : C'.Monic)
    (hdeg : C.natDegree = C'.natDegree) (hne : C ≠ C') :
    (¬ C ∣ C') ∧ (¬ C' ∣ C) := by
  constructor
  · rintro ⟨g,hg⟩
    have hgm : g.Monic := hC.of_mul_monic_left (hg ▸ hC')
    have h := hdeg
    rw [hg, hC.natDegree_mul hgm] at h
    have : g = 1 := eq_one_of_monic_natDegree_zero hgm (by omega)
    exact hne (by simpa [this] using hg.symm)
  · rintro ⟨g,hg⟩
    have hgm : g.Monic := hC'.of_mul_monic_left (hg ▸ hC)
    have h := hdeg
    rw [hg, hC'.natDegree_mul hgm] at h
    have : g = 1 := eq_one_of_monic_natDegree_zero hgm (by omega)
    exact hne (by simpa [this] using hg)

instance primeThree : Fact (Nat.Prime 3) := ⟨by decide⟩
abbrev K := GaloisField 3 6

/-- Instantiation of the multiplier count to the field in the benchmark. -/
theorem monic_card729 (f : Nat) :
    Nat.card {g : K[X] // g.Monic ∧ g.natDegree = f} = 729^f := by
  letI : Fintype K := Fintype.ofFinite K
  have h : Fintype.card K = 729 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 6 (by decide)
  rw [monic_card, h]

omit [DecidableEq F] in
/-- The unsigned slice counts before taking a signed difference. Apply to
the four fine/coarse cap combinations and retain their original weights.
For common labels, the only unpaired term is the primitive upper slice. -/
theorem paired_counts [Fintype F] {C C' R R' : F[X]} {d i j : Nat} {v : Triple F}
    (hc : Prime C) (hc' : Prime C') (hn : ¬ C ∣ C') (hn' : ¬ C' ∣ C)
    (hb : d+1+(i+1) ≤ C.natDegree) (hb' : d+1+(j+1) ≤ C'.natDegree)
    (hvs : Sol C C' R R' v) (hvc : Cap (d+1) (i+1) (j+1) v) (hp : Prim v) :
    Nat.card (AtDegree C C' R R' (d+1) (i+1) (j+1) (d+1)) =
      Fintype.card F * Nat.card (AtDegree C C' R R' (d+1) i j d) +
      (if v.d.natDegree = d+1 then 1 else 0) := by
  classical
  -- In the upper-cap model the primitive reference need not fit the smaller
  -- lower caps. If it does not, no multiple can fit them.
  have lower : Nat.card (AtDegree C C' R R' (d+1) i j d) =
      if v.d.natDegree ≤ d ∧ d-v.d.natDegree+v.y.natDegree < i ∧
        d-v.d.natDegree+v.z.natDegree < j
      then (Fintype.card F)^(d-v.d.natDegree) else 0 := by
    by_cases h : v.y.natDegree < i ∧ v.z.natDegree < j
    · have vsmall : Cap (d+1) i j v :=
        ⟨hvc.1,hvc.2.1,hvc.2.2.1,hvc.2.2.2.1,h.1,h.2⟩
      rw [fiber_card_total hc hc' hn hn' (by omega) (by omega) hvs vsmall hp]
      simp
    · have he : IsEmpty (AtDegree C C' R R' (d+1) i j d) := ⟨fun w => by
        have wc := w.2.2.1
        have wc' : Cap (d+1) (i+1) (j+1) w.1 :=
          ⟨wc.1,wc.2.1,wc.2.2.1,wc.2.2.2.1,by have := wc.2.2.2.2.1; omega,
            by have := wc.2.2.2.2.2; omega⟩
        obtain ⟨hy,hz⟩ := cross hc hc' hn hn' hb hb' hvs w.2.1 hvc wc'
        obtain ⟨g,e,_⟩ := scale_of_cross hp hvc.1.ne_zero hy hz
        have ed : w.1.d = g*v.d := congrArg Triple.d e
        have gm : g.Monic := hvc.1.of_mul_monic_right (ed ▸ wc.1)
        have yB := wc.2.2.2.2.1
        have zB := wc.2.2.2.2.2
        rw [show w.1.y = g*v.y from congrArg Triple.y e, gm.natDegree_mul' hvc.2.1] at yB
        rw [show w.1.z = g*v.z from congrArg Triple.z e, gm.natDegree_mul' hvc.2.2.1] at zB
        exact h ⟨by omega, by omega⟩⟩
      rw [Nat.card_eq_zero.mpr (Or.inl he), if_neg]
      exact fun l => h ⟨by have := l.2.1; omega, by have := l.2.2; omega⟩
  rw [lower, fiber_card_total hc hc' hn hn' hb hb' hvs hvc hp]
  by_cases h : v.d.natDegree ≤ d
  · have e : d+1-v.d.natDegree = d-v.d.natDegree+1 := by omega
    have ne : v.d.natDegree ≠ d+1 := by omega
    have hupper : (v.d.natDegree ≤ d+1 ∧ d+1 ≤ d+1 ∧
        d+1-v.d.natDegree+v.y.natDegree < i+1 ∧
        d+1-v.d.natDegree+v.z.natDegree < j+1) ↔
        (v.d.natDegree ≤ d ∧ d-v.d.natDegree+v.y.natDegree < i ∧
        d-v.d.natDegree+v.z.natDegree < j) := by omega
    simp only [hupper, if_neg ne, add_zero]
    split_ifs <;> simp [e, pow_succ, mul_comm]
  · have e : v.d.natDegree = d+1 := by have := hvc.2.2.2.1; omega
    have hy := hvc.2.2.2.2.1
    have hz := hvc.2.2.2.2.2
    simp [e, hy, hz]

#print axioms family
#print axioms fiberEquiv
#print axioms fiber_card_total
#print axioms monic_scale_primitive
#print axioms monic_card729
#print axioms paired_counts

end
end Q729.PrimitiveBridge
