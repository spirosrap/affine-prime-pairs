import Prefix
namespace Gaps
variable {K : Type} [Field K]

/-- For w^91=1, w^46 is its unique square root in the same subgroup. -/
def scale (w : K) : List K → List K
  | [] => []
  | c :: t => w*c :: scale (w^46) t

theorem scale_length (w : K) (t : List K) : (scale w t).length = t.length := by
  induction t generalizing w <;> simp [scale, *]

theorem lock_scale {S T : Set K} {r : List K} {w : K} (hw : w^91 = 1)
    (hs : ∀ x ∈ S, w*x ∈ T) (hr : Locks S r) : Locks T (scale w r) := by
  induction r generalizing w S T with
  | nil =>
    have nw : w ≠ 0 := by intro h; simp [h] at hw
    refine ⟨trivial, fun x => ?_⟩
    simpa [scale, word, nw, mul_div_cancel₀] using hs (x/w) (hr.2 (x/w))
  | cons c r ih =>
    have hh : (w^46)^2 = w := by
      rw [← pow_mul, show 46*2 = 91+1 by decide, pow_succ, hw, one_mul]
    have hn : (w^46)^91 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hw, one_pow]
    have hstep (x : K) (hx : x ∈ f c ⁻¹' S) : w^46*x ∈ f (w*c) ⁻¹' T := by
      change (w^46*x)^2+w*c ∈ T
      rw [mul_pow, hh, ← mul_add]
      exact hs (f c x) hx
    have tail := ih hn hstep (show Locks (f c ⁻¹' S) r from ⟨hr.1.2, hr.2⟩)
    exact ⟨⟨hs c hr.1.1, tail.1⟩,tail.2⟩

theorem shifted_scale {j w : K} {H : Set K} (hw : w^91 = 1)
    (hH : H ⊆ pattern w j) (x : K) (hx : x ∈ Good (pattern 1 j)) : w*x ∈ Good H := by
  intro h hh sq
  obtain ⟨s,hs,ht⟩ := hH hh
  have h' : ∃ y ∈ pattern 1 j, h = w*y := by
    rcases ht with e | e
    · exact ⟨s,⟨s,hs,.inl (by simp)⟩,e⟩
    · exact ⟨s+j,⟨s,hs,.inr (by simp)⟩,e⟩
  obtain ⟨y,hy,rfl⟩ := h'
  obtain ⟨z,hz⟩ := sq
  apply hx y hy
  refine ⟨w^45*z, ?_⟩
  rw [mul_mul_mul_comm, ← hz, ← mul_add, ← mul_assoc,
      ← pow_add, ← pow_succ, hw, one_mul]

variable [CharP K 3] [Fintype K]

/-- §§4–6. This is simultaneous acceptance, before the polynomial bridge. -/
theorem locks49 (hq : Fintype.card K = 729) {j w : K} (hj : j^2 = -1)
    (hw : w^91 = 1) {H : Set K} (hH : H ⊆ pattern w j) :
    ∃ r : List K, r.length = 49 ∧ Locks (Good H) r := by
  obtain ⟨a,ha⟩ := alpha_exists hq
  obtain ⟨r,hr,hl,hi⟩ := eq9 hq
  exact ⟨scale w (outer (a+j) ++ r), by simp [scale_length, outer, hr],
    lock_scale hw (shifted_scale hw hH) (base_lock hq ha hj hl hi)⟩

/-- w=h^456 and z=h^273. The second factor satisfies z^9=z. -/
theorem cover (hq : Fintype.card K = 729) {i h : K} (hi : i^2 = -1) (hh : h ≠ 0) :
    ∃ w j : K, w^91 = 1 ∧ (j = i ∨ j = -i) ∧ ({0,h} : Set K) ⊆ pattern w j := by
  have h728 : h^728 = 1 := by simpa only [hq] using FiniteField.pow_card_sub_one_eq_one h hh
  let w := h^456
  let z := h^273
  have hw : w^91 = 1 := by
    unfold w; rw [← pow_mul, show 456*91 = 728*57 by decide, pow_mul, h728, one_pow]
  have hz : z^9 = z := by
    unfold z
    rw [← pow_mul, show 273*9 = 728*3+273 by decide, pow_add, pow_mul, h728, one_pow, one_mul]
  have split : h = w*z := by
    unfold w z
    rw [← pow_add, show 456+273 = 728+1 by decide, pow_succ, h728, one_mul]
  let a := -(z+z^3)
  let b := i*(z-z^3)
  have ha : A a = 0 := by unfold A a; clear hw split h728 hh hi; grind only
  have hb : A b = 0 := by unfold A b; clear hw split h728 hh ha; grind only
  have decomp : z = a+b*i := by unfold a b; clear hw split h728 hh ha hb; grind only
  have hm : ∃ j, (j = i ∨ j = -i) ∧ h ∈ pattern w j := by
    rw [split, decomp]
    rcases (prime_iff _).mp hb with e | e | e
    · exact ⟨i,.inl rfl, a,ha,.inl (by rw [e]; ring)⟩
    · exact ⟨i,.inl rfl, a,ha,.inr (by rw [e]; ring)⟩
    · exact ⟨-i,.inr rfl, a,ha,.inr (by rw [e]; ring)⟩
  obtain ⟨j,hj,hm⟩ := hm
  exact ⟨w,j,hw,hj, by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact pattern_zero w j
    · exact hm⟩

end Gaps
