import Reduction
namespace Gaps
variable {K : Type} [Field K]

/-- §3. An accepting test on each letter, in outer-to-inner order. -/
def Pass (S : Set K) : List K → Prop
  | [] => True
  | c :: t => c ∈ S ∧ Pass (f c ⁻¹' S) t

def Good (H : Set K) : Set K := {x | ∀ h ∈ H, ¬ IsSquare (x+h)}
def Locks (S : Set K) (r : List K) := Pass S r ∧ ∀ x, word r x ∈ S

theorem pass_append (S : Set K) (r t : List K) :
    Pass S (r++t) ↔ Pass S r ∧ Pass (word r ⁻¹' S) t := by
  induction r generalizing S with
  | nil => simp [Pass, show word ([] : List K) = id from rfl]
  | cons c r ih => rw [List.cons_append, Pass, Pass, ih, ← and_assoc]; rfl

theorem pass_of_all {S : Set K} (h : ∀ x, x ∈ S) (t : List K) : Pass S t := by
  induction t generalizing S with
  | nil => trivial
  | cons c t ih => exact ⟨h c, ih (S := f c ⁻¹' S) (fun x => h _)⟩

theorem Locks.tail {S : Set K} {r : List K} (hr : Locks S r) (t : List K) :
    Pass S (r++t) :=
  (pass_append ..).mpr ⟨hr.1, pass_of_all (S := word r ⁻¹' S) hr.2 t⟩

theorem pass_subfield {S : Set K} [CharP K 3] (h : ∀ x, L x → x ∈ S)
    (r : List K) (hr : ∀ c ∈ r, L c) : Pass S r := by
  induction r generalizing S with
  | nil => trivial
  | cons c r ih =>
    have hc := hr c (by simp)
    exact ⟨h _ hc, ih (S := f c ⁻¹' S) (fun x hx => h _ (f_L hc (.inl hx)))
      (fun b hb => hr b (by simp [hb]))⟩

theorem six_tests {S : Set K} {u : K} (h : u ∈ S) (h' : u+1 ∈ S) : Pass S (outer u) := by
  simp [Pass, outer, f, h, h', add_comm (1 : K) u]

def pattern (w j : K) : Set K :=
  {h | ∃ s : K, A s = 0 ∧ (h = w*s ∨ h = w*(s+j))}

theorem pattern_zero (w j : K) : 0 ∈ pattern w j :=
  ⟨0, by simp [A], .inl (by simp)⟩

variable [CharP K 3]

theorem shifted_U (a : K) {j h : K} (hj : j^2 = -1) (hh : h ∈ pattern 1 j) :
    U a (a+j+h) := by
  obtain ⟨s,hs,rfl | rfl⟩ := hh
  · exact ⟨s,j,hs,hj,by ring⟩
  · exact ⟨s,-j,hs,by simpa using hj,by linear_combination j * (three_zero (K := K))⟩

theorem base_lock [Fintype K] (hq : Fintype.card K = 729) {a j : K}
    (ha : A a = 1) (hj : j^2 = -1) {r : List K}
    (hr : ∀ c ∈ r, L c) (hi : ∀ x, L (word r x)) :
    Locks (Good (pattern 1 j)) (outer (a+j) ++ r) := by
  have small (x : K) (hx : L x) : word (outer (a+j)) x ∈ Good (pattern 1 j) := by
    intro h hh
    have ht := eq7 hq ha (shifted_U a hj hh) x hx
    rw [outer_eval, add_assoc]; rwa [outer_eval] at ht
  constructor
  · apply (pass_append ..).mpr
    constructor
    · apply six_tests
      · intro h hh
        simpa using eq6 hq ha (shifted_U a hj hh) (t := 0) (.inl (by simp [A]))
      · intro h hh
        rw [add_right_comm]
        exact eq6 hq ha (shifted_U a hj hh) (.inl (by simp [A]))
    · exact pass_subfield (S := word (outer (a+j)) ⁻¹' Good (pattern 1 j)) small r hr
  · intro x
    rw [word_append]
    exact small _ (hi x)

theorem alpha_exists [Fintype K] (hq : Fintype.card K = 729) : ∃ a : K, A a = 1 := by
  have hn : ¬ ∀ x : Kˣ, x^56 = 1 := by
    rw [FiniteField.forall_pow_eq_one_iff, hq]; decide
  obtain ⟨u,hu⟩ := not_forall.mp hn
  let y : K := (u : K)^28
  have yl : y^27 = y := by
    have h : (u : K)^728 = 1 := by
      simpa only [hq] using FiniteField.pow_card_sub_one_eq_one _ u.ne_zero
    unfold y
    rw [← pow_mul, show 28*27 = 728+28 by decide, pow_add, h, one_mul]
  have ny : A y ≠ 0 := by
    intro h
    have hy : y ≠ 0 := pow_ne_zero _ u.ne_zero
    apply hu
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one, show 56 = 28*2 by decide, pow_mul]
    change y^2 = 1
    apply mul_right_cancel₀ hy
    unfold A at h
    rw [← pow_succ, one_mul]
    exact sub_eq_zero.mp h
  have aux (x : K) (nz : A x ≠ 0) (hx : A (A x) = 0) : ∃ a : K, A a = 1 := by
    rcases (prime_iff _).mp hx with e | e | e
    · contradiction
    · exact ⟨x,e⟩
    · exact ⟨-x,by unfold A at *; linear_combination -e⟩
  by_cases g : A (A y) = 0
  · exact aux y ny g
  apply aux (A y) g
  unfold A
  grind only

omit [CharP K 3] in
theorem i_exists [Fintype K] (hq : Fintype.card K = 729) : ∃ j : K, j^2 = -1 := by
  have hc : ringChar K ≠ 2 := by rw [Ne, FiniteField.even_card_iff_char_two, hq]; decide
  have h : IsSquare (-1 : K) := (FiniteField.isSquare_iff hc (neg_ne_zero.mpr one_ne_zero)).mpr
    (by rw [hq]; norm_num)
  obtain ⟨j,hj⟩ := h
  exact ⟨j,by rw [pow_two, ← hj]⟩

end Gaps
