import Patterns
import Criterion
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.List.Induction

namespace Gaps
open Polynomial
noncomputable section
variable {K : Type} [Field K]

/-- (3), including the final input translation. -/
def P : List K → K → K[X]
  | [], a => X+C a
  | c::t, a => (P t a)^2+C c

theorem P_degree (r : List K) (a : K) : (P r a).natDegree = 2^r.length := by
  induction r with
  | nil => simp [P]
  | cons c t ih => rw [P,natDegree_add_C,natDegree_pow,ih,List.length_cons,pow_succ,mul_comm]

theorem P_pos (r : List K) (a : K) : 0 < (P r a).natDegree := by
  rw [P_degree]; exact pow_pos (by decide) _

theorem P_monic (r : List K) (a : K) : (P r a).Monic := by
  induction r with
  | nil => exact monic_X_add_C _
  | cons c t ih =>
    rw [P]
    apply (ih.pow 2).add_of_left
    apply degree_lt_degree
    rw [natDegree_C, natDegree_pow]
    have := P_pos t a
    omega

theorem P_shift (r : List K) (h : K) : (P r 0 + C h).Monic :=
  (P_monic r 0).add_of_left (degree_lt_degree (by rw [natDegree_C]; exact P_pos r _))

theorem P_eval (r : List K) (x : K) : eval x (P r 0) = word r x := by
  induction r <;> simp [P, word, f, *]

theorem P_append (r s : List K) (a : K) : P (r++s) a = (P r 0).comp (P s a) := by
  induction r with
  | nil => simp [P]
  | cons c r ih => rw [List.cons_append, P, P, add_comp, pow_comp, C_comp, ih]

theorem P_taylor (r : List K) (a h : K) : taylor a (P r 0 + C h) = P r a + C h := by
  rw [taylor_apply, add_comp, C_comp]
  simpa only [List.append_nil,P] using congrArg (fun q : K[X] => q+C h)
    (P_append r [] a).symm

def Joint (H : Set K) (p : K[X]) := ∀ h ∈ H, Irreducible (p+C h)

theorem joint_step [Fintype K] (hq : Fintype.card K = 729) (H : Set K) (r : List K) (c : K) :
    Joint H (P (r++[c]) 0) ↔ Joint H (P r 0) ∧ word r c ∈ Good H := by
  have step (h : K) :
      Irreducible (P (r++[c]) 0 + C h) ↔
      Irreducible (P r 0+C h) ∧ ¬ IsSquare (word r c+h) := by
    have hd : 0 < (P r 0+C h).natDegree := by rw [natDegree_add_C]; exact P_pos _ _
    have e := critical_step hq (P_shift r h) hd c
    rw [add_comp, C_comp, eval_add, eval_C, P_eval] at e
    rw [P_append, show P [c] 0 = X^2+C c by simp [P]]
    exact e
  exact ⟨fun l => ⟨fun h hh => ((step h).mp (l h hh)).1,
    fun h hh => ((step h).mp (l h hh)).2⟩,
    fun l h hh => (step h).mpr ⟨l.1 h hh,l.2 h hh⟩⟩

/-- Equation (4), both directions and every input translation. -/
theorem eq4 [Fintype K] (hq : Fintype.card K = 729) (H : Set K) (r : List K) (a : K) :
    Joint H (P r a) ↔ Pass (Good H) r := by
  have tr : Joint H (P r a) ↔ Joint H (P r 0) := by
    unfold Joint
    simp_rw [← P_taylor r a, translate_iff]
  rw [tr]
  clear tr
  induction r using List.reverseRecOn with
  | nil =>
    have base (h : K) : Irreducible (P [] 0+C h) := by
      simpa [P] using irreducible_X_sub_C (-h)
    exact iff_of_true (fun h _ => base h) trivial
  | append_singleton r c ih =>
    refine (joint_step hq H r c).trans ?_
    refine (and_congr ih (Iff.refl _)).trans ?_
    rw [pass_append]
    simp only [Pass, Set.mem_preimage, and_true]

/-- A single length-49 word works for all shifts and all continuations. -/
theorem six_irreducible [CharP K 3] [Fintype K] (hq : Fintype.card K = 729)
    {j w : K} (hj : j^2 = -1) (hw : w^91 = 1) :
    ∃ r : List K, r.length = 49 ∧ ∀ t : List K, ∀ a : K,
      ∀ h ∈ pattern w j, Irreducible (P (r++t) a+C h) := by
  obtain ⟨r,hr,hlock⟩ := locks49 hq hj hw (Set.Subset.refl _)
  exact ⟨r,hr,fun t a => (eq4 hq _ _ a).mpr (hlock.tail t)⟩

end
end Gaps
