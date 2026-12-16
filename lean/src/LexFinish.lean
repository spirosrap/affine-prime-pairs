import LexCount
import LexProgress
import Polynomials

/-! §§5.2–6. The same R for all choices of the outer letter.
The proof of acceptance is separate from the image calculation. -/
namespace Gaps.Deterministic
open Finset Polynomial
open scoped Classical
noncomputable section

theorem invariant (j : ℕ) : pairs (state j) ≤ 39 - j :=
  invariant_from start_pairs j

theorem terminated (j : ℕ) (hj : 39 ≤ j) : bad (state j) = ∅ := by
  apply (zero_iff (state_closed j)).mp
  have h := invariant j
  omega

variable {K : Type} [Field K] [CharP K 3] {a i : K}

theorem field_invariant (ha : A a = 1) (hi : i^2 = -1) (j : ℕ) :
    Stable (I a i j) ∧ (exceptions (I a i j)).card = 2 * m (I a i j) ∧
    m (I a i j) ≤ 39 - j := by
  rw [m_eq ha hi,← image_bad ha hi,card_image_of_injective _ (decode_inj ha hi)]
  refine ⟨?_,twice_pairs (state_closed j),invariant j⟩
  intro x hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨_,state_closed j v hv,decode_conj ha hi v⟩

theorem eq8 (ha : A a = 1) (hi : i^2 = -1) (j : ℕ) :
    (0 < m (I a i j) → m (I a i (j+1)) ≤ m (I a i j) - 1) ∧
    (m (I a i j) = 0 → pick (state j) = none ∧ b a j = 0 ∧ m (I a i (j+1)) = 0) := by
  rw [m_eq ha hi,m_eq ha hi]
  refine ⟨progress (state_closed j),fun h => ?_⟩
  have e := (zero_iff (state_closed j)).mp h
  exact ⟨(pick_none_iff _).mpr e,by rw [b,(pad e).1,readT_zero],
    (zero_iff (state_closed (j+1))).mpr (pad e).2⟩

theorem in_J (ha : A a = 1) (hi : i^2 = -1) (j : ℕ) (hj : 39 ≤ j) :
    ∀ x ∈ I a i j, J x := by
  have ht := (pick_none_iff _).mpr (terminated j hj)
  have h := choice_rule ha hi j
  rw [ht] at h
  exact h.1

variable [Fintype K]

/-- Equation (9) for the computed list, with no existential word input. -/
theorem R_correct (hq : Fintype.card K = 729) (ha : A a = 1) (hi : i^2 = -1) :
    (R a).length = 43 ∧ (∀ c ∈ R a, L c) ∧ ∀ x, L (word (R a) x) := by
  refine ⟨by rw [R,List.length_map,coords_length],?_,?_⟩
  · intro c hc
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hc
    exact readT_fixed ha t
  · intro x
    rw [R_order,word]
    apply f_L (by simp [L])
    apply in_J ha hi 39 le_rfl
    rw [whole_image hq ha hi]
    exact mem_image_of_mem _ (mem_univ x)

/-- Equation (11) at every split, for every allowed u and u'. -/
theorem eq11 (hq : Fintype.card K = 729) (ha : A a = 1) (hi : i^2 = -1)
    {u u' : K} (hu' : U a u') {r t : List K} {c : K} (e : R a = r ++ c :: t) :
    word (outer u ++ r) c + (u'-u) = word (outer u') (word r c) ∧
    ¬ IsSquare (word (outer u ++ r) c + (u'-u)) := by
  have hl := (R_correct hq ha hi).2.1
  rw [e] at hl
  have hr : ∀ x ∈ r, L x := fun x hx => hl x (List.mem_append.mpr (.inl hx))
  have hc := hl c (List.mem_append.mpr (.inr (List.mem_cons_self ..)))
  have he : word (outer u ++ r) c + (u'-u) = word (outer u') (word r c) := by
    rw [word_append,outer_eval,outer_eval]
    ring
  exact ⟨he,by rw [he]; exact eq7 hq ha hu' _ (word_L hr hc)⟩

/-- All six shifts U-u, for a fixed R. -/
theorem all_U (hq : Fintype.card K = 729) (ha : A a = 1) (hi : i^2 = -1) (u : K) :
    Locks (Good {h | U a (u+h)}) (outer u ++ R a) := by
  obtain ⟨_,hl,hr⟩ := R_correct hq ha hi
  have small (x : K) (hx : L x) : word (outer u) x ∈ Good {h | U a (u+h)} := by
    intro h hh
    have e := eq7 hq ha (show U a (u+h) from hh) x hx
    rw [outer_eval,add_assoc]
    rwa [outer_eval] at e
  constructor
  · apply (pass_append ..).mpr
    constructor
    · apply six_tests
      · intro h hh
        simpa using eq6 hq ha (show U a (u+h) from hh) (t := 0) (.inl (by simp [A]))
      · intro h hh
        rw [add_right_comm]
        exact eq6 hq ha (show U a (u+h) from hh) (.inl (by simp [A]))
    · exact pass_subfield (S := word (outer u) ⁻¹' Good {h | U a (u+h)}) small _ hl
  · intro x
    rw [word_append]
    exact small _ (hr x)

def W (a j w : K) := scale w (outer (a+j) ++ R a)

theorem W_correct (hq : Fintype.card K = 729) (ha : A a = 1)
    {j w : K} (hj : j^2 = -1) (hw : w^91 = 1) {H : Set K} (hh : H ⊆ pattern w j) :
    (W a j w).length = 49 ∧ Locks (Good H) (W a j w) := by
  obtain ⟨hr,hl,hi⟩ := R_correct hq ha hj
  exact ⟨by simp [W,scale_length,outer,hr],
    lock_scale hw (shifted_scale hw hh) (base_lock hq ha hj hl hi)⟩

theorem W_irreducible (hq : Fintype.card K = 729) (ha : A a = 1)
    {j w : K} (hj : j^2 = -1) (hw : w^91 = 1) :
    (W a j w).length = 49 ∧ ∀ t : List K, ∀ z : K, ∀ h ∈ pattern w j,
      Irreducible (P (W a j w ++ t) z + C h) := by
  obtain ⟨hl,hs⟩ := W_correct hq ha hj hw (Set.Subset.refl _)
  exact ⟨hl,fun t z => (eq4 hq _ _ z).mpr (hs.tail t)⟩

end
end Gaps.Deterministic
