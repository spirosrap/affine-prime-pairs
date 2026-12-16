import TraceExact
import LexMain

open Gaps Gaps.Deterministic Polynomial
namespace Exact
open scoped Classical
attribute [local irreducible] state

def xs40 : List V := List.map vec [0,27,108,189,243,351,378,432,567]

-- Once exhausted, the next step is exactly the manuscript's final square.
theorem s40 : state 40 = xs40.toFinset :=
  next_state s39 (padding 39 (by decide)).2.1 (by decide +kernel)

theorem final_card : (state 40).card = 9 := by
  have pw := increasing (xs := xs40) (by decide +kernel)
  have nd : xs40.Nodup := pw.imp (fun h e => (ne_of_lt h) (congrArg key e))
  rw [s40,List.toFinset_card_of_nodup nd]
  rfl

section Field
variable {K : Type} [Field K] [CharP K 3] {a i : K}

theorem literal_R (a : K) : R a = literalWord.map (readT a) := by
  rw [R,exact_coords]

theorem literal_W (a j w : K) :
    W a j w = scale w (outer (a+j) ++ literalWord.map (readT a)) := by
  rw [W,literal_R]

theorem field_first (ha : A a = 1) (hi : i^2 = -1) (j : ℕ) :
    m (I a i j) = 0 ↔ 19 ≤ j := by
  rw [m_eq ha hi,pairs_zero_iff]

theorem field_ninth (ha : A a = 1) (hi : i^2 = -1) :
    m (I a i 8) = 13 ∧ b a 8 = 0 ∧
    decode a i ((0,2,2),(0,1,1)) ∈ I a i 8 ∧ ¬ J (decode a i ((0,2,2),(0,1,1))) := by
  have h := choice_rule ha hi 8
  rw [active_zero.2.2.2.1] at h
  exact ⟨(m_eq ha hi 8).trans active_zero.2.2.1,
    by rw [b,active_zero.2.2.2.2.1,readT_zero], h.1,h.2.1⟩

theorem field_zeros (ha : A a = 1) (j : ℕ) :
    b a j = 0 ↔ j = 8 ∨ 19 ≤ j := by
  rw [b, ← readT_zero a, (readT_inj ha).eq_iff, zero_letter_iff]

theorem field_image [Fintype K] (hq : Fintype.card K = 729)
    (ha : A a = 1) (hi : i^2 = -1) :
    Finset.univ.image (word (R a)) = xs40.toFinset.image (decode a i) ∧
    (Finset.univ.image (word (R a))).card = 9 := by
  have e : Finset.univ.image (word (R a)) = I a i 40 := by
    have eb : b a 39 = 0 := (field_zeros ha 39).mpr (.inr (by decide))
    rw [show 40 = 39+1 by decide, I_succ ha hi, eb, whole_image hq ha hi, Finset.image_image, R_order]
    rfl
  rw [e,I,Finset.card_image_of_injective _ (decode_inj ha hi),final_card,s40]
  exact ⟨rfl,rfl⟩
end Field

-- This closed specialization reuses the unchanged irreducibility and root results.
theorem literal_prefix :
    (∃ a : K729, A a = 1) ∧ (∃ i : K729, i^2 = -1) ∧
    ∀ a i : K729, A a = 1 → i^2 = -1 →
      (∀ j : ℕ, m (I a i j) = 0 ↔ 19 ≤ j) ∧
      (∀ j : ℕ, b a j = 0 ↔ j = 8 ∨ 19 ≤ j) ∧
      (∀ w j : K729, w^91 = 1 → (j = i ∨ j = -i) →
        let p := scale w (outer (a+j) ++ literalWord.map (readT a))
        p.length = 49 ∧ ∀ t : List K729, ∀ z : K729, ∀ h ∈ pattern w j,
          Irreducible (P (p ++ t) z + C h)) ∧ Statement i := by
  obtain ⟨ea,ei,all⟩ := concrete
  refine ⟨ea,ei,?_⟩
  intro a i ha hi
  obtain ⟨_,_,_,hp,hs⟩ := all a i ha hi
  refine ⟨field_first ha hi,field_zeros ha,?_,hs⟩
  intro w j hw hj
  have hwrd := hp w j hw hj
  rw [literal_W] at hwrd
  exact hwrd

end Exact
