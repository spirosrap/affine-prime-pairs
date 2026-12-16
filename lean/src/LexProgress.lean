import LexProgram
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Ring

/-! §5.2 on exact images, allowing arbitrary collisions. -/
namespace Gaps.Deterministic
open Finset

def Closed (s : Finset V) := ∀ v ∈ s, conj v ∈ s

theorem conj_conj (v : V) : conj (conj v) = v := by simp [conj]

theorem quad_conj (b : T) (v : V) : quad b (conj v) = conj (quad b v) := by
  apply Prod.ext
  · simp [quad, conj, times]
  · simp [quad, conj, times]
    exact ⟨by ring, by ring, by ring⟩

theorem axes (b : T) (v : V) (h : v.1 = 0 ∨ v.2 = 0) : (quad b v).2 = 0 := by
  rcases h with e | e <;> simp [quad, e, times]

theorem cancel_pair (v : V) :
    (quad (cancelReal v) v).1 = 0 ∧ (quad (cancelReal v) (conj v)).1 = 0 := by
  rw [quad_conj]
  have e : (quad (cancelReal v) v).1 = 0 := by
    change _ - _ + (_ - _) = (0 : T)
    rw [← neg_sub (times v.1 v.1) (times v.2 v.2), add_neg_cancel]
  exact ⟨e,e⟩

theorem state_closed (j : ℕ) : Closed (state j) := by
  induction j with
  | zero =>
    intro y hy
    obtain ⟨v,_,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨conj v, mem_univ _, by simp only [quad_conj]⟩
  | succ j ih =>
    intro y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨conj v, ih v hv, quad_conj _ _⟩

variable {s : Finset V}

theorem bad_closed (hs : Closed s) : Closed (bad s) := by
  intro v hv
  obtain ⟨h,hx,hy⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hs v h, hx, neg_ne_zero.mpr hy⟩

theorem distinct {v : V} (hv : v ∈ bad s) : conj v ≠ v := by
  intro e
  have h : -v.2 = v.2 := congrArg Prod.snd e
  have z : ∀ x : ZMod 3, -x = x → x = 0 := by decide
  apply (mem_filter.mp hv).2.2
  exact Prod.ext (z _ (congrArg Prod.fst h))
    (Prod.ext (z _ (congrArg (fun t : T => t.2.1) h)) (z _ (congrArg (fun t : T => t.2.2) h)))

/-- The earlier and later members of conjugate pairs are in bijection. -/
theorem twice_pairs (hs : Closed s) : (bad s).card = 2 * pairs s := by
  let p := fun v : V => key v < key (conj v)
  have e : ((bad s).filter p).card = ((bad s).filter (fun v => ¬p v)).card := by
    apply card_bij' (fun v _ => conj v) (fun v _ => conj v)
    · intro v hv
      obtain ⟨h,g⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨bad_closed hs v h, by
        unfold p at *
        rw [conj_conj]
        exact not_lt_of_ge g.le⟩
    · intro v hv
      obtain ⟨h,g⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨bad_closed hs v h, by
        unfold p at *
        rw [conj_conj]
        exact lt_of_le_of_ne (le_of_not_gt g) (fun e => distinct h (key.injective e))⟩
    · exact fun v _ => conj_conj v
    · exact fun v _ => conj_conj v
  have c := filter_card_add_filter_neg_card_eq_card (s := bad s) p
  unfold pairs
  omega

theorem pick_none_iff (s : Finset V) : pick s = none ↔ bad s = ∅ := by
  have h := pick_spec s
  cases e : pick s with
  | none => rw [e] at h; exact iff_of_true rfl h
  | some v =>
    rw [e] at h
    exact iff_of_false (by simp) (fun g => by
      have hv : v ∈ bad s := h.1
      rw [g] at hv
      exact notMem_empty v hv)

theorem pad (h : bad s = ∅) : letter s = 0 ∧ bad (step s) = ∅ := by
  refine ⟨by rw [letter, (pick_none_iff s).mpr h], ?_⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨hy',_,hn⟩ := mem_filter.mp hy
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy'
  apply hn
  apply axes
  by_contra! g
  have : v ∈ bad s := mem_filter.mpr ⟨hv,g⟩
  rw [h] at this
  exact notMem_empty v this

/-- The image of the remaining exceptional points covers every new exception. -/
theorem remove_two (hs : Closed s) (hn : (bad s).Nonempty) :
    (bad (step s)).card + 2 ≤ (bad s).card := by
  obtain ⟨v,hv⟩ : ∃ v, pick s = some v := by
    cases e : pick s with
    | none => exact (hn.ne_empty ((pick_none_iff s).mp e)).elim
    | some v => exact ⟨v,rfl⟩
  have h := pick_spec s
  rw [hv] at h
  have h₁ : v ∈ bad s := h.1
  have h₂ : conj v ∈ (bad s).erase v := mem_erase.mpr ⟨distinct h₁,bad_closed hs v h₁⟩
  let d := ((bad s).erase v).erase (conj v)
  have sub : bad (step s) ⊆ d.image (quad (letter s)) := by
    intro y hy
    obtain ⟨hy',hx,hnz⟩ := mem_filter.mp hy
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hy'
    refine mem_image.mpr ⟨x,mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,mem_filter.mpr ⟨hx',?_,?_⟩⟩⟩,rfl⟩
    · rintro rfl
      rw [letter,hv] at hx
      exact hx (cancel_pair v).2
    · rintro rfl
      rw [letter,hv] at hx
      exact hx (cancel_pair _).1
    · exact fun g => hnz (axes _ _ (.inl g))
    · exact fun g => hnz (axes _ _ (.inr g))
  have le : (bad (step s)).card ≤ d.card := (card_le_card sub).trans card_image_le
  have pos := card_pos.mpr (show ((bad s).erase v).Nonempty from ⟨_,h₂⟩)
  unfold d at le
  rw [card_erase_of_mem h₂,card_erase_of_mem h₁] at le
  rw [card_erase_of_mem h₁] at pos
  omega

/-- Equation (8), with no hypotheses about which collisions occur. -/
theorem progress (hs : Closed s) (hp : 0 < pairs s) : pairs (step s) ≤ pairs s - 1 := by
  have hn : (bad s).Nonempty := card_pos.mp (by rw [twice_pairs hs]; omega)
  have le := remove_two hs hn
  unfold pairs at *
  omega

theorem zero_iff (hs : Closed s) : pairs s = 0 ↔ bad s = ∅ := by
  rw [← card_eq_zero, twice_pairs hs]
  omega

theorem invariant_from (h : pairs start = 39) (j : ℕ) : pairs (state j) ≤ 39 - j := by
  induction j with
  | zero => rw [show state 0 = start from rfl, h]
  | succ j ih =>
    have hs := state_closed j
    rw [show state (j+1) = step (state j) from rfl]
    by_cases he : pairs (state j) = 0
    · have hn := (pad ((zero_iff hs).mp he)).2
      simp [pairs, hn]
    · have le := progress hs (Nat.pos_of_ne_zero he)
      omega

end Gaps.Deterministic
