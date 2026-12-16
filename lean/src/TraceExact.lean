import TraceRounds
import LexProgress

open Gaps.Deterministic
namespace Exact
set_option maxRecDepth 65536
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
theorem state_step (j : ℕ) : state (j+1) = step (state j) := rfl

attribute [local irreducible] state

def after (j : ℕ) := ((state j).card, (bad (state j)).card, pairs (state j))

def trace := ((List.range 39).map row, after 39, choices 39, chronological, coords)

theorem join {x y : Row} {xs ys : List Row} (e : x = y) (h : xs = ys) :
    x::xs = y::ys := congrArg₂ List.cons e h

theorem expand (f : ℕ → Row) : (List.range 39).map f = [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12, f 13, f 14, f 15, f 16, f 17, f 18, f 19, f 20, f 21, f 22, f 23, f 24, f 25, f 26, f 27, f 28, f 29, f 30, f 31, f 32, f 33, f 34, f 35, f 36, f 37, f 38] := rfl

theorem all_rows : (List.range 39).map row = literalRows :=
  (expand row).trans
    (join r01 (join r02 (join r03 (join r04 (join r05 (join r06 (join r07 (join r08 (join r09 (join r10 (join r11 (join r12 (join r13 (join r14 (join r15 (join r16 (join r17 (join r18 (join r19 (join r20 (join r21 (join r22 (join r23 (join r24 (join r25 (join r26 (join r27 (join r28 (join r29 (join r30 (join r31 (join r32 (join r33 (join r34 (join r35 (join r36 (join r37 (join r38 (join r39 (Eq.refl ([] : List Row)))))))))))))))))))))))))))))))))))))))))

theorem summary_of_row {j k n m p : ℕ} {o : Option V} {b : T}
    (h : row j = (k,n,m,p,o,b)) : after j = (n,m,p) :=
  congrArg (fun r : Row => (r.2.1,r.2.2.1,r.2.2.2.1)) h

theorem data_of_row {j k n m p : ℕ} {o : Option V} {b : T}
    (h : row j = (k,n,m,p,o,b)) :
    (state j).card = n ∧ (bad (state j)).card = m ∧ pairs (state j) = p ∧
    pick (state j) = o ∧ letter (state j) = b :=
  ⟨congrArg (fun r : Row => r.2.1) h, congrArg (fun r : Row => r.2.2.1) h,
   congrArg (fun r : Row => r.2.2.2.1) h,
   congrArg (fun r : Row => r.2.2.2.2.1) h, letter_of_row h⟩

theorem r40 : row 39 = (40,9,0,0,none,(0,0,0)) :=
  (checked_row s39 (by decide +kernel)).trans (by decide +kernel)

theorem after_39 : after 39 = (9,0,0) :=
  summary_of_row r40

def coeff (r : Row) : T := r.2.2.2.2.2

theorem choices_as_rows (n : ℕ) :
    choices n = ((List.range n).map row).map coeff := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [choices,ih,List.range_succ,List.map_append,List.map_append]
    rfl

theorem exact_choices : choices 39 = literalChoices := by
  rw [choices_as_rows,all_rows]
  rfl

theorem exact_chronological : chronological = literalChronological := by
  rw [chronological,exact_choices]
  rfl

theorem exact_coords : coords = literalWord := by
  rw [coords,exact_chronological]
  rfl

theorem exact_trace :
    trace = (literalRows,(9,0,0),literalChoices,literalChronological,literalWord) := by
  rw [trace,all_rows,after_39,exact_choices,exact_chronological,exact_coords]

theorem empty_persists {j k : ℕ} (h : bad (state j) = ∅) (hjk : j ≤ k) :
    bad (state k) = ∅ := by
  induction k, hjk using Nat.le_induction with
  | base => exact h
  | succ k _ ih => rw [state_step]; exact (pad ih).2

theorem last_pair :
    pairs (state 18) = 1 ∧
    pick (state 18) = some ((2,1,0),(1,1,2)) ∧
    letter (state 18) = (1,0,2) :=
  (data_of_row r19).2.2

theorem first_exhaustion (j : ℕ) : bad (state j) = ∅ ↔ 19 ≤ j := by
  have end19 : pairs (state 19) = 0 := (data_of_row r20).2.2.1
  constructor
  · intro h
    by_contra! hlt
    have z := (zero_iff (state_closed 18)).mpr (empty_persists h (by omega))
    rw [last_pair.1] at z
    contradiction
  · exact empty_persists ((zero_iff (state_closed 19)).mp end19)

theorem none_iff (j : ℕ) : pick (state j) = none ↔ 19 ≤ j :=
  (pick_none_iff _).trans (first_exhaustion j)

theorem pairs_zero_iff (j : ℕ) : pairs (state j) = 0 ↔ 19 ≤ j :=
  (zero_iff (state_closed j)).trans (first_exhaustion j)

theorem padding (j : ℕ) (h : 19 ≤ j) :
    pick (state j) = none ∧ letter (state j) = 0 ∧ bad (state (j+1)) = ∅ :=
  by rw [state_step]; exact ⟨(none_iff j).mpr h,pad ((first_exhaustion j).mpr h)⟩

theorem active_zero :
    (state 8).card = 41 ∧ (bad (state 8)).card = 26 ∧ pairs (state 8) = 13 ∧
    pick (state 8) = some ((0,2,2),(0,1,1)) ∧ letter (state 8) = 0 ∧
    bad (state 8) ≠ ∅ :=
  let h := data_of_row r09
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, fun h => (by decide : ¬ 19 ≤ 8) ((first_exhaustion 8).mp h)⟩

theorem early_lookup (j : ℕ) (hj : j < 19) :
    literalChoices[j]? = some (letter (state j)) := by
  rw [← exact_choices, choices_as_rows, List.getElem?_map, List.getElem?_map,
      List.getElem?_eq_getElem (by simp; omega), List.getElem_range]
  rfl

theorem zero_letter_iff (j : ℕ) : letter (state j) = 0 ↔ j = 8 ∨ 19 ≤ j := by
  by_cases h : 19 ≤ j
  · exact iff_of_true (padding j h).2.1 (.inr h)
  have hl : j < 19 := by omega
  have check : ∀ n : Fin 19, literalChoices[n.val]? = some 0 ↔ n.val = 8 := by decide +kernel
  have e : literalChoices[j]? = some 0 ↔ j = 8 := check ⟨j,hl⟩
  rw [early_lookup j hl, Option.some.injEq] at e
  exact e.trans (or_iff_left h).symm

end Exact
