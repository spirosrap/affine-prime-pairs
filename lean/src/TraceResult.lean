import TraceField
import TraceFormat

open Gaps.Deterministic
namespace Exact
attribute [local irreducible] state

theorem exact_text :
    render ((List.range 39).map row) (after 39) chronological coords = literalText := by
  rw [all_rows, after_39, exact_chronological, exact_coords]
  exact literal_render

theorem certificate :
    trace = (literalRows,(9,0,0),literalChoices,literalChronological,literalWord) ∧
    (∀ j, bad (state j) = ∅ ↔ 19 ≤ j) ∧
    (∀ j, pick (state j) = none ↔ 19 ≤ j) ∧
    (∀ j, pairs (state j) = 0 ↔ 19 ≤ j) ∧
    (∀ j, letter (state j) = 0 ↔ j = 8 ∨ 19 ≤ j) ∧
    (pick (state 8) = some ((0,2,2),(0,1,1)) ∧ letter (state 8) = 0 ∧
      bad (state 8) ≠ ∅) ∧
    (pairs (state 18) = 1 ∧ pick (state 18) = some ((2,1,0),(1,1,2)) ∧
      letter (state 18) = (1,0,2)) ∧
    state 40 = xs40.toFinset ∧ (state 40).card = 9 :=
  ⟨exact_trace, first_exhaustion, none_iff, pairs_zero_iff, zero_letter_iff,
   active_zero.2.2.2, last_pair, s40, final_card⟩

end Exact
