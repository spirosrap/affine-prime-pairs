import TraceResult

open Gaps Gaps.Deterministic Finset
namespace Exact
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [CharP K 3] {a i : K}

-- The six entries are the round number, full and exceptional cardinalities,
-- pair count, optional minimum, and chosen coefficient in the paper's basis.
def ValidRow (a i : K) (r : Row) : Prop :=
  let (k,n,e,p,o,c) := r
  let j := k - 1
  let s := I a i j
  1 ≤ k ∧ k ≤ 39 ∧ s.card = n ∧ (exceptions s).card = e ∧ m s = p ∧
  pick (state j) = o ∧ b a j = readT a c ∧
  I a i k = s.image (f (readT a c)) ∧
  match o with
  | none => (∀ x ∈ s, J x) ∧ readT a c = 0
  | some v =>
    decode a i v ∈ s ∧ ¬ J (decode a i v) ∧
    (∀ w : V, decode a i w ∈ s → ¬ J (decode a i w) → key v ≤ key w) ∧
    readT a c = -((decode a i v)^2 + ((decode a i v)^27)^2) / 2

theorem valid_row (ha : A a = 1) (hi : i^2 = -1) (j : ℕ) (hj : j < 39) :
    ValidRow a i (row j) := by
  dsimp only [ValidRow, row, Nat.add_sub_cancel]
  have hc : (I a i j).card = (state j).card :=
    card_image_of_injective _ (decode_inj ha hi)
  have he : (exceptions (I a i j)).card = (bad (state j)).card := by
    rw [← image_bad ha hi,card_image_of_injective _ (decode_inj ha hi)]
  refine ⟨by omega,by omega,hc,he,m_eq ha hi j,rfl,rfl,I_succ ha hi j,?_⟩
  have h := choice_rule ha hi j
  cases hp : pick (state j) <;> rw [hp] at h <;> exact h

theorem valid_rows (ha : A a = 1) (hi : i^2 = -1) :
    ∀ r ∈ literalRows, ValidRow a i r := by
  rw [← all_rows]
  intro r hr
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
  exact valid_row ha hi j (List.mem_range.mp hj)

theorem axes_exactly (ha : A a = 1) (hi : i^2 = -1) (j : ℕ) :
    (∀ x ∈ I a i j, J x) ↔ 19 ≤ j := by
  rw [← none_iff]
  have h := choice_rule ha hi j
  cases hp : pick (state j) <;> rw [hp] at h
  · exact iff_of_true h.1 rfl
  · exact iff_of_false (fun g => h.2.1 (g _ h.1)) (by simp)

theorem whole_trace [Fintype K] (hq : Fintype.card K = 729)
    (ha : A a = 1) (hi : i^2 = -1) :
    (∀ r ∈ literalRows, ValidRow a i r) ∧
    (∀ j, I a i j = univ.image (word (inner a j))) ∧
    (∀ j, (∀ x ∈ univ.image (word (inner a j)), J x) ↔ 19 ≤ j) ∧
    (∀ j, m (univ.image (word (inner a j))) = 0 ↔ 19 ≤ j) ∧
    (∀ j, b a j = 0 ↔ j = 8 ∨ 19 ≤ j) ∧
    univ.image (word (R a)) = xs40.toFinset.image (decode a i) ∧
    (univ.image (word (R a))).card = 9 := by
  refine ⟨valid_rows ha hi,whole_image hq ha hi,?_,?_,field_zeros ha,field_image hq ha hi⟩
  · intro j
    rw [← whole_image hq ha hi,axes_exactly ha hi]
  · intro j
    rw [← whole_image hq ha hi,field_first ha hi]

/-- Closed instantiation, with both root existences and no input cardinality. -/
theorem paper_trace :
    (∃ a : K729, A a = 1) ∧ (∃ i : K729, i^2 = -1) ∧
    ∀ a i : K729, A a = 1 → i^2 = -1 →
      (∀ r ∈ literalRows, ValidRow a i r) ∧
      (∀ j, (∀ x ∈ I a i j, J x) ↔ 19 ≤ j) ∧
      (∀ j, m (I a i j) = 0 ↔ 19 ≤ j) ∧
      (∀ j, b a j = 0 ↔ j = 8 ∨ 19 ≤ j) ∧
      R a = literalWord.map (readT a) := by
  obtain ⟨ea,ei,_⟩ := literal_prefix
  exact ⟨ea,ei,fun a i ha hi => ⟨valid_rows ha hi, axes_exactly ha hi, field_first ha hi,
    field_zeros ha, literal_R a⟩⟩

end
end Exact
