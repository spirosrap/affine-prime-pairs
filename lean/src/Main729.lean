import Bounds
import Sizes

/-! Combined result for §1 of the 16 December 2026 draft.
Here j denotes σ i, and C91 is a subgroup of units. -/
namespace Gaps
open Polynomial Filter
open scoped Topology Classical
noncomputable section
variable {K : Type} [Field K]

/-- The pattern with w=1 and a specified sign, without set-builder notation. -/
theorem explicit_pattern (i : K) :
    pattern 1 i = ({0,1,-1,i,i+1,i-1} : Set K) := by
  ext h
  simp only [pattern,Set.mem_setOf_eq,Set.mem_insert_iff,Set.mem_singleton_iff,
    one_mul]
  constructor
  · rintro ⟨s,hs,he⟩
    have he' : s = 0 ∨ s = 1 ∨ s = -1 := by
      have h0 : s*(s-1)*(s+1) = 0 := by unfold A at hs; linear_combination hs
      simpa [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, or_assoc] using h0
    rcases he' with rfl | rfl | rfl <;> grind only
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0,by unfold A; ring,.inl rfl⟩
    · exact ⟨1,by unfold A; ring,.inl rfl⟩
    · exact ⟨-1,by unfold A; ring,.inl rfl⟩
    · exact ⟨0,by unfold A; ring,.inr (by ring)⟩
    · exact ⟨1,by unfold A; ring,.inr (by ring)⟩
    · exact ⟨-1,by unfold A; ring,.inr (by ring)⟩

/-- All the quantifiers of the proposed theorem. The same d works throughout. -/
def Statement (i : K) : Prop :=
  Nat.card (C91 K) = 91 ∧
  (∀ k : ℕ, (728/729:ℝ)^k = ((2:ℝ)^k)^(-Real.logb 2 (729/728))) ∧
  ∃ d : Set K → ℚ,
    (∀ H : Set K, 0 ∈ H →
      0 ≤ d H ∧ d H ≤ 1 ∧
      Tendsto (fun k : ℕ => (N H k : ℚ)/729^(k+1)) atTop (𝓝 (d H)) ∧
      ∀ k : ℕ, 1 ≤ k →
        (Family K k).ncard = 729^(k+1) ∧
        0 ≤ (N H k : ℚ)/729^(k+1) - d H ∧
        (N H k : ℚ)/729^(k+1) - d H ≤ (728/729:ℚ)^k) ∧
    (∀ w : Kˣ, w ∈ C91 K → ∀ j : K, j = i ∨ j = -i →
      (pattern (w:K) j).ncard = 6 ∧ 0 ∈ pattern (w:K) j ∧
      (∃ r : List K, r.length = 49 ∧ ∀ t : List K, ∀ a : K,
        ∀ h ∈ pattern (w:K) j, Irreducible (P (r++t) a + C h)) ∧
      ∀ H : Set K, 0 ∈ H → H ⊆ pattern (w:K) j →
        (1/729:ℚ)^49 ≤ d H ∧ ∀ k : ℕ, 49 ≤ k → 729^(k+1-49) ≤ N H k) ∧
    (∀ h : K, h ≠ 0 →
      (∃ w : Kˣ, w ∈ C91 K ∧ ∃ j : K, (j = i ∨ j = -i) ∧
        ({0,h} : Set K) ⊆ pattern (w:K) j) ∧
      (1/729:ℚ)^49 ≤ d {0,h} ∧ ∀ k : ℕ, 49 ≤ k → 729^(k+1-49) ≤ N {0,h} k)

theorem proposed [Fintype K] [CharP K 3] (hq : Fintype.card K = 729)
    {i : K} (hi : i^2 = -1) : Statement i := by
  have sign (j : K) (hj : j = i ∨ j = -i) : j^2 = -1 := by
    rcases hj with rfl | rfl <;> simpa using hi
  refine ⟨subgroup_size hq,degree_error,δ hq,?_,?_,?_⟩
  · intro H _
    exact ⟨(delta_bounds hq H).1,(delta_bounds hq H).2,limiting hq H,eq1 hq H⟩
  · intro w hw j hj
    have e := (mem_C91 w).mp hw
    have sj := sign j hj
    exact ⟨six e sj,pattern_zero _ _,six_irreducible hq sj e,
      fun _ _ h => eq2 hq e sj h⟩
  · intro h hh
    obtain ⟨w,j,hw,hj,hs⟩ := cover hq hi hh
    have nw : w ≠ 0 := by intro e; simp [e] at hw
    let u := Units.mk0 w nw
    exact ⟨⟨u,(mem_C91 u).mpr hw,j,hj,hs⟩,eq2 hq hw (sign j hj) hs⟩

local instance prime3 : Fact (Nat.Prime 3) := ⟨by decide⟩
abbrev K729 := GaloisField 3 6
local instance field729Finite : Fintype K729 := Fintype.ofFinite _

theorem size729 : Fintype.card K729 = 729 := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 3 6 (by decide)

/-- No field, cardinality, root, or reachability hypothesis remains. -/
theorem main729 :
    (∃ i : K729, i^2 = -1) ∧ (∀ i : K729, i^2 = -1 → Statement i) :=
  ⟨i_exists size729,fun _ hi => proposed size729 hi⟩

end
end Gaps
