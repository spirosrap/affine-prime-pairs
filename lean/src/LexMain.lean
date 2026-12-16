import LexFinish
import Main729

/-! Use this word to prove the quantitative lower bounds, and discharge
the original unchanged Statement with this construction. -/
namespace Gaps.Deterministic
open Polynomial
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K] [CharP K 3] {a i : K}

theorem bounds (hq : Fintype.card K = 729) (ha : A a = 1) {w j : K}
    (hw : w^91 = 1) (hj : j^2 = -1) {H : Set K} (hh : H ⊆ pattern w j) :
    (1/729:ℚ)^49 ≤ δ hq H ∧ ∀ k : ℕ, 49 ≤ k → 729^(k+1-49) ≤ N H k := by
  obtain ⟨hr,hlock⟩ := W_correct hq ha hj hw hh
  have lo : (1/729:ℚ)^49 ≤ δ hq H := by
    simpa only [hr,δ] using (solve hq).choose_spec.lower hlock
  refine ⟨lo, ?_⟩
  intro k hk
  have h := lo.trans (sub_nonneg.mp (eq1 hq H k (by omega)).2.1)
  have h' := (le_div_iff₀ (by positivity : (0:ℚ) < 729^(k+1))).mp h
  have p : (729:ℚ)^(k+1-49) ≤ (N H k : ℚ) := by
    rw [pow_sub₀ _ (by norm_num) (by omega),mul_comm, ← inv_pow, ← one_div]
    exact h'
  exact_mod_cast p

theorem via_word (hq : Fintype.card K = 729) (ha : A a = 1) (hi : i^2 = -1) :
    Statement i := by
  have sign (j : K) (hj : j = i ∨ j = -i) : j^2 = -1 := by
    rcases hj with rfl | rfl <;> simpa using hi
  refine ⟨subgroup_size hq,degree_error,δ hq,?_,?_,?_⟩
  · intro H _
    exact ⟨(delta_bounds hq H).1,(delta_bounds hq H).2,limiting hq H,eq1 hq H⟩
  · intro w hw j hj
    have e := (mem_C91 w).mp hw
    have sj := sign j hj
    exact ⟨six e sj,pattern_zero _ _,⟨W a j w, W_irreducible hq ha sj e⟩,
      fun _ _ h => bounds hq ha e sj h⟩
  · intro h hh
    obtain ⟨w,j,hw,hj,hs⟩ := cover hq hi hh
    have nw : w ≠ 0 := by intro e; simp [e] at hw
    let u := Units.mk0 w nw
    exact ⟨⟨u,(mem_C91 u).mpr hw,j,hj,hs⟩,bounds hq ha hw (sign j hj) hs⟩

local instance f729 : Fintype K729 := Fintype.ofFinite _
private theorem card729 : Fintype.card K729 = 729 := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 3 6 (by decide)

/-- No parameters. The construction works for every chosen basis in the paper. -/
theorem concrete :
    (∃ a : K729, A a = 1) ∧ (∃ i : K729, i^2 = -1) ∧
    ∀ a i : K729, A a = 1 → i^2 = -1 →
      (R a).length = 43 ∧ (∀ c ∈ R a, L c) ∧ (∀ x, L (word (R a) x)) ∧
      (∀ w j : K729, w^91 = 1 → (j = i ∨ j = -i) →
        (W a j w).length = 49 ∧ ∀ t : List K729, ∀ z : K729, ∀ h ∈ pattern w j,
          Irreducible (P (W a j w ++ t) z + C h)) ∧ Statement i := by
  refine ⟨alpha_exists card729,i_exists card729,?_⟩
  intro a i ha hi
  obtain ⟨hr,hl,he⟩ := R_correct card729 ha hi
  refine ⟨hr,hl,he,?_,via_word card729 ha hi⟩
  intro w j hw hj
  exact W_irreducible card729 ha (by rcases hj with rfl | rfl <;> simpa using hi) hw

end
end Gaps.Deterministic
