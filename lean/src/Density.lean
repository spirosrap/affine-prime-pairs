import Prefix
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Rational solution of (5) by finite-dimensional linear algebra and a maximum principle. -/
namespace Gaps
open Finset
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K]

def letters (S : Set K) := univ.filter (fun c => c ∈ S)
omit [Field K] in
@[simp] theorem mem_letters (c : K) (S : Set K) : c ∈ letters S ↔ c ∈ S := by simp [letters]

omit [Field K] in
theorem proper (hq : Fintype.card K = 729) {S : Set K} (h : S ≠ Set.univ) :
    (letters S).card ≤ 728 := by
  have hs : letters S ⊂ univ := by
    refine ⟨subset_univ _, fun he => h ?_⟩
    exact Set.eq_univ_of_forall (fun x => (mem_letters x S).mp (he (mem_univ x)))
  have ht := card_lt_card hs
  rw [card_univ,hq] at ht
  omega

def row (u : Set K → ℚ) (S : Set K) : ℚ := ∑ c ∈ letters S, u (f c ⁻¹' S)

/-- Boundary equation at the full set, scaled by q elsewhere. -/
def system (K : Type) [Field K] [Fintype K] : (Set K → ℚ) →ₗ[ℚ] (Set K → ℚ) where
  toFun u S := if S = Set.univ then u S else 729*u S - row u S
  map_add' u v := by
    funext S
    by_cases h : S = Set.univ <;> simp [h,row,sum_add_distrib]
    ring
  map_smul' c u := by
    funext S
    by_cases h : S = Set.univ <;> simp [h,row,← Finset.mul_sum]
    ring

theorem row_bound (hq : Fintype.card K = 729) {u : Set K → ℚ} {S : Set K}
    (hs : S ≠ Set.univ) {m : ℚ} (hm : 0 ≤ m) (hu : ∀ T, u T ≤ m) :
    row u S ≤ 728*m := by
  have hn : ((letters S).card : ℚ) ≤ 728 := by exact_mod_cast proper hq hs
  exact (sum_le_card_nsmul (letters S) (fun c => u (f c ⁻¹' S)) m (fun _ _ => hu _)).trans
    (by rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hn hm)

theorem comparison (hq : Fintype.card K = 729) {u v : Set K → ℚ}
    (h : system K u ≤ system K v) : u ≤ v := by
  have hd : system K (u-v) ≤ 0 := by rw [map_sub]; exact sub_nonpos.mpr h
  obtain ⟨S,_,hm⟩ := exists_max_image univ (u-v) univ_nonempty
  suffices he : (u-v) S ≤ 0 by
    exact sub_nonpos.mp (show u-v ≤ 0 from fun T => (hm T (mem_univ _)).trans he)
  have ht := hd S
  change (if S = Set.univ then (u-v) S else 729*(u-v) S - row (u-v) S) ≤ (0 : ℚ) at ht
  split at ht
  · exact ht
  · rename_i hs
    by_contra! hp
    have b := row_bound hq hs hp.le (fun T => hm T (mem_univ _))
    linarith

def boundary (K : Type) : Set K → ℚ := fun S => if S = Set.univ then 1 else 0

structure Solution (D : Set K → ℚ) : Prop where
  full : D Set.univ = 1
  step : ∀ S, 729*D S = row D S
  bounds : ∀ S, 0 ≤ D S ∧ D S ≤ 1

theorem solve (hq : Fintype.card K = 729) : ∃ D : Set K → ℚ, Solution D := by
  have inj : Function.Injective (system K) := fun u v h =>
    le_antisymm (comparison hq h.le) (comparison hq h.ge)
  obtain ⟨D,hD⟩ := LinearMap.injective_iff_surjective.mp inj (boundary K)
  have hh (S : Set K) := congrFun hD S
  have hu : D Set.univ = 1 := by simpa [system,boundary] using hh Set.univ
  have lo : (0 : Set K → ℚ) ≤ D := by
    apply comparison hq
    rw [map_zero,hD]
    intro S; simp [boundary]; split <;> norm_num
  have up : D ≤ fun _ => 1 := by
    apply comparison hq
    rw [hD]
    intro S
    by_cases hs : S = Set.univ
    · simp [boundary,system,hs]
    · have b := row_bound (u := fun _ => 1) hq hs (by norm_num : (0:ℚ) ≤ 1) (fun _ => le_rfl)
      change (if S = Set.univ then (1:ℚ) else 0) ≤
        if S = Set.univ then 1 else 729*1-row (fun _ => 1) S
      rw [if_neg hs,if_neg hs]
      linarith
  refine ⟨D,hu,?_,fun S => ⟨lo S,up S⟩⟩
  intro S
  by_cases hs : S = Set.univ
  · subst S
    simp [row,letters,hu,hq]
  · exact sub_eq_zero.mp (by simpa [system,boundary,hs] using hh S)

theorem Solution.unique {D E : Set K → ℚ} (hd : Solution D) (he : Solution E)
    (hq : Fintype.card K = 729) : D = E := by
  have eq : system K D = system K E := by
    funext S
    by_cases hs : S = Set.univ
    · simp [system,hs,hd.full,he.full]
    · simp [system,hs,hd.step,he.step]
  exact le_antisymm (comparison hq eq.le) (comparison hq eq.ge)

theorem Solution.lower {D : Set K → ℚ} (hd : Solution D) {S : Set K} {r : List K}
    (h : Locks S r) : (1/729:ℚ)^r.length ≤ D S := by
  induction r generalizing S with
  | nil =>
    have hs : S = Set.univ := Set.eq_univ_of_forall (fun x => h.2 x)
    simp [hs,hd.full]
  | cons c r ih =>
    have ht : Locks (f c ⁻¹' S) r := ⟨h.1.2,h.2⟩
    have hs : D (f c ⁻¹' S) ≤ row D S :=
      single_le_sum (f := fun x => D (f x ⁻¹' S)) (fun _ _ => (hd.bounds _).1)
        ((mem_letters _ _).mpr h.1.1)
    rw [← hd.step] at hs
    rw [List.length_cons,pow_succ]
    linarith [ih ht]

end
end Gaps
