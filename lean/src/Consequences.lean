import Main729
import Mathlib.RingTheory.Polynomial.Basic

/-! The reachability criterion (§3), the impossible all-shift request,
and the distinction between the thin family and the ambient family (§1). -/
namespace Gaps
open Polynomial Finset Filter
open scoped Topology Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K]

theorem positive_iff (hq : Fintype.card K = 729) (H : Set K) :
    0 < δ hq H ↔ ∃ r, Locks (Good H) r := by
  let D := (solve hq).choose
  have hd : Solution D := (solve hq).choose_spec
  constructor
  · let u : Set K → ℚ := fun S => if ∃ r, Locks S r then 1 else 0
    have le : D ≤ u := by
      apply comparison hq
      intro S
      change (if S = Set.univ then D S else 729*D S-row D S) ≤
        if S = Set.univ then u S else 729*u S-row u S
      by_cases h : S = Set.univ
      · have ht : ∃ r, Locks (Set.univ : Set K) r := ⟨[],trivial,fun _ => Set.mem_univ _⟩
        simp only [h,if_true,hd.full,u,if_pos ht,le_refl]
      rw [if_neg h,if_neg h,hd.step,sub_self]
      by_cases g : ∃ r, Locks S r
      · have b := row_bound (u := u) hq h (by norm_num : (0:ℚ) ≤ 1)
          (by intro T; unfold u; split <;> norm_num)
        have e : u S = 1 := if_pos g
        rw [e]; linarith
      · have e : row u S = 0 := by
          apply sum_eq_zero
          intro c hc
          apply if_neg
          rintro ⟨r,hr⟩
          exact g ⟨c::r,⟨(mem_letters c S).mp hc,hr.1⟩,hr.2⟩
        rw [e,show u S = 0 from if_neg g]; norm_num
    intro hp
    by_contra hn
    exact (not_lt.mpr ((le (Good H)).trans_eq (show u (Good H) = 0 from if_neg hn))) hp
  · rintro ⟨r,hr⟩
    exact lt_of_lt_of_le (by positivity) (hd.lower hr)

omit [Fintype K] in
theorem no_all {c : K} (t : List K) : ¬ Pass (Good Set.univ) (c::t) := by
  intro h
  exact h.1 (-c) (Set.mem_univ _) ⟨0,by ring⟩

def Ambient (K : Type) [Field K] (n : ℕ) : Set K[X] := {p | p.Monic ∧ p.natDegree = n}

theorem ambient_card (hq : Fintype.card K = 729) (n : ℕ) :
    (Ambient K n).ncard = 729^n := by
  let e : Ambient K n ≃ (Fin n → K) :=
    (monicEquivDegreeLT n).trans (degreeLTEquiv K n).toEquiv
  rw [← Nat.card_coe_set_eq,Nat.card_congr e,Nat.card_eq_fintype_card,
      Fintype.card_fun,Fintype.card_fin,hq]

variable [CharP K 3]

theorem thin_size (hq : Fintype.card K = 729) (k : ℕ) (hk : 1 ≤ k) :
    ((Family K k).ncard : ℝ) = 729*((2:ℝ)^k)^(Real.logb 2 729) := by
  rw [denominator hq hk,Nat.cast_pow,Nat.cast_ofNat,
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm (k:ℝ),
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num),pow_succ,mul_comm]

theorem thin (hq : Fintype.card K = 729) :
    Tendsto (fun k : ℕ => ((Family K k).ncard : ℚ)/(Ambient K (2^k)).ncard) atTop (𝓝 0) := by
  have ex (k : ℕ) : 2*k ≤ 2^k := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ]
      cases k with
      | zero => decide
      | succ k => omega
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℚ) ≤ 1/729) (by norm_num))
  · exact Eventually.of_forall (fun _ => by positivity)
  · filter_upwards [eventually_ge_atTop 3] with k hk
    rw [denominator hq (by omega),ambient_card hq,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
        one_div,inv_pow,← one_div]
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
    have b : 2*k+1 ≤ 2^k := by
      obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [pow_add]
      have h := ex l
      cases l with
      | zero => decide
      | succ l =>
        cases l with
        | zero => decide
        | succ l => omega
    exact pow_le_pow_right₀ (by norm_num) (by omega)

end
end Gaps
