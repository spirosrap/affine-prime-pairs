import Patterns
namespace Gaps
open Finset
noncomputable section
variable {K : Type} [Field K] [Fintype K]

/-- The subgroup used in §6, represented in Kˣ. -/
def C91 (K : Type) [Field K] : Subgroup Kˣ where
  carrier := {x | x^91 = 1}
  one_mem' := one_pow _
  mul_mem' := by
    intro a b ha hb
    change a^91 = 1 at ha
    change b^91 = 1 at hb
    change (a*b)^91 = 1
    rw [mul_pow,ha,hb,one_mul]
  inv_mem' := by
    intro a ha
    change a^91 = 1 at ha
    change a⁻¹^91 = 1
    rw [inv_pow,ha,inv_one]

omit [Fintype K] in
theorem mem_C91 (w : Kˣ) : w ∈ C91 K ↔ (w:K)^91 = 1 := by
  change w^91 = 1 ↔ _
  constructor
  · intro e; rw [← Units.val_pow_eq_pow_val,e,Units.val_one]
  · intro e; apply Units.ext; rw [Units.val_pow_eq_pow_val,Units.val_one,e]

theorem subgroup_size (hq : Fintype.card K = 729) : Nat.card (C91 K) = 91 := by
  classical
  have hd : 91 ∣ Fintype.card Kˣ := by rw [Fintype.card_units,hq]; decide
  change Nat.card {x : Kˣ // x^91 = 1} = 91
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    ← sum_card_orderOf_eq_card_pow_eq_one (by decide : 91 ≠ 0)]
  calc
    _ = ∑ m ∈ Nat.divisors 91, Nat.totient m := by
      refine sum_congr rfl (fun m hm => ?_)
      exact IsCyclic.card_orderOf_eq_totient ((Nat.mem_divisors.mp hm).1.trans hd)
    _ = 91 := Nat.sum_totient _

variable [CharP K 3]

omit [Fintype K] in
theorem in_prime (x : K) : x ∈ (⊥ : Subfield K) ↔ A x = 0 := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [Subfield.mem_bot_iff_pow_eq_self K 3,A,sub_eq_zero]

theorem six {w j : K} (hw : w^91 = 1) (hj : j^2 = -1) :
    (pattern w j).ncard = 6 := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  let F : Set K := ↑(⊥ : Subfield K)
  have hf : F.ncard = 3 := by
    rw [← Nat.card_coe_set_eq]; exact Subfield.card_bot K 3
  have jn : j ∉ (⊥ : Subfield K) := by
    rw [in_prime]
    intro e
    have n : j ≠ 0 := by intro e'; simp [e'] at hj
    apply n
    unfold A at e
    grind only
  have nw : w ≠ 0 := by intro e; simp [e] at hw
  let t := fun x : K => x+j
  have dis : Disjoint F (t '' F) := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨x,hx',rfl⟩
    apply jn
    have h := (⊥ : Subfield K).sub_mem hx hx'
    simpa [t] using h
  have e : pattern w j = (fun x => w*x) '' (F ∪ t '' F) := by
    ext h
    constructor
    · rintro ⟨x,hx,he | he⟩
      · exact ⟨x,.inl ((in_prime _).mpr hx),he.symm⟩
      · exact ⟨x+j,.inr ⟨x,(in_prime _).mpr hx,rfl⟩,he.symm⟩
    · rintro ⟨y,hy,rfl⟩
      rcases hy with hy | ⟨x,hx,rfl⟩
      · exact ⟨y,(in_prime _).mp hy,.inl rfl⟩
      · exact ⟨x,(in_prime _).mp hx,.inr rfl⟩
  rw [e,Set.ncard_image_of_injective _ (fun _ _ => mul_left_cancel₀ nw),
    Set.ncard_union_eq dis, Set.ncard_image_of_injective _ (fun _ _ => add_right_cancel),hf]

end
end Gaps
