import Normal
import Density
import Mathlib.Tactic.FieldSimp

namespace Gaps
open Finset
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K]

def count (k : ℕ) (S : Set K) :=
  (univ.filter (fun u : Fin k → K => Pass S (List.ofFn u))).card

/-- N_k counts distinct polynomials. The translation is completely free. -/
theorem N_count [CharP K 3] (hq : Fintype.card K = 729) (H : Set K) {k : ℕ} (hk : 1 ≤ k) :
    N H k = count k (Good H) * 729 := by
  let A := {u : Fin k → K // Pass (Good H) (List.ofFn u)}
  let B := {p ∈ Family K k | Joint H p}
  let enc : A × K → B := fun v =>
    ⟨(coordinates hk (v.1.val,v.2)).val,(coordinates hk (v.1.val,v.2)).property,
      (eq4 hq H _ _).mpr v.1.property⟩
  have bij : Function.Bijective enc := by
    constructor
    · rintro ⟨u,a⟩ ⟨v,b⟩ e
      have t : coordinates hk (u.val,a) = coordinates hk (v.val,b) :=
        Subtype.ext (congrArg (fun p : B => p.val) e)
      have l := (eq3 hk).1 t
      exact Prod.ext (Subtype.ext (congrArg Prod.fst l)) (congrArg (fun t : (Fin k → K) × K => t.2) l)
    · rintro ⟨p,hp,hj⟩
      obtain ⟨⟨u,a⟩,he⟩ := (eq3 hk).2 ⟨p,hp⟩
      have ep : P (List.ofFn u) a = p := congrArg Subtype.val he
      have ha := (eq4 hq H (List.ofFn u) a).mp (ep.symm ▸ hj)
      exact ⟨(⟨u,ha⟩,a),Subtype.ext ep⟩
  have ca : Nat.card A = count k (Good H) := by
    unfold A count
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  change B.ncard = _
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective _ bij),
    Nat.card_prod,ca,Nat.card_eq_fintype_card,hq]

theorem count_step (k : ℕ) (S : Set K) :
    count (k+1) S = ∑ c ∈ letters S, count k (f c ⁻¹' S) := by
  let g (u : Fin (k+1) → K) : ℕ := if Pass S (List.ofFn u) then 1 else 0
  have e : count (k+1) S = ∑ u, g u := card_filter _ _
  rw [e, ← (Fin.consEquiv (fun _ : Fin (k+1) => K)).sum_comp g,
    Fintype.sum_prod_type,letters,sum_filter]
  apply sum_congr rfl
  intro c _
  by_cases hc : c ∈ S
  · rw [if_pos hc, count, card_filter]
    apply sum_congr rfl
    intro u _
    simp [g, List.ofFn_succ, Pass,hc]
  · simp [g,List.ofFn_succ,Pass,hc]

def prob (k : ℕ) (S : Set K) : ℚ := (count k S : ℚ) / 729^k

theorem prob_step (k : ℕ) (S : Set K) : 729*prob (k+1) S = row (prob k) S := by
  unfold prob row
  rw [count_step, Nat.cast_sum, pow_succ]
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  ring

theorem prob_full (hq : Fintype.card K = 729) (k : ℕ) :
    prob k (Set.univ : Set K) = 1 := by
  have ht (u : Fin k → K) : Pass Set.univ (List.ofFn u) := pass_of_all (by simp) _
  simp [prob,count,ht,hq]

theorem finite_error (hq : Fintype.card K = 729) {D : Set K → ℚ} (hd : Solution D)
    (k : ℕ) (S : Set K) : 0 ≤ prob k S - D S ∧ prob k S - D S ≤ (728/729:ℚ)^k := by
  induction k generalizing S with
  | zero =>
    have h : prob 0 S = 1 := by simp [prob,count,Pass]
    rw [h, pow_zero]
    constructor <;> linarith [(hd.bounds S).1,(hd.bounds S).2]
  | succ k ih =>
    by_cases hs : S = Set.univ
    · subst S; rw [prob_full hq,hd.full,sub_self]
      exact ⟨le_rfl,by positivity⟩
    let u : Set K → ℚ := fun T => prob k T - D T
    have iden : 729*(prob (k+1) S-D S) = row u S := by
      rw [mul_sub,prob_step,hd.step]
      simp only [row,u,sum_sub_distrib]
    have lo : 0 ≤ row u S := sum_nonneg (fun _ _ => (ih _).1)
    have hi := row_bound (u := u) hq hs (by positivity : (0:ℚ) ≤ (728/729:ℚ)^k)
      (fun T => (ih T).2)
    rw [pow_succ]
    constructor <;> linarith

theorem ratio [CharP K 3] (hq : Fintype.card K = 729) (H : Set K) {k : ℕ} (hk : 1 ≤ k) :
    (N H k : ℚ) / 729^(k+1) = prob k (Good H) := by
  rw [N_count hq H hk, Nat.cast_mul, Nat.cast_ofNat, pow_succ,prob]
  field_simp

end
end Gaps
