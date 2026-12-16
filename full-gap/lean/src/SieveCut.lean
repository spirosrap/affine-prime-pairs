import SieveMass

noncomputable section
namespace Twin
open Finset Polynomial
open scoped Classical

def bmass (t : Bool) (s : Finset R) := ∏ P ∈ s, prob t P
def selections (s : Finset R) (h : ℕ) := s.powerset.filter fun v => wt v ≤ h
def budget (t : Bool) (s : Finset R) := ∑ P ∈ s, prob t P * P.natDegree

theorem bmass_pos (t : Bool) (s : Finset R) : 0 < bmass t s :=
  prod_pos fun _ _ => prob_pos _ _

theorem total_sum (t : Bool) (s : Finset R) : ∑ v ∈ s.powerset, bmass t v = total t s :=
  (prod_one_add s).symm

theorem total_pos (t : Bool) (s : Finset R) : 0 < total t s :=
  prod_pos (fun P _ => by have := prob_pos t P; positivity)

theorem budget_le (t : Bool) (m : ℕ) : budget t (allPrimes m) ≤ 2*m := by
  rw [budget,allPrimes,sum_biUnion (ps_disjoint m)]
  have h (i : ℕ) :
      (∑ P ∈ primes (i+1), prob t P * P.natDegree) ≤ 2 := by
    have he : (∑ P ∈ primes (i+1), prob t P * P.natDegree) =
        width t * ((↑(i+1) : ℝ) * (primes (i+1)).card / q (i+1)) := by
      calc
        _ = ∑ _ ∈ primes (i+1), width t * (1/q (i+1)) * ↑(i+1) :=
          sum_congr rfl fun P hP => by rw [prob,r,deg_of_mem (mem_primes.mp hP).1]
        _ = _ := by rw [sum_const,nsmul_eq_mul]; ring
    have hq := q_pos (i+1)
    have hx := (prime_mass (show 0 < i+1 by omega)).1
    rw [he]
    exact (mul_le_of_le_one_right (by linarith [width_bounds t])
      ((div_le_one hq).mpr hx)).trans (width_bounds t).2
  exact (sum_le_sum (s := range m) fun i _ => h i).trans_eq (by
    rw [sum_const,card_range,nsmul_eq_mul,mul_comm])

theorem moment_budget (t : Bool) (s : Finset R) :
    (∑ v ∈ s.powerset, bmass t v * (wt v:ℝ)) ≤ total t s * budget t s := by
  induction s using Finset.induction_on with
  | empty => simp [wt,budget]
  | @insert P s hp ih =>
    let E := ∑ v ∈ s.powerset, bmass t v * (wt v:ℝ)
    have h (v : Finset R) (hv : v ∈ s.powerset) :
        bmass t (insert P v) * (wt (insert P v):ℝ) =
          prob t P * (bmass t v * (wt v:ℝ)) + prob t P * P.natDegree * bmass t v := by
      have h' : P ∉ v := fun h => hp (mem_powerset.mp hv h)
      rw [bmass,prod_insert h',wt,sum_insert h',Nat.cast_add,bmass,wt]
      ring
    rw [sum_powerset_insert hp,sum_congr rfl h,sum_add_distrib,← mul_sum,← mul_sum,total_sum]
    rw [show total t (insert P s) = (1+prob t P)*total t s from prod_insert hp,
      show budget t (insert P s) = prob t P * P.natDegree + budget t s from sum_insert hp]
    have H := prob_pos t P
    have hh : 0 ≤ (prob t P)^2 * P.natDegree * total t s := by
      have := total_pos t s
      positivity
    linarith [mul_le_mul_of_nonneg_left ih H.le]

theorem enough_mass (t : Bool) {z : ℕ} (hz : 0 < z) :
    target t z / 4 ≤ ∑ v ∈ selections (allPrimes (z-1)) (4*z), bmass t v := by
  let s := allPrimes (z-1)
  have h : (∑ v ∈ s.powerset, 4*(z:ℝ) *
        (bmass t v - if wt v ≤ 4*z then bmass t v else 0)) ≤
      ∑ v ∈ s.powerset, bmass t v * (wt v:ℝ) := by
    refine sum_le_sum fun v _ => ?_
    have h' := bmass_pos t v
    split
    next => rw [sub_self,mul_zero]; positivity
    next hv =>
      rw [sub_zero,mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (le_of_not_ge hv)) h'.le
  rw [← mul_sum,sum_sub_distrib,total_sum,← sum_filter] at h
  have he : budget t s ≤ 2*z := (budget_le t (z-1)).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le z 1) (by norm_num))
  have hb := (h.trans (moment_budget t s)).trans (mul_le_mul_of_nonneg_left he (total_pos t s).le)
  have ht : 0 < (z:ℝ) := by exact_mod_cast hz
  have ht' : total t s / 2 ≤ ∑ v ∈ selections s (4*z), bmass t v := by
    apply le_of_mul_le_mul_left _ ht
    unfold selections
    linarith
  have hm := total_bound t (z-1)
  rw [Nat.sub_add_cancel hz] at hm
  have hs := mul_le_mul_of_nonneg_right (safety_bounds (z-1)).1 (target_pos hz t).le
  exact le_trans (show target t z/4 ≤ total t s/2 by unfold s; linarith) ht'
end Twin
