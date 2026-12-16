import Translate

noncomputable section
namespace Refine
open Twin Finset Filter Topology Polynomial
open scoped Classical

theorem prefix_for_prime {P : R} (hp : P ∈ M 1) (m : ℕ) :
    copSum m P = 1 / q m := by
  have hm := monic_of_mem hp
  have hi := Audit.irreducible_one hp
  have hs := supp_prime hm hi
  induction m with
  | zero =>
    rw [copSum_eq (show 0 ≤ 1 by decide) hm,hs]
    have e : P ∈ allPrimes 1 := mem_all.mpr ⟨hm,hi,(deg_of_mem hp).le⟩
    have t : allPrimes 1 \ {P} = (allPrimes 1).erase P := by ext; simp [and_comm]
    rw [t,pre_insert (notMem_erase P (allPrimes 1)),insert_erase e,
      pre_free (by decide) (by decide),deg_of_mem hp]
    norm_num [q]
  | succ m ih =>
    have e : P ∈ allPrimes (m+1) :=
      mem_all.mpr ⟨hm,hi,by rw [deg_of_mem hp]; omega⟩
    have t : allPrimes (m+1) \ {P} = (allPrimes (m+1)).erase P := by ext; simp [and_comm]
    rw [copSum_eq (Nat.le_succ m) hm,hs,t] at ih
    rw [copSum_eq (le_refl (m+1)) hm,hs,t,
      pre_insert (notMem_erase P (allPrimes (m+1))),insert_erase e,
      pre_free (Nat.succ_pos _) le_rfl,if_neg (by omega : m+1 ≠ 0),
      deg_of_mem hp,if_pos (by omega : 1 ≤ m+1),Nat.add_sub_cancel,ih,
      zero_add,r,deg_of_mem hp,q_add]
    have := q_pos m
    have := q_pos 1
    field_simp

theorem linear_reference (m : ℕ) : ∑ k ∈ range (m+1), refCoeff 1 k = -(1 / q m) := by
  have e (k : ℕ) : refCoeff 1 k = centerBlock k 1 := by
    rw [center_reference,Twin.ref_symm]
  simp only [e,centerBlock,average,← sum_div]
  rw [sum_comm]
  have h : (∑ P ∈ M 1, ∑ k ∈ range (m+1), μ P * unitCenter k P) =
      ∑ _ ∈ M 1, -(1 / q m) := by
    refine sum_congr rfl fun P hp => ?_
    rw [← mul_sum,Audit.mu_linear hp,neg_one_mul]
    exact congrArg Neg.neg (prefix_for_prime hp m)
  rw [h,sum_const,nsmul_eq_mul,card_real]
  have := q_pos 1
  field_simp

theorem oriented_linear {n : ℕ} (hn : 0 < n) (rev : Bool) :
    oriented rev n 1 n = 1 / q n := by
  have h := row_identity hn (show 1 ≤ n by omega) rev
  rw [linear_reference,neg_neg] at h
  refine Eq.trans ?_ h
  symm
  refine sum_eq_single_of_mem n (mem_range.mpr (by omega)) ?_
  intro k hk he
  have := mem_range.mp hk
  cases rev
  · exact if_neg (by omega : ¬n < 1+k)
  · exact if_neg (by omega : ¬n < k+1)

theorem linear_signed {n : ℕ} (hn : 0 < n) :
    twoSigns n 1 n = 1 / q n ∧ twoSigns n n 1 = 1 / q n := by
  exact ⟨by simpa [oriented,cell,show n < 1+n by omega] using oriented_linear hn false,
    by simpa [oriented,cell] using oriented_linear hn true⟩

theorem linear_actual {n : ℕ} (hn : 0 < n) :
    B n 1 n = 1 / q (n-1) ∧ B n n 1 = 1 / q (n-1) := by
  have h : (∑ k ∈ range (n-1+1), refCoeff 1 k) + refCoeff 1 n = -(1/q n) := by
    rw [Nat.sub_add_cancel (show 1 ≤ n by omega),← sum_range_succ,linear_reference]
  rw [linear_reference] at h
  have a := oriented_linear hn false
  have b := oriented_linear hn true
  change cell n 1 n = _ at a
  change cell n n 1 = _ at b
  rw [cell_eq hn (by omega) le_rfl] at a
  rw [cell_eq hn le_rfl (by omega),Twin.ref_symm n 1] at b
  constructor <;> linarith

end Refine
