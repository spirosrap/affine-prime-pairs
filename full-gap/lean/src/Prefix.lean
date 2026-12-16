import Parity

noncomputable section
namespace Twin
open Finset Polynomial Filter Topology
open scoped Classical

def pre (U : Finset R) (k : ℕ) :=
  ∑ s ∈ U.powerset, if wt s ≤ k then coeff s else 0

theorem pre_insert {U : Finset R} {P : R} (hp : P ∉ U) (k : ℕ) :
    pre U k = pre (insert P U) k +
      if P.natDegree ≤ k then r P * pre U (k-P.natDegree) else 0 := by
  unfold pre
  rw [sum_powerset_insert hp]
  by_cases he : P.natDegree ≤ k
  · rw [if_pos he,mul_sum,add_assoc]
    conv_lhs => rw [← add_zero (∑ s ∈ U.powerset, if wt s ≤ k then coeff s else 0)]
    congr 1
    rw [← sum_add_distrib]
    refine (sum_eq_zero fun s hs => ?_).symm
    have h : P ∉ s := fun h => hp (mem_powerset.mp hs h)
    rw [show wt (insert P s) = P.natDegree+wt s from sum_insert h,coeff_insert h]
    by_cases a : wt s ≤ k-P.natDegree
    · rw [if_pos a,if_pos (by omega)]
      ring
    · rw [if_neg a,if_neg (by omega),mul_zero,add_zero]
  · rw [if_neg he,add_zero]
    symm
    refine add_eq_left.mpr (sum_eq_zero fun s hs => ?_)
    have h : P ∉ s := fun h => hp (mem_powerset.mp hs h)
    rw [show wt (insert P s) = P.natDegree+wt s from sum_insert h,if_neg (by omega)]

theorem pre_free {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    pre (allPrimes n) k = if k = 0 then 1 else 0 := by
  have h := free_sum hn (fun d => if d ≤ k then (1:ℝ) else 0)
    (by intro d hd; exact if_neg (by omega))
  by_cases he : k = 0
  · simpa [pre,he] using h
  · simpa [pre,he,show 1 ≤ k by omega] using h

theorem u_sharp {P : R} (hp : 0 < P.natDegree) : u P ≤ 1/101 := by
  have h : u P = (2/729:ℝ)^P.natDegree := by
    rw [u,r,q,div_pow,one_div,div_eq_mul_inv,mul_comm]
  rw [h]
  exact (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2/729) (by norm_num) hp).trans
    (by norm_num)

theorem pre_remove {P : R} {U : Finset R} {n : ℕ} {C : ℝ}
    (hp : P ∉ U) (hd : 0 < P.natDegree) (hc : 0 ≤ C)
    (h : ∀ k ≤ n, (2:ℝ)^k * |pre (insert P U) k| ≤ C) :
    ∀ k ≤ n, (2:ℝ)^k * |pre U k| ≤ C * (101/100) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    rw [pre_insert hp k]
    by_cases he : P.natDegree ≤ k
    · rw [if_pos he]
      have ha := ih (k-P.natDegree) (by omega) (by omega)
      have hb := mul_le_mul (u_sharp hd) ha (by positivity) (by norm_num)
      have e : (2:ℝ)^k * |r P * pre U (k-P.natDegree)| =
          u P * (2^(k-P.natDegree) * |pre U (k-P.natDegree)|) := by
        rw [abs_mul,abs_of_pos (r_small hd).1,u,mul_assoc (r P),← mul_assoc ((2:ℝ)^P.natDegree),
          ← pow_add,Nat.add_sub_of_le he]
        ring
      have ht := mul_le_mul_of_nonneg_left
        (abs_add_le (pre (insert P U) k) (r P * pre U (k-P.natDegree)))
        (show 0 ≤ (2:ℝ)^k by positivity)
      rw [mul_add,e] at ht
      linarith [h k hk]
    · rw [if_neg he,add_zero]
      linarith [h k hk]

theorem pre_bound {n : ℕ} (hn : 0 < n) (T : Finset R) (ht : T ⊆ allPrimes n) :
    ∀ k ≤ n, (2:ℝ)^k * |pre (allPrimes n \ T) k| ≤ (101/100:ℝ)^T.card := by
  induction T using Finset.induction_on with
  | empty =>
    intro k hk
    rw [sdiff_empty,pre_free hn hk]
    split <;> simp_all
  | @insert P T hp ih =>
    have hs := (subset_insert P T).trans ht
    have hP := ht (mem_insert_self _ _)
    have h : P ∉ allPrimes n \ insert P T := by simp
    have he : insert P (allPrimes n \ insert P T) = allPrimes n \ T := by
      ext x
      by_cases e : x = P <;> simp [e,hP,hp]
    rw [card_insert_of_notMem hp,pow_succ]
    apply pre_remove h (mem_all.mp hP).2.1.natDegree_pos (by positivity)
    rw [he]
    exact ih hs

end Twin
