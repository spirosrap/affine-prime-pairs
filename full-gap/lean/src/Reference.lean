import Mass

noncomputable section
namespace Twin
open Polynomial Finset
open scoped Classical

/-- A triangle test with two translated degree indices. -/
def test (n x y : ℕ) : ℝ := if x+y ≤ n then ctr n x * ctr n y else 0
def compatible (T s t : Finset R) : Prop := ∀ P ∈ T, P ∈ s → P ∉ t
def kernel (n : ℕ) (T : Finset R) (a b' : ℕ) (s t : Finset R) : ℝ :=
  if compatible T s t then coeff s * (coeff t * test n (a+wt s) (b'+wt t)) else 0
def evalRef (n : ℕ) (U T : Finset R) (a b' : ℕ) : ℝ :=
  ∑ s ∈ U.powerset, ∑ t ∈ U.powerset, kernel n T a b' s t

theorem test_left {n x : ℕ} (h : n < x) (y : ℕ) : test n x y = 0 :=
  if_neg (by omega)
theorem test_right {n y : ℕ} (h : n < y) (x : ℕ) : test n x y = 0 :=
  if_neg (by omega)

theorem eval_out {n a b' : ℕ} (h : n < a+b') (U T : Finset R) :
    evalRef n U T a b' = 0 := by
  refine sum_eq_zero fun s _ => sum_eq_zero fun t _ => ?_
  have h' : ¬ a+wt s+(b'+wt t) ≤ n := by omega
  simp [kernel,test,h']

theorem eval_empty {n : ℕ} (hn : 0 < n) (a b' : ℕ) :
    evalRef n (allPrimes n) ∅ a b' =
      test n a b' - test n a (b'+1) - (test n (a+1) b' - test n (a+1) (b'+1)) := by
  have one (x : ℕ) :
      (∑ t ∈ (allPrimes n).powerset, coeff t * test n x (b'+wt t)) =
      test n x b' - test n x (b'+1) := by
    simpa only [Nat.add_zero] using free_sum hn (fun d => test n x (b'+d))
      (fun d hd => test_right (by omega) _)
  have e (s t : Finset R) : compatible ∅ s t := by simp [compatible]
  unfold evalRef
  simp only [kernel,e,if_true,← mul_sum,one]
  simpa only [Nat.add_zero] using free_sum hn
    (fun j => test n (a+j) b' - test n (a+j) (b'+1)) (by
      intro j hj
      simp only [test_left (show n < a+j by omega),sub_zero])

theorem eval_empty_exact {n a b' : ℕ} (h : a+b'+2 ≤ n) :
    evalRef n (allPrimes n) ∅ a b' = 1 := by
  rw [eval_empty (by omega)]
  simp only [test, if_pos (by omega : a+b' ≤ n),if_pos (by omega : a+(b'+1) ≤ n),
    if_pos (by omega : a+1+b' ≤ n),if_pos (by omega : a+1+(b'+1) ≤ n),ctr]
  push_cast
  ring

theorem eval_monomials (n : ℕ) (T : Finset R) :
    evalRef n (allPrimes n) T 0 0 =
      ∑ j ∈ range (n+1), ∑ D ∈ M j, μ D / q j *
        (∑ k ∈ range (n+1), ∑ E ∈ M k, μ E / q k *
          (if compatible T (supp D) (supp E) then test n j k else 0)) := by
  let v (j : ℕ) (s : Finset R) (k : ℕ) (t : Finset R) :=
    if compatible T s t then test n j k else 0
  let V (j : ℕ) (s : Finset R) :=
    ∑ t ∈ (allPrimes n).powerset, coeff t * v j s (wt t) t
  have e : evalRef n (allPrimes n) T 0 0 =
      ∑ s ∈ (allPrimes n).powerset, coeff s * V (wt s) s := by
    unfold evalRef V
    refine sum_congr rfl fun s _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    by_cases h : compatible T s t <;> simp [kernel,v,h]
  have hv : ∀ j > n, ∀ s, V j s = 0 := by
    intro j hj s
    simp [V,v,test_left hj]
  rw [e,face_sum n V hv]
  refine sum_congr rfl fun j _ => sum_congr rfl fun D _ => ?_
  rw [show V j (supp D) = _ from face_sum n (v j (supp D))
    (by intro k hk t; simp [v,test_right hk])]

theorem eval_low (n : ℕ) : evalRef n (allPrimes n) (allPrimes n) 0 0 = low n := by
  rw [eval_monomials,low]
  refine sum_congr rfl fun j hj => ?_
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have he {D E : R} (hd : D ∈ M j) (he : E ∈ M k) :
      compatible (allPrimes n) (supp D) (supp E) ↔ IsCoprime D E := by
    rw [coprime_supp (monic_of_mem hd) (monic_of_mem he)]
    exact ⟨fun h P hp => h P (all_supp hd (Nat.le_of_lt_succ (mem_range.mp hj)) hp) hp,
      fun h P _ => h P⟩
  split
  next h =>
    unfold refCoeff
    simp only [sum_div,mul_sum]
    refine sum_congr rfl fun D hd => sum_congr rfl fun E hE => ?_
    rw [he hd hE,test,if_pos h,q_add]
    split <;> simp only [mul_zero,div_eq_mul_inv,mul_inv_rev] <;> ring
  next h => simp [test,h]

def r (P : R) := 1 / q P.natDegree

theorem coeff_insert {P : R} {s : Finset R} (h : P ∉ s) :
    coeff (insert P s) = -r P * coeff s := by
  rw [coeff,coeff,card_insert_of_notMem h,wt,sum_insert h,pow_succ,q_add,r,wt]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem four_faces {P : R} {U : Finset R} (h : P ∉ U)
    (g : Finset R → Finset R → ℝ) :
    (∑ s ∈ (insert P U).powerset, ∑ t ∈ (insert P U).powerset, g s t) =
    ∑ s ∈ U.powerset, ∑ t ∈ U.powerset,
      (g s t + g (insert P s) t + g s (insert P t) + g (insert P s) (insert P t)) := by
  rw [sum_powerset_insert h, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_powerset_insert h,sum_powerset_insert h,← sum_add_distrib,← sum_add_distrib,
    ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem insert_rules {P : R} {U T : Finset R} (h : P ∉ U) (ht : P ∉ T)
    (n a c : ℕ) :
    evalRef n (insert P U) T a c =
      evalRef n U T a c - r P * evalRef n U T (a+P.natDegree) c -
      r P * evalRef n U T a (c+P.natDegree) +
      r P ^ 2 * evalRef n U T (a+P.natDegree) (c+P.natDegree) ∧
    evalRef n (insert P U) (insert P T) a c =
      evalRef n U T a c - r P * evalRef n U T (a+P.natDegree) c -
      r P * evalRef n U T a (c+P.natDegree) := by
  have eq (s t : Finset R) (hs : P ∉ s) (ht' : P ∉ t) :
      (compatible T (insert P s) t ↔ compatible T s t) ∧
      (compatible T s (insert P t) ↔ compatible T s t) ∧
      (compatible T (insert P s) (insert P t) ↔ compatible T s t) ∧
      (compatible (insert P T) s t ↔ compatible T s t) ∧
      (compatible (insert P T) (insert P s) t ↔ compatible T s t) ∧
      (compatible (insert P T) s (insert P t) ↔ compatible T s t) ∧
      ¬ compatible (insert P T) (insert P s) (insert P t) := by
    simp only [compatible,mem_insert]
    grind
  constructor <;> unfold evalRef <;> rw [four_faces h] <;>
    simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib] <;>
    refine sum_congr rfl fun s hs => sum_congr rfl fun t ht' => ?_
  all_goals
    have h₁ : P ∉ s := fun e => h (mem_powerset.mp hs e)
    have h₂ : P ∉ t := fun e => h (mem_powerset.mp ht' e)
    obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆,e₇⟩ := eq s t h₁ h₂
    have u (s : Finset R) (hu : P ∉ s) : wt (insert P s) = P.natDegree + wt s :=
      sum_insert hu
    simp only [kernel,e₁,e₂,e₃,e₄,e₅,e₆,e₇,if_false,coeff_insert h₁,coeff_insert h₂,
      u s h₁,u t h₂,Nat.add_assoc]
    split <;> ring

end Twin
