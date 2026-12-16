import SieveCut

noncomputable section
namespace Twin
open Finset Polynomial
open scoped Classical

def bad (t : Bool) (P F : R) : Prop := P ∣ F ∨ (t = true ∧ P ∣ F+1)
def eligible (A B' P : R) : Prop :=
  P.Monic ∧ Irreducible P ∧ IsCoprime P A ∧ IsCoprime P B'
def localMean (t : Bool) (v : R → ℝ → ℝ) (P : R) :=
  v P 0 + (v P 1-v P 0)*prob t P
def flag (t : Bool) (P F : R) : ℝ := if bad t P F then 1 else 0

theorem fiber_left (n : ℕ) {P A : R} (B' : R) (h : IsCoprime P A) :
    ((fiber n A B').filter fun F => P ∣ F) = fiber n (P*A) B' := by
  ext F
  simp only [fiber,mem_filter]
  exact ⟨fun ⟨⟨m,a,b⟩,d⟩ => ⟨m,h.mul_dvd d a,b⟩,
    fun ⟨m,d,b⟩ => ⟨⟨m,(dvd_mul_left _ _).trans d,b⟩,(dvd_mul_right _ _).trans d⟩⟩

theorem fiber_right (n : ℕ) {P B' : R} (A : R) (h : IsCoprime P B') :
    ((fiber n A B').filter fun F => P ∣ F+1) = fiber n A (P*B') := by
  ext F
  simp only [fiber,mem_filter]
  exact ⟨fun ⟨⟨m,a,b⟩,d⟩ => ⟨m,a,h.mul_dvd d b⟩,
    fun ⟨m,a,d⟩ => ⟨⟨m,a,(dvd_mul_left _ _).trans d⟩,(dvd_mul_right _ _).trans d⟩⟩

theorem flag_split {A B' P : R} (h : eligible A B' P) (t : Bool) (n : ℕ) (g : R → ℝ) :
    (∑ F ∈ fiber n A B', flag t P F * g F) =
      (∑ F ∈ fiber n (P*A) B', g F) +
      (if t then ∑ F ∈ fiber n A (P*B'), g F else 0) := by
  rw [← fiber_left n B' h.2.2.1,← fiber_right n A h.2.2.2,sum_filter,sum_filter]
  cases t
  · simp [flag,bad]
  · simp only [if_true,← sum_add_distrib]
    refine sum_congr rfl fun F _ => ?_
    have e : P ∣ F → ¬P ∣ F+1 := fun a b' =>
      h.2.1.not_isUnit ((coprime_shift a b').isUnit_of_dvd (dvd_refl _))
    by_cases d : P ∣ F
    · simp [flag,bad,d,e d]
    · simp [flag,bad,d]

theorem flags_product {n a c : ℕ} {A B' : R} (ha : A ∈ M a) (hb : B' ∈ M c)
    (hc : IsCoprime A B') {s : Finset R} (hs : ∀ P ∈ s, eligible A B' P)
    (hl : a+c+wt s ≤ n) (t : Bool) (v : R → ℝ → ℝ) :
    (∑ F ∈ fiber n A B', ∏ P ∈ s, v P (flag t P F)) =
      q (n-(a+c)) * ∏ P ∈ s, localMean t v P := by
  induction s using Finset.induction_on generalizing a c A B' with
  | empty =>
    have h : a+c ≤ n := by omega
    simp [fiber_card ha hb h,hc,q]
  | @insert P s hp ih =>
    have h := hs P (mem_insert_self _ _)
    have hs' : ∀ Q ∈ s, eligible A B' Q := fun Q hQ => hs Q (mem_insert_of_mem hQ)
    have hcp (Q : R) (hQ : Q ∈ s) : IsCoprime Q P := by
      have h' := hs' Q hQ
      exact h'.2.1.coprime_iff_not_dvd.mpr (fun d => hp
        (((h'.2.1.associated_of_dvd h.2.1 d).eq_of_normalized
          h'.1.normalize_eq_self h.1.normalize_eq_self) ▸ hQ))
    have hwt : wt (insert P s) = P.natDegree + wt s := sum_insert hp
    rw [hwt] at hl
    have hm : P ∈ M P.natDegree := mem_M.mpr ⟨h.1,rfl⟩
    have ih₀ := ih ha hb hc hs' (by omega)
    have ih₁ := ih (mul_mem hm ha) hb (h.2.2.2.mul_left hc) (fun Q hQ =>
      ⟨(hs' Q hQ).1,(hs' Q hQ).2.1,(hcp Q hQ).mul_right (hs' Q hQ).2.2.1,
       (hs' Q hQ).2.2.2⟩) (by omega)
    have ih₂ := ih ha (mul_mem hm hb) (h.2.2.1.symm.mul_right hc) (fun Q hQ =>
      ⟨(hs' Q hQ).1,(hs' Q hQ).2.1,(hs' Q hQ).2.2.1,
       (hcp Q hQ).mul_right (hs' Q hQ).2.2.2⟩) (by omega)
    let g := fun F => ∏ Q ∈ s, v Q (flag t Q F)
    have e (F : R) : (∏ Q ∈ insert P s, v Q (flag t Q F)) =
        v P 0*g F + (v P 1-v P 0)*(flag t P F*g F) := by
      rw [prod_insert hp]
      change v P (flag t P F) * g F = _
      by_cases e : bad t P F <;> simp [flag,e]
      ring
    have qeq : q (n-(P.natDegree+a+c)) = q (n-(a+c))*r P := by
      rw [r,← mul_div_assoc,mul_one,eq_div_iff (q_pos _).ne',← q_add]
      congr 1
      omega
    have qeq' : q (n-(a+(P.natDegree+c))) = q (n-(a+c))*r P := by
      rw [← qeq]
      congr 1
      omega
    simp_rw [e]
    rw [sum_add_distrib,← mul_sum,← mul_sum,flag_split h t n g,prod_insert hp]
    unfold g
    rw [ih₀,ih₁,ih₂,qeq,qeq']
    cases t <;> simp only [localMean,prob,width,if_true,Bool.false_eq_true,if_false] <;> ring

end Twin
