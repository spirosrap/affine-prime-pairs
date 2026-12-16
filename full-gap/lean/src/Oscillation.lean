import QuadraticWalk

noncomputable section
namespace Edge
open Twin Polynomial Finset
open scoped Classical

theorem swap_sum {α : Type} (S : Finset α) (f : α → ℝ) {a b : α} (ha : a ∈ S) (hb : b ∈ S) :
    ∑ x ∈ S, f x = ∑ x ∈ S, f (Equiv.swap a b x) := by
  have h : ∀ x ∈ S, Equiv.swap a b x ∈ S := by
    intro x hx
    by_cases e : x = a
    · simpa [e] using hb
    by_cases h : x = b
    · simpa [h] using ha
    rwa [Equiv.swap_apply_of_ne_of_ne e h]
  symm
  apply sum_bij (fun x _ => Equiv.swap a b x)
  · exact h
  · exact fun _ _ _ _ e => (Equiv.swap a b).injective e
  · exact fun x hx => ⟨_,h x hx,by simp⟩
  · intros; rfl

theorem contract {α : Type} {S : Finset α} {X Y : α → ℝ} {L : ℝ}
    (hl : 0 ≤ L) (hs : S.card ≤ 531441)
    (hc : S.card ≤ 531440 ∨ ∃ a ∈ S, ∃ b ∈ S, X a = Y b)
    (h : ∀ a ∈ S, ∀ b ∈ S, |X a - Y b| ≤ L) :
    |(∑ x ∈ S, X x) - (∑ x ∈ S, Y x)| ≤ 531440 * L := by
  rcases hc with hc|⟨a,ha,b,hb,e⟩
  · rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x hx => h x hx x hx).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hl
  · rw [swap_sum S Y ha hb,← sum_sub_distrib,← add_sum_erase _ _ ha,
      Equiv.swap_apply_left,e,sub_self,zero_add]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hx (x : α) (h' : x ∈ S.erase a) : |X x - Y (Equiv.swap a b x)| ≤ L := by
      obtain ⟨h1,h2⟩ := mem_erase.mp h'
      refine h x h2 _ ?_
      by_cases he : x = b
      · simpa [he] using ha
      rwa [Equiv.swap_apply_of_ne_of_ne h1 he]
    refine (sum_le_sum hx).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast
      (show (S.erase a).card ≤ 531440 by rw [card_erase_of_mem ha]; omega)) hl

def ρ : ℝ := 1 - 1/1062882
theorem rho_pos : 0 < ρ := by norm_num [ρ]
theorem rho_lt : ρ < 1 := by norm_num [ρ]

theorem mu_le (D : R) : |μ D| ≤ 1 := by
  unfold μ
  split <;> simp [abs_pow]

theorem U_le (D r : R) (n : ℕ) : |U D r n| ≤ q n := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (F : R) : |if D ∣ r*F-1 then μ F else 0| ≤ 1 := by
    split
    · exact mu_le F
    · norm_num
  exact (sum_le_sum (s := M n) fun F _ => h F).trans_eq (by simp [card_real])

def scaleB (n : ℕ) := 4*q n * ρ^n

theorem step_cost (n : ℕ) : 531440 * scaleB n ≤ scaleB (n+2) := by
  have h : (531440:ℝ) ≤ q 2 * ρ^2 := by norm_num [q,ρ]
  have := rho_pos
  have := q_pos n
  unfold scaleB
  rw [q_add,pow_add]
  convert mul_le_mul_of_nonneg_right h (show 0 ≤ 4*q n * ρ^n by positivity) using 1
  ring

theorem oscillation {D : R} (hd : D ∈ M 2) (n : ℕ) {r t : R}
    (hr : IsCoprime D r) (ht : IsCoprime D t) :
    |diff D r t n| ≤ scaleB n := by
  induction n using Nat.strong_induction_on generalizing r t with
  | h n ih =>
    by_cases h : n ≤ 2
    · refine (abs_sub _ _).trans ((add_le_add (U_le D r n) (U_le D t n)).trans ?_)
      have hh : 2 ≤ 4 * ρ^n := by
        have e : n = 0 ∨ n = 1 ∨ n = 2 := by omega
        rcases e with rfl|rfl|rfl <;> norm_num [ρ]
      unfold scaleB
      linarith [mul_le_mul_of_nonneg_left hh (q_pos n).le]
    obtain ⟨m,rfl⟩ : ∃ m : ℕ, n = m+3 := ⟨n-3,by omega⟩
    rw [two_step hd hr ht]
    refine le_trans (contract (L := scaleB (m+1)) ?_ (pairs_le D) ?_ ?_) (step_cost (m+1))
    · have := rho_pos
      have := q_pos (m+1)
      unfold scaleB
      positivity
    · rcases alternatives hd hr ht with h|⟨p,hp,u,hu,e⟩
      · exact Or.inl h
      exact Or.inr ⟨p,hp,u,hu,U_equal e _⟩
    · intro p hp u hu
      exact ih (m+1) (by omega) (walk_unit hr hp) (walk_unit ht hu)

end Edge
