import Model
import EulerAudit

noncomputable section
namespace Audit
open Twin Polynomial Finset Filter Topology
open scoped Classical

def ell (P : R) : ℝ := -1 / (q P.natDegree - 1)
def L (s : Finset R) := ∏ P ∈ s, ell P
def w (P : R) : ℝ := 1 / 54^P.natDegree
def W (s : Finset R) := ∏ P ∈ s, w P
def rate (n : ℕ) : ℝ := 1 / 6^n

theorem W_pos (s : Finset R) : 0 < W s := prod_pos fun _ _ => by unfold w; positivity
theorem rate_pos (n : ℕ) : 0 < rate n := by unfold rate; positivity
theorem rate_anti : Antitone rate := by
  intro i j h
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem budget {d : ℕ} (hd : 0 < d) : (6:ℝ)^d * (54^d + 1) ≤ q d := by
  have h : (2:ℝ) ≤ 2^d := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hd)
  have k : (1:ℝ) ≤ 54^d := one_le_pow₀ (by norm_num)
  calc
    _ ≤ (6:ℝ)^d * (2^d * 54^d) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (show (54:ℝ)^d + 1 ≤ 2 * 54^d by linarith).trans
        (mul_le_mul_of_nonneg_right h (by positivity))
    _ ≤ _ := by
      rw [← mul_pow,← mul_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num : (6:ℝ)*(2*54) ≤ 729) _

theorem ell_bound {P : R} (hi : Irreducible P) :
    |ell P| ≤ rate P.natDegree * w P := by
  have hd := hi.natDegree_pos
  have h1 := q_big hd
  have h2 : 0 < q P.natDegree - 1 := by linarith
  rw [ell,abs_div,abs_neg,abs_one,abs_of_pos h2,rate,w,one_div_mul_one_div]
  apply one_div_le_one_div_of_le (by positivity)
  linarith [budget hd,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 6) (n := P.natDegree)]

theorem L_bound {s : Finset R} (hg : Good s) : |L s| ≤ W s := by
  rw [L,abs_prod]
  apply prod_le_prod (fun _ _ => abs_nonneg _)
  intro P hp
  exact (ell_bound (hg P hp).2).trans (mul_le_of_le_one_left
    (by unfold w; positivity) ((rate_anti (Nat.zero_le _)).trans (by norm_num [rate])))

theorem L_step {P : R} {s : Finset R} (hi : Irreducible P) (hs : P ∉ s) :
    L (insert P s) = (L (insert P s) - L s) / q P.natDegree := by
  have h := q_big hi.natDegree_pos
  have h1 : 0 < q P.natDegree - 1 := by linarith
  have h2 := q_pos P.natDegree
  rw [L,prod_insert hs,L,ell]
  field_simp
  ring

theorem shrink {P : R} {s : Finset R} (hi : Irreducible P) (hs : P ∉ s) (m : ℕ) :
    (rate m * W (insert P s) + rate m * W s) / q P.natDegree ≤
      rate (P.natDegree + m) * W (insert P s) := by
  have h := q_pos P.natDegree
  have hs' := W_pos s
  rw [show W (insert P s) = w P * W s by exact prod_insert hs, w, rate, rate, pow_add]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left (budget hi.natDegree_pos) hs'.le,budget hi.natDegree_pos]

theorem z_error (n : ℕ) (s : Finset R) (hg : Good s) :
    |z s n - L s| ≤ rate n * W s := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨P,hP⟩
    · cases n with
      | zero => norm_num [z,L,W,rate]
      | succ n =>
        rw [z_empty (by omega)]
        simpa [L,W] using (rate_pos (n+1)).le
    obtain ⟨hp,hi⟩ := hg P hP
    have hd := hi.natDegree_pos
    have hs : Good (s.erase P) := fun _ h => hg _ (mem_erase.mp h).2
    have hn := notMem_erase P s
    have hg' : Good (insert P (s.erase P)) := by rwa [insert_erase hP]
    rw [← insert_erase hP]
    by_cases h : n < P.natDegree
    · rw [z_vanish _ h, zero_sub,abs_neg,L,prod_insert hn,abs_mul,
        show W (insert P (s.erase P)) = w P * W (s.erase P) from prod_insert hn,← mul_assoc]
      exact mul_le_mul ((ell_bound hi).trans
        (mul_le_mul_of_nonneg_right (rate_anti h.le) (by unfold w; positivity)))
        (L_bound hs) (abs_nonneg _) (by unfold w rate; positivity)
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    have lt : m < P.natDegree + m := by omega
    rw [z_step hp hi hn,L_step hi hn,← sub_div,
      sub_sub_sub_comm,abs_div,abs_of_pos (q_pos _)]
    refine (div_le_div_of_nonneg_right ((abs_sub _ _).trans
      (add_le_add (ih m lt _ hg') (ih m lt _ hs))) (q_pos _).le).trans (shrink hi hn m)

end Audit
