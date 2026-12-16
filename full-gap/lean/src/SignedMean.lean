import Conv

noncomputable section
namespace Twin
open Finset Polynomial
open scoped Classical

def Umean (z n : ℕ) := average n (fun F => μ F * rough z F)
def Rmean (z n : ℕ) := average n (rough z)
def Lmean (z n : ℕ) := average n (fun F => Λ F * rough z F)

theorem cofactor_sum {j n : ℕ} (hj : j ≤ n) {D : R} (hd : D ∈ M j) (g : R → ℝ) :
    (∑ F ∈ M n with D ∣ F, g F) = ∑ A ∈ M (n-j), g (A*D) := by
  symm
  apply sum_bij (fun A _ => A*D)
  · intro A ha
    have h := mul_mem ha hd
    rw [Nat.sub_add_cancel hj] at h
    exact mem_filter.mpr ⟨h,dvd_mul_left _ _⟩
  · exact fun _ _ _ _ e => mul_right_cancel₀ (monic_of_mem hd).ne_zero e
  · intro F h
    obtain ⟨hf,⟨A,e⟩⟩ := mem_filter.mp h
    have he := e.trans (mul_comm _ _)
    exact ⟨A,cofactor hf hd he,he.symm⟩
  · intros; rfl

theorem weighted_mean {j n : ℕ} (hj : j ≤ n) (z : ℕ) :
    average n (fun F => b j F * rough z F) = Umean z j * Rmean z (n-j) := by
  unfold average Umean Rmean
  unfold average
  rw [div_mul_div_comm,← q_add,Nat.add_sub_of_le hj]
  congr 1
  have e (F : R) : b j F * rough z F =
      ∑ D ∈ M j, if D ∣ F then μ D * rough z F else 0 := by
    rw [b,sum_mul,sum_filter]
  simp_rw [e]
  rw [sum_comm,sum_mul]
  refine sum_congr rfl fun D hd => ?_
  rw [← sum_filter,cofactor_sum hj hd,mul_sum]
  exact sum_congr rfl fun A _ => by rw [rough_mul]; ring

theorem U_zero (z : ℕ) : Umean z 0 = 1 := by
  simp [Umean,average,monics_zero,rough,rough_one,μ,supp,rad,q]

theorem R_zero (z : ℕ) : Rmean z 0 = 1 := by
  rw [Rmean,average,monics_zero,sum_singleton]
  simp [rough,rough_one,q]

theorem L_zero (z : ℕ) : Lmean z 0 = 0 := by
  simp [Lmean,average,monics_zero,Λ,supp]

theorem rough_conv (z : ℕ) : conv (Umean z) (Rmean z) = delta0 := by
  funext n
  by_cases h : n = 0
  · simp [conv,h,U_zero,R_zero,delta0]
  rw [conv,delta0,if_neg h]
  calc
    _ = ∑ j ∈ range (n+1), average n (fun F => b j F * rough z F) :=
      sum_congr rfl fun _ hj => (weighted_mean (Nat.le_of_lt_succ (mem_range.mp hj)) z).symm
    _ = 0 := by
      unfold average
      rw [← sum_div,sum_comm]
      apply (div_eq_zero_iff).mpr
      left
      refine sum_eq_zero fun F hf => ?_
      rw [← sum_mul,row_zero (Nat.pos_of_ne_zero h) hf,zero_mul]

theorem lambda_conv (z : ℕ) : conv (Umean z) (Dseq (Rmean z)) = Lmean z := by
  funext n
  by_cases h : n = 0
  · simp [conv,Dseq,h,L_zero]
  have hn := Nat.pos_of_ne_zero h
  rw [conv]
  calc
    _ = ∑ j ∈ range (n+1), ((n:ℝ)-j) * average n (fun F => b j F * rough z F) := by
      refine sum_congr rfl fun j hj => ?_
      have h' := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [weighted_mean h',Dseq,Nat.cast_sub h']
      ring
    _ = Lmean z n := by
      unfold Lmean average
      simp only [← mul_div_assoc,← sum_div,mul_sum]
      rw [sum_comm]
      congr 1
      refine sum_congr rfl fun F hf => ?_
      have ei := inversion hn hf (n:ℝ)
      calc
        _ = -(∑ j ∈ range (n+1), ((j:ℝ)-n) * b j F) * rough z F := by
          rw [← sum_neg_distrib,sum_mul]
          exact sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [ei,neg_neg]

theorem signed_recurrence (z : ℕ) : Dseq (Umean z) = -conv (Lmean z) (Umean z) :=
  D_inverse (rough_conv z) (lambda_conv z)

theorem Lambda_support {n z : ℕ} (h : n < z) : Lmean z n = 0 := by
  by_cases he : n = 0
  · rw [he,L_zero]
  unfold Lmean average
  apply (div_eq_zero_iff).mpr
  left
  refine sum_eq_zero fun F hf => ?_
  obtain ⟨P,hP⟩ := supp_nonempty (Nat.pos_of_ne_zero he) hf
  obtain ⟨m,i,d⟩ := (mem_supp (monic_of_mem hf)).mp hP
  have hm := natDegree_le_of_dvd d (monic_of_mem hf).ne_zero
  rw [deg_of_mem hf] at hm
  have hr : ¬Rough z F := fun e => (not_le.mpr h) ((e P m i d).trans hm)
  simp [rough,hr]

theorem rough_prime {z : ℕ} {F : R} (hm : F.Monic) (hi : Irreducible F)
    (h : z ≤ F.natDegree) : Rough z F := by
  intro P m i d
  rw [(i.associated_of_dvd hi d).eq_of_normalized m.normalize_eq_self hm.normalize_eq_self]
  exact h

theorem L_bounds {n : ℕ} (hn : 0 < n) (z : ℕ) :
    0 ≤ Lmean z n ∧ Lmean z n ≤ 1 := by
  unfold Lmean average
  refine ⟨div_nonneg (sum_nonneg fun F hf => mul_nonneg (lambda_bounds hf).1
    (by unfold rough; split <;> norm_num)) (q_pos n).le,?_⟩
  rw [← lambda_mean hn]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun F hf =>
    mul_le_of_le_one_right (lambda_bounds hf).1 (by unfold rough; split <;> norm_num))) (q_pos n).le

theorem L_loss {n z : ℕ} (hz : 0 < z) (h : z ≤ n) :
    1-Lmean z n ≤ 2*(n:ℝ)/27^n := by
  have hn := hz.trans_le h
  have hq := q_pos n
  have lower : (n:ℝ)*(primes n).card ≤ ∑ F ∈ M n, Λ F * rough z F := by
    have he : (n:ℝ)*(primes n).card = ∑ F ∈ primes n, Λ F * rough z F := by
      rw [mul_comm,← nsmul_eq_mul,← sum_const]
      refine sum_congr rfl fun F hf => ?_
      obtain ⟨m,i⟩ := mem_primes.mp hf
      have hd := deg_of_mem m
      rw [rough,if_pos (rough_prime (monic_of_mem m) i (by omega)),mul_one,
        lambda_prime (monic_of_mem m) i,hd]
    rw [he]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun F hf _ =>
      mul_nonneg (lambda_bounds hf).1 (by unfold rough; split <;> norm_num)
  unfold Lmean average
  have he : q n = (27:ℝ)^n * 27^n := by rw [← mul_pow,q]; norm_num
  have h' := (prime_mass hn).2
  rw [he] at h' ⊢
  field_simp
  linarith

end Twin
