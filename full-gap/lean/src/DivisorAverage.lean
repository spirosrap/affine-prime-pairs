import Mixed

noncomputable section
namespace Interior729
open Twin Polynomial Finset Filter Topology UniqueFactorizationMonoid
open scoped Classical

def faces (F : R) : ℝ := 2^(supp F).card
def density (F : R) := faces F / q F.natDegree

theorem density_pos (F : R) : 0 < density F := by
  unfold density faces q
  positivity

theorem density_mul {D E : R} (hd : D.Monic) (he : E.Monic) :
    density (D*E) ≤ density D * density E := by
  have h : supp (D*E) = supp D ∪ supp E := by
    rw [supp,normalizedFactors_mul hd.ne_zero he.ne_zero,Multiset.toFinset_add]
    rfl
  rw [density,density,density,div_mul_div_comm,natDegree_mul hd.ne_zero he.ne_zero,← q_add]
  apply div_le_div_of_nonneg_right _ (q_pos _).le
  rw [faces,faces,faces,h,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (card_union_le _ _)

theorem faces_divisors {n : ℕ} {F : R} (hf : F ∈ M n) :
    faces F ≤ ∑ D ∈ pool n, if D ∣ F then (1:ℝ) else 0 := by
  have hm := monic_of_mem hf
  have hc : (supp F).powerset.card ≤ ((pool n).filter fun D => D ∣ F).card := by
    apply card_le_card_of_injOn rad
    · intro s hs
      have sub := mem_powerset.mp hs
      have hd := rad_dvd hm sub
      exact mem_filter.mpr ⟨mem_pool.mpr ⟨rad_monic hm sub,
        (natDegree_le_of_dvd hd hm.ne_zero).trans_eq (deg_of_mem hf)⟩,hd⟩
    · intro s hs t ht eq
      exact (supp_rad hm (mem_powerset.mp hs)).symm.trans
        ((congrArg supp eq).trans (supp_rad hm (mem_powerset.mp ht)))
  rw [card_powerset] at hc
  rw [faces,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hc

theorem faces_mean (n : ℕ) : (∑ F ∈ M n, density F) ≤ (n:ℝ)+1 := by
  have byD (D : R) (hd : D ∈ pool n) :
      (∑ F ∈ M n, if D ∣ F then (1:ℝ) else 0) / q n = 1 / q D.natDegree := by
    obtain ⟨m,le⟩ := mem_pool.mp hd
    have hm : D ∈ M D.natDegree := mem_M.mpr ⟨m,rfl⟩
    rw [← sum_filter,cofactor_sum le hm,sum_const,nsmul_eq_mul,mul_one,card_real]
    have hh : q n = q (n-D.natDegree) * q D.natDegree := by rw [← q_add,Nat.sub_add_cancel le]
    rw [hh]
    have hp := q_pos (n-D.natDegree)
    have hq := q_pos D.natDegree
    field_simp
  calc
    _ ≤ ∑ F ∈ M n, (∑ D ∈ pool n, if D ∣ F then (1:ℝ) else 0) / q n := by
      refine sum_le_sum fun F hf => ?_
      rw [density,deg_of_mem hf]
      exact div_le_div_of_nonneg_right (faces_divisors hf) (q_pos _).le
    _ = (n:ℝ)+1 := by
      rw [← sum_div,sum_comm,sum_div,← pool_norm]
      exact sum_congr rfl byD

theorem pool_mean (v : ℕ) : (∑ D ∈ pool v, density D) ≤ ((v:ℝ)+1)^2 := by
  rw [pool_sum]
  calc
    _ ≤ ∑ _i ∈ range (v+1), ((v:ℝ)+1) := by
      refine sum_le_sum fun i hi => (faces_mean i).trans ?_
      exact add_le_add (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hi))) le_rfl
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one,pow_two]

theorem prefix_sq {k e : ℕ} {E : R} (he : E ∈ M e) :
    (copSum k E)^2 ≤ faces E / 4^k := by
  let n := k+e+1
  have hk : k ≤ n := by unfold n; omega
  have h := pre_bound (show 0 < n by unfold n; omega) (supp E)
    (all_supp he (by unfold n; omega)) k hk
  rw [← copSum_eq hk (monic_of_mem he)] at h
  have h2 := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, sq_abs, ← pow_mul, mul_comm k 2, pow_mul,
    show (2:ℝ)^2 = 4 by norm_num, ← pow_mul, mul_comm (supp E).card 2, pow_mul] at h2
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact h2.trans (pow_le_pow_left₀ (by positivity) (by norm_num : (101/100:ℝ)^2 ≤ 2) _)

end Interior729
