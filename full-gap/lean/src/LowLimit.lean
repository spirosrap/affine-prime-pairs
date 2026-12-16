import Reserve

noncomputable section
namespace Twin
open Polynomial Finset Filter Topology
open scoped Classical

theorem solve_step {x y z w' t R : ℝ}
    (e : x = y + z + w' - t)
    (hy : |y| ≤ 2*R) (hz : |z| ≤ R/2) (hw : |w'| ≤ R/2) (ht : |t| ≤ R/16) :
    |x| ≤ 4*R := by
  obtain ⟨a,b⟩ := abs_le.mp hy
  obtain ⟨c,d⟩ := abs_le.mp hz
  obtain ⟨f,g⟩ := abs_le.mp hw
  obtain ⟨h,i⟩ := abs_le.mp ht
  rw [abs_le]
  constructor <;> linarith

theorem shift_scale (n a c d : ℕ) :
    scale n (a+d) c = 2^d * scale n a c ∧
    scale n a (c+d) = 2^d * scale n a c ∧
    scale n (a+d) (c+d) = (2^d)^2 * scale n a c := by
  simp only [scale,pow_add]
  constructor
  · ring
  · constructor <;> ring

theorem scale_pos {n : ℕ} (hn : 0 < n) (a c : ℕ) : 0 < scale n a c := by
  unfold scale
  positivity

theorem shift_bound {P : R} (hp : 0 < P.natDegree) {x A : ℝ} (ha : 0 ≤ A)
    (hx : |x| ≤ 4*(2^P.natDegree * A)) :
    |r P * x| ≤ A/2 := by
  have hr := r_small hp
  rw [abs_mul,abs_of_pos hr.1]
  calc
    _ ≤ r P * (4*(2^P.natDegree * A)) := mul_le_mul_of_nonneg_left hx hr.1.le
    _ = 4*u P*A := by unfold u; ring
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right (u_small hp) ha]

theorem shift_bound₂ {P : R} {x A : ℝ}
    (hx : |x| ≤ 4*((2^P.natDegree)^2 * A)) :
    |(r P)^2 * x| ≤ 4*(u P)^2*A := by
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans_eq (by unfold u; ring)

def controlled (n : ℕ) (T : Finset R) : Prop :=
  ∀ a c, |err n (allPrimes n) T (base T) a c| ≤ (1 + 4*reserve T) * scale n a c

/-- Removing the two independent choices for P. The translation parameter
strictly increases in all three recursive terms. -/
theorem depleted {n : ℕ} (hn : 0 < n) {P : R} {T U : Finset R}
    (hs : T ⊆ allPrimes n) (hp : P ∉ T) (hu : P ∉ U)
    (hall : allPrimes n = insert P U) (hc : controlled n T) (a c : ℕ) :
    |err n U T (base T/(1-r P)^2) a c| ≤ 4 * scale n a c := by
  have hd := (mem_all.mp (show P ∈ allPrimes n by rw [hall]; simp)).2.1.natDegree_pos
  have hr := r_small hd
  have h0 : 0 < 1-r P := by linarith
  let L := base T / (1-r P)^2
  have hl : (1-r P)^2 * L = base T := by unfold L; field_simp
  have hb := base_bounds hs
  have hl' : 0 ≤ L ∧ L ≤ 2 := by
    unfold L
    exact ⟨div_nonneg hb.1 (sq_nonneg _),(div_le_iff₀ (by positivity)).mpr (by nlinarith)⟩
  change |err n U T L a c| ≤ _
  generalize he : n+1-(a+c) = m
  induction m using Nat.strong_induction_on generalizing a c with
  | h m ih =>
    have ha := scale_pos hn a c
    by_cases out : n < a+c
    · rw [err,eval_out out,zero_sub,abs_mul,abs_neg,abs_of_nonneg hl'.1,
        abs_of_pos (by positivity : 0 < (2:ℝ)^n)]
      have hq : (2:ℝ)^n ≤ 2^(a+c) := pow_le_pow_right₀ (by norm_num) out.le
      have ht : 1 ≤ (n:ℝ) := by exact_mod_cast hn
      refine (mul_le_mul hq hl'.2 hl'.1 (by positivity)).trans ?_
      unfold scale
      have H : 0 ≤ (2:ℝ)^(a+c) := by positivity
      linarith [mul_le_mul_of_nonneg_right (show 1 ≤ (n:ℝ)^2 by nlinarith) H]
    have e : err n U T L a c =
        err n (allPrimes n) T (base T) a c +
        r P * err n U T L (a+P.natDegree) c +
        r P * err n U T L a (c+P.natDegree) -
        (r P)^2 * err n U T L (a+P.natDegree) (c+P.natDegree) := by
      unfold err
      rw [hall,(insert_rules hu hp n a c).1]
      linear_combination -(2:ℝ)^n * hl
    apply solve_step e
    · exact (hc a c).trans (mul_le_mul_of_nonneg_right (by linarith [reserve_small hs]) ha.le)
    · apply shift_bound hd ha.le
      rw [← (shift_scale n a c P.natDegree).1]
      exact ih _ (by omega) _ _ rfl
    · apply shift_bound hd ha.le
      rw [← (shift_scale n a c P.natDegree).2.1]
      exact ih _ (by omega) _ _ rfl
    · have hstep : |err n U T L (a+P.natDegree) (c+P.natDegree)| ≤
          4*((2^P.natDegree)^2 * scale n a c) := by
        rw [← (shift_scale n a c P.natDegree).2.2]
        exact ih _ (by omega) _ _ rfl
      refine (shift_bound₂ hstep).trans ?_
      have hsq : 4*u P^2 ≤ 1/16 := by nlinarith [u_pos P,u_small hd]
      linarith [mul_le_mul_of_nonneg_right hsq ha.le]

theorem controlled_all {n : ℕ} (hn : 0 < n) {T : Finset R} (hs : T ⊆ allPrimes n) :
    controlled n T := by
  induction T using Finset.induction_on with
  | empty =>
    intro a c
    simpa [reserve,base] using base_error hn a c
  | @insert P T hp ih =>
    have hs' : T ⊆ allPrimes n := (subset_insert _ _).trans hs
    have hP := hs (mem_insert_self _ _)
    let U := (allPrimes n).erase P
    have hu : P ∉ U := notMem_erase _ _
    have hall : allPrimes n = insert P U := (insert_erase hP).symm
    have hd := (mem_all.mp hP).2.1.natDegree_pos
    have hc := ih hs'
    intro a c
    have hstep := depleted hn hs' hp hu hall hc (a+P.natDegree) (c+P.natDegree)
    rw [(shift_scale n a c P.natDegree).2.2] at hstep
    have e : err n (allPrimes n) (insert P T) (base (insert P T)) a c =
        err n (allPrimes n) T (base T) a c -
        (r P)^2 * err n U T (base T / (1-r P)^2) (a+P.natDegree) (c+P.natDegree) := by
      have eb : base (insert P T) = localFactor P.natDegree * base T := prod_insert hp
      unfold err
      rw [eb,local_eq hd,hall,(insert_rules hu hp n a c).2,(insert_rules hu hp n a c).1]
      simp only [div_eq_mul_inv]
      ring
    rw [e,reserve,sum_insert hp]
    refine (abs_sub _ _).trans ((add_le_add (hc a c) (shift_bound₂ hstep)).trans_eq ?_)
    unfold reserve
    ring

theorem low_bound {n : ℕ} (hn : 0 < n) :
    |low n - partialS n| ≤ 32*((n:ℝ)^2 / 2^n) := by
  have hs : allPrimes n ⊆ allPrimes n := Subset.rfl
  have h := (controlled_all hn hs 0 0).trans
    (mul_le_mul_of_nonneg_right (show 1+4*reserve (allPrimes n) ≤ 2 by
      linarith [reserve_small hs]) (scale_pos hn 0 0).le)
  rw [err,eval_low,base_all,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^n)] at h
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  simp only [scale,Nat.zero_add,pow_zero,mul_one] at h
  linarith

theorem low_limit : Tendsto low atTop (𝓝 S) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 2
    (by norm_num : (1:ℝ) < 2)).const_mul 32
  rw [mul_zero] at h
  have he : Tendsto (fun n => low n - partialS n) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall (fun _ => abs_nonneg _))
      ((eventually_gt_atTop 0).mono (fun _ hn => low_bound hn))
  simpa using he.add euler_limit

end Twin
