import Center

noncomputable section
namespace Twin
open Finset Polynomial Filter Topology
open scoped Classical

def progress (n k : ℕ) (g : R → ℝ) (E : R) :=
  average (n-k) fun B' => g (B'*E-1)

theorem shift_cofactor {k n : ℕ} (hn : 0 < n) (hk : k ≤ n)
    {E : R} (he : E ∈ M k) (g : R → ℝ) :
    (∑ F ∈ M n with E ∣ F+1, g F) = ∑ B' ∈ M (n-k), g (B'*E-1) := by
  rw [← cofactor_sum hk he (fun F => g (F-1))]
  apply sum_bij (fun F _ => F+1)
  · intro F h
    obtain ⟨hf,d⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨shift hn hf,d⟩
  · exact fun _ _ _ _ h => add_right_cancel h
  · intro G h
    obtain ⟨hg,d⟩ := mem_filter.mp h
    have h1 : (1:R).degree < n := by rw [degree_one]; exact_mod_cast hn
    exact ⟨G-1,mem_filter.mpr ⟨sub_low hg h1,by simpa using d⟩,sub_add_cancel _ _⟩
  · intro F _
    rw [add_sub_cancel_right]

theorem average_progress {k n : ℕ} (hn : 0 < n) (hk : k ≤ n) (g : R → ℝ) :
    average n (fun F => g F * b k (F+1)) =
      average k (fun E => μ E * progress n k g E) := by
  have hq : q n = q (n-k)*q k := by rw [← q_add,Nat.sub_add_cancel hk]
  have h (F : R) : g F * b k (F+1) =
      ∑ E ∈ M k, if E ∣ F+1 then μ E * g F else 0 := by
    rw [b,← sum_filter,mul_sum]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  unfold progress average
  simp only [h,← mul_div_assoc,← sum_div]
  rw [sum_comm,hq,← div_div]
  congr 2
  refine sum_congr rfl fun E he => ?_
  rw [← sum_filter,← mul_sum,shift_cofactor hn hk he]

def discrepancy (n j k : ℕ) := average k fun E =>
  μ E * (progress n k (b j) E - unitCenter j E)

theorem discrepancy_eq {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (j : ℕ) :
    discrepancy n j k = B n j k - centerBlock j k := by
  have e : B n j k = average k (fun E => μ E * progress n k (b j) E) := by
    rw [← average_progress hn hk]
    simp [B,block]
  rw [e,centerBlock,discrepancy,average,average,average,← sub_div,← sum_sub_distrib]
  simp only [mul_sub]

def centeredTotal (n : ℕ) := form (J n) (w n) (discrepancy n)

theorem smooth_centered {n : ℕ} (hn : 0 < n) :
    smooth n = centeredTotal n + centerTotal n := by
  have h : smooth n = form (J n) (w n) (B n) := by
    rw [form_restrict]
    unfold B
    rw [form_block]
    simp only [smooth,H,one_mul]
  rw [h,centeredTotal,centerTotal,form,form,form,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [discrepancy_eq hn (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hk).1))]
  ring

theorem centered_reduction {n : ℕ} (hn : 0 < n) :
    |normalized n - partialS n - (deleted n + centeredTotal n)| ≤
      32 * ((n:ℝ)^2 / 2^n) + 4 * ((n:ℝ)^2 / 27^n) + 3*((n:ℝ)^4 * (4/5:ℝ)^n) := by
  have h := (abs_add_le _ _).trans (add_le_add (finite_reduction hn) (centerTotal_bound hn))
  rw [smooth_centered hn] at h
  convert h using 2
  ring

theorem full_iff_centered :
    Full ↔ Tendsto (fun n => deleted n + centeredTotal n) atTop (𝓝 0) := by
  have e : (fun n => deleted n + smooth n) =ᶠ[atTop]
      (fun n => deleted n + centeredTotal n + centerTotal n) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [smooth_centered hn,add_assoc]
  rw [full_iff_high,tendsto_congr' e]
  constructor
  · intro h
    simpa using h.sub centerTotal_limit
  · intro h
    simpa using h.add centerTotal_limit

theorem full_iff_discrepancy (hd : HighDeletion) :
    Full ↔ Tendsto centeredTotal atTop (𝓝 0) := by
  rw [full_iff_centered]
  constructor
  · intro h
    simpa using h.sub (deletion_limit hd)
  · intro h
    simpa using (deletion_limit hd).add h

end Twin
