import QuadraticSieve

noncomputable section
namespace Twin
open Finset Polynomial
open scoped Classical

def roughM (n z : ℕ) := (M n).filter (Rough z)
def survivor (z : ℕ) (F : R) := Rough z F ∧ Rough z (F+1)

theorem rough_eligible {z : ℕ} {A B' : R} (ha : Rough z A) (hb : Rough z B')
    (hz : 0 < z) (P : R) (h : P ∈ allPrimes (z-1)) : eligible A B' P := by
  obtain ⟨m,i,d⟩ := mem_all.mp h
  have hl : P.natDegree < z := by omega
  exact ⟨m,i,i.coprime_iff_not_dvd.mpr (fun e => (not_le.mpr hl) (ha P m i e)),
    i.coprime_iff_not_dvd.mpr (fun e => (not_le.mpr hl) (hb P m i e))⟩

theorem rough_one (z : ℕ) : Rough z 1 := by
  intro P _ hi d
  exact (hi.not_isUnit (isUnit_of_dvd_one d)).elim

theorem survive_pair {z : ℕ} (hz : 0 < z) (t : Bool) {F : R} (hf : Rough z F)
    (hg : t = true → Rough z (F+1)) : survives t (allPrimes (z-1)) F := by
  intro P hp h
  obtain ⟨m,i,d⟩ := mem_all.mp hp
  have hl : P.natDegree < z := by omega
  exact (not_le.mpr hl) (h.elim (hf P m i) (fun e => hg e.1 P m i e.2))

theorem rough_count {z n : ℕ} (hz : 0 < z) (hl : 8*z ≤ n) :
    ((roughM n z).card:ℝ) ≤ 4*q n / z := by
  have h1 : (1:R) ∈ M 0 := mem_M.mpr ⟨monic_one,natDegree_one⟩
  have hh : IsCoprime (1:R) 1 := ⟨1,0,by simp⟩
  have he := sieve (h := 4*z) (n := n) h1 h1 hh
    (rough_eligible (rough_one z) (rough_one z) hz) (by omega) false
  have hs : roughM n z ⊆ (fiber n 1 1).filter (survives false (allPrimes (z-1))) := by
    intro F hf
    obtain ⟨m,r'⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨m,one_dvd _,one_dvd _⟩,
      survive_pair hz false r' (by simp)⟩
  have hb := mul_le_mul_of_nonneg_left (enough_mass false hz) (Nat.cast_nonneg
    (α := ℝ) ((fiber n 1 1).filter (survives false (allPrimes (z-1)))).card)
  have hc : ((roughM n z).card : ℝ) ≤
      ((fiber n 1 1).filter (survives false (allPrimes (z-1)))).card := by
    exact_mod_cast card_le_card hs
  have hg := hb.trans he
  simp only [target,Bool.false_eq_true,if_false,Nat.zero_add,Nat.sub_zero] at hg
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) z)]

theorem rough_pair_count {n z a c : ℕ} (hz : 0 < z) (hl : a+c+8*z ≤ n)
    {A B' : R} (ha : A ∈ roughM a z) (hb : B' ∈ roughM c z) :
    (((fiber n A B').filter (survivor z)).card:ℝ) ≤ 8*q (n-(a+c)) / (z:ℝ)^2 := by
  have hq := q_pos (n-(a+c))
  obtain ⟨m,r'⟩ := mem_filter.mp ha
  obtain ⟨m',r''⟩ := mem_filter.mp hb
  by_cases e : IsCoprime A B'
  · let F' := (fiber n A B').filter (survives true (allPrimes (z-1)))
    have he := sieve (h := 4*z) (n := n) m m' e (rough_eligible r' r'' hz) (by omega) true
    have hs : (fiber n A B').filter (survivor z) ⊆ F' := by
      intro F h
      obtain ⟨hh,hf,hg⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hh,survive_pair hz true hf (fun _ => hg)⟩
    have hc : (((fiber n A B').filter (survivor z)).card:ℝ) ≤ F'.card := by
      exact_mod_cast card_le_card hs
    have hb := (mul_le_mul_of_nonneg_left (enough_mass true hz)
      (Nat.cast_nonneg (α := ℝ) F'.card)).trans he
    simp only [target,if_true] at hb
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hc (sq_nonneg (z:ℝ)),
      show 0 ≤ (F'.card:ℝ)*z by positivity]
  · have h0 : fiber n A B' = ∅ := by
      rw [← card_eq_zero,fiber_card m m' (by omega : a+c ≤ n),if_neg e]
    rw [h0,filter_empty,card_empty,Nat.cast_zero]
    positivity

theorem mu_abs (D : R) : |μ D| ≤ 1 := by
  unfold μ
  split <;> simp [abs_pow]

theorem rough_of_dvd {z : ℕ} {D F : R} (h : Rough z F) (hd : D ∣ F) :
    Rough z D := fun P m i d => h P m i (d.trans hd)

theorem b_complement {n z j : ℕ} {F : R} (hf : F ∈ M n) (hr : Rough z F) :
    |b j F| ≤ (∑ A ∈ roughM (n-j) z, if A ∣ F then (1:ℝ) else 0) := by
  let D := (M j).filter fun d => d ∣ F
  have hb : |b j F| ≤ (D.card : ℝ) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun d _ => mu_abs d).trans_eq ?_)
    simp [D]
  rw [sum_boole]
  refine hb.trans ?_
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun d : R => F /ₘ d)
  · intro d h
    obtain ⟨hm,hd⟩ := mem_filter.mp h
    have h' := (modByMonic_add_div F (monic_of_mem hm)).symm
    rw [(modByMonic_eq_zero_iff_dvd (monic_of_mem hm)).mpr hd,zero_add,mul_comm] at h'
    have hu : F /ₘ d ∣ F := ⟨d,h'⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨cofactor hf hm h',rough_of_dvd hr hu⟩,hu⟩
  · intro d hd e he eq
    have h (D' : R) (hD : D' ∈ D) : F = D'*(F /ₘ D') := by
      obtain ⟨m,d'⟩ := mem_filter.mp hD
      have h' := (modByMonic_add_div F (monic_of_mem m)).symm
      rwa [(modByMonic_eq_zero_iff_dvd (monic_of_mem m)).mpr d',zero_add] at h'
    have h₁ := h d hd
    have h₂ := h e he
    have hne : F /ₘ e ≠ 0 := fun h0 => (monic_of_mem hf).ne_zero
      (by rw [h0,mul_zero] at h₂; exact h₂)
    change F /ₘ d = F /ₘ e at eq
    rw [eq] at h₁
    exact mul_right_cancel₀ hne (h₁.symm.trans h₂)

end Twin
