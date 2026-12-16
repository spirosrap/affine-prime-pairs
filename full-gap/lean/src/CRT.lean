import Space

noncomputable section
namespace Twin
open Finset Polynomial
open scoped Classical

def fiber (n : ℕ) (D E : R) :=
  (M n).filter fun F => D ∣ F ∧ E ∣ F+1

theorem degree_mem {n : ℕ} {p : R} (hp : p ∈ M n) : p.degree = n := by
  rw [degree_eq_natDegree (monic_of_mem hp).ne_zero,deg_of_mem hp]

theorem add_low {n : ℕ} {p r : R} (hp : p ∈ M n) (hr : r.degree < n) :
    p+r ∈ M n := by
  have hl := hr.trans_eq (degree_mem hp).symm
  exact mem_M.mpr ⟨(monic_of_mem hp).add_of_left hl,natDegree_eq_of_degree_eq_some
    ((degree_add_eq_left_of_degree_lt hl).trans (degree_mem hp))⟩

theorem sub_low {n : ℕ} {p r : R} (hp : p ∈ M n) (hr : r.degree < n) :
    p-r ∈ M n := by
  have hl := hr.trans_eq (degree_mem hp).symm
  exact mem_M.mpr ⟨(monic_of_mem hp).sub_of_left hl,natDegree_eq_of_degree_eq_some
    ((degree_sub_eq_left_of_degree_lt hl).trans (degree_mem hp))⟩

theorem crt_seed {D E : R} (hd : D.Monic) (he : E.Monic) (hc : IsCoprime D E) :
    ∃ r : R, r.degree < (D*E).degree ∧ D ∣ r ∧ E ∣ r+1 := by
  obtain ⟨u,v,h⟩ := hc
  let x := -(u*D)
  let r := x %ₘ (D*E)
  have hde := hd.mul he
  have hdvd : D*E ∣ x-r :=
    ⟨x /ₘ (D*E), by unfold r; linear_combination -(modByMonic_add_div x hde)⟩
  have h1 := dvd_trans (dvd_mul_right D E) hdvd
  have h2 := dvd_trans (dvd_mul_left E D) hdvd
  have hx : D ∣ x := dvd_neg.mpr (dvd_mul_left _ _)
  have hy : E ∣ x+1 := ⟨v,by unfold x; linear_combination -h⟩
  refine ⟨r,degree_modByMonic_lt x hde,(dvd_sub_right hx).mp h1,?_⟩
  exact (dvd_sub_right hy).mp (by simpa using h2 : E ∣ (x+1)-(r+1))

theorem crt_class {D E r F : R} (hc : IsCoprime D E) (hd : D ∣ r) (he : E ∣ r+1) :
    (D ∣ F ∧ E ∣ F+1) ↔ D*E ∣ F-r := by
  have h : E ∣ F-r ↔ E ∣ F+1 := by
    simpa using (dvd_sub_left he : E ∣ (F+1)-(r+1) ↔ E ∣ F+1)
  exact ⟨fun ⟨a,b⟩ => hc.mul_dvd (dvd_sub a hd) (h.mpr b),
    fun d => ⟨(dvd_sub_left hd).mp ((dvd_mul_right _ _).trans d),
      h.mp ((dvd_mul_left _ _).trans d)⟩⟩

theorem crt_sum {j k n : ℕ} {D E r : R} (hd : D ∈ M j) (he : E ∈ M k)
    (hc : IsCoprime D E) (hl : j+k ≤ n) (hr : r.degree < (D*E).degree)
    (h₁ : D ∣ r) (h₂ : E ∣ r+1) (g : R → ℝ) :
    (∑ F ∈ fiber n D E, g F) = ∑ W ∈ M (n-(j+k)), g ((D*E)*W+r) := by
  have hm := mul_mem hd he
  have low : r.degree < n :=
    (hr.trans_eq (degree_mem hm)).trans_le (by exact_mod_cast hl)
  symm
  apply sum_bij (fun W _ => (D*E)*W+r)
  · intro W hw
    have h := mul_mem hm hw
    rw [Nat.add_sub_of_le hl] at h
    exact mem_filter.mpr ⟨add_low h low, (crt_class hc h₁ h₂).mpr
      (by rw [add_sub_cancel_right]; exact dvd_mul_right _ _)⟩
  · intro W _ V _ e
    exact mul_left_cancel₀ (monic_of_mem hm).ne_zero (add_right_cancel e)
  · intro F hf
    obtain ⟨hf',h⟩ := mem_filter.mp hf
    obtain ⟨W,hw⟩ := (crt_class hc h₁ h₂).mp h
    exact ⟨W,cofactor (sub_low hf' low) hm (hw.trans (mul_comm _ _)),
      (eq_sub_iff_add_eq.mp hw.symm)⟩
  · intros; rfl

theorem fiber_card {j k n : ℕ} {D E : R} (hd : D ∈ M j) (he : E ∈ M k)
    (hl : j+k ≤ n) :
    (fiber n D E).card = if IsCoprime D E then 729^(n-(j+k)) else 0 := by
  split
  next hc =>
    obtain ⟨r,hr,h₁,h₂⟩ := crt_seed (monic_of_mem hd) (monic_of_mem he) hc
    have h := crt_sum hd he hc hl hr h₁ h₂ (fun _ => 1)
    simp [card_M] at h
    exact_mod_cast h
  next hc =>
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro F hf
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hf
    exact hc (coprime_shift h₁ h₂)

theorem fiber_unique {j k n : ℕ} {D E F G : R} (hd : D ∈ M j) (he : E ∈ M k)
    (hl : n < j+k) (hf : F ∈ fiber n D E) (hg : G ∈ fiber n D E) : F = G := by
  obtain ⟨hF,d,e⟩ := mem_filter.mp hf
  obtain ⟨hG,d',e'⟩ := mem_filter.mp hg
  have h := (crt_class (coprime_shift d e) d' e').mp (show D ∣ F ∧ E ∣ F+1 from ⟨d,e⟩)
  by_contra hne
  have le := (degree_le_of_dvd h (sub_ne_zero.mpr hne)).trans (degree_sub_le F G)
  rw [degree_mem (mul_mem hd he),degree_mem hF,degree_mem hG,max_self] at le
  exact (not_le_of_gt hl) (by exact_mod_cast le)

end Twin
