import Edges
import ActualLow

noncomputable section
namespace Edge
open Twin Polynomial Finset
open scoped Classical

theorem dvd_same {D E : R} {n : ℕ} (hd : D ∈ M n) (he : E ∈ M n) (h : D ∣ E) :
    D = E := by
  obtain ⟨a,ha⟩ := h
  have e := cofactor he hd (ha.trans (mul_comm _ _))
  rw [Nat.sub_self,monics_zero,mem_singleton] at e
  rw [ha,e,mul_one]

theorem terminal {n : ℕ} {F : R} (hf : F ∈ M n) : b n F = μ F := by
  unfold b
  refine sum_eq_single_of_mem F (mem_filter.mpr ⟨hf,dvd_refl F⟩) ?_
  intro D h ne
  exact (ne (dvd_same (mem_filter.mp h).1 hf (mem_filter.mp h).2)).elim

theorem residue_dvd {D : R} (hd : D.Monic) (x : R) : D ∣ x - x %ₘ D :=
  ⟨x /ₘ D, by linear_combination -(modByMonic_add_div x hd)⟩

theorem unit_of_inv {D r A : R} (h : D ∣ r*A-1) : IsCoprime D r := by
  obtain ⟨v,hv⟩ := h
  exact ⟨-v,A,by linear_combination hv⟩

theorem inv_seed {D r : R} (hd : D.Monic) (hr : IsCoprime D r) :
    ∃ p : R, p.degree < D.degree ∧ D ∣ r*p-1 := by
  obtain ⟨u,v,e⟩ := hr
  have h : D ∣ r*v-1 := ⟨-u,by linear_combination e⟩
  refine ⟨v %ₘ D,degree_modByMonic_lt v hd,?_⟩
  have h' := dvd_sub h (dvd_mul_of_dvd_right (residue_dvd hd v) r)
  convert h' using 1
  ring

theorem class_count {D : R} {d m : ℕ} (hd : D ∈ M d) (hm : d ≤ m) (r : R) :
    (∑ A ∈ M m, if D ∣ r*A-1 then (1:ℝ) else 0) =
      if IsCoprime D r then q (m-d) else 0 := by
  split_ifs with hr
  · obtain ⟨p,hp,h⟩ := inv_seed (monic_of_mem hd) hr
    have low : p.degree < m := (hp.trans_eq (degree_mem hd)).trans_le (by exact_mod_cast hm)
    have eq (A : R) : D ∣ r*A-1 ↔ D ∣ A-p := by
      rw [← dvd_sub_left h,sub_sub_sub_cancel_right,← mul_sub]
      exact ⟨hr.dvd_of_dvd_mul_left,fun hv => dvd_mul_of_dvd_right hv _⟩
    simp only [eq]
    have hc : q (m-d) = ∑ _ ∈ M (m-d), (1:ℝ) := by simp [card_real]
    rw [← sum_filter,hc]
    symm
    apply sum_bij (fun W _ => D*W+p)
    · intro W hw
      have e := mul_mem hd hw
      rw [Nat.add_sub_of_le hm] at e
      exact mem_filter.mpr ⟨add_low e low,by rw [add_sub_cancel_right]; exact dvd_mul_right _ _⟩
    · intro W _ V _ e
      exact mul_left_cancel₀ (monic_of_mem hd).ne_zero (add_right_cancel e)
    · intro A ha
      obtain ⟨ha',W,hw⟩ := mem_filter.mp ha
      exact ⟨W,cofactor (sub_low ha' low) hd (hw.trans (mul_comm _ _)),
        eq_sub_iff_add_eq.mp hw.symm⟩
    · intros; rfl
  · exact sum_eq_zero fun _ _ => if_neg fun h => hr (unit_of_inv h)

def U (D r : R) (n : ℕ) : ℝ := ∑ F ∈ M n, if D ∣ r*F-1 then μ F else 0

def V (D r : R) (n j : ℕ) : ℝ := ∑ F ∈ M n, if D ∣ r*F-1 then b j F else 0

theorem V_expand (D r : R) {j n : ℕ} (hj : j ≤ n) :
    V D r n j = ∑ E ∈ M j, ∑ A ∈ M (n-j), if D ∣ r*(A*E)-1 then μ E else 0 := by
  unfold V b
  simp only [sum_filter]
  have hs (F : R) : (if D ∣ r*F-1 then ∑ E ∈ M j, if E ∣ F then μ E else 0 else 0) =
      ∑ E ∈ M j, if E ∣ F then (if D ∣ r*F-1 then μ E else 0) else 0 := by
    by_cases h : D ∣ r*F-1 <;> simp [h]
  simp only [hs]
  rw [sum_comm]
  refine sum_congr rfl fun E he => ?_
  rw [← sum_filter]
  symm
  apply sum_bij (fun A _ => A*E)
  · intro A ha
    have e := mul_mem ha he
    rw [Nat.sub_add_cancel hj] at e
    exact mem_filter.mpr ⟨e,dvd_mul_left _ _⟩
  · intro A _ B' _ e
    exact mul_right_cancel₀ (monic_of_mem he).ne_zero e
  · intro F hf
    obtain ⟨hf',A,ha⟩ := mem_filter.mp hf
    have e := ha.trans (mul_comm _ _)
    exact ⟨A,cofactor hf' he e,e.symm⟩
  · intros; rfl

end Edge
