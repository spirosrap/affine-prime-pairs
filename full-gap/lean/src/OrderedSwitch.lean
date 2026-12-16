import FixedHit

noncomputable section
namespace Twin
open Finset Polynomial Filter Topology
open scoped Classical

def orderedPart (i j : ℕ) (H' : R) := pairMu H' (M i) (M j)
def orderedWeight (t i j : ℕ) (F : R) := ∑ H' ∈ M t with H' ∣ F, orderedPart i j H'

theorem degreeHit_fiber (n i k : ℕ) {A : R} (ha : A.Monic) (E : R) :
    (∑ F ∈ fiber n A E, orderedPart i k (F /ₘ A)) / q n = degreeHit n i k A E := by
  unfold orderedPart pairMu degreeHit oneDegree
  rw [interchange,sum_div]
  refine sum_congr rfl fun D _ => ?_
  rw [sum_div,mul_sum]
  refine sum_congr rfl fun G _ => ?_
  rw [← sum_filter,hit_fiber_filter n ha,sum_const,nsmul_eq_mul]
  ring

theorem orderedWeight_hit {n t : ℕ} (ht : t ≤ n) (i k : ℕ) (E : R) :
    (∑ F ∈ M n with E ∣ F+1, orderedWeight t i k F) / q n =
    ∑ A ∈ M (n-t), degreeHit n i k A E := by
  have h : (∑ F ∈ M n with E ∣ F+1, orderedWeight t i k F) =
      ∑ F ∈ M n with E ∣ F+1,
        ∑ A ∈ M (n-t), if A ∣ F then orderedPart i k (F /ₘ A) else 0 := by
    refine sum_congr rfl fun F hf => ?_
    rw [← sum_filter]
    exact complement_switch ht (mem_filter.mp hf).1 (orderedPart i k)
  rw [h,sum_comm,sum_div]
  refine sum_congr rfl fun A ha => ?_
  rw [← sum_filter,filter_filter,← degreeHit_fiber n i k (monic_of_mem ha)]
  have he : ((M n).filter fun F => E ∣ F+1 ∧ A ∣ F) = fiber n A E := by
    ext F
    simp only [fiber,mem_filter]
    exact and_congr_right fun _ => and_comm
  rw [he]

theorem ordered_partner_identity {n s : ℕ} (hn : 0 < n) (hs : s ≤ n)
    (u₀ v : ℕ) (g : R → ℝ) :
    average n (fun F => g F * orderedWeight s u₀ v (F+1)) =
    (∑ B' ∈ M (n-s), ∑ D ∈ M u₀, ∑ G ∈ M v,
        (μ D * μ G) * partnerMean n g (B'*D*G)) := by
  have h (F : R) (hf : F ∈ M n) :
      g F * orderedWeight s u₀ v (F+1) =
      (∑ B' ∈ M (n-s), ∑ D ∈ M u₀, ∑ G ∈ M v,
          if B'*D*G ∣ F+1 then (μ D * μ G)*g F else 0) := by
    rw [orderedWeight,complement_switch hs (shift hn hf),sum_filter,mul_sum]
    refine sum_congr rfl fun B' hb => ?_
    by_cases b' : B' ∣ F+1
    · rw [if_pos b',orderedPart,pairMu,mul_sum]
      refine sum_congr rfl fun D _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun G _ => ?_
      rw [← quotient_hit (monic_of_mem hb),and_iff_right b']
      split <;> ring
    · have e (D G : R) : ¬B'*D*G ∣ F+1 :=
        fun d => b' ((dvd_mul_of_dvd_left (dvd_mul_right _ _) _).trans d)
      simp [e,b']
  rw [average,sum_congr rfl h,sum_comm,sum_div]
  refine sum_congr rfl fun B' _ => ?_
  rw [interchange,sum_div]
  refine sum_congr rfl fun D _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun G _ => ?_
  rw [← sum_filter,← mul_sum,partnerMean,mul_div_assoc]


end Twin
