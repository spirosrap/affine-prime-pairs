import ShortHit

noncomputable section
namespace Twin
open Finset Polynomial Filter Topology
open scoped Classical

theorem quotient_factor {A F : R} (ha : A.Monic) (d : A ∣ F) :
    F = A*(F /ₘ A) := by
  have h := (modByMonic_add_div F ha).symm
  rwa [(modByMonic_eq_zero_iff_dvd ha).mpr d,zero_add] at h

theorem quotient_back {F D : R} (hf : F.Monic) (hd : D.Monic) (d : D ∣ F) :
    F /ₘ (F /ₘ D) = D := by
  have h := (quotient_factor hd d).trans (mul_comm _ _)
  have hm : (F /ₘ D).Monic := hd.of_mul_monic_right (by rwa [← h])
  exact mul_left_cancel₀ hm.ne_zero
    ((quotient_factor hm (show F /ₘ D ∣ F from ⟨D,h⟩)).symm.trans h)

theorem complement_switch {n t : ℕ} (ht : t ≤ n) {F : R} (hf : F ∈ M n)
    (g : R → ℝ) :
    (∑ H' ∈ M t with H' ∣ F, g H') =
      ∑ A ∈ M (n-t) with A ∣ F, g (F /ₘ A) := by
  have h {d : ℕ} {D : R} (hd : D ∈ (M d).filter (fun D => D ∣ F)) :
      F /ₘ D ∈ (M (n-d)).filter (fun A => A ∣ F) := by
    obtain ⟨m,dv⟩ := mem_filter.mp hd
    have e := (quotient_factor (monic_of_mem m) dv).trans (mul_comm _ _)
    exact mem_filter.mpr ⟨cofactor hf m e,⟨D,e⟩⟩
  have e {d : ℕ} {D : R} (hd : D ∈ (M d).filter (fun D => D ∣ F)) :
      F /ₘ (F /ₘ D) = D := quotient_back (monic_of_mem hf)
        (monic_of_mem (mem_filter.mp hd).1) (mem_filter.mp hd).2
  apply sum_nbij' (fun D => F /ₘ D) (fun A => F /ₘ A)
  · exact fun _ hd => h hd
  · intro A ha
    simpa only [Nat.sub_sub_self ht] using h ha
  · exact fun _ hd => e hd
  · exact fun _ ha => e ha
  · exact fun _ hd => congrArg g (e hd).symm

theorem hit_fiber_filter (n : ℕ) {A : R} (ha : A.Monic) (D G E : R) :
    ((fiber n A E).filter fun F => D*G ∣ F /ₘ A) = fiber n (A*D*G) E := by
  ext F
  rw [mem_filter,fiber,fiber,mem_filter,mem_filter,mul_assoc A]
  constructor
  · rintro ⟨⟨m,a,b'⟩,d⟩
    exact ⟨m,(quotient_factor ha a).symm ▸ (mul_dvd_mul (dvd_refl A) d :
      A*(D*G) ∣ A*(F /ₘ A)),b'⟩
  · rintro ⟨m,d,b'⟩
    have a := (dvd_mul_right A _).trans d
    refine ⟨⟨m,a,b'⟩,(mul_dvd_mul_iff_left ha.ne_zero).mp ?_⟩
    rwa [← quotient_factor ha a]

theorem shortHit_fiber (n k : ℕ) {A : R} (ha : A.Monic) (E : R) :
    (∑ F ∈ fiber n A E, shortPart k (F /ₘ A)) / q n = shortHit n k A E := by
  unfold shortPart pairMu shortHit oneHit
  rw [sum_neg_distrib,neg_div,interchange,sum_div,neg_inj]
  refine sum_congr rfl fun D _ => ?_
  rw [sum_div,mul_sum]
  refine sum_congr rfl fun G _ => ?_
  rw [← sum_filter,hit_fiber_filter n ha,sum_const,nsmul_eq_mul]
  ring

def shortWeight (t k : ℕ) (F : R) := ∑ D ∈ M t with D ∣ F, shortPart k D
def balancedWeight (t k : ℕ) (F : R) := ∑ D ∈ M t with D ∣ F, balancedPart t k D

theorem b_balanced {k t : ℕ} (hk : k < t) (F : R) :
    b t F = shortWeight t k F + balancedWeight t k F := by
  rw [b,shortWeight,balancedWeight,← sum_add_distrib]
  exact sum_congr rfl fun _ h => balanced_identity hk (mem_filter.mp h).1

theorem shortWeight_hit {n t : ℕ} (ht : t ≤ n) (k : ℕ) (E : R) :
    (∑ F ∈ M n with E ∣ F+1, shortWeight t k F) / q n =
    ∑ A ∈ M (n-t), shortHit n k A E := by
  have h : (∑ F ∈ M n with E ∣ F+1, shortWeight t k F) =
      ∑ F ∈ M n with E ∣ F+1,
        ∑ A ∈ M (n-t), if A ∣ F then shortPart k (F /ₘ A) else 0 := by
    refine sum_congr rfl fun F hf => ?_
    rw [← sum_filter]
    exact complement_switch ht (mem_filter.mp hf).1 (shortPart k)
  rw [h,sum_comm,sum_div]
  refine sum_congr rfl fun A ha => ?_
  rw [← sum_filter,filter_filter,← shortHit_fiber n k (monic_of_mem ha)]
  have he : ((M n).filter fun F => E ∣ F+1 ∧ A ∣ F) = fiber n A E := by
    ext F
    simp only [fiber,mem_filter]
    exact and_congr_right fun _ => and_comm
  rw [he]

end Twin
