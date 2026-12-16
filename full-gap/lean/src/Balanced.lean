import SignedDeterminant

noncomputable section
namespace Twin
open Finset Polynomial
open scoped Classical

def pool (t : ℕ) := (range (t+1)).biUnion M

theorem mem_pool {D : R} {t : ℕ} : D ∈ pool t ↔ D.Monic ∧ D.natDegree ≤ t := by
  rw [pool,mem_biUnion]
  constructor
  · rintro ⟨i,hi,hd⟩
    exact ⟨monic_of_mem hd,(deg_of_mem hd).trans_le (Nat.le_of_lt_succ (mem_range.mp hi))⟩
  · rintro ⟨hm,hd⟩
    exact ⟨_,mem_range.mpr (Nat.lt_succ_of_le hd),mem_M.mpr ⟨hm,rfl⟩⟩

theorem pool_sum (t : ℕ) (g : R → ℝ) :
    (∑ D ∈ pool t, g D) = ∑ i ∈ range (t+1), ∑ D ∈ M i, g D := by
  apply sum_biUnion
  intro i _ j _ h
  exact disjoint_left.mpr fun _ a b' => h ((deg_of_mem a).symm.trans (deg_of_mem b'))

theorem pool_mobius {a t : ℕ} (h : a ≤ t) {F : R} (hf : F ∈ M a) :
    (∑ D ∈ pool t, if D ∣ F then μ D else 0) = if F = 1 then 1 else 0 := by
  rw [pool_sum]
  have hh (i : ℕ) : (∑ D ∈ M i, if D ∣ F then μ D else 0) = b i F := by rw [b,sum_filter]
  simp_rw [hh]
  have he : (∑ i ∈ range (a+1), b i F) = ∑ i ∈ range (t+1), b i F := by
    refine sum_subset (range_mono (by omega)) fun i _ hi => ?_
    rw [mem_range] at hi
    refine sum_eq_zero fun D hd => ?_
    obtain ⟨m,d⟩ := mem_filter.mp hd
    have hl := natDegree_le_of_dvd d (monic_of_mem hf).ne_zero
    rw [deg_of_mem hf,deg_of_mem m] at hl
    omega
  rw [← he]
  by_cases e : a = 0
  · subst a
    rw [monics_zero,mem_singleton] at hf
    simp [b,hf,monics_zero,μ,supp,rad,sum_filter]
  · have hF : F ≠ 1 := fun eq => e (by simpa [eq] using (deg_of_mem hf).symm)
    rw [row_zero (Nat.pos_of_ne_zero e) hf,if_neg hF]

def pairMu (F : R) (S₁ S₂ : Finset R) :=
  ∑ D ∈ S₁, ∑ E ∈ S₂, if D*E ∣ F then μ D * μ E else 0

theorem pairMu_symm (F : R) (S₁ S₂ : Finset R) : pairMu F S₁ S₂ = pairMu F S₂ S₁ := by
  rw [pairMu,pairMu,sum_comm]
  exact sum_congr rfl fun E _ => sum_congr rfl fun D _ => by rw [mul_comm D E,mul_comm (μ D)]

theorem mu_row {t : ℕ} {F D : R} (hf : F ∈ M t) (hd : D.Monic) :
    (∑ E ∈ pool t, if D*E ∣ F then μ D * μ E else 0) =
      if D = F then μ D else 0 := by
  by_cases d : D ∣ F
  · obtain ⟨A,ha⟩ := d
    have hA := cofactor hf (mem_M.mpr ⟨hd,rfl⟩) (ha.trans (mul_comm _ _))
    have eq (E : R) : D*E ∣ F ↔ E ∣ A := by rw [ha,mul_dvd_mul_iff_left hd.ne_zero]
    have e : D = F ↔ A = 1 := by
      rw [ha]
      exact ⟨fun h => mul_left_cancel₀ hd.ne_zero (h.symm.trans (mul_one D).symm),
        fun h => by rw [h,mul_one]⟩
    simp only [eq,← mul_ite_zero,← mul_sum,pool_mobius (Nat.sub_le _ _) hA,e]
    split <;> simp
  · have hh (E : R) : ¬D*E ∣ F := fun h => d ((dvd_mul_right _ _).trans h)
    have he : D ≠ F := fun h => d (h ▸ dvd_refl F)
    simp [he,hh]

theorem pairMu_pool {t : ℕ} {F : R} (hf : F ∈ M t) {S₁ : Finset R} (hs : S₁ ⊆ pool t) :
    pairMu F S₁ (pool t) = if F ∈ S₁ then μ F else 0 := by
  unfold pairMu
  refine (sum_congr rfl (g := fun D => if D = F then μ D else 0)
    (fun D hd => mu_row hf (mem_pool.mp (hs hd)).1)).trans ?_
  rw [sum_ite_eq']

def shortPart (u₀ : ℕ) (F : R) := -pairMu F (pool u₀) (pool u₀)
def balancedPart (t u₀ : ℕ) (F : R) :=
  pairMu F (pool t \ pool u₀) (pool t \ pool u₀)

theorem pairMu_partition (F : R) {S₁ T : Finset R} (h : S₁ ⊆ T) (S₂ : Finset R) :
    pairMu F (T \ S₁) S₂ + pairMu F S₁ S₂ = pairMu F T S₂ := sum_sdiff h

theorem balanced_identity {t u₀ : ℕ} (hu : u₀ < t) {F : R} (hf : F ∈ M t) :
    μ F = shortPart u₀ F + balancedPart t u₀ F := by
  have h : pool u₀ ⊆ pool t := fun _ hd =>
    mem_pool.mpr ⟨(mem_pool.mp hd).1,(mem_pool.mp hd).2.trans hu.le⟩
  have hm : F ∈ pool t \ pool u₀ := by
    simp [mem_pool,monic_of_mem hf,deg_of_mem hf,hu.not_ge]
  have a := pairMu_partition F h (pool t \ pool u₀)
  rw [pairMu_symm F (pool t),pairMu_pool hf sdiff_subset,if_pos hm] at a
  have b' := pairMu_partition F h (pool u₀)
  rw [pairMu_symm F _ (pool u₀),pairMu_symm F (pool t),pairMu_pool hf h,
    if_neg (mem_sdiff.mp hm).2] at b'
  unfold shortPart balancedPart
  linarith

end Twin
