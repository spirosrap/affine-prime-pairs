import Marked

noncomputable section
namespace Audit
open Twin Polynomial Finset Filter Topology UniqueFactorizationMonoid
open scoped Classical

def bag (n : ℕ) := (range n).biUnion fun i => primes (i+1)

theorem bag_spec {P : R} {n : ℕ} :
    P ∈ bag n ↔ (P.Monic ∧ Irreducible P) ∧ P.natDegree ≤ n := by
  simp only [bag,mem_biUnion,mem_range,mem_primes,mem_M]
  constructor
  · rintro ⟨i,hi,⟨hm,hd⟩,hp⟩
    exact ⟨⟨hm,hp⟩,by omega⟩
  · rintro ⟨⟨hm,hp⟩,hd⟩
    have := hp.natDegree_pos
    exact ⟨P.natDegree-1,by omega,⟨hm,by omega⟩,hp⟩

theorem in_bag {D : R} {n j : ℕ} (hd : D ∈ M j) (hj : j ≤ n) :
    supp D ⊆ bag n := by
  intro P hp
  have hm := monic_of_mem hd
  obtain ⟨m,i,d⟩ := (mem_supp hm).mp hp
  exact bag_spec.mpr ⟨⟨m,i⟩,(natDegree_le_of_dvd d hm.ne_zero).trans
    ((deg_of_mem hd).le.trans hj)⟩

theorem coprime_iff {D E : R} (hd : D.Monic) (he : E.Monic) :
    IsCoprime D E ↔ supp D ∩ supp E = ∅ := by
  constructor
  · intro h
    refine eq_empty_of_forall_notMem fun P hp => ?_
    obtain ⟨d,e⟩ := mem_inter.mp hp
    obtain ⟨_,i,a'⟩ := (mem_supp hd).mp d
    exact i.not_isUnit (h.isUnit_of_dvd' a' ((mem_supp he).mp e).2.2)
  · intro hem
    apply isCoprime_of_dvd _ _ (by simp [hd.ne_zero])
    intro Z hu hz hzd hze
    have hf : (supp Z).Nonempty := by
      rw [supp,nonempty_iff_ne_empty,Ne,Multiset.toFinset_eq_empty,
        normalizedFactors_eq_zero_iff hz]
      exact hu
    obtain ⟨P,hp⟩ := hf
    obtain ⟨i,eq,d⟩ := (mem_normalizedFactors_iff' hz).mp (Multiset.mem_toFinset.mp hp)
    have m : P.Monic := eq ▸ monic_normalize i.ne_zero
    have h : P ∈ supp D ∩ supp E := mem_inter.mpr
      ⟨(mem_supp hd).mpr ⟨m,i,d.trans hzd⟩,(mem_supp he).mpr ⟨m,i,d.trans hze⟩⟩
    simp [hem] at h

def sign (s : Finset R) := (-1:ℝ)^s.card

theorem incl_excl {D E : R} {n : ℕ} (hd : D.Monic) (he : E.Monic)
    (hs : supp D ⊆ bag n) :
    (∑ s ∈ (bag n).powerset, sign s * (face s D * face s E)) =
      if IsCoprime D E then μ D * μ E else 0 := by
  have e : ((bag n).powerset.filter (fun s => s ⊆ supp D ∩ supp E)) =
      (supp D ∩ supp E).powerset := by
    ext s
    simp only [mem_filter,mem_powerset]
    exact ⟨And.right,fun h => ⟨h.trans (inter_subset_left.trans hs),h⟩⟩
  calc
    _ = ∑ s ∈ (bag n).powerset with s ⊆ supp D ∩ supp E, sign s * (μ D * μ E) := by
      rw [sum_filter]
      refine sum_congr rfl fun s _ => ?_
      by_cases x : s ⊆ supp D <;> by_cases y : s ⊆ supp E <;>
        simp [face,subset_inter_iff,x,y]
    _ = _ := by
      rw [e,← sum_mul]
      split
      next h => simp [(coprime_iff hd he).mp h,sign]
      next h =>
        have hne := nonempty_iff_ne_empty.mpr (mt (coprime_iff hd he).mpr h)
        have hz : ∑ s ∈ (supp D ∩ supp E).powerset, sign s = 0 := by
          simpa [mark,sign] using constant_zero hne 1
        rw [hz,zero_mul]

theorem gram {n j : ℕ} (hj : j ≤ n) (k : ℕ) :
    (∑ s ∈ (bag n).powerset, sign s * (a s j * a s k)) = refCoeff j k := by
  unfold a refCoeff
  simp only [div_mul_div_comm]
  simp only [← mul_div_assoc,← sum_div,q_add]
  congr 1
  have e (s : Finset R) : sign s * ((∑ D ∈ M j, face s D) * ∑ E ∈ M k, face s E) =
      ∑ D ∈ M j, ∑ E ∈ M k, sign s * (face s D * face s E) := by
    rw [sum_mul]; simp only [mul_sum]
  simp only [e]
  rw [interchange (bag n).powerset (M j) (M k)
    (fun s D E => sign s * (face s D * face s E))]
  exact sum_congr rfl fun _ hd => sum_congr rfl fun _ he =>
    incl_excl (monic_of_mem hd) (monic_of_mem he) (in_bag hd hj)

def model (n : ℕ) := form (range (n+1)) (fun j => (j:ℝ)-n) refCoeff

theorem model_sum (n : ℕ) :
    model n = ∑ s ∈ (bag n).powerset, sign s * z s n ^ 2 := by
  have e (s : Finset R) : sign s * z s n ^ 2 =
      ∑ j ∈ range (n+1), ∑ k ∈ range (n+1),
        sign s * ((((n:ℝ)-j) * a s j) * (((n:ℝ)-k) * a s k)) := by
    rw [pow_two,z,sum_mul]; simp only [mul_sum]
  simp only [e]
  rw [interchange (bag n).powerset (range (n+1)) (range (n+1))
    (fun s j k => sign s * ((((n:ℝ)-j) * a s j) * (((n:ℝ)-k) * a s k)))]
  unfold model form
  refine sum_congr rfl fun j hj => sum_congr rfl fun k _ => ?_
  have h : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [← gram h k,mul_sum]
  exact sum_congr rfl fun _ _ => by ring
end Audit
