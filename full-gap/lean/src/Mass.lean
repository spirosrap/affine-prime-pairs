import Rough

noncomputable section
namespace Twin
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical

def mass (j : ℕ) : ℝ := (∑ D ∈ M j, μ D) / q j

theorem monics_zero : M 0 = {1} := by
  ext F
  rw [mem_singleton]
  constructor
  · intro h
    exact (monic_of_mem h).eq_one_of_isUnit (isUnit_iff_degree_eq_zero.mpr
      (by simpa using degree_mem h))
  · rintro rfl
    exact mem_M.mpr ⟨monic_one,natDegree_one⟩

theorem mass_zero : mass 0 = 1 := by
  simp [mass,monics_zero,μ,supp,rad,q]

theorem divisor_mean {j n : ℕ} (hj : j ≤ n) :
    average n (b j) = mass j := by
  have ref : refCoeff j 0 = mass j := by
    have co (D : R) : IsCoprime D 1 := ⟨0,1,by simp⟩
    simp [refCoeff,monics_zero,mass,μ,supp,rad,co]
  rw [← ref,← low_exact (n := n) (by simpa using hj : j+0 ≤ n)]
  have h0 : ∀ G, b 0 G = 1 := by
    intro G
    simp [b,monics_zero,μ,supp,rad,sum_filter]
  simp [B,block,h0]

theorem mass_sum {n : ℕ} (hn : 0 < n) : ∑ j ∈ range (n+1), mass j = 0 := by
  calc
    _ = ∑ j ∈ range (n+1), average n (b j) := by
      exact sum_congr rfl fun j hj => (divisor_mean (Nat.le_of_lt_succ (mem_range.mp hj))).symm
    _ = 0 := by
      unfold average
      rw [← sum_div,sum_comm]
      rw [sum_eq_zero (fun F h => row_zero hn h),zero_div]

theorem mass_one : mass 1 = -1 := by
  have h := mass_sum (show 0 < 1 by decide)
  rw [sum_range_succ,sum_range_one,mass_zero] at h
  linarith

theorem mass_higher {j : ℕ} (h : 1 < j) : mass j = 0 := by
  cases j with
  | zero => omega
  | succ j =>
    have e := mass_sum (show 0 < j+1 by omega)
    rwa [sum_range_succ,mass_sum (by omega : 0 < j),zero_add] at e

def allPrimes (n : ℕ) := (range n).biUnion fun i => primes (i+1)
def wt (s : Finset R) : ℕ := ∑ P ∈ s, P.natDegree
def coeff (s : Finset R) : ℝ := (-1:ℝ)^s.card / q (wt s)

theorem mem_all {n : ℕ} {P : R} :
    P ∈ allPrimes n ↔ P.Monic ∧ Irreducible P ∧ P.natDegree ≤ n := by
  rw [allPrimes,mem_biUnion]
  constructor
  · rintro ⟨i,h,hp⟩
    obtain ⟨m,g⟩ := mem_primes.mp hp
    exact ⟨monic_of_mem m,g,(deg_of_mem m).trans_le (mem_range.mp h)⟩
  · rintro ⟨m,g,d⟩
    have := g.natDegree_pos
    exact ⟨P.natDegree-1,mem_range.mpr (by omega),
      mem_primes.mpr ⟨mem_M.mpr ⟨m,by omega⟩,g⟩⟩

theorem ps_disjoint (n : ℕ) :
    (↑(range n) : Set ℕ).PairwiseDisjoint (fun i => primes (i+1)) := by
  intro i _ j _ h
  apply disjoint_left.mpr
  intro P h₁ h₂
  exact h (Nat.succ.inj ((deg_of_mem (mem_primes.mp h₁).1).symm.trans
    (deg_of_mem (mem_primes.mp h₂).1)))

theorem all_rad {n : ℕ} {s : Finset R} (hs : s ⊆ allPrimes n) :
    (rad s).Monic ∧ (rad s).natDegree = wt s ∧ supp (rad s) = s := by
  have h : ∀ P ∈ s, P.Monic := fun _ hp => (mem_all.mp (hs hp)).1
  have hm : (rad s).Monic := monic_prod_of_monic s id h
  have sub : s ⊆ supp (rad s) := by
    intro P hp
    exact (mem_supp hm).mpr ⟨h P hp,(mem_all.mp (hs hp)).2.1,dvd_prod_of_mem id hp⟩
  exact ⟨hm,natDegree_prod_of_monic s id h,supp_rad hm sub⟩

theorem all_supp {n j : ℕ} {D : R} (h : D ∈ M j) (hj : j ≤ n) :
    supp D ⊆ allPrimes n := by
  intro P hp
  obtain ⟨m,i,d⟩ := (mem_supp (monic_of_mem h)).mp hp
  exact mem_all.mpr ⟨m,i,(natDegree_le_of_dvd d (monic_of_mem h).ne_zero).trans
    ((deg_of_mem h).trans_le hj)⟩

theorem coprime_supp {D E : R} (hd : D.Monic) (he : E.Monic) :
    IsCoprime D E ↔ ∀ P ∈ supp D, P ∉ supp E := by
  constructor
  · intro h P hp heP
    obtain ⟨_,i,d⟩ := (mem_supp hd).mp hp
    exact i.not_isUnit (h.isUnit_of_dvd' d ((mem_supp he).mp heP).2.2)
  · intro h
    apply IsRelPrime.isCoprime
    rw [isRelPrime_iff_no_prime_factors hd.ne_zero]
    intro P hD hE i
    have hm := monic_normalize i.ne_zero
    have hi := (normalize_associated P).symm.irreducible i.irreducible
    exact h (normalize P) ((mem_supp hd).mpr ⟨hm,hi,normalize_dvd_iff.mpr hD⟩)
      ((mem_supp he).mpr ⟨hm,hi,normalize_dvd_iff.mpr hE⟩)

theorem face_slice {j n : ℕ} (h : j ≤ n) (v : Finset R → ℝ) :
    (∑ s ∈ (allPrimes n).powerset with wt s = j, coeff s * v s) =
    ∑ D ∈ M j, μ D / q j * v (supp D) := by
  have e (D : R) : μ D / q j * v (supp D) =
      if rad (supp D) = D then (-1:ℝ)^(supp D).card / q j * v (supp D) else 0 := by
    unfold μ
    split <;> simp
  simp_rw [e]
  rw [← sum_filter]
  apply sum_nbij' rad supp
  · intro s hs
    obtain ⟨a,d⟩ := mem_filter.mp hs
    obtain ⟨m,g,u⟩ := all_rad (mem_powerset.mp a)
    exact mem_filter.mpr ⟨mem_M.mpr ⟨m,g.trans d⟩,by rw [u]⟩
  · intro D hd
    obtain ⟨m,d⟩ := mem_filter.mp hd
    have s := all_supp m h
    exact mem_filter.mpr ⟨mem_powerset.mpr s,by
      rw [← (all_rad s).2.1,d,deg_of_mem m]⟩
  · exact fun _ hs => (all_rad (mem_powerset.mp (mem_filter.mp hs).1)).2.2
  · exact fun _ hd => (mem_filter.mp hd).2
  · intro s hs
    obtain ⟨a,d⟩ := mem_filter.mp hs
    rw [coeff,(all_rad (mem_powerset.mp a)).2.2,d]

theorem face_sum (n : ℕ) (v : ℕ → Finset R → ℝ)
    (h : ∀ d > n, ∀ s, v d s = 0) :
    (∑ s ∈ (allPrimes n).powerset, coeff s * v (wt s) s) =
    ∑ j ∈ range (n+1), ∑ D ∈ M j, μ D / q j * v j (supp D) := by
  let U := (allPrimes n).powerset
  calc
    _ = ∑ s ∈ U, ∑ j ∈ range (n+1), if wt s = j then coeff s * v j s else 0 := by
      refine sum_congr rfl fun s _ => ?_
      rw [sum_ite_eq]
      by_cases e : wt s ≤ n
      · rw [if_pos (mem_range.mpr (by omega))]
      · rw [if_neg (by rw [mem_range]; omega),h _ (by omega),mul_zero]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j hj => ?_
      rw [← sum_filter]
      exact face_slice (Nat.le_of_lt_succ (mem_range.mp hj)) (v j)

theorem free_sum {n : ℕ} (hn : 0 < n) (v : ℕ → ℝ) (h : ∀ d > n, v d = 0) :
    (∑ s ∈ (allPrimes n).powerset, coeff s * v (wt s)) = v 0 - v 1 := by
  rw [face_sum n (fun d _ => v d) (fun d hd _ => h d hd)]
  have e (j : ℕ) : (∑ D ∈ M j, μ D / q j * v j) = mass j * v j := by
    rw [← sum_mul,← sum_div,mass]
  simp_rw [e]
  rw [sum_range_succ',mass_zero,one_mul]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hn)]
  · rw [zero_add,mass_one]
    ring
  · intro j _ hj
    rw [mass_higher (by omega : 1 < j+1),zero_mul]
end Twin
