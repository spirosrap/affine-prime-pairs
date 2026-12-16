import Prefix

noncomputable section
namespace Twin
open Polynomial Finset Filter Topology
open scoped Classical

def copSum (k : ℕ) (E : R) :=
  ∑ j ∈ range (k+1), ∑ D ∈ M j, if IsCoprime D E then μ D / q j else 0

theorem copSum_eq {n k : ℕ} (hk : k ≤ n) {E : R} (he : E.Monic) :
    copSum k E = pre (allPrimes n \ supp E) k := by
  let v : ℕ → Finset R → ℝ := fun j s =>
    if j ≤ k ∧ (∀ P ∈ s, P ∉ supp E) then 1 else 0
  have h := face_sum n v (by intro j hj s; exact if_neg (by omega))
  have hsub : (allPrimes n \ supp E).powerset ⊆ (allPrimes n).powerset :=
    fun _ hs => mem_powerset.mpr ((mem_powerset.mp hs).trans sdiff_subset)
  have hs : range (k+1) ⊆ range (n+1) := range_mono (by omega)
  refine Eq.trans ?_ (h.symm.trans ?_)
  · unfold copSum
    refine Eq.trans ?_ (sum_subset hs (f := fun j =>
      ∑ D ∈ M j, μ D / q j * v j (supp D)) ?_)
    · refine sum_congr rfl fun j hj => sum_congr rfl fun D hd => ?_
      have hj' : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
      simp [v,hj',coprime_supp (monic_of_mem hd) he]
    · intro j _ hj
      rw [mem_range] at hj
      simp [v,show ¬j ≤ k by omega]
  · unfold pre
    symm
    refine Eq.trans ?_ (sum_subset hsub (f := fun s => coeff s * v (wt s) s) ?_)
    · refine sum_congr rfl fun s hs' => ?_
      have hh : ∀ P ∈ s, P ∉ supp E := fun _ hp =>
        (mem_sdiff.mp (mem_powerset.mp hs' hp)).2
      simp only [v,and_iff_left hh]
      split <;> simp
    · intro s hs' hnot
      have hh : ¬∀ P ∈ s, P ∉ supp E := fun h' =>
        hnot (mem_powerset.mpr fun P hp => mem_sdiff.mpr ⟨mem_powerset.mp hs' hp,h' P hp⟩)
      simp [v,hh]

theorem support_count {e : ℕ} {E : R} (he : E ∈ M e) : (supp E).card ≤ e := by
  simpa using supp_budget (z := 1) he
    (fun _ _ i _ => i.natDegree_pos)

theorem copSum_bound {k e : ℕ} {E : R} (he : E ∈ M e) :
    |copSum k E| ≤ (101/100:ℝ)^e / 2^k := by
  let n := k+e+1
  have hk : k ≤ n := by unfold n; omega
  have h := pre_bound (show 0 < n by unfold n; omega) (supp E)
    (all_supp he (by unfold n; omega)) k hk
  rw [copSum_eq hk (monic_of_mem he),le_div_iff₀ (by positivity),mul_comm]
  exact h.trans (pow_le_pow_right₀ (by norm_num) (support_count he))

theorem copSum_exponential {k e l : ℕ} {E : R} (he : E ∈ M e)
    (h : e ≤ 60*(k-l)) (hl : l ≤ k) : |copSum k E| ≤ 1/(2:ℝ)^l := by
  have h1 : (101/100:ℝ)^60 ≤ 2 := by norm_num
  have h2 := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 101/100) h)
  rw [pow_mul] at h2
  refine (copSum_bound he).trans ((div_le_div_of_nonneg_right
    (h2.trans (pow_le_pow_left₀ (by positivity) h1 _)) (by positivity)).trans_eq ?_)
  rw [div_eq_div_iff (by positivity) (by positivity),← pow_add,Nat.sub_add_cancel hl,one_mul]

end Twin
