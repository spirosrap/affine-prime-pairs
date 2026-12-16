import ArithmeticAudit

noncomputable section
namespace Audit
open Twin Polynomial Finset Filter Topology UniqueFactorizationMonoid
open scoped Classical

def Good (s : Finset R) := ∀ P ∈ s, P.Monic ∧ Irreducible P
def face (s : Finset R) (D : R) : ℝ := if s ⊆ supp D then μ D else 0
def a (s : Finset R) (j : ℕ) := (∑ D ∈ M j, face s D) / q j
def z (s : Finset R) (n : ℕ) :=
  ∑ j ∈ range (n+1), ((n:ℝ)-j) * a s j

theorem zero_space : M 0 = {1} := by
  ext P
  rw [mem_singleton,mem_M]
  constructor
  · rintro ⟨hm,he⟩
    by_contra h
    exact (hm.natDegree_pos.mpr h).ne' he
  · rintro rfl
    exact ⟨monic_one,natDegree_one⟩

theorem empty_a (j : ℕ) : a ∅ j = refCoeff j 0 := by
  have h : μ 1 = 1 := by simp [μ,supp,rad]
  simp [a,refCoeff,zero_space,face,isCoprime_one_right,h]

theorem empty_sum {n : ℕ} (hn : 0 < n) : ∑ j ∈ range (n+1), a ∅ j = 0 := by
  have h0 (F : R) : b 0 F = 1 := by simp [b,zero_space,sum_filter,μ,rad,supp]
  calc
    _ = ∑ j ∈ range (n+1), B n j 0 := by
      refine sum_congr rfl fun j hj => ?_
      rw [empty_a,low_exact (show j+0 ≤ n from Nat.lt_succ_iff.mp (mem_range.mp hj))]
    _ = _ := by
      simp only [B,block,average,h0,one_mul,mul_one,← sum_div]
      rw [sum_comm,sum_eq_zero (fun F hf => row_zero hn hf),zero_div]

theorem z_empty {n : ℕ} (hn : 0 < n) : z ∅ n = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      norm_num [z,sum_range_succ,a,face,zero_space,μ,rad,supp,q]
    have eq : z ∅ (n+1) = z ∅ n + ∑ j ∈ range (n+1), a ∅ j := by
      unfold z
      rw [sum_range_succ,sub_self,zero_mul,add_zero,← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      push_cast
      ring
    rw [eq,empty_sum (by omega),ih (by omega),add_zero]

theorem face_step {P A : R} {s : Finset R} (hp : P.Monic) (hi : Irreducible P)
    (ha : A.Monic) (hs : P ∉ s) :
    face (insert P s) (A*P) = face (insert P s) A - face s A := by
  have e : supp (A*P) = insert P (supp A) := by
    have h : supp (A*P) = supp A ∪ supp P := by
      rw [supp,normalizedFactors_mul ha.ne_zero hp.ne_zero,Multiset.toFinset_add]
      rfl
    rw [h,supp_prime hp hi,union_comm,singleton_union]
  have sub : insert P s ⊆ supp (A*P) ↔ s ⊆ supp A := by
    rw [e]
    exact ⟨fun h x hx => (mem_insert.mp (h (mem_insert_of_mem hx))).resolve_left
      (by rintro rfl; contradiction),insert_subset_insert P⟩
  by_cases hm : P ∈ supp A
  · have hz : μ (A*P) = 0 := by
      rw [mobius (ha.mul hp),if_neg]
      intro hsq
      obtain ⟨C,hC⟩ := ((mem_supp ha).mp hm).2.2
      exact hi.not_isUnit (hsq P ⟨C,by rw [hC]; ring⟩)
    simp only [face,hz,ite_self,insert_subset_iff,hm,true_and,sub_self]
  · have he : μ (A*P) = -μ A := by
      have eq : P * rad (supp A) = A*P ↔ rad (supp A) = A := by
        rw [mul_comm A P,mul_right_inj' hp.ne_zero]
      simp only [μ,e,show rad (insert P (supp A)) = P*rad (supp A) by simp [rad,hm],
        eq,card_insert_of_notMem hm,pow_succ]
      split <;> ring
    simp only [face,sub,he,insert_subset_iff,hm,false_and,if_false]
    split <;> ring

theorem a_step {P : R} {s : Finset R} (hp : P.Monic) (hi : Irreducible P)
    (hs : P ∉ s) (j : ℕ) :
    a (insert P s) (P.natDegree + j) =
      (a (insert P s) j - a s j) / q P.natDegree := by
  have hp' : P ∈ M P.natDegree := mem_M.mpr ⟨hp,rfl⟩
  have step : (∑ D ∈ M (P.natDegree+j), face (insert P s) D) =
      ∑ A ∈ M j, (face (insert P s) A - face s A) := by
    rw [← sum_subset (filter_subset (fun D => P ∣ D) (M (P.natDegree+j))) (by
      intro D hd hn
      apply if_neg
      intro h
      exact hn (mem_filter.mpr ⟨hd,((mem_supp (monic_of_mem hd)).mp
        (h (mem_insert_self _ _))).2.2⟩))]
    symm
    apply sum_bij (fun A _ => A*P)
    · intro A ha
      exact mem_filter.mpr ⟨by rw [add_comm]; exact mul_mem ha hp',dvd_mul_left _ _⟩
    · exact fun _ _ _ _ h => mul_right_cancel₀ hp.ne_zero h
    · intro D hd
      obtain ⟨hd',A,hA⟩ := mem_filter.mp hd
      have e := hA.trans (mul_comm _ _)
      exact ⟨A,by simpa using cofactor hd' hp' e,e.symm⟩
    · exact fun _ ha => (face_step hp hi (monic_of_mem ha) hs).symm
  unfold a
  rw [step,sum_sub_distrib,← sub_div, div_div, q_add]
  ring

theorem a_vanish {P : R} (s : Finset R) {j : ℕ} (hj : j < P.natDegree) :
    a (insert P s) j = 0 := by
  unfold a
  rw [sum_eq_zero,zero_div]
  intro D hd
  apply if_neg
  intro h
  have d := ((mem_supp (monic_of_mem hd)).mp (h (mem_insert_self _ _))).2.2
  exact hj.not_ge ((natDegree_le_of_dvd d (monic_of_mem hd).ne_zero).trans_eq (deg_of_mem hd))

theorem z_step {P : R} {s : Finset R} (hp : P.Monic) (hi : Irreducible P)
    (hs : P ∉ s) (m : ℕ) : z (insert P s) (P.natDegree + m) =
      (z (insert P s) m - z s m) / q P.natDegree := by
  unfold z
  rw [add_assoc, sum_range_add, sum_eq_zero (s := range P.natDegree) (by
    intro j hj; rw [a_vanish s (mem_range.mp hj),mul_zero]), zero_add,
    ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [a_step hp hi hs]
  push_cast
  ring

theorem z_vanish {P : R} (s : Finset R) {n : ℕ} (h : n < P.natDegree) :
    z (insert P s) n = 0 := by
  apply sum_eq_zero
  intro j hj
  rw [a_vanish s (lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hj)) h),mul_zero]
end Audit
