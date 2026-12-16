import Blocks

noncomputable section
namespace Audit
open Twin Polynomial Finset Filter Topology UniqueFactorizationMonoid
open scoped Classical

theorem rad_iff_squarefree {D : R} (hd : D.Monic) :
    rad (supp D) = D ↔ Squarefree D := by
  rw [squarefree_iff_nodup_normalizedFactors hd.ne_zero]
  have er : rad (supp D) = (supp D).val.prod := (prod_val _).symm
  rw [er]
  constructor
  · intro h
    have e : normalizedFactors D = (supp D).val := by
      calc
        _ = normalizedFactors (supp D).val.prod := congrArg normalizedFactors h.symm
        _ = (supp D).val.map normalize := normalizedFactors_prod_eq _ fun P hp =>
          ((mem_supp hd).mp hp).2.1
        _ = (supp D).val.map id := Multiset.map_congr rfl fun P hp =>
          ((mem_supp hd).mp hp).1.normalize_eq_self
        _ = _ := Multiset.map_id _
    rw [e]
    exact (supp D).nodup
  · intro h
    rw [supp, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr h,
      prod_normalizedFactors_eq hd.ne_zero,hd.normalize_eq_self]

theorem mobius {D : R} (hd : D.Monic) :
    μ D = if Squarefree D then (-1:ℝ)^(supp D).card else 0 := by
  simp only [μ,rad_iff_squarefree hd]

theorem proper_power {n : ℕ} {F : R} (hf : F ∈ M n)
    (hc : ¬ Irreducible F) (h : Λ F ≠ 0) :
    ∃ P : R, ∃ e : ℕ, P.Monic ∧ Irreducible P ∧ 2 ≤ e ∧
        F = P^e ∧ n = e * P.natDegree ∧ Λ F = P.natDegree := by
  have h1 : (supp F).card = 1 := by
    by_contra hn
    simp [Λ,hn] at h
  obtain ⟨P,hp⟩ := card_eq_one.mp h1
  obtain ⟨hm,hi,e,he,rfl⟩ := singleton_power (monic_of_mem hf) hp
  refine ⟨P,e,hm,hi,?_,rfl,?_,lambda_power hm hi he⟩
  · by_contra! h'
    have he' : e = 1 := by omega
    simp [he',hi] at hc
  · rw [← deg_of_mem hf,natDegree_pow]

theorem irreducible_one {P : R} (h : P ∈ M 1) : Irreducible P :=
  irreducible_of_degree_eq_one (by simpa using degree_mem h)

theorem N_one : N 1 = 729 := by
  have e : pairs 1 = M 1 := by
    ext P
    rw [pairs,mem_filter]
    exact ⟨And.left, fun h =>
      ⟨h,irreducible_one h,irreducible_one (shift (by decide) h)⟩⟩
  rw [N,e,card_M,pow_one]

theorem N_zero : N 0 = 0 := by
  apply card_eq_zero.mpr
  refine eq_empty_of_forall_notMem fun P h => ?_
  obtain ⟨⟨_,hd⟩,hi,_⟩ := mem_pairs.mp h
  exact hi.natDegree_pos.ne' hd

theorem mu_linear {P : R} (h : P ∈ M 1) : μ P = -1 := by
  simp [μ,supp_prime (monic_of_mem h) (irreducible_one h),rad]

theorem linear_block : B 1 1 1 = 1 := by
  have hb {P : R} (hp : P ∈ M 1) : b 1 P = -1 := by
    have hi := inversion (by decide : 0 < 1) hp 0
    rw [lambda_prime (monic_of_mem hp) (irreducible_one hp),deg_of_mem hp] at hi
    simpa [sum_range_succ] using hi
  have e : B 1 1 1 = (∑ _ ∈ M 1, (1:ℝ)) / q 1 := by
    unfold B block average
    congr 1
    exact sum_congr rfl fun F hf => by simp [hb hf,hb (shift (by decide) hf)]
  rw [e]
  simp [card_real, (q_pos 1).ne']

theorem high_neq_reference : refCoeff 1 1 < B 1 1 1 := by
  rw [linear_block,refCoeff,div_lt_iff₀ (q_pos _), one_mul]
  have eq : q (1+1) = ∑ _ ∈ M 1, ∑ _ ∈ M 1, (1:ℝ) := by
    rw [q_add]; simp [card_real]
  rw [eq]
  apply sum_lt_sum
  · intro D hd
    exact sum_le_sum fun E he => by split <;> simp [mu_linear hd,mu_linear he]
  · have hx : (X:R) ∈ M 1 := mem_M.mpr ⟨monic_X,natDegree_X⟩
    refine ⟨X,hx,sum_lt_sum (fun E he => ?_) ⟨X,hx,?_⟩⟩
    · split <;> simp [mu_linear hx,mu_linear he]
    · have hn : ¬ IsCoprime (X:R) X := by
        intro h
        exact irreducible_X.not_isUnit (isCoprime_self.mp h)
      simp [hn]

theorem high_fiber {j k n : ℕ} {D E r : R} (hd : D ∈ M j) (he : E ∈ M k)
    (hl : n < j+k) (hr : r.degree < (D*E).degree) (a : D ∣ r) (b' : E ∣ r+1) :
    fiber n D E = if r ∈ M n then {r} else ∅ := by
  have all : ∀ F ∈ fiber n D E, F = r := by
    intro F h
    obtain ⟨hf,d,e⟩ := mem_filter.mp h
    have dv := (crt_class (coprime_shift a b') a b').mp (show D ∣ F ∧ E ∣ F+1 from ⟨d,e⟩)
    by_contra hne
    have hle := (degree_le_of_dvd dv (sub_ne_zero.mpr hne)).trans (degree_sub_le F r)
    refine (not_lt_of_ge hle) (max_lt ?_ hr)
    rw [degree_mem hf,degree_mem (mul_mem hd he)]
    exact_mod_cast hl
  split
  next h =>
    ext F
    rw [mem_singleton]
    exact ⟨all F,fun e => e.symm ▸ (show r ∈ fiber n D E from mem_filter.mpr ⟨h,a,b'⟩)⟩
  next h =>
    apply eq_empty_of_forall_notMem
    intro F hf
    exact h (all F hf ▸ (mem_filter.mp hf).1)

theorem high_examples :
    IsCoprime (X:R) (X-1) ∧ fiber 1 X (X-1) = ∅ ∧ fiber 1 X (X+1) = {X} := by
  have hx : (X:R) ∈ M 1 := mem_M.mpr ⟨monic_X,natDegree_X⟩
  have hm : (X-1:R) ∈ M 1 := by
    simpa using (mem_M.mpr ⟨monic_X_sub_C (1:K),natDegree_X_sub_C 1⟩ :
      (X-C (1:K)) ∈ M 1)
  have hp := shift (by decide) hx
  have a : (X:R) ∣ -X := dvd_neg.mpr (dvd_refl _)
  have b' : (X-1:R) ∣ -X+1 := ⟨-1,by ring⟩
  have nm : (-X:R) ∉ M 1 := by
    intro hm'
    have eq := monic_of_mem hm'
    rw [Monic,leadingCoeff_neg,leadingCoeff_X] at eq
    have hh : ((2:ℕ):K) = 0 := by push_cast; linear_combination -eq
    exact (by decide : ¬ 3 ∣ 2) ((CharP.cast_eq_zero_iff K 3 2).mp hh)
  refine ⟨coprime_shift a b',?_,?_⟩
  · rw [high_fiber hx hm (by decide) _ a b',if_neg nm]
    rw [degree_neg,degree_mem hx,degree_mem (mul_mem hx hm)]
    norm_cast
  · rw [high_fiber hx hp (by decide) _ (dvd_refl _) (dvd_refl _),if_pos hx]
    rw [degree_mem hx,degree_mem (mul_mem hx hp)]
    norm_cast
end Audit
