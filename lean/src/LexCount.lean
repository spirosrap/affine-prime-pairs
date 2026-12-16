import LexImages


/-! §5.1, including the exact initial count. No evaluation of a 729-point
finset is required of the kernel. -/
namespace Gaps.Deterministic
open Finset
open scoped Classical
noncomputable section

def torsion (K : Type) [Field K] [Fintype K] (n : ℕ) : Finset K :=
  (univ.filter (fun u : Kˣ => u^n = 1)).image Units.val

variable {K : Type} [Field K] [Fintype K]

theorem torsion_mem {n : ℕ} (hn : n ≠ 0) (y : K) : y ∈ torsion K n ↔ y^n = 1 := by
  constructor
  · intro hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    rw [← Units.val_pow_eq_pow_val, (mem_filter.mp hu).2, Units.val_one]
  · intro hy
    have ny : y ≠ 0 := by intro e; simp [e,hn] at hy
    refine mem_image.mpr ⟨Units.mk0 y ny,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,Units.val_one]
    exact hy

theorem torsion_card (hq : Fintype.card K = 729) {n : ℕ} (hn : n ≠ 0) (hd : n ∣ 728) :
    (torsion K n).card = n := by
  have h : n ∣ Fintype.card Kˣ := by rw [Fintype.card_units,hq]; exact hd
  rw [torsion, card_image_of_injective _ Units.val_injective,
    ← sum_card_orderOf_eq_card_pow_eq_one hn]
  calc
    _ = ∑ m ∈ Nat.divisors n, Nat.totient m := by
      refine sum_congr rfl (fun m hm => ?_)
      exact IsCyclic.card_orderOf_eq_totient ((Nat.mem_divisors.mp hm).1.trans h)
    _ = n := Nat.sum_totient _

variable [CharP K 3] {a i : K}

theorem first_image (hq : Fintype.card K = 729) (ha : A a = 1) (hi : i^2 = -1) :
    I a i 0 = insert 0 (torsion K 91) := by
  rw [I_zero hq ha hi]
  ext y
  rw [mem_insert,torsion_mem (by decide : 91 ≠ 0)]
  constructor
  · intro hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    by_cases hx : x = 0
    · left; simp [hx]
    right
    rw [← pow_mul]
    simpa only [hq] using FiniteField.pow_card_sub_one_eq_one x hx
  · rintro (rfl|h)
    · exact mem_image.mpr ⟨0,mem_univ _,by simp⟩
    · refine mem_image.mpr ⟨y^57,mem_univ _,?_⟩
      rw [← pow_mul,show 57*8 = 91*5+1 by decide,pow_succ,pow_mul,h,one_pow,one_mul]

omit [Fintype K] in
theorem in_J_91 {y : K} (hy : y^91 = 1) : J y ↔ y^13 = 1 := by
  have ny : y ≠ 0 := by intro e; simp [e] at hy
  constructor
  · rintro (h|h)
    · have e : y^26 = 1 := by
        apply mul_right_cancel₀ ny
        rw [← pow_succ,one_mul]
        exact h
      rw [show 91 = 26*3+13 by decide,pow_add,pow_mul,e,one_pow,one_mul] at hy
      exact hy
    · have e := congrArg (fun z : K => z^91) h
      change (y^27)^91 = (-y)^91 at e
      rw [← pow_mul, Nat.mul_comm, pow_mul, hy, one_pow, show (-y)^91 = -(y^91) by ring, hy] at e
      exact (two_ne_zero (K := K) (by linear_combination e)).elim
  · intro h
    left
    unfold L
    rw [show 27 = 13*2+1 by decide,pow_succ,pow_mul,h,one_pow,one_mul]

theorem initial_exceptions (hq : Fintype.card K = 729) (ha : A a = 1) (hi : i^2 = -1) :
    exceptions (I a i 0) = torsion K 91 \ torsion K 13 := by
  rw [first_image hq ha hi]
  ext y
  rw [exceptions, mem_filter, mem_insert,mem_sdiff,
    torsion_mem (by decide : 91 ≠ 0),torsion_mem (by decide : 13 ≠ 0)]
  constructor
  · rintro ⟨rfl | h, hn⟩
    · exact (hn (.inl (by simp [L]))).elim
    · exact ⟨h,fun he => hn ((in_J_91 h).mpr he)⟩
  · exact fun ⟨h,hn⟩ => ⟨.inr h,fun he => hn ((in_J_91 h).mp he)⟩

theorem count_initial (hq : Fintype.card K = 729) (ha : A a = 1) (hi : i^2 = -1) :
    (exceptions (I a i 0)).card = 78 := by
  have h : torsion K 13 ⊆ torsion K 91 := by
    intro y hy
    rw [torsion_mem (by decide : 13 ≠ 0)] at hy
    rw [torsion_mem (by decide : 91 ≠ 0), show 91 = 13*7 by decide, pow_mul,hy,one_pow]
  have c := card_sdiff_add_card_eq_card h
  rw [torsion_card hq (by decide : 13 ≠ 0) (by decide),
    torsion_card hq (by decide : 91 ≠ 0) (by decide)] at c
  rw [initial_exceptions hq ha hi]
  omega

/-- Closed result for the executable coordinate algorithm. -/
theorem start_pairs : pairs start = 39 := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  letI : Fintype (GaloisField 3 6) := Fintype.ofFinite _
  have size729 : Fintype.card (GaloisField 3 6) = 729 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 6 (by decide)
  obtain ⟨a,ha⟩ := alpha_exists size729
  obtain ⟨i,hi⟩ := i_exists size729
  change pairs (state 0) = 39
  rw [← m_eq ha hi, m, count_initial size729 ha hi]

end
end Gaps.Deterministic
