import StrictCap

noncomputable section
namespace Twin
open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

theorem ordered_zero_index (i : ℕ) (F : R) : orderedPart i 0 F = b i F := by
  have hm : μ 1 = 1 := by simp [μ,rad,supp]
  simp [orderedPart,pairMu,monics_zero,hm,b,sum_filter]

theorem X_pow_data {a : ℕ} (ha : 2 ≤ a) :
    (X:R)^a ∈ M a ∧ μ ((X:R)^a) = 0 ∧
    orderedPart 1 0 ((X:R)^a) = -1 ∧ orderedPart 0 1 ((X:R)^a) = -1 := by
  have hm : ((X:R)^a).Monic := monic_X.pow _
  have hi : Irreducible (X:R) := irreducible_X
  have he : supp ((X:R)^a) = {X} := by
    rw [supp,normalizedFactors_pow,normalizedFactors_irreducible hi,monic_X.normalize_eq_self]
    ext x
    simp [show a ≠ 0 by omega]
  have hne : (X:R) ≠ X^a := by
    intro h
    have x := congrArg Polynomial.natDegree h
    rw [natDegree_X,natDegree_X_pow] at x
    omega
  have h1 : orderedPart 1 0 ((X:R)^a) = -1 := by
    rw [ordered_zero_index,b_faces 1 hm,he]
    rw [sum_filter,show ({(X:R)} : Finset R) = insert X ∅ by rfl,
      sum_powerset_insert (by simp)]
    simp [rad]
  exact ⟨mem_M.mpr ⟨hm,natDegree_X_pow a⟩,by simp [μ,he,rad,hne],h1,
    (pairMu_symm _ _ _).trans h1⟩

theorem zero_pair (F : R) : orderedPart 0 0 F = 1 := by
  rw [ordered_zero_index]
  simp [b,sum_filter,monics_zero,μ,rad,supp]

theorem low_boundary {a : ℕ} (ha : 2 ≤ a) :
    lowQ a (a-1) ((X:R)^a) = 1 := by
  have hs : lowMarks a (a-1) = {(0,0),(0,1),(1,0)} := by
    ext ⟨i,j⟩
    simp only [lowMarks,capBox,mem_filter,mem_product,mem_range,mem_insert,mem_singleton,
      Prod.mk.injEq]
    omega
  obtain ⟨_,_,h,g⟩ := X_pow_data ha
  rw [lowQ,hs]
  norm_num [h,g,zero_pair]

theorem strict_counterexample :
    μ ((X:R)^3) = 0 ∧ lowQ 3 2 ((X:R)^3) = 1 ∧
    tripleSum 3 2 ((X:R)^3) = -1 ∧ tripleSum 3 3 ((X:R)^3) = 1 := by
  obtain ⟨hh,hm,_⟩ := X_pow_data (by decide : 2 ≤ 3)
  have q2 := low_boundary (by decide : 2 ≤ 3)
  have q3 : lowQ 3 3 ((X:R)^3) = -1 := by
    have e : lowMarks 3 3 = {(0,0)} := by
      ext ⟨i,j⟩
      simp only [lowMarks,capBox,mem_filter,mem_product,mem_range,mem_singleton,Prod.mk.injEq]
      omega
    rw [lowQ,e,sum_singleton,zero_pair]
  have h := strict_cap_identity (by decide : 2 ≤ 3) (by decide) hh
  have g := strict_cap_identity (by decide : 3 ≤ 3) (by decide) hh
  change lowQ 3 2 _ = _ at q2
  exact ⟨hm,q2,by linarith,by linarith⟩

theorem half_counterexample :
    μ ((X:R)^2) = 0 ∧ lowQ 2 1 ((X:R)^2) = 1 ∧ tripleSum 2 1 ((X:R)^2) = 0 := by
  obtain ⟨hh,hm,_⟩ := X_pow_data (by decide : 2 ≤ 2)
  refine ⟨hm,low_boundary (by decide : 2 ≤ 2),?_⟩
  rw [← strict_triples (by decide : 1 ≤ 2) hh,capJ]
  simp [capHigh,capBox,sum_filter]

end Twin
