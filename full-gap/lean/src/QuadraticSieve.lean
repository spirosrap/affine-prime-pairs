import Flags

noncomputable section
namespace Twin
open Polynomial Finset
open scoped Classical

def basis (t : Bool) (s : Finset R) (F : R) := ∏ P ∈ s, (prob t P - flag t P F)
def part (t : Bool) (s : Finset R) (P : R) (x : ℝ) := if P ∈ s then prob t P - x else 1
def quad (t : Bool) (s v : Finset R) (P : R) (x : ℝ) := part t s P x * part t v P x
def survives (t : Bool) (s : Finset R) (F : R) := ∀ P ∈ s, ¬ bad t P F

theorem basis_extend {s v : Finset R} (h : s ⊆ v) (t : Bool) (F : R) :
    basis t s F = ∏ P ∈ v, part t s P (flag t P F) := by
  have he : basis t s F = ∏ P ∈ s, part t s P (flag t P F) :=
    prod_congr rfl fun P hP => by simp [part,hP]
  exact he.trans (prod_subset h (fun P _ hP => by simp [part,hP]))

theorem basis_mul (t : Bool) (s v : Finset R) (F : R) :
    basis t s F * basis t v F = ∏ P ∈ s ∪ v, quad t s v P (flag t P F) := by
  rw [basis_extend (subset_union_left (s₂ := v)),basis_extend (subset_union_right (s₁ := s)),
    ← prod_mul_distrib]
  rfl

theorem quad_mean (t : Bool) (s v : Finset R)
    (h : ∀ P ∈ s, Irreducible P) :
    (∏ P ∈ s ∪ v, localMean t (quad t s v) P) ≤ if s = v then bmass t s else 0 := by
  split
  next he =>
    subst v
    rw [union_idempotent]
    have he (P : R) (hP : P ∈ s) :
        localMean t (quad t s s) P = prob t P * (1-prob t P) := by
      simp [localMean,quad,part,hP]
      ring
    refine prod_le_prod (fun P hP => ?_) (fun P hP => ?_)
    · rw [he P hP]
      exact mul_nonneg (prob_pos t P).le (sub_nonneg.mpr (prob_lt t (h P hP)).le)
    · rw [he P hP]
      exact mul_le_of_le_one_right (prob_pos t P).le (sub_le_self _ (prob_pos t P).le)
  next hne =>
    refine le_of_eq ?_
    by_contra hn
    apply hne
    ext P
    constructor
    · intro hp
      by_contra hv
      apply hn
      exact prod_eq_zero (mem_union_left _ hp) (by simp [localMean,quad,part,hp,hv])
    · intro hv
      by_contra hp
      apply hn
      exact prod_eq_zero (mem_union_right _ hv) (by simp [localMean,quad,part,hp,hv])

theorem basis_pair {n a c h : ℕ} {A B' : R} (ha : A ∈ M a) (hb : B' ∈ M c)
    (hc : IsCoprime A B') {S : Finset R} (hs : ∀ P ∈ S, eligible A B' P)
    (hl : a+c+2*h ≤ n) (t : Bool) {s v : Finset R}
    (hs' : s ∈ selections S h) (hv : v ∈ selections S h) :
    (∑ F ∈ fiber n A B', basis t s F * basis t v F) ≤
      q (n-(a+c)) * (if s = v then bmass t s else 0) := by
  have ss := mem_powerset.mp (mem_filter.mp hs').1
  have sv := mem_powerset.mp (mem_filter.mp hv).1
  have hw : wt (s ∪ v) + wt (s ∩ v) = wt s + wt v := sum_union_inter
  have hu : a+c+wt (s ∪ v) ≤ n := by
    have h₁ := (mem_filter.mp hs').2
    have h₂ := (mem_filter.mp hv).2
    omega
  have he : ∀ P ∈ s ∪ v, eligible A B' P := fun P hP => hs P (union_subset ss sv hP)
  simp_rw [basis_mul]
  rw [flags_product ha hb hc he hu]
  exact mul_le_mul_of_nonneg_left (quad_mean t s v (fun P hp => (hs P (ss hp)).2.1))
    (q_pos _).le

theorem sieve_square {n a c h : ℕ} {A B' : R} (ha : A ∈ M a) (hb : B' ∈ M c)
    (hc : IsCoprime A B') {S : Finset R} (hs : ∀ P ∈ S, eligible A B' P)
    (hl : a+c+2*h ≤ n) (t : Bool) :
    (∑ F ∈ fiber n A B', (∑ s ∈ selections S h, basis t s F)^2) ≤
      q (n-(a+c)) * ∑ s ∈ selections S h, bmass t s := by
  simp only [pow_two,sum_mul_sum]
  rw [interchange,mul_sum]
  refine sum_le_sum fun s hs' => ?_
  refine (sum_le_sum fun v hv => basis_pair ha hb hc hs hl t hs' hv).trans ?_
  rw [← mul_sum,sum_ite_eq_of_mem _ _ _ hs']

theorem sieve {n a c h : ℕ} {A B' : R} (ha : A ∈ M a) (hb : B' ∈ M c)
    (hc : IsCoprime A B') {S : Finset R} (hs : ∀ P ∈ S, eligible A B' P)
    (hl : a+c+2*h ≤ n) (t : Bool) :
    (((fiber n A B').filter (survives t S)).card : ℝ) *
      (∑ s ∈ selections S h, bmass t s) ≤ q (n-(a+c)) := by
  let D := selections S h
  let L := ∑ s ∈ D, bmass t s
  have he : ∅ ∈ D := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [wt]⟩
  have hp : 0 < L := sum_pos (fun s _ => bmass_pos t s) ⟨_,he⟩
  have hu : (((fiber n A B').filter (survives t S)).card : ℝ) * L^2 ≤
      ∑ F ∈ fiber n A B', (∑ s ∈ D, basis t s F)^2 := by
    rw [← nsmul_eq_mul,← sum_const,sum_filter]
    refine sum_le_sum fun F _ => ?_
    split
    next hf =>
      have h : L = ∑ s ∈ D, basis t s F := by
        refine sum_congr rfl fun s hD => prod_congr rfl fun P hP => ?_
        have hPS := mem_powerset.mp (mem_filter.mp hD).1 hP
        simp [flag,hf P hPS]
      rw [h]
    next => exact sq_nonneg _
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc,← pow_two]
  exact hu.trans (sieve_square ha hb hc hs hl t)

end Twin
