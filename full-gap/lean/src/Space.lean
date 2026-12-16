import Imports

noncomputable section
namespace Twin
open Polynomial Finset Filter Topology
open scoped Classical

instance primeThree : Fact (Nat.Prime 3) := ⟨by decide⟩
abbrev K := GaloisField 3 6
abbrev R := K[X]
instance finiteK : Fintype K := Fintype.ofFinite _

theorem field_card : Fintype.card K = 729 := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 3 6 (by decide)

theorem characteristic : CharP K 3 := inferInstance

def coeffs (n : ℕ) : {p : R // p.Monic ∧ p.natDegree = n} ≃ (Fin n → K) :=
  (monicEquivDegreeLT n).trans (degreeLTEquiv K n).toEquiv

def M (n : ℕ) : Finset R :=
  univ.map ((coeffs n).symm.toEmbedding.trans (Function.Embedding.subtype _))

theorem mem_M {n : ℕ} {p : R} : p ∈ M n ↔ p.Monic ∧ p.natDegree = n := by
  rw [M, Finset.mem_map]
  constructor
  · rintro ⟨x, _, rfl⟩
    exact ((coeffs n).symm x).property
  · intro hp
    exact ⟨coeffs n ⟨p,hp⟩, mem_univ _, congrArg Subtype.val ((coeffs n).symm_apply_apply _)⟩

theorem card_M (n : ℕ) : (M n).card = 729^n := by
  rw [M, card_map, card_univ, Fintype.card_fun, Fintype.card_fin, field_card]

theorem monic_of_mem {n : ℕ} {p : R} (h : p ∈ M n) : p.Monic := (mem_M.mp h).1
theorem deg_of_mem {n : ℕ} {p : R} (h : p ∈ M n) : p.natDegree = n := (mem_M.mp h).2

theorem shift {n : ℕ} (hn : 0 < n) {p : R} (hp : p ∈ M n) : p+1 ∈ M n := by
  have hl : (1 : R).natDegree < p.natDegree := by simpa [deg_of_mem hp] using hn
  exact mem_M.mpr ⟨(monic_of_mem hp).add_of_left (degree_lt_degree hl),
    (natDegree_add_eq_left_of_natDegree_lt hl).trans (deg_of_mem hp)⟩

def pairs (n : ℕ) := (M n).filter fun p => Irreducible p ∧ Irreducible (p+1)
def N (n : ℕ) : ℕ := (pairs n).card

theorem mem_pairs {n : ℕ} {p : R} : p ∈ pairs n ↔
    (p.Monic ∧ p.natDegree = n) ∧ Irreducible p ∧ Irreducible (p + C (1:K)) := by
  simp only [pairs, mem_filter, mem_M, map_one]

theorem mul_mem {a j : ℕ} {A D : R} (ha : A ∈ M a) (hd : D ∈ M j) :
    A*D ∈ M (a+j) :=
  mem_M.mpr ⟨(monic_of_mem ha).mul (monic_of_mem hd), by
    rw [natDegree_mul (monic_of_mem ha).ne_zero (monic_of_mem hd).ne_zero,
        deg_of_mem ha, deg_of_mem hd]⟩

theorem cofactor {n j : ℕ} {F D A : R} (hf : F ∈ M n) (hd : D ∈ M j)
    (e : F = A*D) : A ∈ M (n-j) := by
  subst F
  have ha := (monic_of_mem hd).of_mul_monic_right (monic_of_mem hf)
  have he := deg_of_mem hf
  rw [natDegree_mul ha.ne_zero (monic_of_mem hd).ne_zero, deg_of_mem hd] at he
  exact mem_M.mpr ⟨ha, by omega⟩

theorem coprime_shift {F D E : R} (hd : D ∣ F) (he : E ∣ F+1) : IsCoprime D E := by
  obtain ⟨a,ha⟩ := hd
  obtain ⟨b,hb⟩ := he
  exact ⟨-a,b,by linear_combination ha - hb⟩

def primes (d : ℕ) : Finset R := (M d).filter Irreducible
theorem mem_primes {p : R} {d : ℕ} : p ∈ primes d ↔ p ∈ M d ∧ Irreducible p :=
  mem_filter

def q (n : ℕ) : ℝ := 729^n
theorem q_pos (n : ℕ) : 0 < q n := by unfold q; positivity
theorem q_add (a b : ℕ) : q (a+b) = q a * q b := pow_add _ _ _
theorem card_real (n : ℕ) : ((M n).card : ℝ) = q n := by simp [card_M,q]

def average (n : ℕ) (g : R → ℝ) : ℝ := (∑ F ∈ M n, g F) / q n
def normalized (n : ℕ) : ℝ := (n:ℝ)^2 * N n / q n

end Twin
