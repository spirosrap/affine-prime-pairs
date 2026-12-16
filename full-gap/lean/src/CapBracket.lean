import CapRegion

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

def bracket (n z j k : ℕ) (h l : R → ℝ) :=
  (∑ D ∈ M j, ∑ E ∈ M k, ∑ p ∈ detSet n j k D E,
    rough z p.1 * rough z p.2 * (h D * rough z D) * (l E * rough z E)) / q n

def negSet (n j k : ℕ) (D E : R) :=
  ((M (n-j)) ×ˢ (M (n-k))).filter fun p => p.2*E-p.1*D = -1

def negBracket (n z j k : ℕ) (h l : R → ℝ) :=
  (∑ D ∈ M j, ∑ E ∈ M k, ∑ p ∈ negSet n j k D E,
    rough z p.1 * rough z p.2 * (h D * rough z D) * (l E * rough z E)) / q n

theorem negative_swap (n z j k : ℕ) (h l : R → ℝ) :
    negBracket n z j k h l = bracket n z k j l h := by
  rw [negBracket,bracket,sum_comm]
  congr 1
  refine sum_congr rfl fun E _ => sum_congr rfl fun D _ => ?_
  apply sum_nbij' Prod.swap Prod.swap
  · rintro ⟨A,B'⟩ ha
    simp only [negSet,mem_filter,mem_product] at ha
    exact det_spec.mpr ⟨⟨ha.1.2,ha.1.1⟩,by linear_combination -ha.2⟩
  · rintro ⟨B',A⟩ hb
    obtain ⟨⟨b',a⟩,e⟩ := det_spec.mp hb
    exact mem_filter.mpr ⟨mem_product.mpr ⟨a,b'⟩,by dsimp; linear_combination -e⟩
  · intro p _
    rfl
  · intro p _
    rfl
  · rintro ⟨A,B'⟩ _
    dsimp
    ring

def rawBlock (n j k : ℕ) := bracket n (roughDegree n) j k μ μ
def lowLeft (n j k : ℕ) := bracket n (roughDegree n) j k (lowQ j (jointCap n j k)) μ
def lowRight (n j k : ℕ) := bracket n (roughDegree n) j k μ (lowQ k (jointCap n j k))
def lowBoth (n j k : ℕ) := bracket n (roughDegree n) j k (lowQ j (jointCap n j k))
  (lowQ k (jointCap n j k))
def triplesBlock (n j k : ℕ) := bracket n (roughDegree n) j k
  (tripleSum j (jointCap n j k)) (tripleSum k (jointCap n j k))

theorem rawBlock_exact (n j k : ℕ) : rawBlock n j k = detBlock n (roughDegree n) j k := rfl

theorem triples_reverse (n j k : ℕ) :
    triplesBlock n k j = negBracket n (roughDegree n) j k
      (tripleSum j (jointCap n j k)) (tripleSum k (jointCap n j k)) := by
  rw [negative_swap,triplesBlock,show jointCap n k j = jointCap n j k by
    rw [jointCap,jointCap,min_comm]]

theorem triples_block_eq {n j k : ℕ} (hn : 100 ≤ n) (hp : (j,k) ∈ region n) :
    triplesBlock n j k =
      rawBlock n j k - lowLeft n j k - lowRight n j k + lowBoth n j k := by
  obtain ⟨a,b',c,d,_⟩ := jointCap_range hn hp
  unfold triplesBlock rawBlock lowLeft lowRight lowBoth bracket
  simp only [← sub_div,← add_div,← sum_sub_distrib,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun D hd => sum_congr rfl fun E he => sum_congr rfl fun p _ => ?_
  rw [strict_cap_identity a.le c hd,strict_cap_identity b'.le d he]
  ring

end Twin
