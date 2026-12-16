import LexBasis
import Prefix

/-! Exact interpretation of the finite computation in the field of the paper. -/
namespace Gaps.Deterministic
open Finset
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [CharP K 3] {a i : K}

theorem axes_iff (ha : A a = 1) (hi : i^2 = -1) (v : V) :
    J (decode a i v) ↔ v.1 = 0 ∨ v.2 = 0 := by
  unfold J L
  rw [bar_decode ha hi,decode]
  constructor
  · rintro (h|h)
    · right
      apply readT_inj ha
      rw [readT_zero]
      apply mul_left_cancel₀ (i_ne hi)
      apply mul_left_cancel₀ (two_ne_zero (K := K))
      linear_combination -h
    · left
      apply readT_inj ha
      rw [readT_zero]
      apply mul_left_cancel₀ (two_ne_zero (K := K))
      linear_combination h
  · rintro (e|e)
    · right; simp [e,readT_zero]
    · left; simp [e,readT_zero]

omit [CharP K 3] in
theorem J_iff (hi : i^2 = -1) (x : K) :
    J x ↔ L x ∨ ∃ y, L y ∧ x = i*y := by
  have h : i^27 = -i := by
    rw [show 27 = 2*13+1 by decide, pow_succ, pow_mul, hi]
    ring
  refine or_congr Iff.rfl ⟨fun e => ⟨x/i, ?_, (mul_div_cancel₀ _ (i_ne hi)).symm⟩, ?_⟩
  · unfold L
    rw [div_pow, h, e, neg_div_neg_eq]
  · rintro ⟨y,hy,rfl⟩
    rw [mul_pow,h,show y^27 = y from hy,neg_mul]

def I (a i : K) (j : ℕ) : Finset K := (state j).image (decode a i)
def exceptions (s : Finset K) := s.filter (fun x => ¬ J x)
def m (s : Finset K) := (exceptions s).card / 2
def b (a : K) (j : ℕ) : K := readT a (letter (state j))

theorem mem_I (ha : A a = 1) (hi : i^2 = -1) (j : ℕ) (v : V) :
    decode a i v ∈ I a i j ↔ v ∈ state j := by
  constructor
  · intro h
    obtain ⟨w,hw,e⟩ := mem_image.mp h
    rwa [← decode_inj ha hi e]
  · exact mem_image_of_mem _

theorem image_bad (ha : A a = 1) (hi : i^2 = -1) (j : ℕ) :
    (bad (state j)).image (decode a i) = exceptions (I a i j) := by
  ext x
  constructor
  · intro hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨h,hx,hy⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨(mem_I ha hi j v).mpr h, fun e =>
      ((axes_iff ha hi v).mp e).elim hx hy⟩
  · intro hx
    obtain ⟨hx,hn⟩ := mem_filter.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    rw [axes_iff ha hi] at hn
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨hv,not_or.mp hn⟩,rfl⟩

theorem m_eq (ha : A a = 1) (hi : i^2 = -1) (j : ℕ) : m (I a i j) = pairs (state j) := by
  rw [m, ← image_bad ha hi,card_image_of_injective _ (decode_inj ha hi)]
  rfl

/-- j is zero based. This chooses b_{j+1}, given I_j. -/
theorem choice_rule (ha : A a = 1) (hi : i^2 = -1) (j : ℕ) :
    match pick (state j) with
    | none => (∀ x ∈ I a i j, J x) ∧ b a j = 0
    | some v =>
      decode a i v ∈ I a i j ∧ ¬ J (decode a i v) ∧
      (∀ w : V, decode a i w ∈ I a i j → ¬ J (decode a i w) → key v ≤ key w) ∧
      b a j = -((decode a i v)^2 + ((decode a i v)^27)^2) / 2 := by
  have h := pick_spec (state j)
  cases e : pick (state j) with
  | none =>
    rw [e] at h
    refine ⟨?_,by simp [b,letter,e,readT_zero]⟩
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    rw [axes_iff ha hi]
    by_contra hn
    have g : v ∈ bad (state j) := mem_filter.mpr ⟨hv,not_or.mp hn⟩
    rw [show bad (state j) = ∅ from h] at g
    exact notMem_empty v g
  | some v =>
    rw [e] at h
    obtain ⟨hv,hx,hy⟩ := mem_filter.mp (show v ∈ bad (state j) from h.1)
    refine ⟨(mem_I ha hi j v).mpr hv,fun g => ((axes_iff ha hi v).mp g).elim hx hy,?_,?_⟩
    · intro w hw hn
      rw [axes_iff ha hi] at hn
      exact h.2 w (mem_filter.mpr ⟨(mem_I ha hi j w).mp hw,not_or.mp hn⟩)
    · simp only [b,letter,e]
      exact paper_letter ha hi v

theorem I_zero [Fintype K] (hq : Fintype.card K = 729) (ha : A a = 1) (hi : i^2 = -1) :
    I a i 0 = univ.image (fun x : K => x^8) := by
  unfold I
  rw [show state 0 = start from rfl, start, image_image]
  conv_rhs => rw [← image_univ_of_surjective (basis hq ha hi).2, image_image]
  apply image_congr
  intro v _
  simp only [Function.comp_apply, decode_quad ha hi,readT_zero,f]
  ring

theorem I_succ (ha : A a = 1) (hi : i^2 = -1) (j : ℕ) :
    I a i (j+1) = (I a i j).image (f (b a j)) := by
  unfold I
  rw [show state (j+1) = step (state j) from rfl,step,image_image,image_image]
  exact image_congr (fun v _ => decode_quad ha hi _ v)

/-- The outer-to-inner list after j rounds, before the final square. -/
def inner (a : K) (j : ℕ) := (choices j).reverse.map (readT a) ++ [0,0,0]
def R (a : K) : List K := coords.map (readT a)

theorem inner_succ (a : K) (j : ℕ) : inner a (j+1) = b a j :: inner a j := by
  simp [inner,choices,List.reverse_append,b]

theorem whole_image [Fintype K] (hq : Fintype.card K = 729) (ha : A a = 1) (hi : i^2 = -1)
    (j : ℕ) : I a i j = univ.image (word (inner a j)) := by
  induction j with
  | zero =>
    rw [I_zero hq ha hi]
    apply image_congr
    intro x _
    simp [inner,choices,word,f]
    ring
  | succ j ih =>
    rw [I_succ ha hi,ih,image_image,inner_succ]
    rfl

theorem R_order (a : K) : R a = 0 :: inner a 39 := by
  rw [R,coords_word,List.map_cons,readT_zero,List.map_append]
  simp only [List.map_cons,readT_zero,List.map_nil,inner]

end
end Gaps.Deterministic
