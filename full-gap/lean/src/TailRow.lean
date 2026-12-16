import SingleMark

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

def oriented (rev : Bool) (n t s i j d e : ℕ) :=
  if rev then orderedCross n s t d e i j else orderedCross n t s i j d e

def past (rev : Bool) (n t s i j d e : ℕ) :=
  if i+j+(n-s+d+e) ≤ t then 0 else oriented rev n t s i j d e

theorem oriented_row (rev : Bool) (n s d e : ℕ) {t i : ℕ} (hi : i < t) :
    (∑ j ∈ range (t+1), oriented rev n t s i j d e) = 0 := by
  cases rev
  · exact ordered_row n s d e hi
  · exact ordered_column n s d e hi

theorem past_sum (rev : Bool) (n s d e : ℕ) {t i : ℕ} (hi : i < t) :
    (∑ j ∈ range (t+1), past rev n t s i j d e) =
    -(∑ j ∈ range (t+1), if i+j+(n-s+d+e) ≤ t then oriented rev n t s i j d e else 0) := by
  rw [eq_neg_iff_add_eq_zero,← sum_add_distrib]
  refine Eq.trans ?_ (oriented_row rev n s d e hi)
  refine sum_congr rfl fun j _ => ?_
  unfold past
  split <;> simp

theorem past_sum_bound {n t s i : ℕ} (hn : 100 ≤ n) (ht : t ∈ J n) (hs : s ∈ J n)
    (hi : splitAtDegree n t < i) (hit : i < t) (rev : Bool) (d e : ℕ) :
    |∑ j ∈ range (t+1), past rev n t s i j d e| ≤ (n:ℝ) * (3/2^(n/50)) := by
  have hp : 0 < n := by omega
  have h := J_pair hp ht hs
  rw [past_sum rev n s d e hit,abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => 3/(2:ℝ)^(n/50))
    ?_).trans ?_)
  · intro j _
    split
    next hj =>
      have he : oriented rev n t s i j d e = orderedCross n t s i j d e := by
        cases rev
        · rfl
        · exact (ordered_reciprocity hp (by omega : t ≤ n) (by omega : s ≤ n) hj).symm
      rw [he]
      exact single_ordered hn ht hs hi hj
    next => rw [abs_zero]; positivity
  · rw [sum_const,nsmul_eq_mul,card_range]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show t+1 ≤ n by omega)) (by positivity)

theorem past_long_bound {n t s i d e : ℕ} (hn : 100 ≤ n) (ht : t ∈ J n) (hs : s ∈ J n)
    (hi : splitAtDegree n t < i) (rev : Bool)
    (h : i + splitAtDegree n t + (n-s+d+e) ≤ t) :
    |∑ j ∈ longDegrees n t, past rev n t s i j d e| ≤ (n:ℝ) * (3/2^(n/50)) := by
  have h' := J_pair (by omega) ht hs
  have hit : i < t := by omega
  have eq : (∑ j ∈ longDegrees n t, past rev n t s i j d e) =
      ∑ j ∈ range (t+1), past rev n t s i j d e := by
    rw [longDegrees,sum_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases a : splitAtDegree n t < j
    · rw [if_pos a]
    · rw [if_neg a,past,if_pos (by omega)]
  rw [eq]
  exact past_sum_bound hn ht hs hi hit rev d e

end Twin
