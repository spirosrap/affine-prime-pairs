import TailSplit

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

theorem tailPart_bound {n t s : ℕ} (hn : 100 ≤ n) (ht : t ∈ J n) (hs : s ∈ J n)
    {P : Finset (ℕ × ℕ)} (hp : P.card ≤ n*n) (rev : Bool) :
    |tailPart rev n t s P| ≤ (n:ℝ)^4 * (3/2^(n/50)) := by
  have h := J_pair (by omega) ht hs
  have he : (longDegrees n t).card ≤ n := (card_filter_le _ _).trans
    ((card_range _).trans_le (by omega))
  let c := (n:ℝ) * (3/2^(n/50))
  have hc : 0 ≤ c := by unfold c; positivity
  unfold tailPart
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (n:ℝ)*c) ?_).trans ?_)
  · intro r _
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => c) ?_).trans ?_)
    · intro i hi
      obtain ⟨hi',hf⟩ := mem_filter.mp hi
      exact past_long_bound hn ht hs (mem_filter.mp hi').2 rev hf
    · rw [sum_const,nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hc
      exact_mod_cast (card_filter_le _ _).trans he
  · rw [sum_const,nsmul_eq_mul]
    have hpc : (P.card : ℝ) ≤ (n:ℝ)*n := by exact_mod_cast hp
    refine (mul_le_mul_of_nonneg_right hpc (by positivity : 0 ≤ (n:ℝ)*c)).trans_eq ?_
    unfold c
    ring

theorem tailBlock_bound {n t s : ℕ} (hn : 100 ≤ n) (ht : t ∈ J n) (hs : s ∈ J n) :
    |tailBlock n t s| ≤ (n:ℝ)^4 * (9/2^(n/50)) := by
  obtain ⟨ls,ss⟩ := paired_card hn hs
  have st := (paired_card hn ht).2
  unfold tailBlock
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (le_trans (abs_sub _ _) (le_trans (add_le_add (abs_neg _).le le_rfl)
    (add_le_add (tailPart_bound hn hs ht st true) (tailPart_bound hn ht hs ss false))))
    (tailPart_bound hn ht hs ls false)).trans_eq ?_
  ring

theorem farPart_only {n t s i : ℕ} {r : ℕ × ℕ}
    (h : ¬ rowFit n t s r i) (rev : Bool) :
    rowPast rev n t s r i =
      ∑ j ∈ longDegrees n t, oriented rev n t s i j r.1 r.2 := by
  unfold rowFit at h
  refine sum_congr rfl fun j hj => ?_
  have hj' := (mem_filter.mp hj).2
  rw [past,if_neg (by omega)]

end Twin
