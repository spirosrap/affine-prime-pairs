import MixedMarks

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

theorem kept_bound {n t s : ℕ} (hn : 100 ≤ n) (ht : t ∈ J n) (hs : s ∈ J n)
    {x : DegreePairs} (hx : x.1 ∈ longPairs n t ∨ x.2 ∈ longPairs n s) :
    |kept n t s x| ≤ 9/(4:ℝ)^(n/50) := by
  have h := J_pair (by omega) ht hs
  unfold kept
  split
  next he =>
    unfold inside at he
    unfold four
    rcases hx with hx|hx
    · obtain ⟨a,b'⟩ := mem_product.mp hx
      exact interior_ordered hn ht hs (mem_filter.mp a).2 (mem_filter.mp b').2 he
    · obtain ⟨a,b'⟩ := mem_product.mp hx
      rw [ordered_reciprocity (by omega : 0 < n) (by omega : t ≤ n) (by omega : s ≤ n) he]
      exact interior_ordered hn hs ht (mem_filter.mp a).2 (mem_filter.mp b').2 (by omega)
  next => rw [abs_zero]; positivity

theorem paired_card {n t : ℕ} (hn : 100 ≤ n) (ht : t ∈ J n) :
    (longPairs n t).card ≤ n*n ∧ (shortPairs n t).card ≤ n*n := by
  have h := split_cut hn ht
  have hr := J_range (by omega) ht
  have he : (longDegrees n t).card ≤ n := (card_filter_le _ _).trans
    ((card_range _).trans_le (by omega))
  have hk : (range (splitAtDegree n t+1)).card ≤ n := by rw [card_range]; omega
  rw [longPairs,shortPairs,card_product,card_product]
  exact ⟨Nat.mul_le_mul he he,Nat.mul_le_mul hk hk⟩

theorem covered_bound {n t s : ℕ} (hn : 100 ≤ n) (ht : t ∈ J n) (hs : s ∈ J n) :
    |coveredBlock n t s| ≤ (n:ℝ)^4 * (27/(4:ℝ)^(n/50)) := by
  obtain ⟨lt',st⟩ := paired_card hn ht
  obtain ⟨ls,ss⟩ := paired_card hn hs
  have h (P Q : Finset (ℕ × ℕ)) (hp : P.card ≤ n*n) (hq : Q.card ≤ n*n)
      (hl : P = longPairs n t ∨ Q = longPairs n s) :
      |∑ x ∈ P ×ˢ Q, kept n t s x| ≤ (n:ℝ)^4 * (9/(4:ℝ)^(n/50)) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
      (g := fun _ => 9/(4:ℝ)^(n/50)) ?_).trans ?_)
    · intro x hx
      obtain ⟨a,b'⟩ := mem_product.mp hx
      apply kept_bound hn ht hs
      rcases hl with rfl | rfl
      · exact Or.inl a
      · exact Or.inr b'
    · rw [sum_const,nsmul_eq_mul,card_product]
      have hc : P.card * Q.card ≤ n^4 := by
        rw [show n^4 = n*n*(n*n) by ring]
        exact Nat.mul_le_mul hp hq
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  unfold coveredBlock mixSum shortLong longShort marks
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (le_trans (abs_sub _ _) (le_trans (add_le_add (abs_neg _).le le_rfl)
    (add_le_add (h _ _ st ls (Or.inr rfl)) (h _ _ lt' ss (Or.inl rfl)))))
    (h _ _ lt' ls (Or.inl rfl))).trans_eq ?_
  ring

end Twin
