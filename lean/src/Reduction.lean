import Outer
/-! §5. We only need an upper bound on the number of exceptional values.
They are roots of the geometric sum (X^91-1)/(X^13-1), degree 78. -/
namespace Gaps
open Finset Polynomial
variable {K : Type} [Field K] [CharP K 3]

omit [CharP K 3] in
theorem word_append (r t : List K) (x : K) :
    word (r ++ t) x = word r (word t x) := by
  induction r with
  | nil => rfl
  | cons c r ih => rw [List.cons_append, word, ih, word]

def J (x : K) := L x ∨ x^27 = -x

omit [CharP K 3] in
theorem bar_bar [Fintype K] (hq : Fintype.card K = 729) (x : K) :
    (x^27)^27 = x := by
  rw [← pow_mul, show 27*27 = 729 by decide, ← hq, FiniteField.pow_card]

theorem bar_f {b : K} (hb : L b) (x : K) : (f b x)^27 = f b (x^27) := by
  unfold f
  rw [bar_add, show b^27 = b from hb, ← pow_mul, Nat.mul_comm, pow_mul]

theorem f_L {b x : K} (hb : L b) (hx : J x) : L (f b x) := by
  unfold L
  rw [bar_f hb]
  rcases hx with h | h
  · rw [show x^27 = x from h]
  · rw [h]; simp [f]

theorem word_L {r : List K} (hr : ∀ b ∈ r, L b) {x : K} (hx : L x) :
    L (word r x) := by
  induction r with
  | nil => exact hx
  | cons c t ih =>
    rw [word]
    exact f_L (hr c (by simp)) (.inl (ih (fun b h => hr b (by simp [h]))))

def Stable (s : Finset K) := ∀ x ∈ s, x^27 ∈ s

/-- One choice works on the entire current image, with arbitrary collisions allowed. -/
theorem eliminate [Fintype K] (hq : Fintype.card K = 729) (n : ℕ)
    (s : Finset K) (hs : Stable s) (hc : s.card ≤ 2*n) :
    ∃ r : List K, r.length = n ∧ (∀ b ∈ r, L b) ∧
      ∀ x, x ∈ s ∨ J x → J (word r x) := by
  classical
  have zeroL : L (0 : K) := by simp [L]
  induction n generalizing s with
  | zero =>
    have he : s = ∅ := card_eq_zero.mp (by omega)
    exact ⟨[], rfl, by simp, by simp [he, word]⟩
  | succ n ih =>
    by_cases has : ∃ v ∈ s, ¬ J v
    · obtain ⟨v,hv,hbad⟩ := has
      have ne : v^27 ≠ v := fun h => hbad (.inl h)
      have hbar := hs v hv
      let b := v^2+(v^27)^2
      have hb : L b := by
        unfold b L
        rw [bar_add, ← pow_mul, Nat.mul_comm 2 27, pow_mul,
          ← pow_mul (v^27) 2 27, Nat.mul_comm 2 27, pow_mul (v^27), bar_bar hq, add_comm]
      have pair : f b (v^27) = -f b v := by
        unfold b f
        linear_combination (v^2+(v^27)^2) * (three_zero (K := K))
      let d := (s.erase v).erase (v^27)
      have hd : Stable d := by
        intro x hx
        simp only [d, mem_erase] at hx ⊢
        refine ⟨fun e => hx.2.1 ?_, fun e => hx.1 ?_, hs x hx.2.2⟩
        · exact (bar_bar hq x).symm.trans ((congrArg (fun y : K => y^27) e).trans (bar_bar hq v))
        · exact (bar_bar hq x).symm.trans (congrArg (fun y : K => y^27) e)
      have ht : Stable (d.image (f b)) := by
        intro y hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        exact mem_image.mpr ⟨x^27, hd x hx, (bar_f hb x).symm⟩
      have dc : d.card ≤ 2*n := by
        unfold d
        rw [card_erase_of_mem (mem_erase.mpr ⟨ne,hbar⟩), card_erase_of_mem hv]
        omega
      obtain ⟨r,hr,hl,hj⟩ := ih _ ht (card_image_le.trans dc)
      refine ⟨r ++ [b], by simp [hr], ?_, ?_⟩
      · simp only [List.mem_append, List.mem_singleton]
        rintro x (hx | rfl)
        · exact hl x hx
        · exact hb
      · intro x hx
        rw [word_append, word, word]
        apply hj
        rcases hx with hx | hx
        · by_cases e : x = v
          · subst x; exact .inr (.inr (by rw [bar_f hb, pair]))
          by_cases g : x = v^27
          · subst x; exact .inr (.inr (by rw [bar_f hb, bar_bar hq, pair, neg_neg]))
          exact .inl (mem_image_of_mem _ (by simp [d, g, e, hx]))
        · exact .inr (.inl (f_L hb hx))
    · push_neg at has
      obtain ⟨r,hr,hl,hj⟩ := ih ∅ (by simp [Stable]) (by simp)
      refine ⟨0 :: r, by simp [hr], ?_, ?_⟩
      · simpa using And.intro zeroL hl
      · intro x hx
        exact .inl (f_L zeroL (hj x (.inr (hx.elim (has x) id))))

noncomputable def geom (K : Type) [Field K] : K[X] :=
  X^78 + X^65 + X^52 + X^39 + X^26 + X^13 + 1

omit [CharP K 3] in
theorem initial [Fintype K] (hq : Fintype.card K = 729) :
    ∃ s : Finset K, Stable s ∧ s.card ≤ 78 ∧ ∀ x : K, x^8 ∈ s ∨ J (x^8) := by
  classical
  let s := (univ.image (fun x : K => x^8)).filter (fun y => ¬ J y)
  refine ⟨s, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨ht,hn⟩ := mem_filter.mp hy
    obtain ⟨x,_,e⟩ := mem_image.mp ht
    refine mem_filter.mpr ⟨mem_image.mpr ⟨x^27, mem_univ _, ?_⟩, ?_⟩
    · rw [← e, ← pow_mul, Nat.mul_comm, pow_mul]
    · rintro (h | h)
      · unfold L at h
        rw [bar_bar hq] at h
        exact hn (.inl h.symm)
      · rw [bar_bar hq] at h
        exact hn (.inr (by linear_combination h))
  · have deg : (geom K).natDegree = 78 := by unfold geom; compute_degree!
    have pn : geom K ≠ 0 := fun e => by rw [e, natDegree_zero] at deg; contradiction
    have sub : s ⊆ (geom K).roots.toFinset := by
      intro y hy
      obtain ⟨ht,hn⟩ := mem_filter.mp hy
      obtain ⟨x,_,rfl⟩ := mem_image.mp ht
      have nx : x ≠ 0 := by rintro rfl; exact hn (.inl (by simp [L]))
      have pow91 : (x^8)^91 = 1 := by
        rw [← pow_mul]
        simpa only [hq] using FiniteField.pow_card_sub_one_eq_one x nx
      have no : (x^8)^13 - 1 ≠ 0 := by
        intro h
        apply hn; left; unfold L
        rw [show 27 = 13*2+1 by decide, pow_succ, pow_mul, sub_eq_zero.mp h, one_pow, one_mul]
      rw [Multiset.mem_toFinset, mem_roots pn, IsRoot.def]
      apply (mul_eq_zero.mp (show ((x^8)^13-1)*eval (x^8) (geom K) = 0 from ?_)).resolve_left no
      simp only [geom, eval_add, eval_pow, eval_X, eval_one]
      linear_combination pow91
    exact (card_le_card sub).trans ((Multiset.toFinset_card_le _).trans
      ((card_roots' _).trans deg.le))
  · intro x
    by_cases h : J (x^8)
    · exact .inr h
    exact .inl (mem_filter.mpr ⟨mem_image.mpr ⟨x, mem_univ _, rfl⟩, h⟩)

theorem eq9 [Fintype K] (hq : Fintype.card K = 729) :
    ∃ r : List K, r.length = 43 ∧ (∀ b ∈ r, L b) ∧ ∀ x, L (word r x) := by
  obtain ⟨s,hs,hc,hi⟩ := initial hq
  obtain ⟨r,hr,hl,hj⟩ := eliminate hq 39 s hs hc
  have z : L (0 : K) := by simp [L]
  refine ⟨0 :: (r ++ [0,0,0]), by simp [hr], ?_, ?_⟩
  · simp only [List.mem_cons, List.mem_append, List.not_mem_nil]
    intro b h
    rcases h with rfl | hb | rfl | rfl | rfl | h
    all_goals first | exact z | exact hl b hb | contradiction
  · intro x
    rw [word, word_append, show word [0,0,0] x = x^8 by simp [word, f]; ring]
    exact f_L z (hj _ (hi x))

end Gaps
