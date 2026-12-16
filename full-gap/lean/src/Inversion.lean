import Divisors

noncomputable section
namespace Twin
open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

def mark (s : Finset R) (w : ℕ → ℝ) : ℝ :=
  ∑ t ∈ s.powerset, w (∑ P ∈ t, P.natDegree) * (-1:ℝ)^t.card

theorem mark_eq {n : ℕ} {F : R} (hf : F ∈ M n) (w : ℕ → ℝ) :
    (∑ j ∈ range (n+1), w j * b j F) = mark (supp F) w := by
  rw [weighted_faces hf]
  refine sum_congr rfl fun s h => ?_
  rw [rad, natDegree_prod_of_monic s (fun P => P)
    (fun _ hp => ((mem_supp (monic_of_mem hf)).mp ((mem_powerset.mp h) hp)).1)]

theorem difference {P : R} {s : Finset R} (h : P ∉ s) (w : ℕ → ℝ) :
    mark (insert P s) w = mark s (fun r => w r - w (P.natDegree+r)) := by
  rw [mark, sum_powerset_insert h, ← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  have hp : P ∉ t := fun e => h ((mem_powerset.mp ht) e)
  rw [sum_insert hp, card_insert_of_notMem hp, pow_succ]
  ring

theorem constant_zero {s : Finset R} (h : s.Nonempty) (c : ℝ) :
    mark s (fun _ => c) = 0 := by
  obtain ⟨P,hp⟩ := h
  rw [← insert_erase hp, difference (notMem_erase _ _)]
  simp [mark]

theorem row_zero {n : ℕ} (hn : 0 < n) {F : R} (hf : F ∈ M n) :
    (∑ j ∈ range (n+1), b j F) = 0 := by
  simpa [constant_zero (supp_nonempty hn hf)] using mark_eq hf (fun _ => 1)

def Λ (F : R) : ℝ :=
  if (supp F).card = 1 then ∑ P ∈ supp F, (P.natDegree:ℝ) else 0

theorem inversion {n : ℕ} (hn : 0 < n) {F : R} (hf : F ∈ M n) (c : ℝ) :
    (∑ j ∈ range (n+1), ((j:ℝ) - c) * b j F) = -Λ F := by
  rw [mark_eq hf (fun j => (j:ℝ)-c),Λ]
  obtain ⟨P,hp⟩ := supp_nonempty hn hf
  have h := notMem_erase P (supp F)
  generalize e : supp F = s at *
  rw [← insert_erase hp,difference h]
  have he : (fun r : ℕ => (r:ℝ) - c - (↑(P.natDegree+r) - c)) =
      fun _ => -(P.natDegree:ℝ) := by funext r; push_cast; ring
  rw [he,card_insert_of_notMem h]
  by_cases h0 : s.erase P = ∅
  · simp [h0,mark]
  · have hne := nonempty_iff_ne_empty.mpr h0
    have hh := card_pos.mpr hne
    rw [constant_zero hne, if_neg (by omega)]
    simp

theorem lambda_prime {P : R} (hm : P.Monic) (hi : Irreducible P) :
    Λ P = P.natDegree := by simp [Λ,supp_prime hm hi]

theorem singleton_power {F P : R} (hf : F.Monic) (h : supp F = {P}) :
    P.Monic ∧ Irreducible P ∧ ∃ e : ℕ, 0 < e ∧ F = P^e := by
  obtain ⟨hm,hi,_⟩ := (mem_supp hf).mp (show P ∈ supp F by simp [h])
  have he : normalizedFactors F = Multiset.replicate (normalizedFactors F).card P := by
    apply Multiset.eq_replicate_of_mem
    intro Q hq
    have : Q ∈ supp F := Multiset.mem_toFinset.mpr hq
    simpa [h] using this
  have hp := ((normalizedFactors F).toFinset_eq_singleton_iff P).mp h
  refine ⟨hm,hi,_,Nat.pos_of_ne_zero hp.1,?_⟩
  exact ((prod_normalizedFactors_eq hf.ne_zero).trans hf.normalize_eq_self).symm.trans
    ((congrArg Multiset.prod he).trans (Multiset.prod_replicate _ _))

theorem lambda_power {P : R} (hp : P.Monic) (hi : Irreducible P) {e : ℕ}
    (he : 0 < e) : Λ (P^e) = P.natDegree := by
  have h : supp (P^e) = {P} := by
    rw [supp,normalizedFactors_pow,normalizedFactors_irreducible hi,hp.normalize_eq_self]
    ext x
    simp [he.ne']
  simp [Λ,h]

theorem lambda_bounds {n : ℕ} {F : R} (hf : F ∈ M n) :
    0 ≤ Λ F ∧ Λ F ≤ (n:ℝ) := by
  unfold Λ
  split
  next h =>
    obtain ⟨P,hp⟩ := card_eq_one.mp h
    have d := ((mem_supp (monic_of_mem hf)).mp (show P ∈ supp F by simp [hp])).2.2
    have hl := natDegree_le_of_dvd d (monic_of_mem hf).ne_zero
    rw [deg_of_mem hf] at hl
    rw [hp,sum_singleton]
    exact ⟨by positivity,by exact_mod_cast hl⟩
  next => exact ⟨le_rfl,by positivity⟩

theorem composite_power {n : ℕ} {F : R} (hf : F ∈ M n)
    (hnp : ¬Irreducible F) (h : Λ F ≠ 0) :
    ∃ P : R, ∃ e : ℕ, P ∈ M P.natDegree ∧ P.natDegree ≤ n/2 ∧ e = n / P.natDegree ∧ F = P^e := by
  have hc : (supp F).card = 1 := by
    by_contra hh
    simp [Λ,hh] at h
  obtain ⟨P,hp⟩ := card_eq_one.mp hc
  obtain ⟨m,i,e,he,rfl⟩ := singleton_power (monic_of_mem hf) hp
  have hd := deg_of_mem hf
  rw [natDegree_pow] at hd
  have h2 : 2 ≤ e := by
    by_contra! he'
    have : e = 1 := by omega
    simp [this,i] at hnp
  have h3 := Nat.mul_le_mul_right P.natDegree h2
  have h4 : n / P.natDegree = e := by rw [← hd,Nat.mul_div_cancel _ i.natDegree_pos]
  exact ⟨P,e,mem_M.mpr ⟨m,rfl⟩,by omega,h4.symm,rfl⟩

end Twin
