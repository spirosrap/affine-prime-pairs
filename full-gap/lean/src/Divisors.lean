import Space

noncomputable section
namespace Twin
open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

def supp (F : R) : Finset R := (normalizedFactors F).toFinset
def rad (s : Finset R) : R := ∏ P ∈ s, P
def μ (D : R) : ℝ := if rad (supp D) = D then (-1:ℝ)^(supp D).card else 0
def b (j : ℕ) (F : R) : ℝ := ∑ D ∈ M j with D ∣ F, μ D
def Rough (z : ℕ) (F : R) : Prop :=
  ∀ P : R, P.Monic → Irreducible P → P ∣ F → z ≤ P.natDegree
def rough (z : ℕ) (F : R) : ℝ := if Rough z F then 1 else 0

theorem rough_mul (z : ℕ) (A D : R) : rough z (A*D) = rough z A * rough z D := by
  have e : Rough z (A*D) ↔ Rough z A ∧ Rough z D := by
    constructor
    · intro h
      exact ⟨fun P m i d => h P m i (dvd_mul_of_dvd_left d _),
        fun P m i d => h P m i (dvd_mul_of_dvd_right d _)⟩
    · rintro ⟨a,b'⟩ P m i d
      exact (i.prime.dvd_or_dvd d).elim (a P m i) (b' P m i)
  unfold rough
  rw [e]
  split_ifs <;> simp_all

theorem mem_supp {F P : R} (hf : F.Monic) :
    P ∈ supp F ↔ P.Monic ∧ Irreducible P ∧ P ∣ F := by
  rw [supp, Multiset.mem_toFinset, mem_normalizedFactors_iff' hf.ne_zero]
  constructor
  · rintro ⟨i,e,d⟩
    exact ⟨e ▸ monic_normalize i.ne_zero,i,d⟩
  · rintro ⟨m,i,d⟩
    exact ⟨i,m.normalize_eq_self,d⟩

theorem supp_mono {F D : R} (hf : F.Monic) (hd : D.Monic) (h : D ∣ F) :
    supp D ⊆ supp F := by
  intro P hp
  obtain ⟨m,i,d⟩ := (mem_supp hd).mp hp
  exact (mem_supp hf).mpr ⟨m,i,d.trans h⟩

theorem supp_prime {P : R} (hm : P.Monic) (hi : Irreducible P) : supp P = {P} := by
  simp [supp,normalizedFactors_irreducible hi,hm.normalize_eq_self]

theorem supp_nonempty {n : ℕ} (hn : 0 < n) {F : R} (hf : F ∈ M n) :
    (supp F).Nonempty := by
  have hm := monic_of_mem hf
  rw [nonempty_iff_ne_empty,supp,Ne,Multiset.toFinset_eq_empty,
    normalizedFactors_eq_zero_iff hm.ne_zero]
  intro h
  have d := deg_of_mem hf
  rw [hm.eq_one_of_isUnit h,natDegree_one] at d
  omega

theorem rad_dvd {F : R} (hf : F.Monic) {s : Finset R} (hs : s ⊆ supp F) :
    rad s ∣ F := by
  have h := Multiset.toFinset_prod_dvd_prod (normalizedFactors F)
  rw [prod_normalizedFactors_eq hf.ne_zero,hf.normalize_eq_self] at h
  exact (prod_dvd_prod_of_subset s (supp F) id hs).trans h

theorem rad_monic {F : R} (hf : F.Monic) {s : Finset R} (hs : s ⊆ supp F) :
    (rad s).Monic := monic_prod_of_monic s id fun _ h => ((mem_supp hf).mp (hs h)).1

theorem supp_rad {F : R} (hf : F.Monic) {s : Finset R} (hs : s ⊆ supp F) :
    supp (rad s) = s := by
  induction s using Finset.induction_on with
  | empty => simp [rad,supp]
  | @insert P s h ih =>
    have sub : s ⊆ supp F := (subset_insert _ _).trans hs
    obtain ⟨m,i,_⟩ := (mem_supp hf).mp (hs (mem_insert_self _ _))
    rw [show rad (insert P s) = P * rad s by simp [rad,h]]
    have e : supp (P * rad s) = supp P ∪ supp (rad s) := by
      rw [supp, normalizedFactors_mul m.ne_zero (rad_monic hf sub).ne_zero,
        Multiset.toFinset_add]
      rfl
    rw [e,supp_prime m i,ih sub,singleton_union]

theorem b_faces (j : ℕ) {F : R} (hf : F.Monic) :
    b j F = ∑ s ∈ (supp F).powerset with (rad s).natDegree = j, (-1:ℝ)^s.card := by
  unfold b μ
  rw [← sum_filter]
  apply sum_nbij' supp rad
  · intro D h
    obtain ⟨h',e⟩ := mem_filter.mp h
    obtain ⟨m,d⟩ := mem_filter.mp h'
    exact mem_filter.mpr ⟨mem_powerset.mpr (supp_mono hf (monic_of_mem m) d),
      by rw [e,deg_of_mem m]⟩
  · intro s h
    obtain ⟨hs,d⟩ := mem_filter.mp h
    have sub := mem_powerset.mp hs
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_M.mpr ⟨rad_monic hf sub,d⟩,rad_dvd hf sub⟩,
      by rw [supp_rad hf sub]⟩
  · exact fun _ h => (mem_filter.mp h).2
  · exact fun _ h => supp_rad hf (mem_powerset.mp (mem_filter.mp h).1)
  · exact fun _ _ => rfl

theorem weighted_faces {n : ℕ} {F : R} (hf : F ∈ M n) (w : ℕ → ℝ) :
    (∑ j ∈ range (n+1), w j * b j F) =
    ∑ s ∈ (supp F).powerset, w (rad s).natDegree * (-1:ℝ)^s.card := by
  have hm := monic_of_mem hf
  have hb (s : Finset R) (hs : s ∈ (supp F).powerset) :
      (rad s).natDegree ∈ range (n+1) := by
    rw [mem_range, Nat.lt_succ_iff, ← deg_of_mem hf]
    exact natDegree_le_of_dvd (rad_dvd hm (mem_powerset.mp hs)) hm.ne_zero
  rw [← sum_fiberwise_of_maps_to hb (fun s => w (rad s).natDegree * (-1:ℝ)^s.card)]
  refine sum_congr rfl fun j _ => ?_
  rw [b_faces j hm, mul_sum]
  refine sum_congr rfl fun s h => ?_
  rw [(mem_filter.mp h).2]

end Twin
