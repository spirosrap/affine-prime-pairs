import Recurrence
noncomputable section
namespace Edge
open Twin Polynomial Finset
open scoped Classical

def label (D r : R) (p : R × R) := D + (walk r p) %ₘ D

theorem label_mem {D : R} (hd : D ∈ M 2) (r : R) (p : R × R) :
    label D r p ∈ M 2 :=
  add_low hd ((degree_modByMonic_lt _ (monic_of_mem hd)).trans_eq (degree_mem hd))

theorem label_dvd {D r t : R} {p q' : R × R} (hd : D ∈ M 2)
    (e : label D r p = label D t q') : D ∣ walk r p - walk t q' := by
  have eq : walk r p %ₘ D = walk t q' %ₘ D := add_left_cancel e
  have h := residue_dvd (monic_of_mem hd) (walk r p)
  rw [eq] at h
  simpa using dvd_sub h (residue_dvd (monic_of_mem hd) (walk t q'))

theorem U_equal {D r t : R} (h : D ∣ r-t) (n : ℕ) : U D r n = U D t n := by
  refine sum_congr rfl fun F _ => ?_
  have e : D ∣ (r*F-1)-(t*F-1) := by
    rw [sub_sub_sub_cancel_right,← sub_mul]
    exact dvd_mul_of_dvd_left h _
  have iff : D ∣ r*F-1 ↔ D ∣ t*F-1 :=
    ⟨fun a => (dvd_sub_right a).mp e,fun a => (dvd_sub_left a).mp e⟩
  rw [iff]

theorem pair_mem {D : R} {p : R × R} (hp : p ∈ pairs D) : p.1 ∈ M 1 ∧ p.2 ∈ M 1 :=
  ⟨(mem_filter.mp (mem_product.mp hp).1).1,(mem_filter.mp (mem_product.mp hp).2).1⟩

theorem pair_unique {D r : R} (hd : D ∈ M 2) (hr : IsCoprime D r)
    {p q' : R × R} (hp : p ∈ pairs D) (hq : q' ∈ pairs D)
    (he : label D r p = label D r q') : p = q' ∨ p = q'.swap := by
  obtain ⟨ha,hb⟩ := pair_mem hp
  obtain ⟨hc,hd'⟩ := pair_mem hq
  have e : p.1*p.2 = q'.1*q'.2 := by
    have h := label_dvd hd he
    unfold walk at h
    rw [← mul_sub] at h
    by_contra hn
    have h1 := mul_mem ha hb
    have h2 := mul_mem hc hd'
    have hle := degree_le_of_dvd (hr.dvd_of_dvd_mul_left h) (sub_ne_zero.mpr hn)
    have hlt := degree_sub_lt ((degree_mem h1).trans (degree_mem h2).symm)
      (monic_of_mem h1).ne_zero ((monic_of_mem h1).trans (monic_of_mem h2).symm)
    exact (not_le_of_gt hlt) ((degree_mem h1).trans (degree_mem hd).symm ▸ hle)
  have h : p.1 ∣ q'.1*q'.2 := e ▸ dvd_mul_right _ _
  rcases (Audit.irreducible_one ha).prime.dvd_or_dvd h with h|h
  · have eq := dvd_same ha hc h
    rw [← eq] at e
    exact Or.inl (Prod.ext eq (mul_left_cancel₀ (monic_of_mem ha).ne_zero e))
  · have eq := dvd_same ha hd' h
    rw [← eq,mul_comm q'.1] at e
    exact Or.inr (Prod.ext eq (mul_left_cancel₀ (monic_of_mem ha).ne_zero e))

theorem label_size {D r : R} (hd : D ∈ M 2) (hr : IsCoprime D r) :
    (pairs D).card ≤ 2 * ((pairs D).image (label D r)).card := by
  apply card_le_mul_card_image_of_maps_to (fun p hp => mem_image_of_mem (label D r) hp)
  intro x hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  have h : ((pairs D).filter (fun a => label D r a = label D r p)) ⊆ {p,p.swap} := by
    intro a ha
    rw [mem_insert,mem_singleton]
    exact pair_unique hd hr (mem_filter.mp ha).1 hp (mem_filter.mp ha).2
  exact (card_le_card h).trans (by simpa using card_insert_le p ({p.swap} : Finset (R × R)))

theorem pairs_le (D : R) : (pairs D).card ≤ 531441 := by
  have h : (lines D).card ≤ 729 := (card_le_card (filter_subset _ _)).trans_eq (by simp [card_M])
  rw [pairs,card_product]
  exact Nat.mul_le_mul h h

theorem alternatives {D r t : R} (hd : D ∈ M 2) (hr : IsCoprime D r)
    (ht : IsCoprime D t) :
    (pairs D).card ≤ 531440 ∨
    ∃ p ∈ pairs D, ∃ u ∈ pairs D, D ∣ walk r p - walk t u := by
  let S := fun x => (pairs D).image (label D x)
  have sub (x : R) : S x ⊆ M 2 := by
    intro a ha
    obtain ⟨p,_,rfl⟩ := mem_image.mp ha
    exact label_mem hd x p
  by_cases h : Disjoint (S r) (S t)
  · left
    have hc := card_le_card (union_subset (sub r) (sub t))
    rw [card_union_of_disjoint h,card_M] at hc
    have h1 : (pairs D).card ≤ 2*(S r).card := label_size hd hr
    have h2 : (pairs D).card ≤ 2*(S t).card := label_size hd ht
    norm_num at hc
    omega
  · right
    obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp h
    obtain ⟨p,hp,e⟩ := mem_image.mp hx
    obtain ⟨u,hu,f⟩ := mem_image.mp hy
    exact ⟨p,hp,u,hu,label_dvd hd (e.trans f.symm)⟩

end Edge
