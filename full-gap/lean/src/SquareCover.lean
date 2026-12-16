import Rectangles

noncomputable section
namespace Twin
open Finset Polynomial Filter Topology
open scoped Classical

def noRepeat (F : R) := ∀ P ∈ supp F, ¬ P*P ∣ F
def cleanPair (F : R) := noRepeat F ∧ noRepeat (F+1)

def sqLayer (n d : ℕ) : Finset R :=
  if d+d ≤ n then ((M d) ×ˢ (M (n-(d+d)))).image (fun t => t.2 * (t.1*t.1))
  else ∅

def sqCover (n z : ℕ) := (range (n-z+1)).biUnion fun i => sqLayer n (n-i)
def sqPair (n z : ℕ) := sqCover n z ∪ (sqCover n z).image (fun F => F-1)

theorem sqLayer_card {n i : ℕ} (hi : i ≤ n) : (sqLayer n (n-i)).card ≤ 729^i := by
  unfold sqLayer
  split
  next he =>
    refine card_image_le.trans_eq ?_
    rw [card_product,card_M,card_M,← pow_add]
    congr 1
    omega
  next => simp

theorem sqCover_card (n z : ℕ) : (sqCover n z).card ≤ 2*729^(n-z) := by
  refine card_biUnion_le.trans ((sum_le_sum (fun i hi => sqLayer_card
    (n := n) (i := i) (by rw [mem_range] at hi; omega))).trans (geom_card _))

theorem sqPair_card (n z : ℕ) : (sqPair n z).card ≤ 4*729^(n-z) := by
  refine (card_union_le _ _).trans ?_
  have ht : ((sqCover n z).image (fun F => F-1)).card ≤ 2*729^(n-z) :=
    card_image_le.trans (sqCover_card n z)
  have := sqCover_card n z
  omega

theorem sqCover_mem {n z : ℕ} {F : R} (hf : F ∈ M n) (hr : Rough z F)
    (h : ¬noRepeat F) : F ∈ sqCover n z := by
  unfold noRepeat at h
  push_neg at h
  obtain ⟨P,hp,d⟩ := h
  obtain ⟨m,i,e⟩ := (mem_supp (monic_of_mem hf)).mp hp
  have hz := hr P m i e
  have hm := mem_M.mpr (show P.Monic ∧ P.natDegree = P.natDegree from ⟨m,rfl⟩)
  have hd := mul_mem hm hm
  have hl := natDegree_le_of_dvd d (monic_of_mem hf).ne_zero
  rw [deg_of_mem hd,deg_of_mem hf] at hl
  obtain ⟨A,ha⟩ := d
  have he := ha.trans (mul_comm _ _)
  refine mem_biUnion.mpr ⟨n-P.natDegree,mem_range.mpr (by omega),?_⟩
  rw [Nat.sub_sub_self (by omega : P.natDegree ≤ n),sqLayer,if_pos hl]
  exact mem_image.mpr ⟨(P,A),mem_product.mpr ⟨hm,cofactor hf hd he⟩,he.symm⟩

theorem sqPair_mem {n z : ℕ} (hn : 0 < n) {F : R} (hf : F ∈ M n)
    (hr : survivor z F) (h : ¬cleanPair F) : F ∈ sqPair n z := by
  by_cases ha : noRepeat F
  · have hb : ¬noRepeat (F+1) := fun e => h ⟨ha,e⟩
    exact mem_union_right _ (mem_image.mpr
      ⟨_,sqCover_mem (shift hn hf) hr.2 hb,add_sub_cancel_right _ _⟩)
  · exact mem_union_left _ (sqCover_mem hf hr.1 ha)

theorem supp_degree {n : ℕ} {F : R} (hf : F ∈ M n) : wt (supp F) ≤ n := by
  have h := natDegree_le_of_dvd (rad_dvd (monic_of_mem hf) (Subset.refl (supp F)))
    (monic_of_mem hf).ne_zero
  rwa [(all_rad (all_supp hf le_rfl)).2.1,deg_of_mem hf] at h

theorem supp_budget {n z : ℕ} {F : R} (hf : F ∈ M n) (hr : Rough z F) :
    (supp F).card * z ≤ n := by
  refine le_trans ?_ (supp_degree hf)
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum fun P hp => by
    obtain ⟨m,i,e⟩ := (mem_supp (monic_of_mem hf)).mp hp
    exact hr P m i e

theorem H_bound {n z K₀ : ℕ} (hz : 0 < z) (hl : n ≤ K₀*z)
    {F : R} (hf : F ∈ M n) (hr : Rough z F) :
    |H n F| ≤ (2:ℝ)^K₀*n := by
  have hc := Nat.le_of_mul_le_mul_right ((supp_budget hf hr).trans hl) hz
  rw [H,moment,weighted_faces hf]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (n:ℝ)) ?_).trans ?_)
  · intro s hs
    have hd := natDegree_le_of_dvd (rad_dvd (monic_of_mem hf) (mem_powerset.mp hs))
      (monic_of_mem hf).ne_zero
    rw [deg_of_mem hf] at hd
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one,w,abs_mul,
      abs_of_nonneg (window_bounds _).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (window_bounds _).2).trans (ctr_le hd)
  · rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
    gcongr
    norm_num

end Twin
