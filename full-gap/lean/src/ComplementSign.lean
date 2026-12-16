import SquareRemoval

noncomputable section
namespace Twin
open Finset Polynomial Filter Topology
open scoped Classical

theorem noRepeat_iff {n : ℕ} {F : R} (hf : F ∈ M n) :
    noRepeat F ↔ rad (supp F) = F := by
  have hm := monic_of_mem hf
  have hs := Subset.refl (supp F)
  have hr := rad_monic hm hs
  constructor
  · intro h
    obtain ⟨A,ha⟩ := rad_dvd hm hs
    have he := ha.trans (mul_comm _ _)
    have hA := cofactor hf (mem_M.mpr ⟨hr,rfl⟩) he
    by_cases e : n-(rad (supp F)).natDegree = 0
    · rw [e,monics_zero,mem_singleton] at hA
      simpa [hA] using he.symm
    obtain ⟨P,hp⟩ := supp_nonempty (Nat.pos_of_ne_zero e) hA
    have sub := supp_mono hm (monic_of_mem hA) (show A ∣ F from ⟨_,he⟩)
    have d := ((mem_supp (monic_of_mem hA)).mp hp).2.2
    have d' : P ∣ rad (supp F) := dvd_prod_of_mem id (sub hp)
    exact False.elim (h P (sub hp) (by rw [he]; exact mul_dvd_mul d d'))
  · intro e P hp d
    obtain ⟨m,i,_⟩ := (mem_supp hm).mp hp
    have a : P * rad ((supp F).erase P) = F := by
      rw [rad,mul_prod_erase _ (fun Q : R => Q) hp]
      exact e
    have b : P ∣ rad ((supp F).erase P) := by
      apply (mul_dvd_mul_iff_left m.ne_zero).mp
      rwa [a]
    have sub := erase_subset P (supp F)
    have c := (mem_supp (rad_monic hm sub)).mpr ⟨m,i,b⟩
    rw [supp_rad hm sub] at c
    exact notMem_erase P _ c

theorem repeat_mu {n : ℕ} {F : R} (hf : F ∈ M n) (h : ¬noRepeat F) : μ F = 0 := by
  exact if_neg (mt (noRepeat_iff hf).mpr h)

theorem mark_complement (s : Finset R) (g : ℕ → ℝ) :
    mark s g = (-1:ℝ)^s.card * mark s (fun j => g (wt s - j)) := by
  rw [mark,mark,mul_sum]
  apply sum_nbij' (fun t => s \ t) (fun t => s \ t)
  · exact fun _ _ => mem_powerset.mpr sdiff_subset
  · exact fun _ _ => mem_powerset.mpr sdiff_subset
  · exact fun _ ht => Finset.sdiff_sdiff_eq_self (mem_powerset.mp ht)
  · exact fun _ ht => Finset.sdiff_sdiff_eq_self (mem_powerset.mp ht)
  · intro t ht
    have sub := mem_powerset.mp ht
    have hd : wt (s \ t) + wt t = wt s := sum_sdiff sub
    have hc := card_sdiff_add_card_eq_card sub
    have hg : wt s - wt (s \ t) = wt t := by omega
    have ha : ((-1:ℝ)^(s \ t).card)^2 = 1 := by
      rw [← pow_mul,mul_comm,pow_mul]
      norm_num
    change g (wt t) * _ = _ * (g (wt s - wt (s \ t)) * _)
    rw [hg,← hc,pow_add]
    linear_combination -g (wt t) * (-1:ℝ)^t.card * ha

def shortMark (n : ℕ) (F : R) := moment (range (n+1)) (fun j => w n (n-j)) F

theorem H_complement {n : ℕ} {F : R} (hf : F ∈ M n) (h : noRepeat F) :
    H n F = μ F * shortMark n F := by
  have e := (noRepeat_iff hf).mp h
  have he : wt (supp F) = n :=
    (all_rad (all_supp hf le_rfl)).2.1.symm.trans ((congrArg natDegree e).trans (deg_of_mem hf))
  rw [H,shortMark,moment,moment,mark_eq hf,mark_eq hf,μ,if_pos e,mark_complement,he]

theorem short_window {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) (h : w n (n-j) ≠ 0) :
    136*n < 1000*j ∧ 1000*j < 401*n := by
  have he : n-j ∈ J n := by
    by_contra e
    exact h (w_out (mem_range.mpr (by omega)) e)
  have := J_range hn he
  omega

def paritySum (δ : ℝ) (n : ℕ) := average n fun F =>
  sift (cut δ n) F * (μ F * μ (F+1)) * (shortMark n F * shortMark n (F+1))

theorem parity_identity (δ : ℝ) {n : ℕ} (hn : 0 < n) :
    cleanSum δ n = paritySum δ n := by
  rw [cleanSum,paritySum,average,average]
  congr 1
  refine sum_congr rfl fun F hf => ?_
  have hg := shift hn hf
  by_cases c : cleanPair F
  · rw [clean,if_pos c,raw,H_complement hf c.1,H_complement hg c.2]
    ring
  · rw [clean,if_neg c]
    by_cases e : noRepeat F
    · simp [repeat_mu hg (fun x => c ⟨e,x⟩)]
    · simp [repeat_mu hf e]

theorem parity_limit {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/400) :
    Tendsto (fun n => signedSum δ n - paritySum δ n) atTop (𝓝 0) := by
  refine (clean_limit hd hu).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [parity_identity δ hn]

end Twin
