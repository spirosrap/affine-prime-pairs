import ShortSwitch

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

def partnerMean (n : ℕ) (g : R → ℝ) (E : R) :=
  (∑ F ∈ M n with E ∣ F+1, g F) / q n

theorem short_partner {n t k e l : ℕ} (ht : t ≤ n) {E : R} (he : E ∈ M e)
    (hl : 2*k+e ≤ t) (h : e ≤ 60*(k-l)) (hl' : l ≤ k) :
    |partnerMean n (shortWeight t k) E| ≤ (1/(2:ℝ)^l)^2 / q e := by
  rw [partnerMean,shortWeight_hit ht]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun _ ha =>
    shortHit_bound ha he (by omega : n-t+2*k+e ≤ n) h hl')).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,card_real,q_add]
  have h1 := q_pos (n-t)
  have h2 := q_pos e
  field_simp

theorem quotient_hit {B' : R} (hb : B'.Monic) (D G F : R) :
    (B' ∣ F+1 ∧ D*G ∣ (F+1) /ₘ B') ↔ B'*D*G ∣ F+1 := by
  rw [mul_assoc B']
  constructor
  · rintro ⟨b',d⟩
    rw [quotient_factor hb b']
    exact mul_dvd_mul (dvd_refl _) d
  · intro h
    have a := (dvd_mul_right B' _).trans h
    refine ⟨a,(mul_dvd_mul_iff_left hb.ne_zero).mp ?_⟩
    rwa [← quotient_factor hb a]

theorem short_partner_identity {n s : ℕ} (hn : 0 < n) (hs : s ≤ n)
    (v : ℕ) (g : R → ℝ) :
    average n (fun F => g F * shortWeight s v (F+1)) =
    -(∑ B' ∈ M (n-s), ∑ D ∈ pool v, ∑ G ∈ pool v,
        (μ D * μ G) * partnerMean n g (B'*D*G)) := by
  have h (F : R) (hf : F ∈ M n) :
      g F * shortWeight s v (F+1) =
      -(∑ B' ∈ M (n-s), ∑ D ∈ pool v, ∑ G ∈ pool v,
          if B'*D*G ∣ F+1 then (μ D * μ G)*g F else 0) := by
    rw [shortWeight,complement_switch hs (shift hn hf),sum_filter,mul_sum,← sum_neg_distrib]
    refine sum_congr rfl fun B' hb => ?_
    by_cases b' : B' ∣ F+1
    · rw [if_pos b',shortPart,pairMu,mul_neg,mul_sum]
      congr 1
      refine sum_congr rfl fun D _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun G _ => ?_
      rw [← quotient_hit (monic_of_mem hb),and_iff_right b']
      split <;> ring
    · have e (D G : R) : ¬B'*D*G ∣ F+1 :=
        fun d => b' ((dvd_mul_of_dvd_left (dvd_mul_right _ _) _).trans d)
      simp [e,b']
  rw [average,sum_congr rfl h,sum_neg_distrib,neg_div,neg_inj,sum_comm,sum_div]
  refine sum_congr rfl fun B' _ => ?_
  rw [interchange,sum_div]
  refine sum_congr rfl fun D _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun G _ => ?_
  rw [← sum_filter,← mul_sum,partnerMean,mul_div_assoc]

theorem pool_norm (v : ℕ) : (∑ D ∈ pool v, 1/q D.natDegree) = (v:ℝ)+1 := by
  rw [pool_sum]
  have h (d : ℕ) : (∑ D ∈ M d, 1/q D.natDegree) = 1 := by
    refine (sum_congr rfl (g := fun _ => 1/q d)
      (fun _ hd => by rw [deg_of_mem hd])).trans ?_
    rw [sum_const,nsmul_eq_mul,card_real,mul_one_div,div_self (q_pos _).ne']
  simp only [h]
  simp

def shortCross (n t k s v : ℕ) :=
  average n fun F => shortWeight t k F * shortWeight s v (F+1)

theorem shortCross_bound {n t s k v l : ℕ} (hn : 0 < n) (ht : t ≤ n) (hs : s ≤ n)
    (hr : 2*k+(n-s+2*v) ≤ t) (he : n-s+2*v ≤ 60*(k-l)) (hl : l ≤ k) :
    |shortCross n t k s v| ≤ ((v:ℝ)+1)^2 * (1/(2:ℝ)^l)^2 := by
  let c := (1/(2:ℝ)^l)^2 / q (n-s)
  rw [shortCross,short_partner_identity hn hs,abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ =>
    ((v:ℝ)+1) * (((v:ℝ)+1) * c)) ?_).trans_eq ?_)
  · intro B' hb
    rw [← pool_norm v,sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun D hd => ?_)
    rw [sum_mul,mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun G hg => ?_)
    obtain ⟨md,dd⟩ := mem_pool.mp hd
    obtain ⟨mg,dg⟩ := mem_pool.mp hg
    have hd' : D ∈ M D.natDegree := mem_M.mpr ⟨md,rfl⟩
    have hg' : G ∈ M G.natDegree := mem_M.mpr ⟨mg,rfl⟩
    rw [abs_mul,abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _)
      (mul_le_one₀ (mu_abs _) (abs_nonneg _) (mu_abs _))).trans ?_
    refine (short_partner ht (mul_mem (mul_mem hb hd') hg') (by omega)
      (by omega) hl).trans_eq ?_
    rw [q_add,q_add]
    unfold c
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · rw [sum_const,nsmul_eq_mul,card_real]
    unfold c
    have h := q_pos (n-s)
    field_simp

end Twin
