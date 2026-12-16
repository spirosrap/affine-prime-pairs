import Space

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

def localFactor (d : ℕ) : ℝ := 1 - 1 / (q d - 1)^2
def layer (d : ℕ) : ℝ := ∏ _ ∈ primes d, localFactor d
def partialS (m : ℕ) := ∏ i ∈ range m, layer (i+1)
def S : ℝ := ⨅ m, partialS m
def Δ (n : ℕ) : ℝ := normalized n - S
def Full : Prop := Tendsto normalized atTop (𝓝 S)

theorem local_density {d : ℕ} (hd : 0 < d) :
    localFactor d = (1 - 2/q d) / (1 - 1/q d)^2 := by
  have hp := q_pos d
  have h : 1 < q d := one_lt_pow₀ (by norm_num : (1:ℝ) < 729) hd.ne'
  have h' : 0 < 1 - 1/q d := sub_pos.mpr ((div_lt_one hp).mpr h)
  have h'' := sub_pos.mpr h
  unfold localFactor
  field_simp
  ring

theorem layer_bounds (i : ℕ) :
    1 - 4 / q (i+1) ≤ layer (i+1) ∧ layer (i+1) ≤ 1 := by
  let x := q (i+1)
  have hx : 729 ≤ x := by
    change (729:ℝ) ≤ 729^(i+1)
    rw [pow_succ]
    exact le_mul_of_one_le_left (by norm_num) (one_le_pow₀ (by norm_num))
  have h1 : 0 < x := by linarith
  have h2 : 0 < x-1 := by linarith
  have h3 : 1 / (x-1)^2 ≤ (1:ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hc : ((primes (i+1)).card:ℝ) ≤ x := by
    change _ ≤ q (i+1)
    rw [← card_real]
    exact_mod_cast card_filter_le (M (i+1)) Irreducible
  rw [layer, prod_const, localFactor]
  change 1 - 4/x ≤ (1-1/(x-1)^2)^_ ∧ (1-1/(x-1)^2)^_ ≤ (1:ℝ)
  constructor
  · rw [sub_eq_add_neg 1 (1/(x-1)^2)]
    refine le_trans ?_ (one_add_mul_le_pow (by linarith) _)
    have hb : ((primes (i+1)).card:ℝ) * (1/(x-1)^2) ≤ 4/x := by
      refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 1/(x-1)^2)).trans ?_
      field_simp
      nlinarith
    linarith
  · exact pow_le_one₀ (by linarith) (sub_le_self _ (by positivity))

theorem partial_bounds (m : ℕ) :
    1 - 4/728 + 4/(728 * q m) ≤ partialS m ∧ partialS m ≤ 1 := by
  induction m with
  | zero => norm_num [partialS,q]
  | succ m ih =>
    have l := layer_bounds m
    have hq := q_pos m
    have hx : 0 < 4/(728*q m) := by positivity
    have hp : 0 ≤ partialS m := by linarith [ih.1]
    have step : partialS (m+1) = partialS m * layer (m+1) := prod_range_succ _ _
    have eq : 4/(728*q m) - 4/q (m+1) = 4/(728*q (m+1)) := by
      rw [q_add, show q 1 = 729 by norm_num [q]]
      field_simp
      ring
    rw [step]
    constructor
    · have h := mul_le_mul_of_nonneg_left l.1 hp
      have he := mul_le_mul_of_nonneg_right ih.2 (show 0 ≤ 4/q (m+1) from
        div_nonneg (by norm_num) (q_pos _).le)
      linarith [ih.1]
    · exact (mul_le_of_le_one_right hp l.2).trans ih.2

theorem partial_antitone : Antitone partialS := by
  apply antitone_nat_of_succ_le
  intro m
  have hq := q_pos m
  have hp : 0 ≤ partialS m := by
    linarith [(partial_bounds m).1,show 0 < 4/(728*q m) by positivity]
  unfold partialS
  rw [prod_range_succ]
  exact mul_le_of_le_one_right hp (layer_bounds m).2

theorem partial_lower (m : ℕ) : 1 - 4/728 ≤ partialS m :=
  (le_add_of_nonneg_right (div_nonneg (by norm_num) (mul_nonneg (by norm_num)
    (q_pos m).le))).trans (partial_bounds m).1

theorem euler_limit : Tendsto partialS atTop (𝓝 S) :=
  tendsto_atTop_ciInf partial_antitone ⟨1-4/728, by
    rintro _ ⟨m,rfl⟩; exact partial_lower m⟩

theorem S_pos : 0 < S :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1-4/728)
    (ge_of_tendsto euler_limit (Eventually.of_forall partial_lower))

theorem full_iff_delta : Full ↔ Tendsto Δ atTop (𝓝 0) := by
  constructor
  · intro h
    simpa [Δ] using (show Tendsto normalized atTop (𝓝 S) from h).sub
      (tendsto_const_nhds (x := S))
  · intro h
    simpa [Full,Δ] using h.add (tendsto_const_nhds (x := S))

theorem full_iff_ratio : Full ↔
    Tendsto (fun n : ℕ => (N n:ℝ) / (S * q n / (n:ℝ)^2)) atTop (𝓝 1) := by
  have eq : (fun n : ℕ => (N n:ℝ) / (S * q n / (n:ℝ)^2)) =
      fun n => normalized n / S := by
    funext n
    simp only [normalized,div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  rw [eq]
  constructor
  · intro h
    simpa [S_pos.ne'] using (show Tendsto normalized atTop (𝓝 S) from h).div_const S
  · intro h
    simpa [Full, S_pos.ne'] using h.mul_const S
end Twin
