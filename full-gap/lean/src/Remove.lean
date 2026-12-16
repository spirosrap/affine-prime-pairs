import Partner
import DeepComparison

noncomputable section
namespace Interior729
open Twin Finset Filter Topology
open scoped Classical

def depth (n j k : ℕ) := (j+k-n)/4
def far (n j k : ℕ) : Prop := ((n:ℝ)+1)^10 ≤ (4:ℝ)^(depth n j k)
def localMixed (j k h : ℕ) (F : R) :=
  shortWeight j h F * balancedWeight k h (F+1) +
  balancedWeight j h F * shortWeight k h (F+1) +
  balancedWeight j h F * balancedWeight k h (F+1)
def leftOver (n j k : ℕ) :=
  if far n j k then average n (localMixed j k (depth n j k)) else B n j k
def part (n : ℕ) (g : ℕ → ℕ → ℝ) (j k : ℕ) :=
  if n < j+k ∧ 3 ≤ min j k ∧ j < n ∧ k < n then
    ((j:ℝ)-n)*((k:ℝ)-n)*g j k else 0
def rest (n : ℕ) :=
  ∑ j ∈ range (n+1), ∑ k ∈ range (n+1), part n (leftOver n) j k

theorem local_split {n j k h : ℕ} (hj : h < j) (hk : h < k) :
    B n j k = shortCross n j h k h + average n (localMixed j k h) := by
  rw [B,block,shortCross,average,average,average,← add_div,← sum_add_distrib]
  refine congrArg (fun x : ℝ => x / q n) ?_
  refine sum_congr rfl fun F _ => ?_
  rw [b_balanced hj,b_balanced hk,localMixed]
  ring

theorem far_bound {n j k : ℕ} (hn : 0 < n) (hj : j ≤ n) (hk : k ≤ n)
    (h : n < j+k) (hf : far n j k) :
    |shortCross n j (depth n j k) k (depth n j k)| ≤ 1 / ((n:ℝ)+1)^5 := by
  let d := depth n j k
  have cut : 2*d+(n-k+2*d) ≤ j := by unfold d depth; omega
  have le : (d:ℝ) ≤ n := by exact_mod_cast (show d ≤ n by unfold d depth; omega)
  have sub : ((n-k:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n k
  have b : (((n-k:ℕ):ℝ)+1) * ((d:ℝ)+1)^4 ≤ ((n:ℝ)+1)^5 := by
    rw [show ((n:ℝ)+1)^5 = ((n:ℝ)+1)*((n:ℝ)+1)^4 by ring]
    exact mul_le_mul (add_le_add sub le_rfl)
      (pow_le_pow_left₀ (by positivity) (add_le_add le le_rfl) 4) (by positivity) (by positivity)
  refine (uniform_short hn hj hk cut).trans ?_
  refine (div_le_div_of_nonneg_right b (by positivity : (0:ℝ) ≤ 4^d)).trans ?_
  refine (div_le_div_of_nonneg_left (by positivity : (0:ℝ) ≤ ((n:ℝ)+1)^5)
    (by positivity) (show ((n:ℝ)+1)^10 ≤ (4:ℝ)^d from hf)).trans_eq ?_
  field_simp

theorem part_bound {n j k : ℕ} (hn : 0 < n) :
    |part n (B n) j k - part n (leftOver n) j k| ≤ 1 / ((n:ℝ)+1)^3 := by
  have hw (i : ℕ) (hi : i < n) : |(i:ℝ)-n| ≤ (n:ℝ)+1 := by
    have h : (i:ℝ) ≤ n := by exact_mod_cast hi.le
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]
  unfold part
  split
  next high =>
    obtain ⟨h,_,hj,hk⟩ := high
    unfold leftOver
    split
    next hf =>
      have dj : depth n j k < j := by unfold depth; omega
      have dk : depth n j k < k := by unfold depth; omega
      rw [local_split dj dk,mul_add,add_sub_cancel_right,abs_mul,abs_mul]
      refine (mul_le_mul (mul_le_mul (hw _ hj) (hw _ hk) (abs_nonneg _) (by positivity))
        (far_bound hn hj.le hk.le h hf) (abs_nonneg _) (by positivity)).trans_eq ?_
      field_simp
    next => rw [sub_self,abs_zero]; positivity
  next => rw [sub_self,abs_zero]; positivity

theorem removed_abs {n : ℕ} (hn : 0 < n) :
    (∑ j ∈ range (n+1), ∑ k ∈ range (n+1),
      |part n (B n) j k - part n (leftOver n) j k|) ≤ 1 / ((n:ℝ)+1) := by
  calc
    _ ≤ ∑ _j ∈ range (n+1), ∑ _k ∈ range (n+1), 1 / ((n:ℝ)+1)^3 :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => part_bound hn
    _ = _ := by
      simp only [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
      field_simp

theorem bulk_error {n : ℕ} (hn : 0 < n) :
    |Edge.bulk n - rest n| ≤ 1 / ((n:ℝ)+1) := by
  change |(∑ j ∈ range (n+1), ∑ k ∈ range (n+1), part n (B n) j k) - rest n| ≤ _
  simp only [rest,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _).trans (removed_abs hn))

theorem bulk_difference : Tendsto (fun n => Edge.bulk n - rest n) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact bulk_error hn

theorem signed_difference : Tendsto (fun n => allSigned n - rest n) atTop (𝓝 0) := by
  simpa using Compare729.bridge_limit.add bulk_difference

theorem full_iff_rest : Full ↔ Tendsto rest atTop (𝓝 0) := by
  rw [Edge.full_iff_bulk]
  constructor
  · intro h
    simpa using h.sub bulk_difference
  · intro h
    simpa using bulk_difference.add h

end Interior729
