import Blocks

noncomputable section
namespace Audit
open Twin Polynomial Finset Filter Topology
open scoped Classical

abbrev MP := {P : R // P.Monic ∧ Irreducible P}
def loc (P : MP) : ℝ := localFactor P.val.natDegree
def slice (i : ℕ) : Finset MP :=
  (primes (i+1)).subtype (fun P => P.Monic ∧ Irreducible P)
def cut (m : ℕ) := (range m).biUnion slice

theorem mem_slice (P : MP) (i : ℕ) : P ∈ slice i ↔ P.val.natDegree = i+1 := by
  simp [slice, mem_primes, mem_M, P.property.1, P.property.2]

theorem cut_spec (P : MP) (m : ℕ) : P ∈ cut m ↔ P.val.natDegree ≤ m := by
  simp only [cut,mem_biUnion,mem_range,mem_slice]
  have h := P.property.2.natDegree_pos
  constructor
  · rintro ⟨i,hi,he⟩; omega
  · intro hm; exact ⟨P.val.natDegree-1,by omega,by omega⟩

theorem exhausts : Tendsto cut atTop atTop := by
  refine tendsto_atTop.mpr fun s => ?_
  filter_upwards [eventually_ge_atTop (s.sup (fun P => P.val.natDegree))] with m hm
  intro P hp
  exact (cut_spec P m).mpr ((Finset.le_sup (f := fun Q : MP => Q.val.natDegree) hp).trans hm)

theorem disjoint_slices (m : ℕ) : (↑(range m) : Set ℕ).PairwiseDisjoint slice := by
  intro i _ j _ h
  apply disjoint_left.mpr
  intro P hi hj
  exact h (Nat.succ.inj (((mem_slice _ _).mp hi).symm.trans ((mem_slice _ _).mp hj)))

theorem slice_prod (i : ℕ) : (∏ P ∈ slice i, loc P) = layer (i+1) := by
  calc
    _ = ∏ _ ∈ slice i, localFactor (i+1) := prod_congr rfl fun P hp =>
      congrArg localFactor ((mem_slice P i).mp hp)
    _ = _ := prod_subtype_of_mem (fun _ => localFactor (i+1))
      (fun _ h => ⟨monic_of_mem (mem_primes.mp h).1,(mem_primes.mp h).2⟩)

theorem cut_prod (m : ℕ) : (∏ P ∈ cut m, loc P) = partialS m := by
  rw [cut,prod_biUnion (disjoint_slices m)]
  exact prod_congr rfl fun i _ => slice_prod i

theorem q_big {d : ℕ} (hd : 0 < d) : 729 ≤ q d := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  unfold q
  rw [pow_succ]
  exact le_mul_of_one_le_left (by norm_num) (one_le_pow₀ (by norm_num))

theorem bounds (P : MP) : 0 < loc P ∧ loc P ≤ 1 := by
  have h := q_big P.property.2.natDegree_pos
  unfold loc localFactor
  constructor
  · exact sub_pos.mpr ((div_lt_one (by nlinarith)).mpr (by nlinarith))
  · exact sub_le_self _ (by positivity)

theorem euler_all : HasProd loc S := by
  let f : Finset MP → ℝ := fun s => ∏ P ∈ s, loc P
  have hf : Antitone f := by
    intro s t h
    unfold f
    rw [← prod_sdiff h]
    exact mul_le_of_le_one_left (prod_nonneg fun i _ => (bounds i).1.le)
      (prod_le_one (fun i _ => (bounds i).1.le) (fun i _ => (bounds i).2))
  have lo : BddBelow (Set.range f) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s,rfl⟩
    exact prod_nonneg fun i _ => (bounds i).1.le
  have lim := tendsto_atTop_ciInf hf lo
  have e : (⨅ s, f s) = S := tendsto_nhds_unique (lim.comp exhausts)
    (show Tendsto (f ∘ cut) atTop (𝓝 S) by simpa only [Function.comp_def,f,cut_prod] using euler_limit)
  rw [e] at lim
  exact lim

theorem slice_error (i : ℕ) :
    (∑ P ∈ slice i, |loc P - 1|) ≤ 4 / q (i+1) := by
  have h := q_big (Nat.succ_pos i)
  have hd : 0 < q (i+1)-1 := by linarith
  have hq := q_pos (i+1)
  have hc : ((primes (i+1)).card:ℝ) ≤ q (i+1) := by
    rw [← card_real]
    exact_mod_cast card_filter_le (M (i+1)) Irreducible
  calc
    _ = ∑ _ ∈ slice i, 1 / (q (i+1)-1)^2 := by
      refine sum_congr rfl fun P hp => ?_
      rw [abs_of_nonpos (sub_nonpos.mpr (bounds P).2),loc,(mem_slice _ _).mp hp,localFactor]
      ring
    _ = ∑ _ ∈ primes (i+1), 1 / (q (i+1)-1)^2 := sum_subtype_of_mem
      (fun _ => 1 / (q (i+1)-1)^2)
      (fun _ hp => ⟨monic_of_mem (mem_primes.mp hp).1,(mem_primes.mp hp).2⟩)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 1 / (q (i+1)-1)^2)).trans ?_
      field_simp
      nlinarith

theorem cut_error (m : ℕ) :
    (∑ P ∈ cut m, |loc P - 1|) ≤ 4/728 - 4/(728*q m) := by
  rw [cut,sum_biUnion (disjoint_slices m)]
  refine (sum_le_sum (fun i _ => slice_error i)).trans (le_of_eq ?_)
  induction m with
  | zero => norm_num [q]
  | succ m ih =>
    rw [sum_range_succ,ih,q_add,show q 1 = 729 by norm_num [q]]
    have h := q_pos m
    field_simp
    ring

theorem euler_absolute : Summable (fun P : MP => |loc P - 1|) := by
  refine summable_of_sum_le (c := 4/728) (fun P => abs_nonneg _) fun s => ?_
  obtain ⟨m,hm⟩ := (exhausts.eventually (eventually_ge_atTop s)).exists
  exact (sum_le_sum_of_subset_of_nonneg hm (fun _ _ _ => abs_nonneg _)).trans
    ((cut_error m).trans (sub_le_self _ (by have := q_pos m; positivity)))

def targetSet (n : ℕ) : Set R :=
  {F | (F.Monic ∧ F.natDegree = n) ∧ Irreducible F ∧ Irreducible (F + C (1 : K))}

theorem ambient (n : ℕ) : targetSet n = (↑(pairs n) : Set R) := by
  ext F
  exact mem_pairs.symm

theorem ambient_finite (n : ℕ) : (targetSet n).Finite := by
  rw [ambient]; exact (pairs n).finite_toSet

theorem literal_iff : Full ↔
    Tendsto (fun n : ℕ => ((targetSet n).ncard : ℝ) /
      ((∏' P : MP, (1 - 1 / ((729:ℝ)^P.val.natDegree - 1)^2)) * 729^n / (n:ℝ)^2))
      atTop (𝓝 1) := by
  change Full ↔ Tendsto (fun n : ℕ => ((targetSet n).ncard : ℝ) /
    ((∏' P : MP, loc P) * q n / (n:ℝ)^2)) atTop (𝓝 1)
  simp only [ambient, Set.ncard_coe_finset, euler_all.tprod_eq]
  exact full_iff_ratio

end Audit
