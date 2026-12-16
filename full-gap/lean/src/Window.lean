import Blocks

noncomputable section
namespace Twin
open Finset Filter Topology
open scoped Classical

def bump (u : ℝ) := if 0 < u then Real.exp (-1/u) else 0
def step (u : ℝ) := bump u / (bump u + bump (1-u))
def window (t : ℝ) := step ((t-0.599) * 1000) * step ((0.864-t) * 1000)
def f (t : ℝ) := (t-0.73) * window t
def frac (n j : ℕ) := (j:ℝ)/n
def middle (n j : ℕ) : Prop := 0.6 ≤ frac n j ∧ frac n j ≤ 0.863
def J (n : ℕ) := (range (n+1)).filter fun j => 0.599 < frac n j ∧ frac n j < 0.864
def ctr (n j : ℕ) := (j:ℝ) - 0.73*n
def w (n j : ℕ) := ctr n j * window (frac n j)
def H (n : ℕ) := moment (range (n+1)) (w n)

theorem step_zero {u : ℝ} (h : u ≤ 0) : step u = 0 := by
  simp [step,bump,not_lt.mpr h]

theorem step_one {u : ℝ} (h : 1 ≤ u) : step u = 1 := by
  have e : bump (1-u) = 0 := by simp [bump,show ¬ 0 < 1-u by linarith]
  have hp : 0 < bump u := by
    rw [bump,if_pos (by linarith)]
    exact Real.exp_pos _
  rw [step,e,add_zero,div_self hp.ne']

theorem step_bounds (u : ℝ) : 0 ≤ step u ∧ step u ≤ 1 := by
  by_cases h : u ≤ 0
  · simp [step_zero h]
  have hp : 0 < bump u := by
    rw [bump,if_pos (by linarith)]
    exact Real.exp_pos _
  have hq : 0 ≤ bump (1-u) := by unfold bump; split <;> positivity
  exact ⟨div_nonneg hp.le (by positivity),(div_le_one (by positivity)).mpr (by linarith)⟩

theorem window_bounds (t : ℝ) : 0 ≤ window t ∧ window t ≤ 1 :=
  ⟨mul_nonneg (step_bounds _).1 (step_bounds _).1,
   mul_le_one₀ (step_bounds _).2 (step_bounds _).1 (step_bounds _).2⟩

theorem w_middle {n j : ℕ} (h : middle n j) : w n j = ctr n j := by
  obtain ⟨a,b'⟩ := h
  rw [w,window,step_one (by linarith),step_one (by linarith),mul_one,mul_one]

theorem w_out {n j : ℕ} (hj : j ∈ range (n+1)) (h : j ∉ J n) : w n j = 0 := by
  rw [J,mem_filter] at h
  unfold w window
  by_cases a : 0.599 < frac n j
  · have : 0.864 ≤ frac n j := le_of_not_gt fun b' => h ⟨hj,a,b'⟩
    rw [step_zero (u := (0.864-frac n j) * 1000) (by linarith),mul_zero,mul_zero]
  · rw [step_zero (by linarith),zero_mul,mul_zero]

theorem w_scale {n : ℕ} (hn : 0 < n) (j : ℕ) : w n j = n * f (frac n j) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  unfold w ctr f frac
  field_simp

theorem J_range {n j : ℕ} (hn : 0 < n) (hj : j ∈ J n) :
    599*n < 1000*j ∧ 1000*j < 864*n := by
  obtain ⟨_,a,b'⟩ := mem_filter.mp hj
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have ha := (lt_div_iff₀ hp).mp a
  have hb := (div_lt_iff₀ hp).mp b'
  exact ⟨by exact_mod_cast (show 599*(n:ℝ) < 1000*j by linarith),
    by exact_mod_cast (show 1000*(j:ℝ) < 864*n by linarith)⟩

theorem J_pair {n j k : ℕ} (hn : 0 < n) (hj : j ∈ J n) (hk : k ∈ J n) :
    0 < j ∧ j < n ∧ 0 < k ∧ k < n ∧ n < j+k ∧
    136*n < 1000*(n-j) ∧ 1000*(n-j) < 401*n ∧ 198*n < 1000*(j+k-n) := by
  have := J_range hn hj
  have := J_range hn hk
  omega

theorem form_restrict (n : ℕ) (T : ℕ → ℕ → ℝ) :
    form (J n) (w n) T = form (range (n+1)) (w n) T := by
  have sub : J n ⊆ range (n+1) := filter_subset _ _
  unfold form
  refine (sum_congr (s₂ := J n) rfl (g := fun j =>
    ∑ k ∈ range (n+1), w n j * w n k * T j k) ?_).trans (sum_subset sub ?_)
  · intro j _
    exact sum_subset sub (fun k hk h => by simp [w_out hk h])
  · intro j hj h
    simp [w_out hj h]

def low (n : ℕ) : ℝ := ∑ j ∈ range (n+1), ∑ k ∈ range (n+1),
  if j+k ≤ n then ctr n j * ctr n k * refCoeff j k else 0

def remTerm (n j k : ℕ) : ℝ := if n < j+k then
  (ctr n j * ctr n k - w n j * w n k) * B n j k else 0
def deleted (n : ℕ) := ∑ j ∈ range (n+1), ∑ k ∈ range (n+1), remTerm n j k
def smooth (n : ℕ) := average n fun F => H n F * H n (F+1)

theorem split_exact {n : ℕ} (hn : 0 < n) : corr n = low n + deleted n + smooth n := by
  have hs : smooth n = form (range (n+1)) (w n) (B n) := by
    unfold B
    rw [form_block]
    simp only [smooth,H,one_mul]
  rw [hs,← centered hn (0.73*n)]
  unfold low deleted form
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
  change ctr n j * ctr n k * B n j k = _
  unfold remTerm
  by_cases h : j+k ≤ n
  · rw [if_pos h,if_neg (not_lt.mpr h),low_exact h]
    by_cases a : j ∈ J n
    · have b' : k ∉ J n := fun e => (not_lt.mpr h) (J_pair hn a e).2.2.2.2.1
      simp [w_out hk b']
    · simp [w_out hj a]
  · rw [if_neg h,if_pos (lt_of_not_ge h)]
    ring

end Twin
