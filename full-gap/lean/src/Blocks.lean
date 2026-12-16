import CRT
import Powers

noncomputable section
namespace Twin
open Finset Polynomial
open scoped Classical

def block (n j k : ℕ) (g : R → ℝ) :=
  average n fun F => g F * (b j F * b k (F+1))

def B (n j k : ℕ) : ℝ := block n j k (fun _ => 1)
def sift (z : ℕ) (F : R) := rough z F * rough z (F+1)
def Bz (n z j k : ℕ) : ℝ := block n j k (sift z)
def refCoeff (j k : ℕ) : ℝ :=
  (∑ D ∈ M j, ∑ E ∈ M k, if IsCoprime D E then μ D * μ E else 0) / q (j+k)

theorem interchange {α β γ : Type} (s : Finset α) (t : Finset β) (u : Finset γ)
    (g : α → β → γ → ℝ) :
    (∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, g a b c) =
     ∑ b ∈ t, ∑ c ∈ u, ∑ a ∈ s, g a b c := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem block_fibers (n j k : ℕ) (g : R → ℝ) :
    block n j k g =
      (∑ D ∈ M j, ∑ E ∈ M k, ∑ F ∈ fiber n D E, g F * (μ D * μ E)) / q n := by
  unfold block average fiber
  simp only [sum_filter]
  rw [← interchange (M n) (M j) (M k)
    (fun F D E => if D ∣ F ∧ E ∣ F+1 then g F * (μ D * μ E) else 0)]
  congr 1
  refine sum_congr rfl fun F _ => ?_
  simp only [b, sum_filter]
  rw [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun D _ => sum_congr rfl fun E _ => ?_
  by_cases d : D ∣ F <;> by_cases e : E ∣ F+1 <;> simp [d,e]

theorem low_exact {n j k : ℕ} (hl : j+k ≤ n) : B n j k = refCoeff j k := by
  rw [B,block_fibers,refCoeff]
  have hn : q n = q (n-(j+k)) * q (j+k) := by rw [← q_add,Nat.sub_add_cancel hl]
  rw [hn,← div_div, sum_div]
  congr 1
  refine sum_congr rfl fun D hd => ?_
  rw [sum_div]
  refine sum_congr rfl fun E he => ?_
  rw [sum_const,nsmul_eq_mul,fiber_card hd he hl,one_mul]
  split <;> simp [q, mul_div_cancel_left₀]

def moment (s : Finset ℕ) (w : ℕ → ℝ) (F : R) := ∑ j ∈ s, w j * b j F
def form (s : Finset ℕ) (w : ℕ → ℝ) (T : ℕ → ℕ → ℝ) :=
  ∑ j ∈ s, ∑ k ∈ s, w j * w k * T j k

theorem form_block (n : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) (g : R → ℝ) :
    form s w (fun j k => block n j k g) =
    average n (fun F => g F * (moment s w F * moment s w (F+1))) := by
  unfold form block average
  simp only [← mul_div_assoc, ← sum_div]
  congr 1
  have prod (F : R) : moment s w F * moment s w (F+1) =
      ∑ j ∈ s, ∑ k ∈ s, w j * b j F * (w k * b k (F+1)) := by
    unfold moment
    rw [sum_mul]
    simp only [mul_sum]
  simp only [prod,mul_sum]
  rw [interchange (M n) s s (fun F j k => g F * (w j * b j F * (w k * b k (F+1))))]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun F _ => ?_
  ring

theorem centered {n : ℕ} (hn : 0 < n) (c : ℝ) :
    form (range (n+1)) (fun j => (j:ℝ)-c) (B n) = corr n := by
  unfold B corr
  rw [form_block]
  unfold average moment
  congr 1
  refine sum_congr rfl fun F hf => ?_
  dsimp only
  rw [inversion hn hf, inversion hn (shift hn hf), neg_mul_neg, one_mul]

def detSet (n j k : ℕ) (D E : R) :=
  ((M (n-j)) ×ˢ (M (n-k))).filter fun p => p.2*E-p.1*D = 1

theorem det_spec {n j k : ℕ} {D E A B' : R} :
    (A,B') ∈ detSet n j k D E ↔
      (A ∈ M (n-j) ∧ B' ∈ M (n-k)) ∧ B'*E-A*D = 1 := by
  simp [detSet]

theorem det_coprime {A B' D E : R} (h : B'*E-A*D = 1) :
    IsCoprime A B' ∧ IsCoprime D E ∧ IsCoprime A E ∧ IsCoprime D B' := by
  have e : B'*E = A*D+1 := by linear_combination h
  have a : A ∣ A*D := dvd_mul_right _ _
  have d : D ∣ A*D := dvd_mul_left _ _
  have b' : B' ∣ A*D+1 := e ▸ dvd_mul_right _ _
  have f : E ∣ A*D+1 := e ▸ dvd_mul_left _ _
  exact ⟨coprime_shift a b',coprime_shift d f,coprime_shift a f,coprime_shift d b'⟩

theorem fiber_det {n j k : ℕ} (hn : 0 < n) (hj : j ≤ n)
    {D E : R} (hd : D ∈ M j) (he : E ∈ M k) (g : R → ℝ) :
    (∑ F ∈ fiber n D E, g F) = ∑ p ∈ detSet n j k D E, g (p.1*D) := by
  symm
  apply sum_bij (fun p _ => p.1*D)
  · rintro ⟨A,B'⟩ h
    obtain ⟨⟨ha,_⟩,e⟩ := det_spec.mp h
    have hF := mul_mem ha hd
    rw [Nat.sub_add_cancel hj] at hF
    exact mem_filter.mpr ⟨hF,dvd_mul_left _ _,⟨B',by linear_combination -e⟩⟩
  · rintro ⟨A,B'⟩ h ⟨U,V⟩ h' e
    change A*D = U*D at e
    exact Prod.ext (mul_right_cancel₀ (monic_of_mem hd).ne_zero e)
      (mul_right_cancel₀ (monic_of_mem he).ne_zero
        (show B'*E = V*E by linear_combination (det_spec.mp h).2 - (det_spec.mp h').2 + e))
  · intro F h
    obtain ⟨hf,⟨A,a⟩,⟨B',b'⟩⟩ := mem_filter.mp h
    have e := a.trans (mul_comm D A)
    exact ⟨(A,B'),det_spec.mpr ⟨⟨cofactor hf hd e,
      cofactor (shift hn hf) he (b'.trans (mul_comm _ _))⟩,
      by linear_combination a - b'⟩,e.symm⟩
  · intros; rfl

def detBlock (n z j k : ℕ) :=
  (∑ D ∈ M j, ∑ E ∈ M k, ∑ p ∈ detSet n j k D E,
    rough z p.1 * rough z p.2 * (μ D * rough z D) * (μ E * rough z E)) / q n

theorem determinant_identity {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) (k z : ℕ) :
    Bz n z j k = detBlock n z j k := by
  rw [Bz,block_fibers,detBlock]
  congr 1
  refine sum_congr rfl fun D hd => sum_congr rfl fun E he => ?_
  rw [fiber_det hn hj hd he]
  refine sum_congr rfl ?_
  rintro ⟨A,B'⟩ h
  have e : A*D+1 = B'*E := by linear_combination -(det_spec.mp h).2
  simp only [sift,e,rough_mul]
  ring

end Twin
