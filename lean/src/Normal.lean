import Polynomials
import Mathlib.Data.List.OfFn

/-! §2.1. The family begins with actual polynomials, not formal words. -/
namespace Gaps
open Polynomial
noncomputable section
variable {K : Type} [Field K]

def Family (K : Type) [Field K] : ℕ → Set K[X]
  | 0 => {X}
  | n+1 => {p | ∃ q : K[X], q.Monic ∧ q.natDegree = 2 ∧
                   ∃ t ∈ Family K n, p = q.comp t}

def N (H : Set K) (k : ℕ) : ℕ := {p ∈ Family K k | Joint H p}.ncard

theorem P_mem (r : List K) (a : K) (hr : r ≠ []) : P r a ∈ Family K r.length := by
  induction r with
  | nil => contradiction
  | cons c t ih =>
    cases t with
    | nil =>
      refine ⟨P [c] a,P_monic _ _,by rw [P_degree]; rfl, X, rfl, by rw [comp_X]⟩
    | cons d t =>
      exact ⟨X^2+C c, monic_X_pow_add_C _ (by decide), by simp, P (d::t) a,
        ih (by simp), by rw [P,add_comp,pow_comp,X_comp,C_comp]⟩

variable [CharP K 3]

theorem complete_square {q : K[X]} (hm : q.Monic) (hd : q.natDegree = 2) :
    ∃ b c : K, q = (X + C b)^2 + C c := by
  have h2 : q.coeff 2 = 1 := by simpa [leadingCoeff,hd] using hm.leadingCoeff
  have e := q.as_sum_range_C_mul_X_pow
  rw [hd] at e
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h2, map_one, one_mul,
    pow_zero, mul_one, pow_one] at e
  refine ⟨-q.coeff 1, q.coeff 0 - (q.coeff 1)^2, ?_⟩
  rw [map_neg,map_sub,map_pow]
  have h3 : (3 : K[X]) = 0 := by simpa using CharP.cast_eq_zero K[X] 3
  linear_combination e + (C (q.coeff 1)*X)*h3

theorem normal {k : ℕ} {p : K[X]} (hp : p ∈ Family K k) (a : K) :
    ∃ r : List K, ∃ b : K, r.length = k ∧ p+C a = P r b := by
  induction k generalizing p a with
  | zero =>
    have h : p = X := hp
    exact ⟨[],a,rfl,by rw [h,P]⟩
  | succ k ih =>
    obtain ⟨q,hm,hd,t,ht,rfl⟩ := hp
    obtain ⟨b,c,rfl⟩ := complete_square hm hd
    obtain ⟨r,d,hr,he⟩ := ih ht b
    refine ⟨(c+a)::r,d,by simp [hr],?_⟩
    rw [add_comp,pow_comp,add_comp,X_comp,C_comp,C_comp,he,P,map_add,add_assoc]

theorem peel {u v : K[X]} (hu : u.Monic) (hv : v.Monic) (hd : 0 < u.natDegree)
    {c d : K} (h : u^2+C c = v^2+C d) : u = v ∧ c = d := by
  have hn : u.leadingCoeff + v.leadingCoeff ≠ 0 := by
    rw [hu,hv,one_add_one_eq_two]; exact two_ne_zero
  have hdeg : (u+v).degree = max u.degree v.degree :=
    degree_add_eq_of_leadingCoeff_add_ne_zero hn
  have dne : 0 < (u+v).degree := by
    rw [hdeg]; exact lt_of_lt_of_le (by rw [degree_eq_natDegree hu.ne_zero]; exact_mod_cast hd)
      (le_max_left ..)
  have n : u+v ≠ 0 := by intro e; simp [e] at dne
  have e : u = v := by
    by_contra ne
    have eq : (u-v)*(u+v) = C (d-c) := by rw [map_sub]; linear_combination h
    have he := congrArg natDegree eq
    rw [natDegree_mul (sub_ne_zero.mpr ne) n,natDegree_C] at he
    rw [degree_eq_natDegree n] at dne
    have pos : 0 < (u+v).natDegree := by exact_mod_cast dne
    omega
  subst v
  exact ⟨rfl, C_injective (add_left_cancel h)⟩

theorem P_unique {r t : List K} {a b : K} (hl : r.length = t.length)
    (hp : P r a = P t b) : r = t ∧ a = b := by
  induction r generalizing t with
  | nil =>
    cases t with
    | nil => exact ⟨rfl,C_injective (add_left_cancel hp)⟩
    | cons => simp at hl
  | cons c r ih =>
    cases t with
    | nil => simp at hl
    | cons d t =>
      rw [P,P] at hp
      obtain ⟨he,rfl⟩ := peel (P_monic r a) (P_monic t b) (P_pos r a) hp
      obtain ⟨rfl,rfl⟩ := ih (Nat.succ.inj hl) he
      exact ⟨rfl,rfl⟩

def coordinates {k : ℕ} (hk : 1 ≤ k) (u : (Fin k → K) × K) : Family K k :=
  ⟨P (List.ofFn u.1) u.2,by
    have e : List.ofFn u.1 ≠ [] := fun h => by
      have := congrArg List.length h
      simp only [List.length_ofFn,List.length_nil] at this
      omega
    simpa only [List.length_ofFn] using P_mem _ u.2 e⟩

/-- Equation (3) as a bijection. -/
theorem eq3 {k : ℕ} (hk : 1 ≤ k) :
    Function.Bijective (coordinates (K := K) hk) := by
  constructor
  · rintro ⟨u,a⟩ ⟨v,b⟩ h
    have e : P (List.ofFn u) a = P (List.ofFn v) b := congrArg Subtype.val h
    obtain ⟨he,ha⟩ := P_unique (by simp) e
    exact Prod.ext (List.ofFn_injective he) ha
  · rintro ⟨p,hp⟩
    obtain ⟨r,a,hr,he⟩ := normal hp 0
    rw [map_zero,add_zero] at he
    subst k
    refine ⟨(r.get,a),Subtype.ext ?_⟩
    change P (List.ofFn r.get) a = p
    rw [List.ofFn_get,he]

theorem denominator [Fintype K] (hq : Fintype.card K = 729) {k : ℕ} (hk : 1 ≤ k) :
    (Family K k).ncard = 729^(k+1) := by
  classical
  rw [← Nat.card_coe_set_eq,
    ← Nat.card_congr (Equiv.ofBijective _ (eq3 (K := K) hk)), Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_fun,Fintype.card_fin,hq,pow_succ]

end
end Gaps
