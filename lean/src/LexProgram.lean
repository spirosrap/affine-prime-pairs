import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Max

/-! Executable §5. All coordinates use the least residues in ZMod 3.
No field representation, order, sorting oracle or witnesses are inputs. -/
namespace Gaps.Deterministic
open Finset

abbrev T := ZMod 3 × ZMod 3 × ZMod 3
abbrev V := T × T
abbrev Digits := Fin 3 ×ₗ Fin 3 ×ₗ Fin 3
abbrev Key := Digits ×ₗ Digits

/-- ZMod 3 is definitionally Fin 3. Only the order on the nested pairs changes. -/
def key : V ≃ Key where
  toFun v := v
  invFun k := k
  left_inv _ := rfl
  right_inv _ := rfl

def earlier (x y : T) : Prop :=
  x.1.val < y.1.val ∨ x.1 = y.1 ∧
    (x.2.1.val < y.2.1.val ∨ x.2.1 = y.2.1 ∧ x.2.2.val < y.2.2.val)

theorem key_lt (v w : V) :
    key v < key w ↔ earlier v.1 w.1 ∨ v.1 = w.1 ∧ earlier v.2 w.2 := by
  simp only [Prod.Lex.lt_iff]
  rfl

/-- Polynomial multiplication reduced by a³ = a+1 and a⁴ = a²+a. -/
def times (x y : T) : T :=
  let s := x.2.1*y.2.2 + x.2.2*y.2.1
  let t := x.2.2*y.2.2
  (x.1*y.1 + s, x.1*y.2.1 + x.2.1*y.1 + s + t,
    x.1*y.2.2 + x.2.1*y.2.1 + x.2.2*y.1 + t)

def conj (v : V) : V := (v.1, -v.2)
def quad (b : T) (v : V) : V :=
  (times v.1 v.1 - times v.2 v.2 + b, times v.1 v.2 + times v.1 v.2)
def cancelReal (v : V) : T := times v.2 v.2 - times v.1 v.1

def bad (s : Finset V) := s.filter (fun v => v.1 ≠ 0 ∧ v.2 ≠ 0)
def pairs (s : Finset V) := (bad s).card / 2

/-- Take a minimum over the full current image outside the two axes. -/
def pick (s : Finset V) : Option V :=
  if h : ((bad s).image key).Nonempty then
    some (key.symm (((bad s).image key).min' h))
  else none

theorem pick_spec (s : Finset V) :
    match pick s with
    | none => bad s = ∅
    | some v => v ∈ bad s ∧ ∀ w ∈ bad s, key v ≤ key w := by
  unfold pick
  by_cases h : ((bad s).image key).Nonempty
  · rw [dif_pos h]
    have hm := min'_mem _ h
    obtain ⟨v,hv,e⟩ := mem_image.mp hm
    exact ⟨by rw [← e, Equiv.symm_apply_apply]; exact hv,
      fun w hw => by rw [Equiv.apply_symm_apply]; exact min'_le _ _ (mem_image_of_mem key hw)⟩
  · rw [dif_neg h]
    exact eq_empty_iff_forall_notMem.mpr (fun v hv => h ⟨_, mem_image_of_mem key hv⟩)

def letter (s : Finset V) : T :=
  match pick s with
  | none => 0
  | some v => cancelReal v

def start : Finset V := univ.image (fun v => quad 0 (quad 0 (quad 0 v)))
def step (s : Finset V) : Finset V := s.image (quad (letter s))
def state : ℕ → Finset V
  | 0 => start
  | j+1 => step (state j)

/-- Chronological list of just the j reduction letters. -/
def choices : ℕ → List T
  | 0 => []
  | j+1 => choices j ++ [letter (state j)]

def chronological : List T := [0,0,0] ++ choices 39 ++ [0]
def coords : List T := chronological.reverse

theorem choices_length (j : ℕ) : (choices j).length = j := by
  induction j <;> simp [choices, *]

theorem coords_word : coords = 0 :: ((choices 39).reverse ++ [0,0,0]) := by
  simp [coords, chronological, List.reverse_append]

theorem coords_length : coords.length = 43 := by
  rw [coords_word, List.length_cons, List.length_append, List.length_reverse, choices_length]
  rfl

end Gaps.Deterministic
