import LexProgram
open Gaps.Deterministic
namespace Exact
def dig (n : ℕ) : Fin 3 := ⟨n%3, Nat.mod_lt _ (by decide)⟩
def tri (n : ℕ) : T := (dig (n/9),dig (n/3),dig n)
def vec (n : ℕ) : V := (tri (n/27),tri n)
def num (x : T) : ℕ := 9*Fin.val x.1 + 3*Fin.val x.2.1 + Fin.val x.2.2
def code (v : V) : ℕ := num v.1*27 + num v.2
def bits : List V → ℕ
| [] => 0
| x::xs => 2^(code x) ||| bits xs
def block (b : T) (xs : List V) := bits (xs.map (quad b))

theorem num_lt (x : T) : num x < 27 := by
  revert x
  decide +kernel

theorem tri_num (x : T) : tri (num x) = x := by
  revert x
  decide +kernel

theorem vec_code (v : V) : vec (code v) = v := by
  have h := num_lt v.2
  rw [vec, code, show (num v.1 * 27 + num v.2) / 27 = num v.1 by omega]
  have e : tri (num v.1*27 + num v.2) = tri (num v.2) := by
    unfold tri dig
    refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
    all_goals dsimp only; omega
  rw [e,tri_num,tri_num]

def allVec : List V := (List.range 729).map vec

theorem all_vec : allVec.toFinset = Finset.univ := by
  ext v
  simp only [List.mem_toFinset, Finset.mem_univ, iff_true, allVec, List.mem_map]
  exact ⟨code v,List.mem_range.mpr (by have := num_lt v.1; have := num_lt v.2; unfold code; omega),vec_code v⟩

theorem bit_mem (xs : List V) (v : V) : (bits xs).testBit (code v) = true ↔ v ∈ xs := by
  induction xs with
  | nil => simp [bits]
  | cons x xs ih =>
    have h : code x = code v ↔ v = x :=
      ⟨fun e => by simpa only [vec_code] using congrArg vec e.symm,fun e => congrArg code e.symm⟩
    rw [bits, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
        ih, h, List.mem_cons]

theorem image_cert {xs ys : List V} {b : T} (h : block b xs = bits ys) :
    xs.toFinset.image (quad b) = ys.toFinset := by
  ext v
  have he := (bit_mem (xs.map (quad b)) v)
  unfold block at h
  rw [h, bit_mem] at he
  simp only [Finset.mem_image, List.mem_toFinset]
  rw [he, List.mem_map]

-- Check adjacent keys once. Strictness gives distinctness as well as minimality.
def inc : List V → Bool
  | [] => true
  | [_] => true
  | v :: w :: xs => decide (key v < key w) && inc (w :: xs)

abbrev Before (v w : V) := key v < key w

theorem increasing : ∀ {xs : List V}, inc xs = true → xs.Pairwise Before
  | [], _ => .nil
  | [v], _ => by simp
  | v :: w :: xs, h => by
    rw [inc, Bool.and_eq_true, decide_eq_true_eq] at h
    have pw := increasing h.2
    refine List.pairwise_cons.mpr ⟨?_,pw⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl|e
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp pw).1 u e)

def outside (v : V) := decide (v.1 ≠ 0 ∧ v.2 ≠ 0)

theorem filtered (xs : List V) :
    (xs.filter outside).toFinset = bad xs.toFinset := by
  ext
  simp [outside, bad]

theorem first_is_pick {xs : List V} (h : xs.Pairwise Before) :
    pick xs.toFinset = (xs.filter outside).head? := by
  have pw := h.filter outside
  have hp := pick_spec xs.toFinset
  rw [← filtered] at hp
  cases e : xs.filter outside with
  | nil =>
    rw [e] at hp
    cases f : pick xs.toFinset with
    | none => rfl
    | some v => rw [f] at hp; simp at hp
  | cons v vs =>
    rw [e] at hp pw
    have hv : v ∈ (v::vs).toFinset := by simp
    cases f : pick xs.toFinset with
    | none => rw [f] at hp; simp at hp
    | some u =>
      rw [f] at hp
      have le := hp.2 v hv
      rcases List.mem_cons.mp (List.mem_toFinset.mp hp.1) with rfl | hu
      · rfl
      · exact (not_lt_of_ge le ((List.pairwise_cons.mp pw).1 u hu)).elim

abbrev Row := ℕ × ℕ × ℕ × ℕ × Option V × T
def row (j : ℕ) : Row :=
  let s := state j
  (j+1,s.card,(bad s).card,pairs s,pick s,letter s)

def view (j : ℕ) (xs : List V) : Row :=
  let bads := xs.filter outside
  let p := bads.head?
  (j+1,xs.length,bads.length,bads.length/2,p,
    match p with | none => 0 | some v => cancelReal v)

theorem checked_row {j : ℕ} {xs : List V} (hs : state j = xs.toFinset) (ho : inc xs = true) :
    row j = view j xs := by
  have pw := increasing ho
  have nd : xs.Nodup := pw.imp (fun h e => (ne_of_lt h) (congrArg key e))
  simp only [row, view, pairs, letter, hs, first_is_pick pw, ← filtered,
    List.toFinset_card_of_nodup nd, List.toFinset_card_of_nodup (nd.filter outside)]
  rfl

theorem next_state {j : ℕ} {xs ys : List V} {b : T}
    (hs : state j = xs.toFinset) (hl : letter (state j) = b) (h : block b xs = bits ys) :
    state (j+1) = ys.toFinset := by
  change (state j).image (quad (letter (state j))) = _
  rw [hl,hs]
  exact image_cert h

theorem letter_of_row {j k n m p : ℕ} {o : Option V} {b : T}
    (h : row j = (k,n,m,p,o,b)) : letter (state j) = b :=
  congrArg (fun r : Row => r.2.2.2.2.2) h

end Exact
