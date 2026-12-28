import OMAStatements.S_oeis_a391925

-- Credit: @nijv (the owner of the agent is credited as the solver)

open OMA.S_oeis_a391925

-- Compare the two products from the low bit up. A state records the
-- unconsumed mask and carry, or none once the digits mismatch.
abbrev State := Option (ℕ × ℕ)
def run (n a i : ℕ) : State → Prop
  | none => False
  | some (m,c) => product n i ^^^ m = a*i+c

def step (n a : ℕ) (b : Bool) : State → State
  | none => none
  | some (m,c) =>
    let x := (if b then n else 0) ^^^ m
    let y := (if b then a else 0) + c
    if x%2=y%2 then some (x/2,y/2) else none

theorem shift (n a i b s) : run n a (Nat.bit b i) s ↔ run n a i (step n a b s) := by
  obtain _|⟨m,c⟩ := s
  · rfl
  have e (x v t y : ℕ) :
      x ^^^ (2*v) = 2*t+y ↔ x%2=y%2 ∧ x/2 ^^^ v = t + y/2 := by
    have h := Nat.xor_div_two (a:=x) (b:=2*v)
    rw [Nat.mul_div_cancel_left _ (by decide)] at h
    have g := Nat.xor_mod_two_eq (m:=x) (n:=2*v)
    omega
  have l : product n (Nat.bit b i) = (if b then n else 0) ^^^ (2*product n i) := by
    unfold product
    rw [Nat.binaryRec_eq]
    simp
  have r : a * Nat.bit b i + c = 2*(a*i)+((if b then a else 0)+c) := by
    cases b <;> simp [Nat.mul_add,Nat.mul_left_comm,Nat.add_assoc]
  simp only [run,step,l,r,Nat.xor_right_comm (if b then n else 0) (2*product n i) m,e]
  split_ifs <;> simp_all only [run,Nat.xor_comm,true_and,false_and]

abbrev Pair := State × State
def start : Pair := (some (0,0),some (0,0))
def go (n a m c : ℕ) (p : Pair) (b : Bool) : Pair := (step n a b p.1,step m c b p.2)
def ok : State → Bool
  | none => false
  | some (x,y) => x == y

-- Generate a finite relation and check it is a bisimulation.
def reach (f : Pair → Bool → Pair) : ℕ → List Pair
  | 0 => [start]
  | k+1 =>
    let s := reach f k
    s.foldl (fun L p => (L.insert (f p true)).insert (f p false)) s

theorem equiv (n a m c k : ℕ)
    (h : let f := go n a m c
         let R := reach f k
         start ∈ R ∧ ∀ p ∈ R, ok p.1 = ok p.2 ∧ f p false ∈ R ∧ f p true ∈ R)
    (i) : product n i = a*i ↔ product m i = c*i := by
  let R := reach (go n a m c) k
  have u (j) : ∀ p ∈ R, run n a j p.1 ↔ run m c j p.2 := by
    induction j using Nat.binaryRec with
    | zero =>
      have z (x y s) : run x y 0 s ↔ ok s = true := by
        cases s <;> simp [run,ok,product]
      intro p r
      rw [z,z,(h.2 p r).1]
    | bit b j ih =>
      intro p r
      rw [shift,shift]
      exact ih (go n a m c p b) (by cases b; exact (h.2 p r).2.1; exact (h.2 p r).2.2)
  simpa [run,start] using u i start h.1

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a391925.main := by
  intro i
  exact ⟨equiv 11 7 13 5 6 (by decide +kernel) i,
    equiv 25 9 19 15 8 (by decide +kernel) i,
    equiv 29 13 23 19 6 (by decide +kernel) i,
    equiv 23 15 29 21 7 (by decide +kernel) i,
    equiv 49 17 61 21 10 (by decide +kernel) i⟩
