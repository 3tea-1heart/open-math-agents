import OMAStatements.S_bb6_structured_overflow
import Mathlib

-- Reduction bb6-structured-overflow.R1
-- Credit: @TheBeems
-- Return map on the two sides of a D reading zero.  No fuel parameter:
-- D and F sweep right and B/C consume pairs on the left.
namespace OMA.R_bb6_structured_overflow_R1
open OMA.S_bb6_structured_overflow

abbrev Tape := List Bool
abbrev PairT := Tape × Tape
def front (p : PairT) : Cfg := ⟨.D,p.1,false,p.2⟩

def Live (n : ℕ) (c : Cfg) : Prop :=
  ∀ i, run i = some c → ∀ k ≤ n, run (i+k) ≠ none

theorem tick {n : ℕ} {c : Cfg} (d : Cfg) (e : step c = some d)
    (h : Live n d) : Live (n+1) c := by
  intro i hi k hk
  cases k with
  | zero => simp [hi]
  | succ k =>
    have hd : run (i+1) = some d := by rw [run, hi]; exact e
    rw [show i + k.succ = i + 1 + k by omega]
    exact h _ hd _ (by omega)

theorem back {n : ℕ} {c : Cfg} (d : Cfg) (e : step c = some d)
    (h : Live n d) : Live n c := by
  intro i hi k hk
  exact tick d e h i hi k (by omega)

def scanD (l : Tape) : Tape → PairT
  | [] => (l, [])
  | false :: r => (l, r)
  | true :: r => scanD (true :: l) r

theorem liveD (n : ℕ) (l r : Tape) (h : Live n (front (scanD l r))) :
    Live n ⟨.D,l,r.headD false,r.tail⟩ := by
  induction r generalizing l with
  | nil => exact h
  | cons b r ih =>
    cases b with
    | false => exact h
    | true =>
      exact back ⟨.D,true :: l,r.headD false,r.tail⟩ rfl (ih _ h)

def scanF (l : Tape) : Tape → PairT
  | [] => scanD l.tail [l.headD false, true]
  | false :: r => scanD l.tail (l.headD false :: true :: r)
  | true :: r => scanF (false :: l) r

theorem liveF (n : ℕ) (l r : Tape) (h : Live n (front (scanF l r))) :
    Live n ⟨.F,l,r.headD false,r.tail⟩ := by
  induction r generalizing l with
  | nil =>
    exact back ⟨.D,l.tail,l.headD false,[true]⟩ rfl
      (liveD n l.tail [l.headD false, true] h)
  | cons b r ih =>
    cases b with
    | false =>
      exact back ⟨.D,l.tail,l.headD false,true :: r⟩ rfl
        (liveD n l.tail (l.headD false :: true :: r) h)
    | true =>
      exact back ⟨.F,false :: l,r.headD false,r.tail⟩ rfl (ih _ h)

def scanB : Tape → Bool → Tape → PairT
  | [], b, r => scanD [true] ((!b) :: r)
  | false :: l, b, r => scanD (true :: l) ((!b) :: r)
  | [true], b, r => scanD [true] (true :: true :: (!b) :: r)
  | true :: a :: l, b, r => scanB l a (true :: (!b) :: r)

theorem liveB (n : ℕ) (l : Tape) (b : Bool) (r : Tape)
    (h : Live n (front (scanB l b r))) : Live n ⟨.B, l, b, r⟩ := by
  have bBack (l : Tape) (b : Bool) (r : Tape)
      (hc : Live n ⟨.C, l.tail, l.headD false, (!b) :: r⟩) :
      Live n ⟨.B, l, b, r⟩ :=
    back ⟨.C, l.tail, l.headD false, (!b) :: r⟩ (by cases b <;> rfl) hc
  have cZero (l r : Tape) (hd : Live n (front (scanD (true :: l) r))) :
      Live n ⟨.C, l, false, r⟩ :=
    back ⟨.D, true :: l, r.headD false, r.tail⟩ rfl (liveD n (true :: l) r hd)
  have cOne (l r : Tape) (hb : Live n ⟨.B, l.tail, l.headD false, true :: r⟩) :
      Live n ⟨.C, l, true, r⟩ :=
    back ⟨.B, l.tail, l.headD false, true :: r⟩ rfl hb
  cases l with
  | nil =>
    exact bBack [] b r (cZero [] ((!b) :: r) (by simpa only [scanB] using h))
  | cons a l =>
    cases a with
    | false =>
      exact bBack (false :: l) b r
        (cZero l ((!b) :: r) (by simpa only [scanB] using h))
    | true =>
      cases l with
      | nil =>
        exact bBack [true] b r
          (cOne [] ((!b) :: r) (bBack [] false (true :: (!b) :: r)
            (cZero [] (true :: true :: (!b) :: r) (by simpa only [scanB] using h))))
      | cons a l =>
        exact bBack (true :: a :: l) b r
          (cOne (a :: l) ((!b) :: r)
            (liveB n l a (true :: (!b) :: r) (by simpa only [scanB] using h)))
termination_by l.length
decreasing_by simp_wf <;> omega

def start : PairT := scanB [true] false []

-- At D0 the left neighbour is read by E, the next cell by F or A.
-- The return map is totalized on the bad branch, excluded by the two hypotheses.
def jump (p : PairT) : PairT :=
  if p.1.headD false then
    scanF p.1.tail.tail (p.1.tail.headD false :: true :: true :: p.2)
  else
    scanB (true :: p.1.tail.tail) false (true :: p.2)

def orbit : ℕ → PairT
  | 0 => start
  | i+1 => jump (orbit i)

theorem rewind (n : ℕ) (p : PairT)
    (ok : p.1.headD false = false → p.1.tail.headD false = false)
    (h : Live n (front (jump p))) : Live (n+1) (front p) := by
  apply tick (c := front p) ⟨.E,p.1.tail,p.1.headD false,true :: p.2⟩ rfl
  cases e : p.1.headD false with
  | false =>
    have z := ok e
    rw [jump, if_neg (show ¬ p.1.headD false = true by simp [e])] at h
    apply back (c := ⟨.E,p.1.tail,false,true :: p.2⟩) ⟨.A,p.1.tail.tail,p.1.tail.headD false,false :: true :: p.2⟩ rfl
    rw [z]
    exact back ⟨.B,true :: p.1.tail.tail,false,true :: p.2⟩ rfl
      (liveB n (true :: p.1.tail.tail) false (true :: p.2) h)
  | true =>
    rw [jump, if_pos e] at h
    exact back ⟨.F,p.1.tail.tail,p.1.tail.headD false,true :: true :: p.2⟩ rfl
      (liveF n p.1.tail.tail (p.1.tail.headD false :: true :: true :: p.2) h)

def safe (p : PairT) : Prop :=
  p.1.headD false = false → p.1.tail.headD false = false

-- A solitary leading one followed by three zeros and a one exposes
-- the halting pair on the next visit. Lists are nearest first.
def guardFive (p : PairT) : Prop :=
  ∀ t : Tape, p.1 ≠ true :: false :: false :: false :: true :: t

def H1 : Prop := ∀ p : PairT, guardFive p → safe (jump p)

def H2 : Prop := ∀ i : ℕ, guardFive (orbit i)

theorem main : H1 → H2 → ∀ n : ℕ, run n ≠ none := by
  intro localStep globalGuard n
  have avoid : ∀ i, safe (orbit i) := by
    intro i
    cases i with
    | zero =>
      intro h
      change true = false at h
      contradiction
    | succ i => exact localStep _ (globalGuard i)
  have allLive : ∀ m i : ℕ, Live m (front (orbit i)) := by
    intro m
    induction m with
    | zero =>
      intro i j hj k hk
      have : k = 0 := by omega
      simp [this, hj]
    | succ m ih =>
      intro i
      exact rewind m (orbit i) (avoid i) (ih (i+1))
  have init : Live n ⟨.A,[],false,[]⟩ :=
    back ⟨.B,[true],false,[]⟩ rfl (liveB n [true] false [] (allLive n 0))
  simpa using init 0 rfl n le_rfl

end OMA.R_bb6_structured_overflow_R1
