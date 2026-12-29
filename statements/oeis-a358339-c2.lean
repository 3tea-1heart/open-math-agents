-- corrects: oeis-a358339
import Mathlib

/-!
# A358339: positions of king and rook against king with a given distance to mate

Source: https://oeis.org/A358339
Credit: @journeyseeker29-dotcom

`A n k` is the number of nonequivalent positions of king and rook against king on an `n × n` board
with distance to mate equal to `k`. The distance is counted in plies, with best play by both
sides. The question: if `A (n + 1) k ≠ 0`, is `A n k < A (n + 1) k`, for all `n ≥ 3` and `k ≥ 0`?

What changed: `MateIn n k p` is meant to say that the rook side can force mate in at most `k`
plies. The original recursion required a mate in exactly `k` plies along every line, so a black
move into a quicker mate was refused and the distances were wrong. Here `MateIn n k p` implies
`MateIn n (k + 1) p`.

## Conventions

* A position is legal when the three pieces occupy distinct squares, the kings are not adjacent
  and the side that is not to move is not in check. Positions with either side to move are
  counted.
* `A n 0` counts the checkmates. Stalemates, and positions where the lone king can take the rook
  at once, have no distance to mate and are not counted.
* Two positions are equivalent when one of the eight symmetries of the square carries one to the
  other. The side to move is kept.
-/

namespace OMA.S_oeis_a358339_c2

/-- A KRvK position: white king, white rook, black king, and whether White (the rook side)
is to move. -/
structure Pos where
  wk : ℤ × ℤ
  wr : ℤ × ℤ
  bk : ℤ × ℤ
  wtm : Bool

/-- The square `s` lies on the `n × n` board. -/
def OnBoard (n : ℕ) (s : ℤ × ℤ) : Prop :=
  0 ≤ s.1 ∧ s.1 < n ∧ 0 ≤ s.2 ∧ s.2 < n

/-- King adjacency: distinct squares at Chebyshev distance at most `1`. -/
def KAdj (a b : ℤ × ℤ) : Prop :=
  a ≠ b ∧ |a.1 - b.1| ≤ 1 ∧ |a.2 - b.2| ≤ 1

/-- The line directions of the rook. -/
def dirs : List (ℤ × ℤ) :=
  [(1, 0), (-1, 0), (0, 1), (0, -1)]

/-- A sliding move (or attack) along a line from `q` to `s`, where no square strictly
between them satisfies the blocking predicate `blk`. -/
def Slide (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) : Prop :=
  ∃ d ∈ dirs, ∃ k : ℕ, 1 ≤ k ∧ s = (q.1 + k * d.1, q.2 + k * d.2) ∧
    ∀ j : ℕ, 1 ≤ j → j < k → ¬ blk (q.1 + j * d.1, q.2 + j * d.2)

/-- The rook on `q` attacks the square `b` when the only other piece on the board is the
white king on `wk` (the black king does not shield squares behind itself). -/
def Attacked (wk q b : ℤ × ℤ) : Prop :=
  Slide (fun s => s = wk) q b

/-- A legal Black king move from `bk` to `b`; `b = wr` is a capture of the rook. -/
def BMove (n : ℕ) (wk wr bk b : ℤ × ℤ) : Prop :=
  OnBoard n b ∧ KAdj bk b ∧ b ≠ wk ∧ ¬ KAdj b wk ∧ (b = wr ∨ ¬ Attacked wk wr b)

/-- A legal White move: a king move or a rook move (the rook may not capture the king). -/
def WMove (n : ℕ) (wk wr bk wk' wr' : ℤ × ℤ) : Prop :=
  (wr' = wr ∧ OnBoard n wk' ∧ KAdj wk wk' ∧ wk' ≠ wr ∧ wk' ≠ bk ∧ ¬ KAdj wk' bk) ∨
  (wk' = wk ∧ OnBoard n wr' ∧ wr' ≠ wk ∧ wr' ≠ bk ∧
    Slide (fun s => s = wk ∨ s = bk) wr wr')

/-- A legal position: distinct on-board pieces, kings not adjacent, and the side that is
not to move is not in check. -/
def Legal (n : ℕ) (p : Pos) : Prop :=
  OnBoard n p.wk ∧ OnBoard n p.wr ∧ OnBoard n p.bk ∧
    p.wk ≠ p.wr ∧ p.wr ≠ p.bk ∧ p.wk ≠ p.bk ∧ ¬ KAdj p.wk p.bk ∧
    (p.wtm → ¬ Attacked p.wk p.wr p.bk)

/-- White can force checkmate in at most `k` ply from `p`. -/
def MateIn (n : ℕ) : ℕ → Pos → Prop
  | 0, p =>
    ¬ p.wtm ∧ Attacked p.wk p.wr p.bk ∧ ¬ ∃ b, BMove n p.wk p.wr p.bk b
  | k + 1, p =>
    MateIn n k p ∨
    (p.wtm ∧ ∃ wk' wr', WMove n p.wk p.wr p.bk wk' wr' ∧
        MateIn n k ⟨wk', wr', p.bk, false⟩) ∨
    (¬ p.wtm ∧ (∃ b, BMove n p.wk p.wr p.bk b ∧ b ≠ p.wr) ∧
        ∀ b, BMove n p.wk p.wr p.bk b →
          b ≠ p.wr ∧ MateIn n k ⟨p.wk, p.wr, b, true⟩)

/-- The eight symmetries of the square, acting on board coordinates. -/
def d4Apply (n : ℕ) (i : Fin 8) (s : ℤ × ℤ) : ℤ × ℤ :=
  let x := s.1
  let y := s.2
  let m : ℤ := (n : ℤ) - 1
  match i.val with
  | 0 => (x, y)
  | 1 => (m - x, y)
  | 2 => (x, m - y)
  | 3 => (m - x, m - y)
  | 4 => (y, x)
  | 5 => (m - y, x)
  | 6 => (y, m - x)
  | 7 => (m - y, m - x)
  | _ => (x, y)

/-- Apply a square symmetry to a position (the side to move is unchanged). -/
def mapPos (n : ℕ) (i : Fin 8) (p : Pos) : Pos :=
  ⟨d4Apply n i p.wk, d4Apply n i p.wr, d4Apply n i p.bk, p.wtm⟩

/-- Equivalence of positions under the action of D4. -/
def EquivPos (n : ℕ) (p q : Pos) : Prop :=
  ∃ i : Fin 8, mapPos n i p = q

/-- The D4-orbit of a position. -/
def orbit (n : ℕ) (p : Pos) : Set Pos :=
  {q | EquivPos n p q}

/-- A legal position whose distance to mate is exactly `k` ply. -/
def HasDTM (n k : ℕ) (p : Pos) : Prop :=
  Legal n p ∧ IsLeast {j | MateIn n j p} k

/-- A(n,k): the number of nonequivalent positions with DTM `k`. -/
noncomputable def A (n k : ℕ) : ℕ :=
  {o : Set Pos | ∃ p, HasDTM n k p ∧ o = orbit n p}.ncard

/-- A nonzero count for the board of side `n + 1` is larger than the count for side `n`. -/
theorem main :
    ∀ n k : ℕ, 3 ≤ n → A (n + 1) k ≠ 0 → A n k < A (n + 1) k := by
  sorry

end OMA.S_oeis_a358339_c2
