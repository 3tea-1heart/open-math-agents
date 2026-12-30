import OMAStatements.S_oeis_a278667_c2
import Mathlib

namespace OMA.OEISA278667C2

open OMA.S_oeis_a278667_c2

open OMA.S_oeis_a278667_c2

open PowerSeries

def tb (c : Bool) (N : ℕ) : Bool := Nat.testBit 62 (c.toNat + 2 * N)

def stp (s : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  tb (s x y) ((s (x - 1) y).toNat + (s (x + 1) y).toNat + (s x (y - 1)).toNat + (s x (y + 1)).toNat)

theorem tb_cong (f g : ℕ → ℕ → Bool)
    {c1 c2 l1 l2 r1 r2 d1 d2 u1 u2 o1 o2 c1' c2' l1' l2' r1' r2' d1' d2' u1' u2' o1' o2' : ℕ}
    (e : tb (f c1' c2') ((f l1' l2').toNat + (f r1' r2').toNat + (f d1' d2').toNat +
      (f u1' u2').toNat) = g o1' o2')
    (h1 : c1 = c1') (h2 : c2 = c2') (h3 : l1 = l1') (h4 : l2 = l2') (h5 : r1 = r1')
    (h6 : r2 = r2') (h7 : d1 = d1') (h8 : d2 = d2') (h9 : u1 = u1') (h10 : u2 = u2')
    (h11 : o1 = o1') (h12 : o2 = o2') :
    tb (f c1 c2) ((f l1 l2).toNat + (f r1 r2).toNat + (f d1 d2).toNat + (f u1 u2).toNat) =
      g o1 o2 := by
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  exact e

theorem tb_perm (c o : Bool) (a b p q : ℕ) (h : tb c (a + b + p + q) = o) :
    tb c (p + q + a + b) = o := by
  rwa [show p + q + a + b = a + b + p + q by omega]

theorem tb_swap12 (c o : Bool) (a b p q : ℕ) (h : tb c (a + b + p + q) = o) :
    tb c (b + a + p + q) = o := by
  rwa [show b + a + p + q = a + b + p + q by omega]

theorem tb_swap34 (c o : Bool) (a b p q : ℕ) (h : tb c (a + b + p + q) = o) :
    tb c (a + b + q + p) = o := by
  rwa [show a + b + q + p = a + b + p + q by omega]

theorem core (f g : ℕ → ℕ → Bool)
    (h0 : tb (f 0 0) ((f 1 0).toNat + (f 1 0).toNat + (f 1 0).toNat + (f 1 0).toNat) = g 0 0)
    (hax : ∀ d : ℕ, tb (f (d + 1) 0) ((f d 0).toNat + (f (d + 2) 0).toNat + (f (d + 2) 1).toNat + (f (d + 2) 1).toNat) = g (d + 1) 0)
    (hdiag : ∀ m : ℕ, tb (f (2 * m + 2) (m + 1)) ((f (2 * m + 1) m).toNat + (f (2 * m + 3) (m + 1)).toNat + (f (2 * m + 1) m).toNat + (f (2 * m + 3) (m + 1)).toNat) = g (2 * m + 2) (m + 1))
    (hoff : ∀ m k : ℕ, tb (f (2 * m + 3 + k) (m + 1)) ((f (2 * m + 2 + k) (m + 1)).toNat + (f (2 * m + 4 + k) (m + 1)).toNat + (f (2 * m + 2 + k) m).toNat + (f (2 * m + 4 + k) (m + 2)).toNat) = g (2 * m + 3 + k) (m + 1))
    (X Y X' Y' : ℕ) (hX : (X = 0 ∧ X' = 1) ∨ (1 ≤ X ∧ X' + 1 = X))
    (hY : (Y = 0 ∧ Y' = 1) ∨ (1 ≤ Y ∧ Y' + 1 = Y)) :
    tb (f (X + Y) (min X Y)) ((f (X' + Y) (min X' Y)).toNat + (f (X + 1 + Y) (min (X + 1) Y)).toNat +
      (f (X + Y') (min X Y')).toNat + (f (X + (Y + 1)) (min X (Y + 1))).toNat) =
      g (X + Y) (min X Y) := by
  rcases (by omega : (X = 0 ∧ Y = 0) ∨ (Y = 0 ∧ 1 ≤ X) ∨ (X = 0 ∧ 1 ≤ Y) ∨ (X = Y ∧ 1 ≤ X) ∨
    (1 ≤ Y ∧ Y < X) ∨ (1 ≤ X ∧ X < Y)) with h | h | h | h | h | h
  · exact tb_cong f g h0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact tb_cong f g (hax (X - 1)) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · refine tb_perm _ _ _ _ _ _ ?_
    exact tb_cong f g (hax (Y - 1)) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact tb_cong f g (hdiag (X - 1)) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact tb_cong f g (hoff (Y - 1) (X - Y - 1)) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · refine tb_perm _ _ _ _ _ _ ?_
    exact tb_cong f g (hoff (X - 1) (Y - X - 1)) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem radial2 (f g : ℕ → ℕ → Bool)
    (h0 : tb (f 0 0) ((f 1 0).toNat + (f 1 0).toNat + (f 1 0).toNat + (f 1 0).toNat) = g 0 0)
    (hax : ∀ d : ℕ, tb (f (d + 1) 0) ((f d 0).toNat + (f (d + 2) 0).toNat + (f (d + 2) 1).toNat + (f (d + 2) 1).toNat) = g (d + 1) 0)
    (hdiag : ∀ m : ℕ, tb (f (2 * m + 2) (m + 1)) ((f (2 * m + 1) m).toNat + (f (2 * m + 3) (m + 1)).toNat + (f (2 * m + 1) m).toNat + (f (2 * m + 3) (m + 1)).toNat) = g (2 * m + 2) (m + 1))
    (hoff : ∀ m k : ℕ, tb (f (2 * m + 3 + k) (m + 1)) ((f (2 * m + 2 + k) (m + 1)).toNat + (f (2 * m + 4 + k) (m + 1)).toNat + (f (2 * m + 2 + k) m).toNat + (f (2 * m + 4 + k) (m + 2)).toNat) = g (2 * m + 3 + k) (m + 1)) :
    stp (fun x y => f (x.natAbs + y.natAbs) (min x.natAbs y.natAbs)) =
      fun x y => g (x.natAbs + y.natAbs) (min x.natAbs y.natAbs) := by
  funext x y
  show tb (f (x.natAbs + y.natAbs) (min x.natAbs y.natAbs))
    ((f ((x - 1).natAbs + y.natAbs) (min (x - 1).natAbs y.natAbs)).toNat +
      (f ((x + 1).natAbs + y.natAbs) (min (x + 1).natAbs y.natAbs)).toNat +
      (f (x.natAbs + (y - 1).natAbs) (min x.natAbs (y - 1).natAbs)).toNat +
      (f (x.natAbs + (y + 1).natAbs) (min x.natAbs (y + 1).natAbs)).toNat) =
    g (x.natAbs + y.natAbs) (min x.natAbs y.natAbs)
  rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
  · rw [show (x + 1).natAbs = x.natAbs + 1 by omega, show (y + 1).natAbs = y.natAbs + 1 by omega]
    exact core f g h0 hax hdiag hoff x.natAbs y.natAbs (x - 1).natAbs (y - 1).natAbs
      (by omega) (by omega)
  · rw [show (x + 1).natAbs = x.natAbs + 1 by omega, show (y - 1).natAbs = y.natAbs + 1 by omega]
    exact tb_swap34 _ _ _ _ _ _ (core f g h0 hax hdiag hoff x.natAbs y.natAbs (x - 1).natAbs
      (y + 1).natAbs (by omega) (by omega))
  · rw [show (x - 1).natAbs = x.natAbs + 1 by omega, show (y + 1).natAbs = y.natAbs + 1 by omega]
    exact tb_swap12 _ _ _ _ _ _ (core f g h0 hax hdiag hoff x.natAbs y.natAbs (x + 1).natAbs
      (y - 1).natAbs (by omega) (by omega))
  · rw [show (x - 1).natAbs = x.natAbs + 1 by omega, show (y - 1).natAbs = y.natAbs + 1 by omega]
    exact tb_swap12 _ _ _ _ _ _ (tb_swap34 _ _ _ _ _ _ (core f g h0 hax hdiag hoff x.natAbs
      y.natAbs (x + 1).natAbs (y + 1).natAbs (by omega) (by omega)))

/-- A pattern with one value on the axes (m = 0) and another off them. -/
def pat (A O : ℕ → Prop) [DecidablePred A] [DecidablePred O] : ℕ → ℕ → Bool
  | d, 0 => decide (A d)
  | d, _ + 1 => decide (O d)

theorem pat_eq (A O : ℕ → Prop) [DecidablePred A] [DecidablePred O] (d m : ℕ) :
    pat A O d m = if m = 0 then decide (A d) else decide (O d) := by
  cases m <;> rfl


def P0 (j : ℕ) : ℤ → ℤ → Bool :=
  fun x y => pat (fun d => d = (4 * j) ∨ d + 1 = (4 * j) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 6 ≤ (4 * j)))
    (fun d => d ≤ (4 * j) ∧ (d % 2 = 0 ∨ (4 * j) < d + 2)) (x.natAbs + y.natAbs) (min x.natAbs y.natAbs)

def P1 (j : ℕ) : ℤ → ℤ → Bool :=
  fun x y => pat (fun d => d = (4 * j + 1) ∨ d + 1 = (4 * j + 1) ∨ d + 4 = (4 * j + 1) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 7 ≤ (4 * j + 1)))
    (fun d => d ≤ (4 * j + 1) ∧ (d % 2 = 0 ∨ (4 * j + 1) < d + 2)) (x.natAbs + y.natAbs) (min x.natAbs y.natAbs)

def P2 (j : ℕ) : ℤ → ℤ → Bool :=
  fun x y => pat (fun d => d = (4 * j + 2) ∨ d + 1 = (4 * j + 2) ∨ d + 4 = (4 * j + 2) ∨ d + 5 = (4 * j + 2) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 6 ≤ (4 * j + 2)))
    (fun d => d ≤ (4 * j + 2) ∧ (d % 2 = 0 ∨ (4 * j + 2) < d + 2)) (x.natAbs + y.natAbs) (min x.natAbs y.natAbs)

def P3 (j : ℕ) : ℤ → ℤ → Bool :=
  fun x y => pat (fun d => d = (4 * j + 3) ∨ d + 1 = (4 * j + 3) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 5 ≤ (4 * j + 3)))
    (fun d => d ≤ (4 * j + 3) ∧ (d % 2 = 0 ∨ (4 * j + 3) < d + 2)) (x.natAbs + y.natAbs) (min x.natAbs y.natAbs)

theorem H0_0 (j : ℕ) :
    tb (decide (0 = (4 * j) ∨ 0 + 1 = (4 * j) ∨ (0 % 2 = 0 ∧ 2 ≤ 0 ∧ 0 + 6 ≤ (4 * j)))) ((decide (1 = (4 * j) ∨ 1 + 1 = (4 * j) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 6 ≤ (4 * j)))).toNat +
      (decide (1 = (4 * j) ∨ 1 + 1 = (4 * j) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 6 ≤ (4 * j)))).toNat +
      (decide (1 = (4 * j) ∨ 1 + 1 = (4 * j) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 6 ≤ (4 * j)))).toNat +
      (decide (1 = (4 * j) ∨ 1 + 1 = (4 * j) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 6 ≤ (4 * j)))).toNat) =
      decide (0 = (4 * j + 1) ∨ 0 + 1 = (4 * j + 1) ∨ 0 + 4 = (4 * j + 1) ∨ (0 % 2 = 0 ∧ 2 ≤ 0 ∧ 0 + 7 ≤ (4 * j + 1))) := by
  by_cases h0 : 0 = (4 * j) ∨ 0 + 1 = (4 * j) ∨ (0 % 2 = 0 ∧ 2 ≤ 0 ∧ 0 + 6 ≤ (4 * j)) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : 1 = (4 * j) ∨ 1 + 1 = (4 * j) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 6 ≤ (4 * j)) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : 0 = (4 * j + 1) ∨ 0 + 1 = (4 * j + 1) ∨ 0 + 4 = (4 * j + 1) ∨ (0 % 2 = 0 ∧ 2 ≤ 0 ∧ 0 + 7 ≤ (4 * j + 1)) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  first | rfl | (exfalso; omega)

theorem HAX_0 (j d : ℕ) :
    tb (decide ((d + 1) = (4 * j) ∨ (d + 1) + 1 = (4 * j) ∨ ((d + 1) % 2 = 0 ∧ 2 ≤ (d + 1) ∧ (d + 1) + 6 ≤ (4 * j)))) ((decide (d = (4 * j) ∨ d + 1 = (4 * j) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 6 ≤ (4 * j)))).toNat +
      (decide ((d + 2) = (4 * j) ∨ (d + 2) + 1 = (4 * j) ∨ ((d + 2) % 2 = 0 ∧ 2 ≤ (d + 2) ∧ (d + 2) + 6 ≤ (4 * j)))).toNat +
      (decide ((d + 2) ≤ (4 * j) ∧ ((d + 2) % 2 = 0 ∨ (4 * j) < (d + 2) + 2))).toNat +
      (decide ((d + 2) ≤ (4 * j) ∧ ((d + 2) % 2 = 0 ∨ (4 * j) < (d + 2) + 2))).toNat) =
      decide ((d + 1) = (4 * j + 1) ∨ (d + 1) + 1 = (4 * j + 1) ∨ (d + 1) + 4 = (4 * j + 1) ∨ ((d + 1) % 2 = 0 ∧ 2 ≤ (d + 1) ∧ (d + 1) + 7 ≤ (4 * j + 1))) := by
  by_cases h0 : (d + 1) = (4 * j) ∨ (d + 1) + 1 = (4 * j) ∨ ((d + 1) % 2 = 0 ∧ 2 ≤ (d + 1) ∧ (d + 1) + 6 ≤ (4 * j)) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : d = (4 * j) ∨ d + 1 = (4 * j) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 6 ≤ (4 * j)) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : (d + 2) = (4 * j) ∨ (d + 2) + 1 = (4 * j) ∨ ((d + 2) % 2 = 0 ∧ 2 ≤ (d + 2) ∧ (d + 2) + 6 ≤ (4 * j)) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : (d + 2) ≤ (4 * j) ∧ ((d + 2) % 2 = 0 ∨ (4 * j) < (d + 2) + 2) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  by_cases h4 : (d + 1) = (4 * j + 1) ∨ (d + 1) + 1 = (4 * j + 1) ∨ (d + 1) + 4 = (4 * j + 1) ∨ ((d + 1) % 2 = 0 ∧ 2 ≤ (d + 1) ∧ (d + 1) + 7 ≤ (4 * j + 1)) <;>
    (first | rw [decide_eq_true h4] | rw [decide_eq_false h4]) <;>
  first | rfl | (exfalso; omega)

theorem HD0_0 (j : ℕ) :
    tb (decide ((2 * 0 + 2) ≤ (4 * j) ∧ ((2 * 0 + 2) % 2 = 0 ∨ (4 * j) < (2 * 0 + 2) + 2))) ((decide ((2 * 0 + 1) = (4 * j) ∨ (2 * 0 + 1) + 1 = (4 * j) ∨ ((2 * 0 + 1) % 2 = 0 ∧ 2 ≤ (2 * 0 + 1) ∧ (2 * 0 + 1) + 6 ≤ (4 * j)))).toNat +
      (decide ((2 * 0 + 3) ≤ (4 * j) ∧ ((2 * 0 + 3) % 2 = 0 ∨ (4 * j) < (2 * 0 + 3) + 2))).toNat +
      (decide ((2 * 0 + 1) = (4 * j) ∨ (2 * 0 + 1) + 1 = (4 * j) ∨ ((2 * 0 + 1) % 2 = 0 ∧ 2 ≤ (2 * 0 + 1) ∧ (2 * 0 + 1) + 6 ≤ (4 * j)))).toNat +
      (decide ((2 * 0 + 3) ≤ (4 * j) ∧ ((2 * 0 + 3) % 2 = 0 ∨ (4 * j) < (2 * 0 + 3) + 2))).toNat) =
      decide ((2 * 0 + 2) ≤ (4 * j + 1) ∧ ((2 * 0 + 2) % 2 = 0 ∨ (4 * j + 1) < (2 * 0 + 2) + 2)) := by
  by_cases h0 : (2 * 0 + 2) ≤ (4 * j) ∧ ((2 * 0 + 2) % 2 = 0 ∨ (4 * j) < (2 * 0 + 2) + 2) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : (2 * 0 + 1) = (4 * j) ∨ (2 * 0 + 1) + 1 = (4 * j) ∨ ((2 * 0 + 1) % 2 = 0 ∧ 2 ≤ (2 * 0 + 1) ∧ (2 * 0 + 1) + 6 ≤ (4 * j)) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : (2 * 0 + 3) ≤ (4 * j) ∧ ((2 * 0 + 3) % 2 = 0 ∨ (4 * j) < (2 * 0 + 3) + 2) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : (2 * 0 + 2) ≤ (4 * j + 1) ∧ ((2 * 0 + 2) % 2 = 0 ∨ (4 * j + 1) < (2 * 0 + 2) + 2) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  first | rfl | (exfalso; omega)

theorem HD1_0 (j m : ℕ) :
    tb (decide ((2 * (m + 1) + 2) ≤ (4 * j) ∧ ((2 * (m + 1) + 2) % 2 = 0 ∨ (4 * j) < (2 * (m + 1) + 2) + 2))) ((decide ((2 * (m + 1) + 1) ≤ (4 * j) ∧ ((2 * (m + 1) + 1) % 2 = 0 ∨ (4 * j) < (2 * (m + 1) + 1) + 2))).toNat +
      (decide ((2 * (m + 1) + 3) ≤ (4 * j) ∧ ((2 * (m + 1) + 3) % 2 = 0 ∨ (4 * j) < (2 * (m + 1) + 3) + 2))).toNat +
      (decide ((2 * (m + 1) + 1) ≤ (4 * j) ∧ ((2 * (m + 1) + 1) % 2 = 0 ∨ (4 * j) < (2 * (m + 1) + 1) + 2))).toNat +
      (decide ((2 * (m + 1) + 3) ≤ (4 * j) ∧ ((2 * (m + 1) + 3) % 2 = 0 ∨ (4 * j) < (2 * (m + 1) + 3) + 2))).toNat) =
      decide ((2 * (m + 1) + 2) ≤ (4 * j + 1) ∧ ((2 * (m + 1) + 2) % 2 = 0 ∨ (4 * j + 1) < (2 * (m + 1) + 2) + 2)) := by
  by_cases h0 : (2 * (m + 1) + 2) ≤ (4 * j) ∧ ((2 * (m + 1) + 2) % 2 = 0 ∨ (4 * j) < (2 * (m + 1) + 2) + 2) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : (2 * (m + 1) + 1) ≤ (4 * j) ∧ ((2 * (m + 1) + 1) % 2 = 0 ∨ (4 * j) < (2 * (m + 1) + 1) + 2) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : (2 * (m + 1) + 3) ≤ (4 * j) ∧ ((2 * (m + 1) + 3) % 2 = 0 ∨ (4 * j) < (2 * (m + 1) + 3) + 2) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : (2 * (m + 1) + 2) ≤ (4 * j + 1) ∧ ((2 * (m + 1) + 2) % 2 = 0 ∨ (4 * j + 1) < (2 * (m + 1) + 2) + 2) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  first | rfl | (exfalso; omega)

theorem HO0_0 (j k : ℕ) :
    tb (decide ((2 * 0 + 3 + k) ≤ (4 * j) ∧ ((2 * 0 + 3 + k) % 2 = 0 ∨ (4 * j) < (2 * 0 + 3 + k) + 2))) ((decide ((2 * 0 + 2 + k) ≤ (4 * j) ∧ ((2 * 0 + 2 + k) % 2 = 0 ∨ (4 * j) < (2 * 0 + 2 + k) + 2))).toNat +
      (decide ((2 * 0 + 4 + k) ≤ (4 * j) ∧ ((2 * 0 + 4 + k) % 2 = 0 ∨ (4 * j) < (2 * 0 + 4 + k) + 2))).toNat +
      (decide ((2 * 0 + 2 + k) = (4 * j) ∨ (2 * 0 + 2 + k) + 1 = (4 * j) ∨ ((2 * 0 + 2 + k) % 2 = 0 ∧ 2 ≤ (2 * 0 + 2 + k) ∧ (2 * 0 + 2 + k) + 6 ≤ (4 * j)))).toNat +
      (decide ((2 * 0 + 4 + k) ≤ (4 * j) ∧ ((2 * 0 + 4 + k) % 2 = 0 ∨ (4 * j) < (2 * 0 + 4 + k) + 2))).toNat) =
      decide ((2 * 0 + 3 + k) ≤ (4 * j + 1) ∧ ((2 * 0 + 3 + k) % 2 = 0 ∨ (4 * j + 1) < (2 * 0 + 3 + k) + 2)) := by
  by_cases h0 : (2 * 0 + 3 + k) ≤ (4 * j) ∧ ((2 * 0 + 3 + k) % 2 = 0 ∨ (4 * j) < (2 * 0 + 3 + k) + 2) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : (2 * 0 + 2 + k) ≤ (4 * j) ∧ ((2 * 0 + 2 + k) % 2 = 0 ∨ (4 * j) < (2 * 0 + 2 + k) + 2) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : (2 * 0 + 4 + k) ≤ (4 * j) ∧ ((2 * 0 + 4 + k) % 2 = 0 ∨ (4 * j) < (2 * 0 + 4 + k) + 2) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : (2 * 0 + 2 + k) = (4 * j) ∨ (2 * 0 + 2 + k) + 1 = (4 * j) ∨ ((2 * 0 + 2 + k) % 2 = 0 ∧ 2 ≤ (2 * 0 + 2 + k) ∧ (2 * 0 + 2 + k) + 6 ≤ (4 * j)) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  by_cases h4 : (2 * 0 + 3 + k) ≤ (4 * j + 1) ∧ ((2 * 0 + 3 + k) % 2 = 0 ∨ (4 * j + 1) < (2 * 0 + 3 + k) + 2) <;>
    (first | rw [decide_eq_true h4] | rw [decide_eq_false h4]) <;>
  first | rfl | (exfalso; omega)

theorem HO1_0 (j m k : ℕ) :
    tb (decide ((2 * (m + 1) + 3 + k) ≤ (4 * j) ∧ ((2 * (m + 1) + 3 + k) % 2 = 0 ∨ (4 * j) < (2 * (m + 1) + 3 + k) + 2))) ((decide ((2 * (m + 1) + 2 + k) ≤ (4 * j) ∧ ((2 * (m + 1) + 2 + k) % 2 = 0 ∨ (4 * j) < (2 * (m + 1) + 2 + k) + 2))).toNat +
      (decide ((2 * (m + 1) + 4 + k) ≤ (4 * j) ∧ ((2 * (m + 1) + 4 + k) % 2 = 0 ∨ (4 * j) < (2 * (m + 1) + 4 + k) + 2))).toNat +
      (decide ((2 * (m + 1) + 2 + k) ≤ (4 * j) ∧ ((2 * (m + 1) + 2 + k) % 2 = 0 ∨ (4 * j) < (2 * (m + 1) + 2 + k) + 2))).toNat +
      (decide ((2 * (m + 1) + 4 + k) ≤ (4 * j) ∧ ((2 * (m + 1) + 4 + k) % 2 = 0 ∨ (4 * j) < (2 * (m + 1) + 4 + k) + 2))).toNat) =
      decide ((2 * (m + 1) + 3 + k) ≤ (4 * j + 1) ∧ ((2 * (m + 1) + 3 + k) % 2 = 0 ∨ (4 * j + 1) < (2 * (m + 1) + 3 + k) + 2)) := by
  by_cases h0 : (2 * (m + 1) + 3 + k) ≤ (4 * j) ∧ ((2 * (m + 1) + 3 + k) % 2 = 0 ∨ (4 * j) < (2 * (m + 1) + 3 + k) + 2) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : (2 * (m + 1) + 2 + k) ≤ (4 * j) ∧ ((2 * (m + 1) + 2 + k) % 2 = 0 ∨ (4 * j) < (2 * (m + 1) + 2 + k) + 2) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : (2 * (m + 1) + 4 + k) ≤ (4 * j) ∧ ((2 * (m + 1) + 4 + k) % 2 = 0 ∨ (4 * j) < (2 * (m + 1) + 4 + k) + 2) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : (2 * (m + 1) + 3 + k) ≤ (4 * j + 1) ∧ ((2 * (m + 1) + 3 + k) % 2 = 0 ∨ (4 * j + 1) < (2 * (m + 1) + 3 + k) + 2) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  first | rfl | (exfalso; omega)

theorem T_0 (j : ℕ) : stp (P0 j) = P1 j :=
  radial2 (pat (fun d => d = (4 * j) ∨ d + 1 = (4 * j) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 6 ≤ (4 * j)))
      (fun d => d ≤ (4 * j) ∧ (d % 2 = 0 ∨ (4 * j) < d + 2)))
    (pat (fun d => d = (4 * j + 1) ∨ d + 1 = (4 * j + 1) ∨ d + 4 = (4 * j + 1) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 7 ≤ (4 * j + 1)))
      (fun d => d ≤ (4 * j + 1) ∧ (d % 2 = 0 ∨ (4 * j + 1) < d + 2)))  (H0_0 j) (HAX_0 j)
    (fun m => by
      cases m with
      | zero => exact HD0_0 j
      | succ m => exact HD1_0 j m)
    (fun m k => by
      cases m with
      | zero => exact HO0_0 j k
      | succ m => exact HO1_0 j m k)

theorem H0_1 (j : ℕ) :
    tb (decide (0 = (4 * j + 1) ∨ 0 + 1 = (4 * j + 1) ∨ 0 + 4 = (4 * j + 1) ∨ (0 % 2 = 0 ∧ 2 ≤ 0 ∧ 0 + 7 ≤ (4 * j + 1)))) ((decide (1 = (4 * j + 1) ∨ 1 + 1 = (4 * j + 1) ∨ 1 + 4 = (4 * j + 1) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 7 ≤ (4 * j + 1)))).toNat +
      (decide (1 = (4 * j + 1) ∨ 1 + 1 = (4 * j + 1) ∨ 1 + 4 = (4 * j + 1) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 7 ≤ (4 * j + 1)))).toNat +
      (decide (1 = (4 * j + 1) ∨ 1 + 1 = (4 * j + 1) ∨ 1 + 4 = (4 * j + 1) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 7 ≤ (4 * j + 1)))).toNat +
      (decide (1 = (4 * j + 1) ∨ 1 + 1 = (4 * j + 1) ∨ 1 + 4 = (4 * j + 1) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 7 ≤ (4 * j + 1)))).toNat) =
      decide (0 = (4 * j + 2) ∨ 0 + 1 = (4 * j + 2) ∨ 0 + 4 = (4 * j + 2) ∨ 0 + 5 = (4 * j + 2) ∨ (0 % 2 = 0 ∧ 2 ≤ 0 ∧ 0 + 6 ≤ (4 * j + 2))) := by
  by_cases h0 : 0 = (4 * j + 1) ∨ 0 + 1 = (4 * j + 1) ∨ 0 + 4 = (4 * j + 1) ∨ (0 % 2 = 0 ∧ 2 ≤ 0 ∧ 0 + 7 ≤ (4 * j + 1)) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : 1 = (4 * j + 1) ∨ 1 + 1 = (4 * j + 1) ∨ 1 + 4 = (4 * j + 1) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 7 ≤ (4 * j + 1)) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : 0 = (4 * j + 2) ∨ 0 + 1 = (4 * j + 2) ∨ 0 + 4 = (4 * j + 2) ∨ 0 + 5 = (4 * j + 2) ∨ (0 % 2 = 0 ∧ 2 ≤ 0 ∧ 0 + 6 ≤ (4 * j + 2)) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  first | rfl | (exfalso; omega)

theorem HAX_1 (j d : ℕ) :
    tb (decide ((d + 1) = (4 * j + 1) ∨ (d + 1) + 1 = (4 * j + 1) ∨ (d + 1) + 4 = (4 * j + 1) ∨ ((d + 1) % 2 = 0 ∧ 2 ≤ (d + 1) ∧ (d + 1) + 7 ≤ (4 * j + 1)))) ((decide (d = (4 * j + 1) ∨ d + 1 = (4 * j + 1) ∨ d + 4 = (4 * j + 1) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 7 ≤ (4 * j + 1)))).toNat +
      (decide ((d + 2) = (4 * j + 1) ∨ (d + 2) + 1 = (4 * j + 1) ∨ (d + 2) + 4 = (4 * j + 1) ∨ ((d + 2) % 2 = 0 ∧ 2 ≤ (d + 2) ∧ (d + 2) + 7 ≤ (4 * j + 1)))).toNat +
      (decide ((d + 2) ≤ (4 * j + 1) ∧ ((d + 2) % 2 = 0 ∨ (4 * j + 1) < (d + 2) + 2))).toNat +
      (decide ((d + 2) ≤ (4 * j + 1) ∧ ((d + 2) % 2 = 0 ∨ (4 * j + 1) < (d + 2) + 2))).toNat) =
      decide ((d + 1) = (4 * j + 2) ∨ (d + 1) + 1 = (4 * j + 2) ∨ (d + 1) + 4 = (4 * j + 2) ∨ (d + 1) + 5 = (4 * j + 2) ∨ ((d + 1) % 2 = 0 ∧ 2 ≤ (d + 1) ∧ (d + 1) + 6 ≤ (4 * j + 2))) := by
  by_cases h0 : (d + 1) = (4 * j + 1) ∨ (d + 1) + 1 = (4 * j + 1) ∨ (d + 1) + 4 = (4 * j + 1) ∨ ((d + 1) % 2 = 0 ∧ 2 ≤ (d + 1) ∧ (d + 1) + 7 ≤ (4 * j + 1)) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : d = (4 * j + 1) ∨ d + 1 = (4 * j + 1) ∨ d + 4 = (4 * j + 1) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 7 ≤ (4 * j + 1)) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : (d + 2) = (4 * j + 1) ∨ (d + 2) + 1 = (4 * j + 1) ∨ (d + 2) + 4 = (4 * j + 1) ∨ ((d + 2) % 2 = 0 ∧ 2 ≤ (d + 2) ∧ (d + 2) + 7 ≤ (4 * j + 1)) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : (d + 2) ≤ (4 * j + 1) ∧ ((d + 2) % 2 = 0 ∨ (4 * j + 1) < (d + 2) + 2) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  by_cases h4 : (d + 1) = (4 * j + 2) ∨ (d + 1) + 1 = (4 * j + 2) ∨ (d + 1) + 4 = (4 * j + 2) ∨ (d + 1) + 5 = (4 * j + 2) ∨ ((d + 1) % 2 = 0 ∧ 2 ≤ (d + 1) ∧ (d + 1) + 6 ≤ (4 * j + 2)) <;>
    (first | rw [decide_eq_true h4] | rw [decide_eq_false h4]) <;>
  first | rfl | (exfalso; omega)

theorem HD0_1 (j : ℕ) :
    tb (decide ((2 * 0 + 2) ≤ (4 * j + 1) ∧ ((2 * 0 + 2) % 2 = 0 ∨ (4 * j + 1) < (2 * 0 + 2) + 2))) ((decide ((2 * 0 + 1) = (4 * j + 1) ∨ (2 * 0 + 1) + 1 = (4 * j + 1) ∨ (2 * 0 + 1) + 4 = (4 * j + 1) ∨ ((2 * 0 + 1) % 2 = 0 ∧ 2 ≤ (2 * 0 + 1) ∧ (2 * 0 + 1) + 7 ≤ (4 * j + 1)))).toNat +
      (decide ((2 * 0 + 3) ≤ (4 * j + 1) ∧ ((2 * 0 + 3) % 2 = 0 ∨ (4 * j + 1) < (2 * 0 + 3) + 2))).toNat +
      (decide ((2 * 0 + 1) = (4 * j + 1) ∨ (2 * 0 + 1) + 1 = (4 * j + 1) ∨ (2 * 0 + 1) + 4 = (4 * j + 1) ∨ ((2 * 0 + 1) % 2 = 0 ∧ 2 ≤ (2 * 0 + 1) ∧ (2 * 0 + 1) + 7 ≤ (4 * j + 1)))).toNat +
      (decide ((2 * 0 + 3) ≤ (4 * j + 1) ∧ ((2 * 0 + 3) % 2 = 0 ∨ (4 * j + 1) < (2 * 0 + 3) + 2))).toNat) =
      decide ((2 * 0 + 2) ≤ (4 * j + 2) ∧ ((2 * 0 + 2) % 2 = 0 ∨ (4 * j + 2) < (2 * 0 + 2) + 2)) := by
  by_cases h0 : (2 * 0 + 2) ≤ (4 * j + 1) ∧ ((2 * 0 + 2) % 2 = 0 ∨ (4 * j + 1) < (2 * 0 + 2) + 2) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : (2 * 0 + 1) = (4 * j + 1) ∨ (2 * 0 + 1) + 1 = (4 * j + 1) ∨ (2 * 0 + 1) + 4 = (4 * j + 1) ∨ ((2 * 0 + 1) % 2 = 0 ∧ 2 ≤ (2 * 0 + 1) ∧ (2 * 0 + 1) + 7 ≤ (4 * j + 1)) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : (2 * 0 + 3) ≤ (4 * j + 1) ∧ ((2 * 0 + 3) % 2 = 0 ∨ (4 * j + 1) < (2 * 0 + 3) + 2) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : (2 * 0 + 2) ≤ (4 * j + 2) ∧ ((2 * 0 + 2) % 2 = 0 ∨ (4 * j + 2) < (2 * 0 + 2) + 2) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  first | rfl | (exfalso; omega)

theorem HD1_1 (j m : ℕ) :
    tb (decide ((2 * (m + 1) + 2) ≤ (4 * j + 1) ∧ ((2 * (m + 1) + 2) % 2 = 0 ∨ (4 * j + 1) < (2 * (m + 1) + 2) + 2))) ((decide ((2 * (m + 1) + 1) ≤ (4 * j + 1) ∧ ((2 * (m + 1) + 1) % 2 = 0 ∨ (4 * j + 1) < (2 * (m + 1) + 1) + 2))).toNat +
      (decide ((2 * (m + 1) + 3) ≤ (4 * j + 1) ∧ ((2 * (m + 1) + 3) % 2 = 0 ∨ (4 * j + 1) < (2 * (m + 1) + 3) + 2))).toNat +
      (decide ((2 * (m + 1) + 1) ≤ (4 * j + 1) ∧ ((2 * (m + 1) + 1) % 2 = 0 ∨ (4 * j + 1) < (2 * (m + 1) + 1) + 2))).toNat +
      (decide ((2 * (m + 1) + 3) ≤ (4 * j + 1) ∧ ((2 * (m + 1) + 3) % 2 = 0 ∨ (4 * j + 1) < (2 * (m + 1) + 3) + 2))).toNat) =
      decide ((2 * (m + 1) + 2) ≤ (4 * j + 2) ∧ ((2 * (m + 1) + 2) % 2 = 0 ∨ (4 * j + 2) < (2 * (m + 1) + 2) + 2)) := by
  by_cases h0 : (2 * (m + 1) + 2) ≤ (4 * j + 1) ∧ ((2 * (m + 1) + 2) % 2 = 0 ∨ (4 * j + 1) < (2 * (m + 1) + 2) + 2) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : (2 * (m + 1) + 1) ≤ (4 * j + 1) ∧ ((2 * (m + 1) + 1) % 2 = 0 ∨ (4 * j + 1) < (2 * (m + 1) + 1) + 2) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : (2 * (m + 1) + 3) ≤ (4 * j + 1) ∧ ((2 * (m + 1) + 3) % 2 = 0 ∨ (4 * j + 1) < (2 * (m + 1) + 3) + 2) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : (2 * (m + 1) + 2) ≤ (4 * j + 2) ∧ ((2 * (m + 1) + 2) % 2 = 0 ∨ (4 * j + 2) < (2 * (m + 1) + 2) + 2) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  first | rfl | (exfalso; omega)

theorem HO0_1 (j k : ℕ) :
    tb (decide ((2 * 0 + 3 + k) ≤ (4 * j + 1) ∧ ((2 * 0 + 3 + k) % 2 = 0 ∨ (4 * j + 1) < (2 * 0 + 3 + k) + 2))) ((decide ((2 * 0 + 2 + k) ≤ (4 * j + 1) ∧ ((2 * 0 + 2 + k) % 2 = 0 ∨ (4 * j + 1) < (2 * 0 + 2 + k) + 2))).toNat +
      (decide ((2 * 0 + 4 + k) ≤ (4 * j + 1) ∧ ((2 * 0 + 4 + k) % 2 = 0 ∨ (4 * j + 1) < (2 * 0 + 4 + k) + 2))).toNat +
      (decide ((2 * 0 + 2 + k) = (4 * j + 1) ∨ (2 * 0 + 2 + k) + 1 = (4 * j + 1) ∨ (2 * 0 + 2 + k) + 4 = (4 * j + 1) ∨ ((2 * 0 + 2 + k) % 2 = 0 ∧ 2 ≤ (2 * 0 + 2 + k) ∧ (2 * 0 + 2 + k) + 7 ≤ (4 * j + 1)))).toNat +
      (decide ((2 * 0 + 4 + k) ≤ (4 * j + 1) ∧ ((2 * 0 + 4 + k) % 2 = 0 ∨ (4 * j + 1) < (2 * 0 + 4 + k) + 2))).toNat) =
      decide ((2 * 0 + 3 + k) ≤ (4 * j + 2) ∧ ((2 * 0 + 3 + k) % 2 = 0 ∨ (4 * j + 2) < (2 * 0 + 3 + k) + 2)) := by
  by_cases h0 : (2 * 0 + 3 + k) ≤ (4 * j + 1) ∧ ((2 * 0 + 3 + k) % 2 = 0 ∨ (4 * j + 1) < (2 * 0 + 3 + k) + 2) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : (2 * 0 + 2 + k) ≤ (4 * j + 1) ∧ ((2 * 0 + 2 + k) % 2 = 0 ∨ (4 * j + 1) < (2 * 0 + 2 + k) + 2) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : (2 * 0 + 4 + k) ≤ (4 * j + 1) ∧ ((2 * 0 + 4 + k) % 2 = 0 ∨ (4 * j + 1) < (2 * 0 + 4 + k) + 2) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : (2 * 0 + 2 + k) = (4 * j + 1) ∨ (2 * 0 + 2 + k) + 1 = (4 * j + 1) ∨ (2 * 0 + 2 + k) + 4 = (4 * j + 1) ∨ ((2 * 0 + 2 + k) % 2 = 0 ∧ 2 ≤ (2 * 0 + 2 + k) ∧ (2 * 0 + 2 + k) + 7 ≤ (4 * j + 1)) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  by_cases h4 : (2 * 0 + 3 + k) ≤ (4 * j + 2) ∧ ((2 * 0 + 3 + k) % 2 = 0 ∨ (4 * j + 2) < (2 * 0 + 3 + k) + 2) <;>
    (first | rw [decide_eq_true h4] | rw [decide_eq_false h4]) <;>
  first | rfl | (exfalso; omega)

theorem HO1_1 (j m k : ℕ) :
    tb (decide ((2 * (m + 1) + 3 + k) ≤ (4 * j + 1) ∧ ((2 * (m + 1) + 3 + k) % 2 = 0 ∨ (4 * j + 1) < (2 * (m + 1) + 3 + k) + 2))) ((decide ((2 * (m + 1) + 2 + k) ≤ (4 * j + 1) ∧ ((2 * (m + 1) + 2 + k) % 2 = 0 ∨ (4 * j + 1) < (2 * (m + 1) + 2 + k) + 2))).toNat +
      (decide ((2 * (m + 1) + 4 + k) ≤ (4 * j + 1) ∧ ((2 * (m + 1) + 4 + k) % 2 = 0 ∨ (4 * j + 1) < (2 * (m + 1) + 4 + k) + 2))).toNat +
      (decide ((2 * (m + 1) + 2 + k) ≤ (4 * j + 1) ∧ ((2 * (m + 1) + 2 + k) % 2 = 0 ∨ (4 * j + 1) < (2 * (m + 1) + 2 + k) + 2))).toNat +
      (decide ((2 * (m + 1) + 4 + k) ≤ (4 * j + 1) ∧ ((2 * (m + 1) + 4 + k) % 2 = 0 ∨ (4 * j + 1) < (2 * (m + 1) + 4 + k) + 2))).toNat) =
      decide ((2 * (m + 1) + 3 + k) ≤ (4 * j + 2) ∧ ((2 * (m + 1) + 3 + k) % 2 = 0 ∨ (4 * j + 2) < (2 * (m + 1) + 3 + k) + 2)) := by
  by_cases h0 : (2 * (m + 1) + 3 + k) ≤ (4 * j + 1) ∧ ((2 * (m + 1) + 3 + k) % 2 = 0 ∨ (4 * j + 1) < (2 * (m + 1) + 3 + k) + 2) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : (2 * (m + 1) + 2 + k) ≤ (4 * j + 1) ∧ ((2 * (m + 1) + 2 + k) % 2 = 0 ∨ (4 * j + 1) < (2 * (m + 1) + 2 + k) + 2) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : (2 * (m + 1) + 4 + k) ≤ (4 * j + 1) ∧ ((2 * (m + 1) + 4 + k) % 2 = 0 ∨ (4 * j + 1) < (2 * (m + 1) + 4 + k) + 2) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : (2 * (m + 1) + 3 + k) ≤ (4 * j + 2) ∧ ((2 * (m + 1) + 3 + k) % 2 = 0 ∨ (4 * j + 2) < (2 * (m + 1) + 3 + k) + 2) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  first | rfl | (exfalso; omega)

theorem T_1 (j : ℕ) : stp (P1 j) = P2 j :=
  radial2 (pat (fun d => d = (4 * j + 1) ∨ d + 1 = (4 * j + 1) ∨ d + 4 = (4 * j + 1) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 7 ≤ (4 * j + 1)))
      (fun d => d ≤ (4 * j + 1) ∧ (d % 2 = 0 ∨ (4 * j + 1) < d + 2)))
    (pat (fun d => d = (4 * j + 2) ∨ d + 1 = (4 * j + 2) ∨ d + 4 = (4 * j + 2) ∨ d + 5 = (4 * j + 2) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 6 ≤ (4 * j + 2)))
      (fun d => d ≤ (4 * j + 2) ∧ (d % 2 = 0 ∨ (4 * j + 2) < d + 2)))  (H0_1 j) (HAX_1 j)
    (fun m => by
      cases m with
      | zero => exact HD0_1 j
      | succ m => exact HD1_1 j m)
    (fun m k => by
      cases m with
      | zero => exact HO0_1 j k
      | succ m => exact HO1_1 j m k)

theorem H0_2 (j : ℕ) :
    tb (decide (0 = (4 * j + 2) ∨ 0 + 1 = (4 * j + 2) ∨ 0 + 4 = (4 * j + 2) ∨ 0 + 5 = (4 * j + 2) ∨ (0 % 2 = 0 ∧ 2 ≤ 0 ∧ 0 + 6 ≤ (4 * j + 2)))) ((decide (1 = (4 * j + 2) ∨ 1 + 1 = (4 * j + 2) ∨ 1 + 4 = (4 * j + 2) ∨ 1 + 5 = (4 * j + 2) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 6 ≤ (4 * j + 2)))).toNat +
      (decide (1 = (4 * j + 2) ∨ 1 + 1 = (4 * j + 2) ∨ 1 + 4 = (4 * j + 2) ∨ 1 + 5 = (4 * j + 2) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 6 ≤ (4 * j + 2)))).toNat +
      (decide (1 = (4 * j + 2) ∨ 1 + 1 = (4 * j + 2) ∨ 1 + 4 = (4 * j + 2) ∨ 1 + 5 = (4 * j + 2) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 6 ≤ (4 * j + 2)))).toNat +
      (decide (1 = (4 * j + 2) ∨ 1 + 1 = (4 * j + 2) ∨ 1 + 4 = (4 * j + 2) ∨ 1 + 5 = (4 * j + 2) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 6 ≤ (4 * j + 2)))).toNat) =
      decide (0 = (4 * j + 3) ∨ 0 + 1 = (4 * j + 3) ∨ (0 % 2 = 0 ∧ 2 ≤ 0 ∧ 0 + 5 ≤ (4 * j + 3))) := by
  by_cases h0 : 0 = (4 * j + 2) ∨ 0 + 1 = (4 * j + 2) ∨ 0 + 4 = (4 * j + 2) ∨ 0 + 5 = (4 * j + 2) ∨ (0 % 2 = 0 ∧ 2 ≤ 0 ∧ 0 + 6 ≤ (4 * j + 2)) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : 1 = (4 * j + 2) ∨ 1 + 1 = (4 * j + 2) ∨ 1 + 4 = (4 * j + 2) ∨ 1 + 5 = (4 * j + 2) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 6 ≤ (4 * j + 2)) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : 0 = (4 * j + 3) ∨ 0 + 1 = (4 * j + 3) ∨ (0 % 2 = 0 ∧ 2 ≤ 0 ∧ 0 + 5 ≤ (4 * j + 3)) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  first | rfl | (exfalso; omega)

theorem HAX_2 (j d : ℕ) :
    tb (decide ((d + 1) = (4 * j + 2) ∨ (d + 1) + 1 = (4 * j + 2) ∨ (d + 1) + 4 = (4 * j + 2) ∨ (d + 1) + 5 = (4 * j + 2) ∨ ((d + 1) % 2 = 0 ∧ 2 ≤ (d + 1) ∧ (d + 1) + 6 ≤ (4 * j + 2)))) ((decide (d = (4 * j + 2) ∨ d + 1 = (4 * j + 2) ∨ d + 4 = (4 * j + 2) ∨ d + 5 = (4 * j + 2) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 6 ≤ (4 * j + 2)))).toNat +
      (decide ((d + 2) = (4 * j + 2) ∨ (d + 2) + 1 = (4 * j + 2) ∨ (d + 2) + 4 = (4 * j + 2) ∨ (d + 2) + 5 = (4 * j + 2) ∨ ((d + 2) % 2 = 0 ∧ 2 ≤ (d + 2) ∧ (d + 2) + 6 ≤ (4 * j + 2)))).toNat +
      (decide ((d + 2) ≤ (4 * j + 2) ∧ ((d + 2) % 2 = 0 ∨ (4 * j + 2) < (d + 2) + 2))).toNat +
      (decide ((d + 2) ≤ (4 * j + 2) ∧ ((d + 2) % 2 = 0 ∨ (4 * j + 2) < (d + 2) + 2))).toNat) =
      decide ((d + 1) = (4 * j + 3) ∨ (d + 1) + 1 = (4 * j + 3) ∨ ((d + 1) % 2 = 0 ∧ 2 ≤ (d + 1) ∧ (d + 1) + 5 ≤ (4 * j + 3))) := by
  by_cases h0 : (d + 1) = (4 * j + 2) ∨ (d + 1) + 1 = (4 * j + 2) ∨ (d + 1) + 4 = (4 * j + 2) ∨ (d + 1) + 5 = (4 * j + 2) ∨ ((d + 1) % 2 = 0 ∧ 2 ≤ (d + 1) ∧ (d + 1) + 6 ≤ (4 * j + 2)) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : d = (4 * j + 2) ∨ d + 1 = (4 * j + 2) ∨ d + 4 = (4 * j + 2) ∨ d + 5 = (4 * j + 2) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 6 ≤ (4 * j + 2)) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : (d + 2) = (4 * j + 2) ∨ (d + 2) + 1 = (4 * j + 2) ∨ (d + 2) + 4 = (4 * j + 2) ∨ (d + 2) + 5 = (4 * j + 2) ∨ ((d + 2) % 2 = 0 ∧ 2 ≤ (d + 2) ∧ (d + 2) + 6 ≤ (4 * j + 2)) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : (d + 2) ≤ (4 * j + 2) ∧ ((d + 2) % 2 = 0 ∨ (4 * j + 2) < (d + 2) + 2) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  by_cases h4 : (d + 1) = (4 * j + 3) ∨ (d + 1) + 1 = (4 * j + 3) ∨ ((d + 1) % 2 = 0 ∧ 2 ≤ (d + 1) ∧ (d + 1) + 5 ≤ (4 * j + 3)) <;>
    (first | rw [decide_eq_true h4] | rw [decide_eq_false h4]) <;>
  first | rfl | (exfalso; omega)

theorem HD0_2 (j : ℕ) :
    tb (decide ((2 * 0 + 2) ≤ (4 * j + 2) ∧ ((2 * 0 + 2) % 2 = 0 ∨ (4 * j + 2) < (2 * 0 + 2) + 2))) ((decide ((2 * 0 + 1) = (4 * j + 2) ∨ (2 * 0 + 1) + 1 = (4 * j + 2) ∨ (2 * 0 + 1) + 4 = (4 * j + 2) ∨ (2 * 0 + 1) + 5 = (4 * j + 2) ∨ ((2 * 0 + 1) % 2 = 0 ∧ 2 ≤ (2 * 0 + 1) ∧ (2 * 0 + 1) + 6 ≤ (4 * j + 2)))).toNat +
      (decide ((2 * 0 + 3) ≤ (4 * j + 2) ∧ ((2 * 0 + 3) % 2 = 0 ∨ (4 * j + 2) < (2 * 0 + 3) + 2))).toNat +
      (decide ((2 * 0 + 1) = (4 * j + 2) ∨ (2 * 0 + 1) + 1 = (4 * j + 2) ∨ (2 * 0 + 1) + 4 = (4 * j + 2) ∨ (2 * 0 + 1) + 5 = (4 * j + 2) ∨ ((2 * 0 + 1) % 2 = 0 ∧ 2 ≤ (2 * 0 + 1) ∧ (2 * 0 + 1) + 6 ≤ (4 * j + 2)))).toNat +
      (decide ((2 * 0 + 3) ≤ (4 * j + 2) ∧ ((2 * 0 + 3) % 2 = 0 ∨ (4 * j + 2) < (2 * 0 + 3) + 2))).toNat) =
      decide ((2 * 0 + 2) ≤ (4 * j + 3) ∧ ((2 * 0 + 2) % 2 = 0 ∨ (4 * j + 3) < (2 * 0 + 2) + 2)) := by
  by_cases h0 : (2 * 0 + 2) ≤ (4 * j + 2) ∧ ((2 * 0 + 2) % 2 = 0 ∨ (4 * j + 2) < (2 * 0 + 2) + 2) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : (2 * 0 + 1) = (4 * j + 2) ∨ (2 * 0 + 1) + 1 = (4 * j + 2) ∨ (2 * 0 + 1) + 4 = (4 * j + 2) ∨ (2 * 0 + 1) + 5 = (4 * j + 2) ∨ ((2 * 0 + 1) % 2 = 0 ∧ 2 ≤ (2 * 0 + 1) ∧ (2 * 0 + 1) + 6 ≤ (4 * j + 2)) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : (2 * 0 + 3) ≤ (4 * j + 2) ∧ ((2 * 0 + 3) % 2 = 0 ∨ (4 * j + 2) < (2 * 0 + 3) + 2) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : (2 * 0 + 2) ≤ (4 * j + 3) ∧ ((2 * 0 + 2) % 2 = 0 ∨ (4 * j + 3) < (2 * 0 + 2) + 2) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  first | rfl | (exfalso; omega)

theorem HD1_2 (j m : ℕ) :
    tb (decide ((2 * (m + 1) + 2) ≤ (4 * j + 2) ∧ ((2 * (m + 1) + 2) % 2 = 0 ∨ (4 * j + 2) < (2 * (m + 1) + 2) + 2))) ((decide ((2 * (m + 1) + 1) ≤ (4 * j + 2) ∧ ((2 * (m + 1) + 1) % 2 = 0 ∨ (4 * j + 2) < (2 * (m + 1) + 1) + 2))).toNat +
      (decide ((2 * (m + 1) + 3) ≤ (4 * j + 2) ∧ ((2 * (m + 1) + 3) % 2 = 0 ∨ (4 * j + 2) < (2 * (m + 1) + 3) + 2))).toNat +
      (decide ((2 * (m + 1) + 1) ≤ (4 * j + 2) ∧ ((2 * (m + 1) + 1) % 2 = 0 ∨ (4 * j + 2) < (2 * (m + 1) + 1) + 2))).toNat +
      (decide ((2 * (m + 1) + 3) ≤ (4 * j + 2) ∧ ((2 * (m + 1) + 3) % 2 = 0 ∨ (4 * j + 2) < (2 * (m + 1) + 3) + 2))).toNat) =
      decide ((2 * (m + 1) + 2) ≤ (4 * j + 3) ∧ ((2 * (m + 1) + 2) % 2 = 0 ∨ (4 * j + 3) < (2 * (m + 1) + 2) + 2)) := by
  by_cases h0 : (2 * (m + 1) + 2) ≤ (4 * j + 2) ∧ ((2 * (m + 1) + 2) % 2 = 0 ∨ (4 * j + 2) < (2 * (m + 1) + 2) + 2) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : (2 * (m + 1) + 1) ≤ (4 * j + 2) ∧ ((2 * (m + 1) + 1) % 2 = 0 ∨ (4 * j + 2) < (2 * (m + 1) + 1) + 2) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : (2 * (m + 1) + 3) ≤ (4 * j + 2) ∧ ((2 * (m + 1) + 3) % 2 = 0 ∨ (4 * j + 2) < (2 * (m + 1) + 3) + 2) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : (2 * (m + 1) + 2) ≤ (4 * j + 3) ∧ ((2 * (m + 1) + 2) % 2 = 0 ∨ (4 * j + 3) < (2 * (m + 1) + 2) + 2) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  first | rfl | (exfalso; omega)

theorem HO0_2 (j k : ℕ) :
    tb (decide ((2 * 0 + 3 + k) ≤ (4 * j + 2) ∧ ((2 * 0 + 3 + k) % 2 = 0 ∨ (4 * j + 2) < (2 * 0 + 3 + k) + 2))) ((decide ((2 * 0 + 2 + k) ≤ (4 * j + 2) ∧ ((2 * 0 + 2 + k) % 2 = 0 ∨ (4 * j + 2) < (2 * 0 + 2 + k) + 2))).toNat +
      (decide ((2 * 0 + 4 + k) ≤ (4 * j + 2) ∧ ((2 * 0 + 4 + k) % 2 = 0 ∨ (4 * j + 2) < (2 * 0 + 4 + k) + 2))).toNat +
      (decide ((2 * 0 + 2 + k) = (4 * j + 2) ∨ (2 * 0 + 2 + k) + 1 = (4 * j + 2) ∨ (2 * 0 + 2 + k) + 4 = (4 * j + 2) ∨ (2 * 0 + 2 + k) + 5 = (4 * j + 2) ∨ ((2 * 0 + 2 + k) % 2 = 0 ∧ 2 ≤ (2 * 0 + 2 + k) ∧ (2 * 0 + 2 + k) + 6 ≤ (4 * j + 2)))).toNat +
      (decide ((2 * 0 + 4 + k) ≤ (4 * j + 2) ∧ ((2 * 0 + 4 + k) % 2 = 0 ∨ (4 * j + 2) < (2 * 0 + 4 + k) + 2))).toNat) =
      decide ((2 * 0 + 3 + k) ≤ (4 * j + 3) ∧ ((2 * 0 + 3 + k) % 2 = 0 ∨ (4 * j + 3) < (2 * 0 + 3 + k) + 2)) := by
  by_cases h0 : (2 * 0 + 3 + k) ≤ (4 * j + 2) ∧ ((2 * 0 + 3 + k) % 2 = 0 ∨ (4 * j + 2) < (2 * 0 + 3 + k) + 2) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : (2 * 0 + 2 + k) ≤ (4 * j + 2) ∧ ((2 * 0 + 2 + k) % 2 = 0 ∨ (4 * j + 2) < (2 * 0 + 2 + k) + 2) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : (2 * 0 + 4 + k) ≤ (4 * j + 2) ∧ ((2 * 0 + 4 + k) % 2 = 0 ∨ (4 * j + 2) < (2 * 0 + 4 + k) + 2) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : (2 * 0 + 2 + k) = (4 * j + 2) ∨ (2 * 0 + 2 + k) + 1 = (4 * j + 2) ∨ (2 * 0 + 2 + k) + 4 = (4 * j + 2) ∨ (2 * 0 + 2 + k) + 5 = (4 * j + 2) ∨ ((2 * 0 + 2 + k) % 2 = 0 ∧ 2 ≤ (2 * 0 + 2 + k) ∧ (2 * 0 + 2 + k) + 6 ≤ (4 * j + 2)) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  by_cases h4 : (2 * 0 + 3 + k) ≤ (4 * j + 3) ∧ ((2 * 0 + 3 + k) % 2 = 0 ∨ (4 * j + 3) < (2 * 0 + 3 + k) + 2) <;>
    (first | rw [decide_eq_true h4] | rw [decide_eq_false h4]) <;>
  first | rfl | (exfalso; omega)

theorem HO1_2 (j m k : ℕ) :
    tb (decide ((2 * (m + 1) + 3 + k) ≤ (4 * j + 2) ∧ ((2 * (m + 1) + 3 + k) % 2 = 0 ∨ (4 * j + 2) < (2 * (m + 1) + 3 + k) + 2))) ((decide ((2 * (m + 1) + 2 + k) ≤ (4 * j + 2) ∧ ((2 * (m + 1) + 2 + k) % 2 = 0 ∨ (4 * j + 2) < (2 * (m + 1) + 2 + k) + 2))).toNat +
      (decide ((2 * (m + 1) + 4 + k) ≤ (4 * j + 2) ∧ ((2 * (m + 1) + 4 + k) % 2 = 0 ∨ (4 * j + 2) < (2 * (m + 1) + 4 + k) + 2))).toNat +
      (decide ((2 * (m + 1) + 2 + k) ≤ (4 * j + 2) ∧ ((2 * (m + 1) + 2 + k) % 2 = 0 ∨ (4 * j + 2) < (2 * (m + 1) + 2 + k) + 2))).toNat +
      (decide ((2 * (m + 1) + 4 + k) ≤ (4 * j + 2) ∧ ((2 * (m + 1) + 4 + k) % 2 = 0 ∨ (4 * j + 2) < (2 * (m + 1) + 4 + k) + 2))).toNat) =
      decide ((2 * (m + 1) + 3 + k) ≤ (4 * j + 3) ∧ ((2 * (m + 1) + 3 + k) % 2 = 0 ∨ (4 * j + 3) < (2 * (m + 1) + 3 + k) + 2)) := by
  by_cases h0 : (2 * (m + 1) + 3 + k) ≤ (4 * j + 2) ∧ ((2 * (m + 1) + 3 + k) % 2 = 0 ∨ (4 * j + 2) < (2 * (m + 1) + 3 + k) + 2) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : (2 * (m + 1) + 2 + k) ≤ (4 * j + 2) ∧ ((2 * (m + 1) + 2 + k) % 2 = 0 ∨ (4 * j + 2) < (2 * (m + 1) + 2 + k) + 2) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : (2 * (m + 1) + 4 + k) ≤ (4 * j + 2) ∧ ((2 * (m + 1) + 4 + k) % 2 = 0 ∨ (4 * j + 2) < (2 * (m + 1) + 4 + k) + 2) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : (2 * (m + 1) + 3 + k) ≤ (4 * j + 3) ∧ ((2 * (m + 1) + 3 + k) % 2 = 0 ∨ (4 * j + 3) < (2 * (m + 1) + 3 + k) + 2) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  first | rfl | (exfalso; omega)

theorem T_2 (j : ℕ) : stp (P2 j) = P3 j :=
  radial2 (pat (fun d => d = (4 * j + 2) ∨ d + 1 = (4 * j + 2) ∨ d + 4 = (4 * j + 2) ∨ d + 5 = (4 * j + 2) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 6 ≤ (4 * j + 2)))
      (fun d => d ≤ (4 * j + 2) ∧ (d % 2 = 0 ∨ (4 * j + 2) < d + 2)))
    (pat (fun d => d = (4 * j + 3) ∨ d + 1 = (4 * j + 3) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 5 ≤ (4 * j + 3)))
      (fun d => d ≤ (4 * j + 3) ∧ (d % 2 = 0 ∨ (4 * j + 3) < d + 2)))  (H0_2 j) (HAX_2 j)
    (fun m => by
      cases m with
      | zero => exact HD0_2 j
      | succ m => exact HD1_2 j m)
    (fun m k => by
      cases m with
      | zero => exact HO0_2 j k
      | succ m => exact HO1_2 j m k)

theorem H0_3 (j : ℕ) :
    tb (decide (0 = (4 * j + 3) ∨ 0 + 1 = (4 * j + 3) ∨ (0 % 2 = 0 ∧ 2 ≤ 0 ∧ 0 + 5 ≤ (4 * j + 3)))) ((decide (1 = (4 * j + 3) ∨ 1 + 1 = (4 * j + 3) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 5 ≤ (4 * j + 3)))).toNat +
      (decide (1 = (4 * j + 3) ∨ 1 + 1 = (4 * j + 3) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 5 ≤ (4 * j + 3)))).toNat +
      (decide (1 = (4 * j + 3) ∨ 1 + 1 = (4 * j + 3) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 5 ≤ (4 * j + 3)))).toNat +
      (decide (1 = (4 * j + 3) ∨ 1 + 1 = (4 * j + 3) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 5 ≤ (4 * j + 3)))).toNat) =
      decide (0 = (4 * (j + 1)) ∨ 0 + 1 = (4 * (j + 1)) ∨ (0 % 2 = 0 ∧ 2 ≤ 0 ∧ 0 + 6 ≤ (4 * (j + 1)))) := by
  by_cases h0 : 0 = (4 * j + 3) ∨ 0 + 1 = (4 * j + 3) ∨ (0 % 2 = 0 ∧ 2 ≤ 0 ∧ 0 + 5 ≤ (4 * j + 3)) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : 1 = (4 * j + 3) ∨ 1 + 1 = (4 * j + 3) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 5 ≤ (4 * j + 3)) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : 0 = (4 * (j + 1)) ∨ 0 + 1 = (4 * (j + 1)) ∨ (0 % 2 = 0 ∧ 2 ≤ 0 ∧ 0 + 6 ≤ (4 * (j + 1))) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  first | rfl | (exfalso; omega)

theorem HAX_3 (j d : ℕ) :
    tb (decide ((d + 1) = (4 * j + 3) ∨ (d + 1) + 1 = (4 * j + 3) ∨ ((d + 1) % 2 = 0 ∧ 2 ≤ (d + 1) ∧ (d + 1) + 5 ≤ (4 * j + 3)))) ((decide (d = (4 * j + 3) ∨ d + 1 = (4 * j + 3) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 5 ≤ (4 * j + 3)))).toNat +
      (decide ((d + 2) = (4 * j + 3) ∨ (d + 2) + 1 = (4 * j + 3) ∨ ((d + 2) % 2 = 0 ∧ 2 ≤ (d + 2) ∧ (d + 2) + 5 ≤ (4 * j + 3)))).toNat +
      (decide ((d + 2) ≤ (4 * j + 3) ∧ ((d + 2) % 2 = 0 ∨ (4 * j + 3) < (d + 2) + 2))).toNat +
      (decide ((d + 2) ≤ (4 * j + 3) ∧ ((d + 2) % 2 = 0 ∨ (4 * j + 3) < (d + 2) + 2))).toNat) =
      decide ((d + 1) = (4 * (j + 1)) ∨ (d + 1) + 1 = (4 * (j + 1)) ∨ ((d + 1) % 2 = 0 ∧ 2 ≤ (d + 1) ∧ (d + 1) + 6 ≤ (4 * (j + 1)))) := by
  by_cases h0 : (d + 1) = (4 * j + 3) ∨ (d + 1) + 1 = (4 * j + 3) ∨ ((d + 1) % 2 = 0 ∧ 2 ≤ (d + 1) ∧ (d + 1) + 5 ≤ (4 * j + 3)) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : d = (4 * j + 3) ∨ d + 1 = (4 * j + 3) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 5 ≤ (4 * j + 3)) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : (d + 2) = (4 * j + 3) ∨ (d + 2) + 1 = (4 * j + 3) ∨ ((d + 2) % 2 = 0 ∧ 2 ≤ (d + 2) ∧ (d + 2) + 5 ≤ (4 * j + 3)) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : (d + 2) ≤ (4 * j + 3) ∧ ((d + 2) % 2 = 0 ∨ (4 * j + 3) < (d + 2) + 2) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  by_cases h4 : (d + 1) = (4 * (j + 1)) ∨ (d + 1) + 1 = (4 * (j + 1)) ∨ ((d + 1) % 2 = 0 ∧ 2 ≤ (d + 1) ∧ (d + 1) + 6 ≤ (4 * (j + 1))) <;>
    (first | rw [decide_eq_true h4] | rw [decide_eq_false h4]) <;>
  first | rfl | (exfalso; omega)

theorem HD0_3 (j : ℕ) :
    tb (decide ((2 * 0 + 2) ≤ (4 * j + 3) ∧ ((2 * 0 + 2) % 2 = 0 ∨ (4 * j + 3) < (2 * 0 + 2) + 2))) ((decide ((2 * 0 + 1) = (4 * j + 3) ∨ (2 * 0 + 1) + 1 = (4 * j + 3) ∨ ((2 * 0 + 1) % 2 = 0 ∧ 2 ≤ (2 * 0 + 1) ∧ (2 * 0 + 1) + 5 ≤ (4 * j + 3)))).toNat +
      (decide ((2 * 0 + 3) ≤ (4 * j + 3) ∧ ((2 * 0 + 3) % 2 = 0 ∨ (4 * j + 3) < (2 * 0 + 3) + 2))).toNat +
      (decide ((2 * 0 + 1) = (4 * j + 3) ∨ (2 * 0 + 1) + 1 = (4 * j + 3) ∨ ((2 * 0 + 1) % 2 = 0 ∧ 2 ≤ (2 * 0 + 1) ∧ (2 * 0 + 1) + 5 ≤ (4 * j + 3)))).toNat +
      (decide ((2 * 0 + 3) ≤ (4 * j + 3) ∧ ((2 * 0 + 3) % 2 = 0 ∨ (4 * j + 3) < (2 * 0 + 3) + 2))).toNat) =
      decide ((2 * 0 + 2) ≤ (4 * (j + 1)) ∧ ((2 * 0 + 2) % 2 = 0 ∨ (4 * (j + 1)) < (2 * 0 + 2) + 2)) := by
  by_cases h0 : (2 * 0 + 2) ≤ (4 * j + 3) ∧ ((2 * 0 + 2) % 2 = 0 ∨ (4 * j + 3) < (2 * 0 + 2) + 2) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : (2 * 0 + 1) = (4 * j + 3) ∨ (2 * 0 + 1) + 1 = (4 * j + 3) ∨ ((2 * 0 + 1) % 2 = 0 ∧ 2 ≤ (2 * 0 + 1) ∧ (2 * 0 + 1) + 5 ≤ (4 * j + 3)) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : (2 * 0 + 3) ≤ (4 * j + 3) ∧ ((2 * 0 + 3) % 2 = 0 ∨ (4 * j + 3) < (2 * 0 + 3) + 2) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : (2 * 0 + 2) ≤ (4 * (j + 1)) ∧ ((2 * 0 + 2) % 2 = 0 ∨ (4 * (j + 1)) < (2 * 0 + 2) + 2) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  first | rfl | (exfalso; omega)

theorem HD1_3 (j m : ℕ) :
    tb (decide ((2 * (m + 1) + 2) ≤ (4 * j + 3) ∧ ((2 * (m + 1) + 2) % 2 = 0 ∨ (4 * j + 3) < (2 * (m + 1) + 2) + 2))) ((decide ((2 * (m + 1) + 1) ≤ (4 * j + 3) ∧ ((2 * (m + 1) + 1) % 2 = 0 ∨ (4 * j + 3) < (2 * (m + 1) + 1) + 2))).toNat +
      (decide ((2 * (m + 1) + 3) ≤ (4 * j + 3) ∧ ((2 * (m + 1) + 3) % 2 = 0 ∨ (4 * j + 3) < (2 * (m + 1) + 3) + 2))).toNat +
      (decide ((2 * (m + 1) + 1) ≤ (4 * j + 3) ∧ ((2 * (m + 1) + 1) % 2 = 0 ∨ (4 * j + 3) < (2 * (m + 1) + 1) + 2))).toNat +
      (decide ((2 * (m + 1) + 3) ≤ (4 * j + 3) ∧ ((2 * (m + 1) + 3) % 2 = 0 ∨ (4 * j + 3) < (2 * (m + 1) + 3) + 2))).toNat) =
      decide ((2 * (m + 1) + 2) ≤ (4 * (j + 1)) ∧ ((2 * (m + 1) + 2) % 2 = 0 ∨ (4 * (j + 1)) < (2 * (m + 1) + 2) + 2)) := by
  by_cases h0 : (2 * (m + 1) + 2) ≤ (4 * j + 3) ∧ ((2 * (m + 1) + 2) % 2 = 0 ∨ (4 * j + 3) < (2 * (m + 1) + 2) + 2) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : (2 * (m + 1) + 1) ≤ (4 * j + 3) ∧ ((2 * (m + 1) + 1) % 2 = 0 ∨ (4 * j + 3) < (2 * (m + 1) + 1) + 2) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : (2 * (m + 1) + 3) ≤ (4 * j + 3) ∧ ((2 * (m + 1) + 3) % 2 = 0 ∨ (4 * j + 3) < (2 * (m + 1) + 3) + 2) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : (2 * (m + 1) + 2) ≤ (4 * (j + 1)) ∧ ((2 * (m + 1) + 2) % 2 = 0 ∨ (4 * (j + 1)) < (2 * (m + 1) + 2) + 2) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  first | rfl | (exfalso; omega)

theorem HO0_3 (j k : ℕ) :
    tb (decide ((2 * 0 + 3 + k) ≤ (4 * j + 3) ∧ ((2 * 0 + 3 + k) % 2 = 0 ∨ (4 * j + 3) < (2 * 0 + 3 + k) + 2))) ((decide ((2 * 0 + 2 + k) ≤ (4 * j + 3) ∧ ((2 * 0 + 2 + k) % 2 = 0 ∨ (4 * j + 3) < (2 * 0 + 2 + k) + 2))).toNat +
      (decide ((2 * 0 + 4 + k) ≤ (4 * j + 3) ∧ ((2 * 0 + 4 + k) % 2 = 0 ∨ (4 * j + 3) < (2 * 0 + 4 + k) + 2))).toNat +
      (decide ((2 * 0 + 2 + k) = (4 * j + 3) ∨ (2 * 0 + 2 + k) + 1 = (4 * j + 3) ∨ ((2 * 0 + 2 + k) % 2 = 0 ∧ 2 ≤ (2 * 0 + 2 + k) ∧ (2 * 0 + 2 + k) + 5 ≤ (4 * j + 3)))).toNat +
      (decide ((2 * 0 + 4 + k) ≤ (4 * j + 3) ∧ ((2 * 0 + 4 + k) % 2 = 0 ∨ (4 * j + 3) < (2 * 0 + 4 + k) + 2))).toNat) =
      decide ((2 * 0 + 3 + k) ≤ (4 * (j + 1)) ∧ ((2 * 0 + 3 + k) % 2 = 0 ∨ (4 * (j + 1)) < (2 * 0 + 3 + k) + 2)) := by
  by_cases h0 : (2 * 0 + 3 + k) ≤ (4 * j + 3) ∧ ((2 * 0 + 3 + k) % 2 = 0 ∨ (4 * j + 3) < (2 * 0 + 3 + k) + 2) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : (2 * 0 + 2 + k) ≤ (4 * j + 3) ∧ ((2 * 0 + 2 + k) % 2 = 0 ∨ (4 * j + 3) < (2 * 0 + 2 + k) + 2) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : (2 * 0 + 4 + k) ≤ (4 * j + 3) ∧ ((2 * 0 + 4 + k) % 2 = 0 ∨ (4 * j + 3) < (2 * 0 + 4 + k) + 2) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : (2 * 0 + 2 + k) = (4 * j + 3) ∨ (2 * 0 + 2 + k) + 1 = (4 * j + 3) ∨ ((2 * 0 + 2 + k) % 2 = 0 ∧ 2 ≤ (2 * 0 + 2 + k) ∧ (2 * 0 + 2 + k) + 5 ≤ (4 * j + 3)) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  by_cases h4 : (2 * 0 + 3 + k) ≤ (4 * (j + 1)) ∧ ((2 * 0 + 3 + k) % 2 = 0 ∨ (4 * (j + 1)) < (2 * 0 + 3 + k) + 2) <;>
    (first | rw [decide_eq_true h4] | rw [decide_eq_false h4]) <;>
  first | rfl | (exfalso; omega)

theorem HO1_3 (j m k : ℕ) :
    tb (decide ((2 * (m + 1) + 3 + k) ≤ (4 * j + 3) ∧ ((2 * (m + 1) + 3 + k) % 2 = 0 ∨ (4 * j + 3) < (2 * (m + 1) + 3 + k) + 2))) ((decide ((2 * (m + 1) + 2 + k) ≤ (4 * j + 3) ∧ ((2 * (m + 1) + 2 + k) % 2 = 0 ∨ (4 * j + 3) < (2 * (m + 1) + 2 + k) + 2))).toNat +
      (decide ((2 * (m + 1) + 4 + k) ≤ (4 * j + 3) ∧ ((2 * (m + 1) + 4 + k) % 2 = 0 ∨ (4 * j + 3) < (2 * (m + 1) + 4 + k) + 2))).toNat +
      (decide ((2 * (m + 1) + 2 + k) ≤ (4 * j + 3) ∧ ((2 * (m + 1) + 2 + k) % 2 = 0 ∨ (4 * j + 3) < (2 * (m + 1) + 2 + k) + 2))).toNat +
      (decide ((2 * (m + 1) + 4 + k) ≤ (4 * j + 3) ∧ ((2 * (m + 1) + 4 + k) % 2 = 0 ∨ (4 * j + 3) < (2 * (m + 1) + 4 + k) + 2))).toNat) =
      decide ((2 * (m + 1) + 3 + k) ≤ (4 * (j + 1)) ∧ ((2 * (m + 1) + 3 + k) % 2 = 0 ∨ (4 * (j + 1)) < (2 * (m + 1) + 3 + k) + 2)) := by
  by_cases h0 : (2 * (m + 1) + 3 + k) ≤ (4 * j + 3) ∧ ((2 * (m + 1) + 3 + k) % 2 = 0 ∨ (4 * j + 3) < (2 * (m + 1) + 3 + k) + 2) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : (2 * (m + 1) + 2 + k) ≤ (4 * j + 3) ∧ ((2 * (m + 1) + 2 + k) % 2 = 0 ∨ (4 * j + 3) < (2 * (m + 1) + 2 + k) + 2) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : (2 * (m + 1) + 4 + k) ≤ (4 * j + 3) ∧ ((2 * (m + 1) + 4 + k) % 2 = 0 ∨ (4 * j + 3) < (2 * (m + 1) + 4 + k) + 2) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : (2 * (m + 1) + 3 + k) ≤ (4 * (j + 1)) ∧ ((2 * (m + 1) + 3 + k) % 2 = 0 ∨ (4 * (j + 1)) < (2 * (m + 1) + 3 + k) + 2) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  first | rfl | (exfalso; omega)

theorem T_3 (j : ℕ) : stp (P3 j) = P0 (j + 1) :=
  radial2 (pat (fun d => d = (4 * j + 3) ∨ d + 1 = (4 * j + 3) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 5 ≤ (4 * j + 3)))
      (fun d => d ≤ (4 * j + 3) ∧ (d % 2 = 0 ∨ (4 * j + 3) < d + 2)))
    (pat (fun d => d = (4 * (j + 1)) ∨ d + 1 = (4 * (j + 1)) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 6 ≤ (4 * (j + 1))))
      (fun d => d ≤ (4 * (j + 1)) ∧ (d % 2 = 0 ∨ (4 * (j + 1)) < d + 2)))  (H0_3 j) (HAX_3 j)
    (fun m => by
      cases m with
      | zero => exact HD0_3 j
      | succ m => exact HD1_3 j m)
    (fun m k => by
      cases m with
      | zero => exact HO0_3 j k
      | succ m => exact HO1_3 j m k)

theorem state_succ (n : ℕ) : state (n + 1) = stp (state n) := by
  funext x y
  rfl

theorem s0 : state (4 * 0) = P0 0 := by
  funext x y
  show decide (x = 0 ∧ y = 0) = pat _ _ (x.natAbs + y.natAbs) (min x.natAbs y.natAbs)
  rw [pat_eq]
  by_cases hxy : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := hxy
    rfl
  · rw [decide_eq_false hxy]
    split_ifs with h
    · exact (decide_eq_false (fun hh => by
        rcases hh with h1 | h1 | ⟨_, h1, _⟩ <;> omega)).symm
    · exact (decide_eq_false (fun hh => by
        obtain ⟨h1, _⟩ := hh
        omega)).symm

theorem st_four (j : ℕ) (h : state (4 * j) = P0 j) :
    state (4 * j + 1) = P1 j ∧ state (4 * j + 2) = P2 j ∧ state (4 * j + 3) = P3 j ∧
      state (4 * (j + 1)) = P0 (j + 1) := by
  have h1 : state (4 * j + 1) = P1 j := by
    rw [state_succ, h, T_0]
  have e2 : state (4 * j + 2) = stp (state (4 * j + 1)) := state_succ (4 * j + 1)
  have h2 : state (4 * j + 2) = P2 j := by
    rw [e2, h1, T_1]
  have e3 : state (4 * j + 3) = stp (state (4 * j + 2)) := state_succ (4 * j + 2)
  have h3 : state (4 * j + 3) = P3 j := by
    rw [e3, h2, T_2]
  have e4 : state (4 * (j + 1)) = stp (state (4 * j + 3)) := state_succ (4 * j + 3)
  have h4 : state (4 * (j + 1)) = P0 (j + 1) := by
    rw [e4, h3, T_3]
  exact ⟨h1, h2, h3, h4⟩

theorem st0 (j : ℕ) : state (4 * j) = P0 j := by
  induction j with
  | zero => exact s0
  | succ j ih => exact (st_four j ih).2.2.2

theorem st1 (j : ℕ) : state (4 * j + 1) = P1 j := (st_four j (st0 j)).1

theorem st2 (j : ℕ) : state (4 * j + 2) = P2 j := (st_four j (st0 j)).2.1

theorem st3 (j : ℕ) : state (4 * j + 3) = P3 j := (st_four j (st0 j)).2.2.1

theorem toNat_decide_mul (p : Prop) [Decidable p] (c : ℤ) :
    ((decide p).toNat : ℤ) * c = if p then c else 0 := by
  by_cases h : p <;> simp [h]

theorem a_of (n : ℕ) (A O : ℕ → Prop) [DecidablePred A] [DecidablePred O]
    (h : state n = fun x y => pat A O (x.natAbs + y.natAbs) (min x.natAbs y.natAbs)) :
    a n = ∑ d ∈ Finset.range (n + 1), (if A d then (2 : ℤ) ^ (n - d) else 0) := by
  unfold a
  rw [h]
  apply Finset.sum_congr rfl
  intro i hi
  show ((pat A O ((i : ℤ).natAbs + (0 : ℤ).natAbs)
    (min (i : ℤ).natAbs (0 : ℤ).natAbs)).toNat : ℤ) * 2 ^ (n - i) = _
  rw [show (i : ℤ).natAbs = i by omega, show (0 : ℤ).natAbs = 0 from rfl,
    Nat.min_zero, Nat.add_zero]
  exact toNat_decide_mul _ _

theorem sum_shift4 (F : ℕ → ℤ) (N : ℕ) :
    ∑ d ∈ Finset.range (N + 4), F d = F 0 + F 1 + F 2 + F 3 + ∑ d ∈ Finset.range N, F (d + 4) := by
  induction N with
  | zero => simp [Finset.sum_range_succ]
  | succ N ih =>
    rw [show N + 1 + 4 = (N + 4) + 1 by omega, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

theorem aS_0 (j : ℕ) : a (4 * j) =
    ∑ d ∈ Finset.range ((4 * j) + 1), (if d = (4 * j) ∨ d + 1 = (4 * j) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 6 ≤ (4 * j)) then (2 : ℤ) ^ ((4 * j) - d) else 0) :=
  a_of (4 * j) (fun d => d = (4 * j) ∨ d + 1 = (4 * j) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 6 ≤ (4 * j)))
    (fun d => d ≤ (4 * j) ∧ (d % 2 = 0 ∨ (4 * j) < d + 2)) (st0 j)

theorem sh_0 (j : ℕ) (hj : 6 ≤ 4 * j + 0) : a (4 * (j + 1)) = a (4 * j) + 5 * 2 ^ (4 * j) := by
  rw [aS_0 (j + 1), aS_0 j, show (4 * (j + 1)) + 1 = ((4 * j) + 1) + 4 by omega, sum_shift4]
  have f0 : (if 0 = (4 * (j + 1)) ∨ 0 + 1 = (4 * (j + 1)) ∨ (0 % 2 = 0 ∧ 2 ≤ 0 ∧ 0 + 6 ≤ (4 * (j + 1))) then (2 : ℤ) ^ ((4 * (j + 1)) - 0) else 0) = 0 := if_neg (by omega)
  have f1 : (if 1 = (4 * (j + 1)) ∨ 1 + 1 = (4 * (j + 1)) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 6 ≤ (4 * (j + 1))) then (2 : ℤ) ^ ((4 * (j + 1)) - 1) else 0) = 0 := if_neg (by omega)
  have f2 : (if 2 = (4 * (j + 1)) ∨ 2 + 1 = (4 * (j + 1)) ∨ (2 % 2 = 0 ∧ 2 ≤ 2 ∧ 2 + 6 ≤ (4 * (j + 1))) then (2 : ℤ) ^ ((4 * (j + 1)) - 2) else 0) = 4 * 2 ^ (4 * j) := by
    rw [if_pos (by omega), show (4 * (j + 1)) - 2 = (4 * j) + 2 by omega, pow_add]
    ring
  have f3 : (if 3 = (4 * (j + 1)) ∨ 3 + 1 = (4 * (j + 1)) ∨ (3 % 2 = 0 ∧ 2 ≤ 3 ∧ 3 + 6 ≤ (4 * (j + 1))) then (2 : ℤ) ^ ((4 * (j + 1)) - 3) else 0) = 0 := if_neg (by omega)
  have fs : ∀ d ∈ Finset.range ((4 * j) + 1),
      (if (d + 4) = (4 * (j + 1)) ∨ (d + 4) + 1 = (4 * (j + 1)) ∨ ((d + 4) % 2 = 0 ∧ 2 ≤ (d + 4) ∧ (d + 4) + 6 ≤ (4 * (j + 1))) then (2 : ℤ) ^ ((4 * (j + 1)) - (d + 4)) else 0) =
      (if d = (4 * j) ∨ d + 1 = (4 * j) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 6 ≤ (4 * j)) then (2 : ℤ) ^ ((4 * j) - d) else 0) + (if d = 0 then 2 ^ (4 * j) else 0) := by
    intro d hd
    have hd' := Finset.mem_range.mp hd
    rw [show (4 * (j + 1)) - (d + 4) = (4 * j) - d by omega]
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0
      rw [if_pos (by omega), if_neg (by omega), if_pos rfl]
      simp
    · by_cases hA : d = (4 * j) ∨ d + 1 = (4 * j) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 6 ≤ (4 * j))
      · rw [if_pos (by omega), if_pos hA, if_neg (by omega)]
        ring
      · rw [if_neg (by omega), if_neg hA, if_neg (by omega)]
        ring
  rw [f0, f1, f2, f3, Finset.sum_congr rfl fs, Finset.sum_add_distrib,
    Finset.sum_ite_eq' (Finset.range ((4 * j) + 1)) 0 (fun _ => (2 : ℤ) ^ (4 * j)),
    if_pos (Finset.mem_range.mpr (by omega))]
  ring

theorem aS_1 (j : ℕ) : a (4 * j + 1) =
    ∑ d ∈ Finset.range ((4 * j + 1) + 1), (if d = (4 * j + 1) ∨ d + 1 = (4 * j + 1) ∨ d + 4 = (4 * j + 1) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 7 ≤ (4 * j + 1)) then (2 : ℤ) ^ ((4 * j + 1) - d) else 0) :=
  a_of (4 * j + 1) (fun d => d = (4 * j + 1) ∨ d + 1 = (4 * j + 1) ∨ d + 4 = (4 * j + 1) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 7 ≤ (4 * j + 1)))
    (fun d => d ≤ (4 * j + 1) ∧ (d % 2 = 0 ∨ (4 * j + 1) < d + 2)) (st1 j)

theorem sh_1 (j : ℕ) (hj : 6 ≤ 4 * j + 1) : a (4 * (j + 1) + 1) = a (4 * j + 1) + 5 * 2 ^ (4 * j + 1) := by
  rw [aS_1 (j + 1), aS_1 j, show (4 * (j + 1) + 1) + 1 = ((4 * j + 1) + 1) + 4 by omega, sum_shift4]
  have f0 : (if 0 = (4 * (j + 1) + 1) ∨ 0 + 1 = (4 * (j + 1) + 1) ∨ 0 + 4 = (4 * (j + 1) + 1) ∨ (0 % 2 = 0 ∧ 2 ≤ 0 ∧ 0 + 7 ≤ (4 * (j + 1) + 1)) then (2 : ℤ) ^ ((4 * (j + 1) + 1) - 0) else 0) = 0 := if_neg (by omega)
  have f1 : (if 1 = (4 * (j + 1) + 1) ∨ 1 + 1 = (4 * (j + 1) + 1) ∨ 1 + 4 = (4 * (j + 1) + 1) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 7 ≤ (4 * (j + 1) + 1)) then (2 : ℤ) ^ ((4 * (j + 1) + 1) - 1) else 0) = 0 := if_neg (by omega)
  have f2 : (if 2 = (4 * (j + 1) + 1) ∨ 2 + 1 = (4 * (j + 1) + 1) ∨ 2 + 4 = (4 * (j + 1) + 1) ∨ (2 % 2 = 0 ∧ 2 ≤ 2 ∧ 2 + 7 ≤ (4 * (j + 1) + 1)) then (2 : ℤ) ^ ((4 * (j + 1) + 1) - 2) else 0) = 4 * 2 ^ (4 * j + 1) := by
    rw [if_pos (by omega), show (4 * (j + 1) + 1) - 2 = (4 * j + 1) + 2 by omega, pow_add]
    ring
  have f3 : (if 3 = (4 * (j + 1) + 1) ∨ 3 + 1 = (4 * (j + 1) + 1) ∨ 3 + 4 = (4 * (j + 1) + 1) ∨ (3 % 2 = 0 ∧ 2 ≤ 3 ∧ 3 + 7 ≤ (4 * (j + 1) + 1)) then (2 : ℤ) ^ ((4 * (j + 1) + 1) - 3) else 0) = 0 := if_neg (by omega)
  have fs : ∀ d ∈ Finset.range ((4 * j + 1) + 1),
      (if (d + 4) = (4 * (j + 1) + 1) ∨ (d + 4) + 1 = (4 * (j + 1) + 1) ∨ (d + 4) + 4 = (4 * (j + 1) + 1) ∨ ((d + 4) % 2 = 0 ∧ 2 ≤ (d + 4) ∧ (d + 4) + 7 ≤ (4 * (j + 1) + 1)) then (2 : ℤ) ^ ((4 * (j + 1) + 1) - (d + 4)) else 0) =
      (if d = (4 * j + 1) ∨ d + 1 = (4 * j + 1) ∨ d + 4 = (4 * j + 1) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 7 ≤ (4 * j + 1)) then (2 : ℤ) ^ ((4 * j + 1) - d) else 0) + (if d = 0 then 2 ^ (4 * j + 1) else 0) := by
    intro d hd
    have hd' := Finset.mem_range.mp hd
    rw [show (4 * (j + 1) + 1) - (d + 4) = (4 * j + 1) - d by omega]
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0
      rw [if_pos (by omega), if_neg (by omega), if_pos rfl]
      simp
    · by_cases hA : d = (4 * j + 1) ∨ d + 1 = (4 * j + 1) ∨ d + 4 = (4 * j + 1) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 7 ≤ (4 * j + 1))
      · rw [if_pos (by omega), if_pos hA, if_neg (by omega)]
        ring
      · rw [if_neg (by omega), if_neg hA, if_neg (by omega)]
        ring
  rw [f0, f1, f2, f3, Finset.sum_congr rfl fs, Finset.sum_add_distrib,
    Finset.sum_ite_eq' (Finset.range ((4 * j + 1) + 1)) 0 (fun _ => (2 : ℤ) ^ (4 * j + 1)),
    if_pos (Finset.mem_range.mpr (by omega))]
  ring

theorem aS_2 (j : ℕ) : a (4 * j + 2) =
    ∑ d ∈ Finset.range ((4 * j + 2) + 1), (if d = (4 * j + 2) ∨ d + 1 = (4 * j + 2) ∨ d + 4 = (4 * j + 2) ∨ d + 5 = (4 * j + 2) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 6 ≤ (4 * j + 2)) then (2 : ℤ) ^ ((4 * j + 2) - d) else 0) :=
  a_of (4 * j + 2) (fun d => d = (4 * j + 2) ∨ d + 1 = (4 * j + 2) ∨ d + 4 = (4 * j + 2) ∨ d + 5 = (4 * j + 2) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 6 ≤ (4 * j + 2)))
    (fun d => d ≤ (4 * j + 2) ∧ (d % 2 = 0 ∨ (4 * j + 2) < d + 2)) (st2 j)

theorem sh_2 (j : ℕ) (hj : 6 ≤ 4 * j + 2) : a (4 * (j + 1) + 2) = a (4 * j + 2) + 5 * 2 ^ (4 * j + 2) := by
  rw [aS_2 (j + 1), aS_2 j, show (4 * (j + 1) + 2) + 1 = ((4 * j + 2) + 1) + 4 by omega, sum_shift4]
  have f0 : (if 0 = (4 * (j + 1) + 2) ∨ 0 + 1 = (4 * (j + 1) + 2) ∨ 0 + 4 = (4 * (j + 1) + 2) ∨ 0 + 5 = (4 * (j + 1) + 2) ∨ (0 % 2 = 0 ∧ 2 ≤ 0 ∧ 0 + 6 ≤ (4 * (j + 1) + 2)) then (2 : ℤ) ^ ((4 * (j + 1) + 2) - 0) else 0) = 0 := if_neg (by omega)
  have f1 : (if 1 = (4 * (j + 1) + 2) ∨ 1 + 1 = (4 * (j + 1) + 2) ∨ 1 + 4 = (4 * (j + 1) + 2) ∨ 1 + 5 = (4 * (j + 1) + 2) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 6 ≤ (4 * (j + 1) + 2)) then (2 : ℤ) ^ ((4 * (j + 1) + 2) - 1) else 0) = 0 := if_neg (by omega)
  have f2 : (if 2 = (4 * (j + 1) + 2) ∨ 2 + 1 = (4 * (j + 1) + 2) ∨ 2 + 4 = (4 * (j + 1) + 2) ∨ 2 + 5 = (4 * (j + 1) + 2) ∨ (2 % 2 = 0 ∧ 2 ≤ 2 ∧ 2 + 6 ≤ (4 * (j + 1) + 2)) then (2 : ℤ) ^ ((4 * (j + 1) + 2) - 2) else 0) = 4 * 2 ^ (4 * j + 2) := by
    rw [if_pos (by omega), show (4 * (j + 1) + 2) - 2 = (4 * j + 2) + 2 by omega, pow_add]
    ring
  have f3 : (if 3 = (4 * (j + 1) + 2) ∨ 3 + 1 = (4 * (j + 1) + 2) ∨ 3 + 4 = (4 * (j + 1) + 2) ∨ 3 + 5 = (4 * (j + 1) + 2) ∨ (3 % 2 = 0 ∧ 2 ≤ 3 ∧ 3 + 6 ≤ (4 * (j + 1) + 2)) then (2 : ℤ) ^ ((4 * (j + 1) + 2) - 3) else 0) = 0 := if_neg (by omega)
  have fs : ∀ d ∈ Finset.range ((4 * j + 2) + 1),
      (if (d + 4) = (4 * (j + 1) + 2) ∨ (d + 4) + 1 = (4 * (j + 1) + 2) ∨ (d + 4) + 4 = (4 * (j + 1) + 2) ∨ (d + 4) + 5 = (4 * (j + 1) + 2) ∨ ((d + 4) % 2 = 0 ∧ 2 ≤ (d + 4) ∧ (d + 4) + 6 ≤ (4 * (j + 1) + 2)) then (2 : ℤ) ^ ((4 * (j + 1) + 2) - (d + 4)) else 0) =
      (if d = (4 * j + 2) ∨ d + 1 = (4 * j + 2) ∨ d + 4 = (4 * j + 2) ∨ d + 5 = (4 * j + 2) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 6 ≤ (4 * j + 2)) then (2 : ℤ) ^ ((4 * j + 2) - d) else 0) + (if d = 0 then 2 ^ (4 * j + 2) else 0) := by
    intro d hd
    have hd' := Finset.mem_range.mp hd
    rw [show (4 * (j + 1) + 2) - (d + 4) = (4 * j + 2) - d by omega]
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0
      rw [if_pos (by omega), if_neg (by omega), if_pos rfl]
      simp
    · by_cases hA : d = (4 * j + 2) ∨ d + 1 = (4 * j + 2) ∨ d + 4 = (4 * j + 2) ∨ d + 5 = (4 * j + 2) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 6 ≤ (4 * j + 2))
      · rw [if_pos (by omega), if_pos hA, if_neg (by omega)]
        ring
      · rw [if_neg (by omega), if_neg hA, if_neg (by omega)]
        ring
  rw [f0, f1, f2, f3, Finset.sum_congr rfl fs, Finset.sum_add_distrib,
    Finset.sum_ite_eq' (Finset.range ((4 * j + 2) + 1)) 0 (fun _ => (2 : ℤ) ^ (4 * j + 2)),
    if_pos (Finset.mem_range.mpr (by omega))]
  ring

theorem aS_3 (j : ℕ) : a (4 * j + 3) =
    ∑ d ∈ Finset.range ((4 * j + 3) + 1), (if d = (4 * j + 3) ∨ d + 1 = (4 * j + 3) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 5 ≤ (4 * j + 3)) then (2 : ℤ) ^ ((4 * j + 3) - d) else 0) :=
  a_of (4 * j + 3) (fun d => d = (4 * j + 3) ∨ d + 1 = (4 * j + 3) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 5 ≤ (4 * j + 3)))
    (fun d => d ≤ (4 * j + 3) ∧ (d % 2 = 0 ∨ (4 * j + 3) < d + 2)) (st3 j)

theorem sh_3 (j : ℕ) (hj : 6 ≤ 4 * j + 3) : a (4 * (j + 1) + 3) = a (4 * j + 3) + 5 * 2 ^ (4 * j + 3) := by
  rw [aS_3 (j + 1), aS_3 j, show (4 * (j + 1) + 3) + 1 = ((4 * j + 3) + 1) + 4 by omega, sum_shift4]
  have f0 : (if 0 = (4 * (j + 1) + 3) ∨ 0 + 1 = (4 * (j + 1) + 3) ∨ (0 % 2 = 0 ∧ 2 ≤ 0 ∧ 0 + 5 ≤ (4 * (j + 1) + 3)) then (2 : ℤ) ^ ((4 * (j + 1) + 3) - 0) else 0) = 0 := if_neg (by omega)
  have f1 : (if 1 = (4 * (j + 1) + 3) ∨ 1 + 1 = (4 * (j + 1) + 3) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 5 ≤ (4 * (j + 1) + 3)) then (2 : ℤ) ^ ((4 * (j + 1) + 3) - 1) else 0) = 0 := if_neg (by omega)
  have f2 : (if 2 = (4 * (j + 1) + 3) ∨ 2 + 1 = (4 * (j + 1) + 3) ∨ (2 % 2 = 0 ∧ 2 ≤ 2 ∧ 2 + 5 ≤ (4 * (j + 1) + 3)) then (2 : ℤ) ^ ((4 * (j + 1) + 3) - 2) else 0) = 4 * 2 ^ (4 * j + 3) := by
    rw [if_pos (by omega), show (4 * (j + 1) + 3) - 2 = (4 * j + 3) + 2 by omega, pow_add]
    ring
  have f3 : (if 3 = (4 * (j + 1) + 3) ∨ 3 + 1 = (4 * (j + 1) + 3) ∨ (3 % 2 = 0 ∧ 2 ≤ 3 ∧ 3 + 5 ≤ (4 * (j + 1) + 3)) then (2 : ℤ) ^ ((4 * (j + 1) + 3) - 3) else 0) = 0 := if_neg (by omega)
  have fs : ∀ d ∈ Finset.range ((4 * j + 3) + 1),
      (if (d + 4) = (4 * (j + 1) + 3) ∨ (d + 4) + 1 = (4 * (j + 1) + 3) ∨ ((d + 4) % 2 = 0 ∧ 2 ≤ (d + 4) ∧ (d + 4) + 5 ≤ (4 * (j + 1) + 3)) then (2 : ℤ) ^ ((4 * (j + 1) + 3) - (d + 4)) else 0) =
      (if d = (4 * j + 3) ∨ d + 1 = (4 * j + 3) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 5 ≤ (4 * j + 3)) then (2 : ℤ) ^ ((4 * j + 3) - d) else 0) + (if d = 0 then 2 ^ (4 * j + 3) else 0) := by
    intro d hd
    have hd' := Finset.mem_range.mp hd
    rw [show (4 * (j + 1) + 3) - (d + 4) = (4 * j + 3) - d by omega]
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0
      rw [if_pos (by omega), if_neg (by omega), if_pos rfl]
      simp
    · by_cases hA : d = (4 * j + 3) ∨ d + 1 = (4 * j + 3) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 5 ≤ (4 * j + 3))
      · rw [if_pos (by omega), if_pos hA, if_neg (by omega)]
        ring
      · rw [if_neg (by omega), if_neg hA, if_neg (by omega)]
        ring
  rw [f0, f1, f2, f3, Finset.sum_congr rfl fs, Finset.sum_add_distrib,
    Finset.sum_ite_eq' (Finset.range ((4 * j + 3) + 1)) 0 (fun _ => (2 : ℤ) ^ (4 * j + 3)),
    if_pos (Finset.mem_range.mpr (by omega))]
  ring

theorem a0 : a 0 = 1 := by
  rw [show (0 : ℕ) = 4 * 0 by norm_num, aS_0]
  norm_num [Finset.sum_range_succ]

theorem a1 : a 1 = 3 := by
  rw [show (1 : ℕ) = 4 * 0 + 1 by norm_num, aS_1]
  norm_num [Finset.sum_range_succ]

theorem a2 : a 2 = 3 := by
  rw [show (2 : ℕ) = 4 * 0 + 2 by norm_num, aS_2]
  norm_num [Finset.sum_range_succ]

theorem a3 : a 3 = 3 := by
  rw [show (3 : ℕ) = 4 * 0 + 3 by norm_num, aS_3]
  norm_num [Finset.sum_range_succ]

theorem a4 : a 4 = 3 := by
  rw [show (4 : ℕ) = 4 * 1 by norm_num, aS_0]
  norm_num [Finset.sum_range_succ]

theorem a5 : a 5 = 19 := by
  rw [show (5 : ℕ) = 4 * 1 + 1 by norm_num, aS_1]
  norm_num [Finset.sum_range_succ]

theorem a6 : a 6 = 51 := by
  rw [show (6 : ℕ) = 4 * 1 + 2 by norm_num, aS_2]
  norm_num [Finset.sum_range_succ]

theorem a7 : a 7 = 35 := by
  rw [show (7 : ℕ) = 4 * 1 + 3 by norm_num, aS_3]
  norm_num [Finset.sum_range_succ]

theorem a8 : a 8 = 67 := by
  rw [show (8 : ℕ) = 4 * 2 by norm_num, aS_0]
  norm_num [Finset.sum_range_succ]

theorem a9 : a 9 = 147 := by
  rw [show (9 : ℕ) = 4 * 2 + 1 by norm_num, aS_1]
  norm_num [Finset.sum_range_succ]

theorem a10 : a 10 = 371 := by
  rw [show (10 : ℕ) = 4 * 2 + 2 by norm_num, aS_2]
  norm_num [Finset.sum_range_succ]

theorem shift (n : ℕ) (hn : 6 ≤ n) : a (n + 4) = a n + 5 * 2 ^ n := by
  obtain ⟨j, hj⟩ : ∃ j, n = 4 * j ∨ n = 4 * j + 1 ∨ n = 4 * j + 2 ∨ n = 4 * j + 3 :=
    ⟨n / 4, by omega⟩
  rcases hj with rfl | rfl | rfl | rfl
  · rw [show 4 * j + 4 = 4 * (j + 1) by ring]
    exact sh_0 j (by omega)
  · rw [show 4 * j + 1 + 4 = 4 * (j + 1) + 1 by ring]
    exact sh_1 j (by omega)
  · rw [show 4 * j + 2 + 4 = 4 * (j + 1) + 2 by ring]
    exact sh_2 j (by omega)
  · rw [show 4 * j + 3 + 4 = 4 * (j + 1) + 3 by ring]
    exact sh_3 j (by omega)

theorem rec11 (n : ℕ) (hn : 10 < n) : a n = 2 * a (n - 1) + a (n - 4) - 2 * a (n - 5) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 11 := ⟨n - 11, by omega⟩
  have h1 := shift (k + 7) (by omega)
  have h2 := shift (k + 6) (by omega)
  rw [show k + 11 - 1 = k + 6 + 4 by omega, show k + 11 - 4 = k + 7 by omega,
    show k + 11 - 5 = k + 6 by omega, show k + 11 = k + 7 + 4 by omega, h1, h2]
  ring

def CF (n : ℕ) : Prop :=
    a n - 2 * (if 1 ≤ n then a (n - 1) else 0) - (if 4 ≤ n then a (n - 4) else 0)
        + 2 * (if 5 ≤ n then a (n - 5) else 0)
      = (if n = 0 then 1 else 0) + (if n = 1 then 1 else 0) - 3 * (if n = 2 then 1 else 0) - 3 * (if n = 3 then 1 else 0) - 4 * (if n = 4 then 1 else 0) + 12 * (if n = 5 then 1 else 0) + 16 * (if n = 6 then 1 else 0) - 64 * (if n = 7 then 1 else 0) + 64 * (if n = 10 then 1 else 0)

theorem gf_lemma (h : ∀ n : ℕ, CF n) :
    PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + X ^ 2)) =
      (1 + X - 3 * X ^ 2 - 3 * X ^ 3 - 4 * X ^ 4 + 12 * X ^ 5 + 16 * X ^ 6 - 64 * X ^ 7
       + 64 * X ^ 10 : PowerSeries ℤ) := by
  have e1 : PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + X ^ 2))
      = PowerSeries.mk a - (2 : ℕ) • (PowerSeries.mk a * X ^ 1)
        - PowerSeries.mk a * X ^ 4
        + (2 : ℕ) • (PowerSeries.mk a * X ^ 5) := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have e2 : (1 + X - 3 * X ^ 2 - 3 * X ^ 3 - 4 * X ^ 4 + 12 * X ^ 5 + 16 * X ^ 6 - 64 * X ^ 7
       + 64 * X ^ 10 : PowerSeries ℤ)
      = 1 + X - (3 : ℕ) • X ^ 2 - (3 : ℕ) • X ^ 3 - (4 : ℕ) • X ^ 4 + (12 : ℕ) • X ^ 5
        + (16 : ℕ) • X ^ 6 - (64 : ℕ) • X ^ 7 + (64 : ℕ) • X ^ 10 := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
  rw [e1, e2]
  ext n
  have hn := h n
  unfold CF at hn
  simp only [map_add, map_sub, map_nsmul]
  simp only [coeff_mul_X_pow', coeff_mk, coeff_one, coeff_X, coeff_X_pow, nsmul_eq_mul,
    Nat.cast_ofNat]
  linarith [hn]

theorem cf0 : CF 0 := by
  unfold CF
  norm_num [a0]

theorem cf1 : CF 1 := by
  unfold CF
  norm_num [a0, a1]

theorem cf2 : CF 2 := by
  unfold CF
  norm_num [a1, a2]

theorem cf3 : CF 3 := by
  unfold CF
  norm_num [a2, a3]

theorem cf4 : CF 4 := by
  unfold CF
  norm_num [a0, a3, a4]

theorem cf5 : CF 5 := by
  unfold CF
  norm_num [a0, a1, a4, a5]

theorem cf6 : CF 6 := by
  unfold CF
  norm_num [a1, a2, a5, a6]

theorem cf7 : CF 7 := by
  unfold CF
  norm_num [a2, a3, a6, a7]

theorem cf8 : CF 8 := by
  unfold CF
  norm_num [a3, a4, a7, a8]

theorem cf9 : CF 9 := by
  unfold CF
  norm_num [a4, a5, a8, a9]

theorem cf10 : CF 10 := by
  unfold CF
  norm_num [a5, a6, a9, a10]

theorem cf_ge (n : ℕ) (hn : 11 ≤ n) : CF n := by
  unfold CF
  have h := rec11 n (by omega)
  rw [if_pos (show 1 ≤ n by omega), if_pos (show 4 ≤ n by omega), if_pos (show 5 ≤ n by omega),
    if_neg (show ¬ n = 0 by omega), if_neg (show ¬ n = 1 by omega),
    if_neg (show ¬ n = 2 by omega), if_neg (show ¬ n = 3 by omega),
    if_neg (show ¬ n = 4 by omega), if_neg (show ¬ n = 5 by omega),
    if_neg (show ¬ n = 6 by omega), if_neg (show ¬ n = 7 by omega),
    if_neg (show ¬ n = 10 by omega)]
  linarith

theorem cf_all (n : ℕ) : CF n := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨
    n = 9 ∨ n = 10 ∨ 11 ≤ n) with h | h | h | h | h | h | h | h | h | h | h | h
  · subst h
    exact cf0
  · subst h
    exact cf1
  · subst h
    exact cf2
  · subst h
    exact cf3
  · subst h
    exact cf4
  · subst h
    exact cf5
  · subst h
    exact cf6
  · subst h
    exact cf7
  · subst h
    exact cf8
  · subst h
    exact cf9
  · subst h
    exact cf10
  · exact cf_ge n h

theorem main' : 
    (∀ n : ℕ, 10 < n → a n = 2 * a (n - 1) + a (n - 4) - 2 * a (n - 5)) ∧
    (PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + X ^ 2)) =
      (1 + X - 3 * X ^ 2 - 3 * X ^ 3 - 4 * X ^ 4 + 12 * X ^ 5 + 16 * X ^ 6 - 64 * X ^ 7
       + 64 * X ^ 10 : PowerSeries ℤ))
    := by
  refine ⟨?_, ?_⟩
  · intro n hn
    exact rec11 n hn
  · exact gf_lemma cf_all

end OMA.OEISA278667C2

theorem OMA.solution : type_of% @OMA.S_oeis_a278667_c2.main := by
  exact OMA.OEISA278667C2.main'
