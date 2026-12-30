-- corrects: mo-402670
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Multiset.Replicate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Weighted enumeration of binary (s,s+1)-cores by a finite matrix product

Source: https://mathoverflow.net/questions/402670 (T. Amdeberhan).
The hook and partition definitions are those of statements/mo-402670.lean.
The product below uses only s, the dyadic part sizes and the chosen weights.
Rows are added from shortest to longest. The empty partition has weight one.
-/

namespace OMA.S_mo_402670_c2

def hookBase (P : Multiset ℕ) (p c : ℕ) : ℕ :=
  p - c + 1 + (P.filter (fun q => c ≤ q ∧ q < p)).card

def IsCore (s : ℕ) (P : Multiset ℕ) : Prop :=
  ∀ p ∈ P, ∀ c, 1 ≤ c → c ≤ p → ∀ r, r < P.count p →
    hookBase P p c + r ≠ s ∧ hookBase P p c + r ≠ s + 1

def IsBinaryCore (s : ℕ) (P : Multiset ℕ) : Prop :=
  (∀ p ∈ P, ∃ j : ℕ, p = 2 ^ j) ∧ IsCore s P

/-- Bit r tests the pair of predecessor positions for the candidate row at offset r.
The two offsets s-1 and s always fail, and all larger offsets pass. -/
abbrev Mask (s : ℕ) := Fin (s - 1) → Bool

def testBit (s : ℕ) (a : Mask s) (r : ℕ) : Bool :=
  if h : r < s - 1 then a ⟨r, h⟩ else decide (s < r)

def choices (s : ℕ) (a : Mask s) : Finset ℕ :=
  (Finset.range s).filter fun m => ∀ r ∈ Finset.range m, testBit s a r = true

/-- After m copies of p, jump to part 2p. The jump inserts p consecutive gaps. -/
def advance (s p m : ℕ) (a : Mask s) : Mask s :=
  fun r => decide (p + r.val < s) && testBit s a (p + m + r.val)

variable {R : Type} [CommSemiring R]

/-- A row is the incoming mask. Different multiplicities can share a destination. -/
noncomputable def transfer (s p : ℕ) (w : ℕ → R) : Matrix (Mask s) (Mask s) R :=
  Matrix.of fun a b =>
    ∑ m ∈ choices s a, if advance s p m a = b then w p ^ m else 0

/-- Ordered from left to right by increasing powers of two. -/
noncomputable def formula (s : ℕ) (w : ℕ → R) : R :=
  let k := Nat.log 2 (2 * s - 1) + 1
  let M := ((List.range' 0 k).map (fun i => transfer s (2 ^ i) w)).prod
  M.mulVec (fun _ => 1) (fun _ => true)

/-- Constant unit weights count cores. Polynomial weights w(p) = X^p give the
size generating polynomial. A separate variable for each part records multiplicities. -/
theorem main : ∀ s : ℕ, 1 ≤ s →
    {P : Multiset ℕ | IsBinaryCore s P}.ncard = formula s (fun _ => (1 : ℕ)) ∧
    ∃ F : Finset (Multiset ℕ), (∀ P, P ∈ F ↔ IsBinaryCore s P) ∧
      ∀ (R : Type) [CommSemiring R] (w : ℕ → R),
        (∑ P ∈ F, (P.map w).prod) = formula s w := by
  sorry

end OMA.S_mo_402670_c2
