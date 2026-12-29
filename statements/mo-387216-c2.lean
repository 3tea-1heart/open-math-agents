-- corrects: mo-387216
import Mathlib

/-!
# Multiplication of two Pauli strings: the phase factor

Source: https://mathoverflow.net/questions/387216
Credit: @yhay81

The source asks how to multiply two Pauli strings `P, Q` in `{I, X, Y, Z}^{⊗ n}` and, more precisely,
how to determine the phase factor of the product. The former edition states only the three products
of strings of length 3 that the source works out as examples.

This edition treats all `n` and all pairs of strings. The product is the ordinary matrix product.
Let `a` be the number of sites where the pair of letters is `XY`, `YZ` or `ZX`, and `b` the number of
sites where it is `YX`, `ZY` or `XZ`. Then:

1. `P * Q = c • R` for a scalar `c` and a Pauli string `R` exactly when `R` is the string of the
   sitewise products without their phases and `c = i ^ a * (-i) ^ b`.
2. `P * Q = k • ((P_1 Q_1) ⊗ ... ⊗ (P_n Q_n))`, where the `P_j Q_j` are the 2 x 2 matrix products with
   their phases, exactly when `k = 1`. This is the factor `k` of the source. Its first example has
   `k = -1` because it uses `XZ = iY`, while `XZ = -iY` for the matrices given there.

The rules for the products of two Pauli matrices are recalled in a comment by Carlo Beenakker; that the
tensor product is multiplicative for strings of every length (so `k = 1`), and the sign of `XZ`, are
pointed out in comments by Igor Khavkine.

The tensor product of `n` matrices of size 2 x 2 is indexed by `Fin n → Fin 2`; its entry at `(x, y)` is
the product of the entries `(x j, y j)` of the factors. The background remark of the source on
computing `H ^ 2` for a real combination `H` of Pauli strings is not treated.
-/

namespace OMA.S_mo_387216_c2

/-- The four letters of a Pauli string. -/
inductive Pauli
  | I | X | Y | Z
  deriving DecidableEq

/-- The 2 x 2 matrix of a letter, as in the source. -/
def Pauli.mat : Pauli → Matrix (Fin 2) (Fin 2) ℂ
  | .I => !![1, 0; 0, 1]
  | .X => !![0, 1; 1, 0]
  | .Y => !![0, -Complex.I; Complex.I, 0]
  | .Z => !![1, 0; 0, -1]

/-- The letter of the product of two Pauli matrices, without its phase. -/
def Pauli.letterMul : Pauli → Pauli → Pauli
  | .I, q => q
  | p, .I => p
  | .X, .X => .I
  | .Y, .Y => .I
  | .Z, .Z => .I
  | .X, .Y => .Z
  | .Y, .X => .Z
  | .Y, .Z => .X
  | .Z, .Y => .X
  | .Z, .X => .Y
  | .X, .Z => .Y

/-- The tensor (Kronecker) product `A 0 ⊗ ... ⊗ A (n - 1)` of 2 x 2 matrices. -/
def tensor {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun x y => ∏ j, A j (x j) (y j)

/-- The matrix of a Pauli string. -/
def stringMat {n : ℕ} (P : Fin n → Pauli) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  tensor fun j => (P j).mat

/-- The number of sites where the pair of letters is `XY`, `YZ` or `ZX`. -/
def cyclicSites {n : ℕ} (P Q : Fin n → Pauli) : ℕ :=
  (Finset.univ.filter fun j => (P j = .X ∧ Q j = .Y) ∨ (P j = .Y ∧ Q j = .Z) ∨
    (P j = .Z ∧ Q j = .X)).card

theorem main : ∀ (n : ℕ) (P Q : Fin n → Pauli),
    (∀ (c : ℂ) (R : Fin n → Pauli), stringMat P * stringMat Q = c • stringMat R ↔
      (R = fun j => (P j).letterMul (Q j)) ∧
        c = Complex.I ^ cyclicSites P Q * (-Complex.I) ^ cyclicSites Q P) ∧
    (∀ k : ℂ, stringMat P * stringMat Q = k • tensor (fun j => (P j).mat * (Q j).mat) ↔ k = 1) := by
  sorry

end OMA.S_mo_387216_c2
