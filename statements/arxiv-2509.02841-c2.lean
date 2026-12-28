-- corrects: arxiv-2509.02841
import Mathlib

/-!
# Strong `P`-tableaux and the `q`-coefficients in the elementary basis (Siegl, Conjecture 1.5)

**Correction (second reading).** The previous version stated Conjecture 1.3 (all `(3+1)`-free
posets, no `q`). The question is Conjecture 1.5: for a natural unit interval order `P` with `n`
elements and `λ ⊢ n`, the polynomial `c^P_λ(q) - ∑_{T ∈ strongSTP(λ)} q^{inv_P(T)}` has non-negative
integer coefficients. What changed: the order is a natural unit interval order with its labelling,
the chromatic polynomial carries the variable `q`, and tableaux are counted by their inversion
number. `diagram`, `Cells`, `Column`, `Incomparable` and `IsStrong` are unchanged.

Source: Isaiah Siegl, *Toward Lower Bounds for Chromatic Symmetric Functions in the Elementary
Basis*, https://arxiv.org/abs/2509.02841v3, Conjecture 1.5.

Notes.
* Definition 2.2: `P` on `[n]` is a natural unit interval order if there are reals
  `a_1 ≤ … ≤ a_n` with `i <_P j ↔ a_i + 1 < a_j`. Here `P` is a finite type `V` and `e` is its
  labelling by `Fin n`.
* Equations (1.1), (1.2): `X(x, q) = ∑_κ q^{inv(κ)} ∏ x_{κ(i)}` over proper colourings `κ` of the
  incomparability graph, with `inv(κ)` the number of edges `i < j` with `κ(i) > κ(j)`. For a natural
  unit interval order it is symmetric. It is taken in `n` variables, where the `e_λ` with `λ ⊢ n` are
  linearly independent, so the coefficients `c_λ(q)` are determined.
* Equation (2.4): `inv_P(T)` is the number of incomparable pairs `i < j` with `i` to the right of
  `j` in `T`, that is, in a column of larger index.
* The coefficient of `q^k` in the sum over `T` is the number of strong standard tableaux with
  `inv_P(T) = k`, so the conjecture says that this number is at most the coefficient of `q^k` in
  `c_λ(q)`. The paper reports a check for at most `10` elements.
-/

namespace OMA.S_arxiv_2509_02841_c2

def Incomparable {V : Type} [PartialOrder V] (x y : V) : Prop :=
  ¬ x ≤ y ∧ ¬ y ≤ x

/-- `e` labels `V` by `0, …, n - 1` as a natural unit interval order (Definition 2.2). -/
def IsNaturalUnitIntervalOrder {V : Type} [PartialOrder V] {n : ℕ} (e : V ≃ Fin n) : Prop :=
  ∃ a : Fin n → ℝ, Monotone a ∧ ∀ x y : V, x < y ↔ a (e x) + 1 < a (e y)

def diagram {n : ℕ} (μ : n.Partition) : YoungDiagram :=
  YoungDiagram.ofRowLens (μ.parts.sort (· ≥ ·)) (Multiset.pairwise_sort _ _).sortedGE

abbrev Cells {n : ℕ} (μ : n.Partition) :=
  {x : ℕ × ℕ // x ∈ (diagram μ).cells}

abbrev Column {n : ℕ} (μ : n.Partition) (j : ℕ) :=
  {x : Cells μ // x.val.2 = j}

/-- Column increase, row non-descent, and the matching criterion of Corollary 3.8. -/
def IsStrong {V : Type} [PartialOrder V] {n : ℕ} {μ : n.Partition} (T : Cells μ ≃ V) : Prop :=
  (∀ x y : Cells μ, x.val.2 = y.val.2 → x.val.1 + 1 = y.val.1 → T x < T y) ∧
  (∀ x y : Cells μ, x.val.1 = y.val.1 → x.val.2 + 1 = y.val.2 → ¬ T y < T x) ∧
  ∀ j : ℕ, ∃ f : Column μ (j + 1) ↪ Column μ j,
    ∀ x, Incomparable (T x.val) (T (f x).val)

/-- Equation (2.4): the number of incomparable pairs `x`, `y`, with the label of `x` smaller,
such that `x` appears in `T` in a column to the right of the column of `y`. -/
noncomputable def tableauInv {V : Type} [PartialOrder V] {n : ℕ} {μ : n.Partition}
    (e : V ≃ Fin n) (T : Cells μ ≃ V) : ℕ :=
  Nat.card {p : V × V // e p.1 < e p.2 ∧ Incomparable p.1 p.2 ∧
    (T.symm p.2).val.2 < (T.symm p.1).val.2}

/-- Equation (1.1): the number of incomparable pairs `x`, `y`, with the label of `x` smaller,
such that the colour of `x` is larger. -/
noncomputable def coloringInv {V : Type} [PartialOrder V] {n : ℕ} (e : V ≃ Fin n)
    (c : V → Fin n) : ℕ :=
  Nat.card {p : V × V // e p.1 < e p.2 ∧ Incomparable p.1 p.2 ∧ c p.2 < c p.1}

/-- Equation (1.2) in `n` variables, with coefficients in `ℤ[q]`. -/
noncomputable def chromaticPolynomial {V : Type} [PartialOrder V] [Fintype V] {n : ℕ}
    (e : V ≃ Fin n) : MvPolynomial (Fin n) (Polynomial ℤ) := by
  classical
  exact ∑ c : V → Fin n,
    if ∀ x y : V, Incomparable x y → c x ≠ c y then
      MvPolynomial.C ((Polynomial.X : Polynomial ℤ) ^ coloringInv e c) *
        ∏ x : V, MvPolynomial.X (c x)
    else 0

/-- Conjecture 1.5, the strong-tableau lower bound for the elementary coefficients of the
chromatic quasisymmetric function, coefficient by coefficient in `q`. -/
theorem main :
    ∀ (V : Type) [PartialOrder V] [Fintype V] (n : ℕ) (e : V ≃ Fin n),
      IsNaturalUnitIntervalOrder e →
      ∃ c : n.Partition → Polynomial ℤ,
        chromaticPolynomial e =
          ∑ μ, MvPolynomial.C (c μ) * MvPolynomial.esymmPart _ (Polynomial ℤ) μ ∧
        ∀ (μ : n.Partition) (k : ℕ),
          (Nat.card {T : Cells μ ≃ V // IsStrong T ∧ tableauInv e T = k} : ℤ) ≤
            (c μ).coeff k := by
  sorry

end OMA.S_arxiv_2509_02841_c2
