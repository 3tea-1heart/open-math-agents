import OMAReductions.R_mo_13394_R2

/-!
改编自 Antonio Acuaviva 的 Banach spaces with the scalar-plus-nuclear property
及其 Lean 形式化 https://github.com/ahacua/scalar-plus-nuclear
版本 76600a70d9c64a40e5b4b7b76e7a1e3a2155dd78，Apache License 2.0。
原项目由 AI 辅助形式化。本文件为实空间情形裁剪、合并并移植到 Lean 4.33.1，
省去只用于余型与核性的高斯行收敛条件。
沿逐次商的等距嵌入取完备化。利用图子空间的迹估计提取标量部分，最后转为弱平方和估计。
-/

-- Basic
/-! Definitions for the scalar-plus-nuclear problem. All spaces are in Type 0. -/

noncomputable section
open Filter Topology
namespace ScalarPlusNuclear

abbrev Hilb (𝕜 : Type) [RCLike 𝕜] (d : ℕ) := EuclideanSpace 𝕜 (Fin d)

def unitVec (𝕜 : Type) [RCLike 𝕜] {d : ℕ} (i : Fin d) : Hilb 𝕜 d :=
  EuclideanSpace.single i 1

abbrev Dual (𝕜 : Type) [RCLike 𝕜] (E : Type) [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] := E →L[𝕜] 𝕜

section Operators
variable {𝕜 : Type} [RCLike 𝕜] {E F : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- An absolutely convergent series of rank-one maps in operator norm. -/
def Represents (T : E →L[𝕜] F) (f : ℕ → Dual 𝕜 E) (y : ℕ → F) : Prop :=
  Summable (fun i => ‖f i‖ * ‖y i‖) ∧
  HasSum (fun i => (f i).smulRight (y i)) T

def IsNuclear (T : E →L[𝕜] F) : Prop :=
  ∃ (f : ℕ → Dual 𝕜 E) (y : ℕ → F), Represents T f y

/-- The nuclear norm is at most C. The infimum need not be attained. -/
def NuclearBound (T : E →L[𝕜] F) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∃ (f : ℕ → Dual 𝕜 E) (y : ℕ → F),
    Represents T f y ∧ (∑' i, ‖f i‖ * ‖y i‖) < C + ε

/-- The closed ball of the absolutely 2-summing norm, using Section 2's test maps. -/
def PiTwoBound (T : E →L[𝕜] F) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (d : ℕ) (L : Hilb 𝕜 d →L[𝕜] E), ‖L‖ ≤ 1 →
    Real.sqrt (∑ i : Fin d, ‖T (L (unitVec 𝕜 i))‖ ^ 2) ≤ C

def IsTwoSumming (T : E →L[𝕜] F) : Prop := ∃ C : ℝ, PiTwoBound T C

/-- The extended nuclear norm is infinite if there is no nuclear representation. -/
def nuclearNorm (T : E →L[𝕜] F) : ENNReal :=
  ⨅ (f : ℕ → Dual 𝕜 E) (y : ℕ → F) (_ : Represents T f y),
    ENNReal.ofReal (∑' i, ‖f i‖ * ‖y i‖)

/-- The extended 2-summing norm is infinite if no finite bound works. -/
def piTwoNorm (T : E →L[𝕜] F) : ENNReal :=
  ⨅ (C : ℝ) (_ : PiTwoBound T C), ENNReal.ofReal C

def IsStrictlySingular (T : E →L[𝕜] F) : Prop :=
  ∀ U : Submodule 𝕜 E, ¬ FiniteDimensional 𝕜 U →
    ∀ c : ℝ, 0 < c → ∃ x ∈ U, ‖T x‖ < c * ‖x‖

def IsFiniteRank (T : E →L[𝕜] F) : Prop :=
  FiniteDimensional 𝕜 (LinearMap.range T.toLinearMap)

def IsApproximable (T : E →L[𝕜] F) : Prop :=
  T ∈ closure {S : E →L[𝕜] F | IsFiniteRank S}

end Operators

section Spaces
variable (𝕜 : Type) [RCLike 𝕜] (E : Type) [NormedAddCommGroup E] [NormedSpace 𝕜 E]

def HasSchurProperty : Prop :=
  ∀ (x : ℕ → E) (y : E), (∀ f : Dual 𝕜 E, Tendsto (fun n => f (x n)) atTop (𝓝 (f y))) →
    Tendsto x atTop (𝓝 y)

/-- Cotype two with the uniform average over all Rademacher sign vectors. -/
def HasCotypeTwo : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (x : Fin d → E),
    Real.sqrt (∑ i, ‖x i‖ ^ 2) ≤ C *
      ((∑ s : Fin d → Bool, ‖∑ i, (if s i then (1 : 𝕜) else -1) • x i‖) / (2 : ℝ) ^ d)

def HasScalarPlusStrictlySingularProperty : Prop :=
  ∀ T : E →L[𝕜] E, ∃ a : 𝕜, IsStrictlySingular (T - a • ContinuousLinearMap.id 𝕜 E)

def HasScalarPlusCompactProperty : Prop :=
  ∀ T : E →L[𝕜] E, ∃ a : 𝕜, IsCompactOperator ⇑(T - a • ContinuousLinearMap.id 𝕜 E)

def HasScalarPlusNuclearProperty : Prop :=
  ∀ T : E →L[𝕜] E, ∃ a : 𝕜, IsNuclear (T - a • ContinuousLinearMap.id 𝕜 E)

def HasCompactApproximationProperty : Prop :=
  ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ T : E →L[𝕜] E, IsCompactOperator T ∧ ∀ x ∈ K, ‖T x - x‖ < ε

end Spaces
end ScalarPlusNuclear

end

-- Main
/-! Statements of the main results. A branch of the binary tree is a binary sequence. -/
namespace ScalarPlusNuclear

abbrev Branch := ℕ → Bool

/-- The data of a Banach space, with no countability or dimension assumptions. -/
structure Space (𝕜 : Type) [RCLike 𝕜] where
  carrier : Type
  [group : NormedAddCommGroup carrier]
  [normed : NormedSpace 𝕜 carrier]
  [complete : CompleteSpace carrier]

instance {𝕜 : Type} [RCLike 𝕜] (X : Space 𝕜) : NormedAddCommGroup X.carrier := X.group
instance {𝕜 : Type} [RCLike 𝕜] (X : Space 𝕜) : NormedSpace 𝕜 X.carrier := X.normed
instance {𝕜 : Type} [RCLike 𝕜] (X : Space 𝕜) : CompleteSpace X.carrier := X.complete

end ScalarPlusNuclear

-- Construction
/-!
# The finite-dimensional input and the real construction

This file states the numbered results of Sections 2–7. The section numbers refer
to the manuscript. The definitions use the images of the intermediate spaces
inside the completed space, so the inclusions need no choices of representatives.
Indices of the finite-dimensional data and of list entries start at zero.
Stages and their origins start at one.
-/

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory

namespace ScalarPlusNuclear

/-! ## Section 2. Finite-dimensional data -/

/-- The inherited norm on a coordinate space is the supremum norm. -/
abbrev Coordinates (N : ℕ) := Fin N → ℝ

def meanL1 {N : ℕ} (x : Coordinates N) : ℝ :=
  (∑ t, |x t|) / (N : ℝ)

def meanPair {N : ℕ} (x y : Coordinates N) : ℝ :=
  (∑ t, x t * y t) / (N : ℝ)

/-- The middle summand is the range of the specified isometry. -/
structure ACBlock (d : ℕ) where
  N : ℕ
  positive : 0 < N
  W : Submodule ℝ (Coordinates N)
  R : Submodule ℝ (Coordinates N)
  I : Hilb ℝ d →ₗ[ℝ] Coordinates N

namespace ACBlock

variable {d : ℕ} (b : ACBlock d)

def H := LinearMap.range b.I
def V := b.W ⊔ b.H
def S := b.H ⊔ b.R

def row (t : Fin b.N) : Hilb ℝ d :=
  ∑ a : Fin d, b.I (unitVec ℝ a) t • unitVec ℝ a

/-- The adjoint for the probability normalisation of the scalar product. -/
def adjoint (z : Coordinates b.N) : Hilb ℝ d :=
  (b.N : ℝ)⁻¹ • ∑ t, z t • b.row t

def orthogonal {N : ℕ} (U V : Submodule ℝ (Coordinates N)) : Prop :=
  ∀ u ∈ U, ∀ v ∈ V, meanPair u v = 0

def admissible (κ : ℝ) : Prop :=
  (∀ h, meanPair (b.I h) (b.I h) = ‖h‖ ^ 2) ∧
  b.V ⊔ b.R = ⊤ ∧
  orthogonal b.W b.H ∧ orthogonal b.H b.R ∧ orthogonal b.W b.R ∧
  ∀ z, z ∈ b.V ∨ z ∈ b.S → κ * Real.sqrt (meanPair z z) ≤ meanL1 z

/-- Quantifying over all bounds avoids putting two different norms on the
same subtype. The source carries its mean ℓ₁ norm and the target its sup norm. -/
def extension {N N' : ℕ} (U : Submodule ℝ (Coordinates N))
    (V : Submodule ℝ (Coordinates N')) (M : ℝ) : Prop :=
  ∀ (T : U →ₗ[ℝ] V) (c : ℝ), 0 ≤ c →
    (∀ u : U, ‖T u‖ ≤ c * meanL1 u.val) →
    ∃ L : Coordinates N →ₗ[ℝ] V,
      (∀ u : U, L u.val = T u) ∧ ∀ z, ‖L z‖ ≤ M * c * meanL1 z

def rowAverage (φ : Hilb ℝ d → ℝ) : ℝ :=
  (∑ t, φ (b.row t)) / (b.N : ℝ)

end ACBlock

def ACConditions (κ M : ℝ) (dim : ℕ → ℕ) (b : ∀ j, ACBlock (dim j)) : Prop :=
  (∀ j, (b j).admissible κ) ∧
  (∀ i j, i < j →
    ACBlock.extension (b j).S (b i).R M ∧ ACBlock.extension (b j).V (b i).V M)

/-- Lemma 2.1 (Aznay and Chabbabi). The choice at j may use the previous
requests and the present one, but cannot see any future request. -/
def Lemma21 : Prop :=
  ∃ κ M : ℝ, 0 < κ ∧ 1 ≤ M ∧
    ∃ chooseBlock : List ℕ → (d : ℕ) → ACBlock d,
      ∀ dim : ℕ → ℕ, (∀ j, 0 < dim j) →
        ACConditions κ M dim (fun j => chooseBlock ((List.range j).map dim) (dim j))

/-- Different branches may use different subsets of this same sequence. -/
structure ACRun where
  κ : ℝ
  M : ℝ
  κ_pos : 0 < κ
  M_ge : 1 ≤ M
  dim : ℕ → ℕ
  dim_pos : ∀ j, 0 < dim j
  block : ∀ j, ACBlock (dim j)
  valid : ACConditions κ M dim block

def ACRun.B (r : ACRun) : ℝ := (2 * r.M + 2) / r.κ

/-! ## Section 3. Operators on the lists and the quotient steps -/

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A graph retains the original pair. An extra contraction has no second map. -/
structure Entry (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (n : ℕ) where
  d : ℕ
  L : Hilb ℝ d →L[ℝ] X
  U : Option (Hilb ℝ d →L[ℝ] Hilb ℝ (2 * n))

def Entry.operator {n : ℕ} (e : Entry X n) (J : Hilb ℝ (2 * n) →L[ℝ] X) :
    Hilb ℝ e.d →L[ℝ] X :=
  match e.U with
  | none => e.L
  | some U => e.L + J.comp U

def IsContractionInto {d : ℕ} (E : Submodule ℝ X) (L : Hilb ℝ d →L[ℝ] X) : Prop :=
  ‖L‖ ≤ 1 ∧ ∀ h, L h ∈ E

def GraphPair {n d : ℕ} (E : Submodule ℝ X) (L : Hilb ℝ d →L[ℝ] X)
    (U : Hilb ℝ d →L[ℝ] Hilb ℝ (2 * n)) : Prop :=
  0 < d ∧ d ≤ 2 * n ∧ IsContractionInto E L ∧ ∀ h, ‖U h‖ = ‖h‖

def Entry.allowed {n : ℕ} (e : Entry X n) (E : Submodule ℝ X) : Prop :=
  match e.U with
  | none => 0 < e.d ∧ e.d ≤ n ∧ IsContractionInto E e.L
  | some U => GraphPair E e.L U

/-- Density for pairs is in both operator norms, with a separate density
condition for the additional contractions. -/
def StageList {n : ℕ} (E : Submodule ℝ X) (l : ℕ → Entry X n) : Prop :=
  (∀ k, (l k).allowed E) ∧
  (∀ (d : ℕ) (L : Hilb ℝ d →L[ℝ] X) (U : Hilb ℝ d →L[ℝ] Hilb ℝ (2 * n)),
    GraphPair E L U → ∀ ε : ℝ, 0 < ε →
    ∃ (k : ℕ) (L' : Hilb ℝ d →L[ℝ] X) (U' : Hilb ℝ d →L[ℝ] Hilb ℝ (2 * n)),
      l k = ⟨d, L', some U'⟩ ∧ ‖L - L'‖ < ε ∧ ‖U - U'‖ < ε) ∧
  ∀ (d : ℕ) (L : Hilb ℝ d →L[ℝ] X), 0 < d → d ≤ n → IsContractionInto E L →
    ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (L' : Hilb ℝ d →L[ℝ] X),
      l k = ⟨d, L', none⟩ ∧ ‖L - L'‖ < ε

/-- Intrinsic description of (3.1). The sum is the whole next subspace and
its norm is exactly the quotient norm. The map C realises y ↦ [0,y]. -/
def QuotientStep {d : ℕ} (η : ℝ) (b : ACBlock d) (D : Hilb ℝ d →L[ℝ] X)
    (P Q : Submodule ℝ X) : Prop :=
  ‖D‖ ≤ 2 ∧ (∀ h, D h ∈ P) ∧
  ∃ C : Coordinates b.N →ₗ[ℝ] X, Q = P ⊔ LinearMap.range C ∧
    (∀ v ∈ b.V, C v = η • D (b.adjoint v)) ∧
    ∀ x ∈ P, ∀ y : Coordinates b.N, ‖x + C y‖ =
      ⨅ v : b.V, ‖x - η • D (b.adjoint v.val)‖ + meanL1 (y + v.val)

/-- At stage n, use the k-th entry on the list originating at i. -/
def Scheduled (n i k : ℕ) : Prop := 0 < i ∧ i ≤ n ∧ k < n

def NextSpace (E : ℕ → Submodule ℝ X) (P : ℕ → ℕ → ℕ → Submodule ℝ X)
    (n i k : ℕ) : Submodule ℝ X :=
  if k + 1 < n then P n i (k + 1)
  else if i < n then P n (i + 1) 0
  else E (n + 1)

/-- A realisation inside X of the increasing chain of Section 3. The index
function is strictly increasing in the prescribed order, allowing gaps. -/
structure Construction (r : ACRun) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  η : ℝ
  η_pos : 0 < η
  small : (1 + r.M) * (2 * η / r.κ) ≤ 1 / 2
  E : ℕ → Submodule ℝ X
  J : ∀ n, Hilb ℝ (2 * n) →L[ℝ] X
  entries : ∀ n, ℕ → Entry X n
  P : ℕ → ℕ → ℕ → Submodule ℝ X
  idx : ℕ → ℕ → ℕ → ℕ
  initial : E 1 = ⊥
  finiteStage : ∀ n, 0 < n → FiniteDimensional ℝ (E n)
  dense : Dense {x : X | ∃ n, 0 < n ∧ x ∈ E n}
  hilbertSum : ∀ n, 0 < n → ∀ x ∈ E n, ∀ h, ‖x + J n h‖ = ‖x‖ + ‖h‖
  first : ∀ n, 0 < n → P n 1 0 = E n ⊔ LinearMap.range (J n).toLinearMap
  lists : ∀ n, 0 < n → StageList (E n) (entries n)
  ordered : ∀ n i k m p q, Scheduled n i k → Scheduled m p q →
    (n < m ∨ (n = m ∧ (i < p ∨ (i = p ∧ k < q)))) → idx n i k < idx m p q
  agreement : ∀ n i k, Scheduled n i k → r.dim (idx n i k) = (entries i k).d
  quotient : ∀ n i k (h : Scheduled n i k),
    QuotientStep η (cast (congrArg ACBlock (agreement n i k h)) (r.block (idx n i k)))
      ((entries i k).operator (J i)) (P n i k) (NextSpace E P n i k)

variable {r : ACRun}

def Construction.K (c : Construction r X) : ℝ := r.B / c.η

/-- Lemma 3.1. -/
def Lemma31 : Prop :=
  ∀ (r : ACRun) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    Construction r X → HasSchurProperty ℝ X

/-! ## Section 4. The two lifting assertions -/

/-- The coordinate functionals have squared norms summing to at most one. -/
def CoordinateBound {d : ℕ} (F : X →L[ℝ] Hilb ℝ d) : Prop :=
  (∑ a : Fin d, ‖(EuclideanSpace.proj a).comp F‖ ^ 2) ≤ 1

/-- For a skipped index j, the space immediately before the next used
index is the domain in the lifting assertion. -/
def Construction.firstFrom (c : Construction r X) (j n i k : ℕ) : Prop :=
  Scheduled n i k ∧ j ≤ c.idx n i k ∧
    ∀ m p q, Scheduled m p q → j ≤ c.idx m p q → c.idx n i k ≤ c.idx m p q

/-- Express annihilation on the original graph in the ambient space X. -/
def KillsRange {d : ℕ} {P : Submodule ℝ X} (D : Hilb ℝ d →L[ℝ] X)
    (A : P →L[ℝ] Y) : Prop :=
  ∀ x : P, x.val ∈ Set.range D → A x = 0

/-- Lemma 4.1. The same lift can preserve the vanishing on a graph when
the index j is used for that graph. -/
def Lemma41 : Prop :=
  ∀ (r : ACRun) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (c : Construction r X) (j n i k : ℕ), c.firstFrom j n i k →
    ∀ F : c.P n i k →L[ℝ] Hilb ℝ (r.dim j), CoordinateBound F →
      ∃ A : c.P n i k →L[ℝ] (r.block j).V,
        (∀ x, (r.block j).adjoint (A x).val = F x) ∧ ‖A‖ ≤ r.B ∧
        (c.idx n i k = j → (c.entries i k).U.isSome = true →
          KillsRange ((c.entries i k).operator (c.J i)) F →
          KillsRange ((c.entries i k).operator (c.J i)) A)

/-! ## Section 5. The trace estimate and graph distances -/

def Construction.skips (c : Construction r X) (j : ℕ) : Prop :=
  ∀ n i k, Scheduled n i k → c.idx n i k ≠ j

def TraceBound {d : ℕ} (D : Hilb ℝ d →L[ℝ] X) (T : X →L[ℝ] Y)
    (F : Y →L[ℝ] Hilb ℝ d) (K : ℝ) : Prop :=
  |LinearMap.trace ℝ (Hilb ℝ d) (F.comp (T.comp D)).toLinearMap| ≤ K * ‖T‖

/-- Lemma 5.1. Stating the two cases separately keeps the endomorphism
case on one space and uses exactly the same finite-dimensional run in both. -/
def Lemma51 : Prop :=
  ∀ (r : ACRun) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (c : Construction r X) (i k : ℕ), 0 < i →
    let e := c.entries i k
    let D := e.operator (c.J i)
    (e.U.isSome = true → ∀ (T : X →L[ℝ] X) (F : X →L[ℝ] Hilb ℝ e.d),
      CoordinateBound F → F.comp D = 0 → TraceBound D T F c.K) ∧
    (∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
        (c' : Construction r Y),
      Set.Infinite {j | c'.skips j ∧ ∃ n, Scheduled n i k ∧ c.idx n i k = j} →
      ∀ (T : X →L[ℝ] Y) (F : Y →L[ℝ] Hilb ℝ e.d),
        CoordinateBound F → TraceBound D T F c.K)

/-- Corollary 5.2, for all graph pairs, including pairs outside the lists. -/
def Corollary52 : Prop :=
  ∀ (r : ACRun) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (c : Construction r X) (n d : ℕ) (L : Hilb ℝ d →L[ℝ] X)
    (U : Hilb ℝ d →L[ℝ] Hilb ℝ (2 * n)), 0 < n → GraphPair (c.E n) L U →
    ∀ T : X →L[ℝ] X,
      let D := L + (c.J n).comp U
      Real.sqrt (∑ a : Fin d, Metric.infDist (T (D (unitVec ℝ a))) (Set.range D) ^ 2)
        ≤ c.K * ‖T‖

/-! ## Section 6. Scalar approximation -/

/-- Lemma 6.1. The scalar here may depend on the Euclidean summand. -/
def Lemma61 : Prop :=
  ∀ (r : ACRun) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (c : Construction r X) (T : X →L[ℝ] X) (n : ℕ), 0 < n →
    ∃ a : ℝ, |a| ≤ 2 * ‖T‖ ∧
      Real.sqrt (∑ i : Fin (2 * n), ‖(T - a • ContinuousLinearMap.id ℝ X)
        (c.J n (unitVec ℝ i))‖ ^ 2) ≤ 17 * c.K * ‖T‖

/-- Proposition 6.2. One scalar works simultaneously for all test maps. -/
def Proposition62 : Prop :=
  ∀ (r : ACRun) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (c : Construction r X) (T : X →L[ℝ] X),
    ∃ a : ℝ, PiTwoBound (T - a • ContinuousLinearMap.id ℝ X) (90 * c.K * ‖T‖)

end ScalarPlusNuclear

end

-- Families
/-! The tree construction and passage to complex scalars in Section 8.
These are intermediate formulations, separate from Theorems 1.1 and 1.2. -/

noncomputable section
namespace ScalarPlusNuclear

def CommonPrefix (α β : Branch) (n : ℕ) : Prop :=
  ∀ i : ℕ, i < n → α i = β i

/-- A quotient index belongs to a node and a position in that node's list of
steps. Two branches therefore use the same indices up to their separation. -/
def TreeIndices {r : ACRun} {X : Branch → Space ℝ}
    (c : ∀ α, Construction r (X α).carrier) : Prop :=
  ∀ α β : Branch, ∀ n i k m p q : ℕ, Scheduled n i k → Scheduled m p q →
    ((c α).idx n i k = (c β).idx m p q ↔
      n = m ∧ i = p ∧ k = q ∧ CommonPrefix α β n)

/-- The existence assertion for the family of real constructions.
The same finite-dimensional run is used for every branch. -/
def BranchConstructions : Prop :=
  ∃ (r : ACRun) (X : Branch → Space ℝ) (c : ∀ α, Construction r (X α).carrier),
    TreeIndices (X := X) c

def BetweenBranches : Prop :=
  ∀ (r : ACRun) (X : Branch → Space ℝ) (c : ∀ α, Construction r (X α).carrier),
    TreeIndices (X := X) c → ∀ α β, α ≠ β →
    ∀ T : (X α).carrier →L[ℝ] (X β).carrier,
      PiTwoBound T ((c α).K * ‖T‖) ∧ IsNuclear T

end ScalarPlusNuclear

end

-- Blocks
noncomputable section

open scoped InnerProductSpace

namespace ScalarPlusNuclear.Proofs

theorem meanPair_nonneg {N : ℕ} (z : Coordinates N) : 0 ≤ meanPair z z := by
  exact div_nonneg (Finset.sum_nonneg fun t _ => mul_self_nonneg (z t)) (Nat.cast_nonneg N)

theorem meanPair_sq_le {N : ℕ} (x y : Coordinates N) :
    meanPair x y ^ 2 ≤ meanPair x x * meanPair y y := by
  unfold meanPair
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  simp only [sq] at h
  simpa only [div_pow, div_mul_div_comm, ← sq] using
    (div_le_div_of_nonneg_right h (sq_nonneg (N : ℝ)))

theorem euclidean_sum_unitVec {d : ℕ} (h : Hilb ℝ d) :
    (∑ a : Fin d, h a • unitVec ℝ a) = h := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, unitVec]
    using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr h

theorem inner_row {d : ℕ} (b : ACBlock d) (h : Hilb ℝ d) (t : Fin b.N) :
    ⟪h, b.row t⟫_ℝ = b.I h t := by
  rw [ACBlock.row, inner_sum]
  simp_rw [real_inner_smul_right, unitVec, EuclideanSpace.inner_single_right, one_mul]
  have heq := congrArg (fun x => b.I x t) (euclidean_sum_unitVec h)
  simp only [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul] at heq
  nth_rw 1 [← heq]
  apply Finset.sum_congr rfl
  intro a _
  simp [unitVec, mul_comm]

theorem inner_adjoint {d : ℕ} (b : ACBlock d) (h : Hilb ℝ d) (z : Coordinates b.N) :
    ⟪h, b.adjoint z⟫_ℝ = meanPair (b.I h) z := by
  rw [ACBlock.adjoint, real_inner_smul_right, inner_sum, meanPair, div_eq_inv_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [real_inner_smul_right, inner_row, mul_comm]

theorem adjoint_le_sqrt_meanPair {d : ℕ} (b : ACBlock d)
    {κ : ℝ} (hb : b.admissible κ) (z : Coordinates b.N) :
    ‖b.adjoint z‖ ≤ Real.sqrt (meanPair z z) := by
  by_cases hz : b.adjoint z = 0
  · simp [hz, Real.sqrt_nonneg]
  · have hn := norm_pos_iff.mpr hz
    have h := meanPair_sq_le (b.I (b.adjoint z)) z
    rw [← inner_adjoint, real_inner_self_eq_norm_sq, hb.1] at h
    have hs : ‖b.adjoint z‖ ^ 2 ≤ meanPair z z := by
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn)
      calc
        ‖b.adjoint z‖ ^ 2 * ‖b.adjoint z‖ ^ 2 = (‖b.adjoint z‖ ^ 2) ^ 2 := by ring
        _ ≤ _ := h
    exact Real.le_sqrt_of_sq_le hs

theorem adjoint_le_meanL1_div {d : ℕ} (b : ACBlock d)
    {κ : ℝ} (hb : b.admissible κ) (hκ : 0 < κ) {z : Coordinates b.N} (hz : z ∈ b.V) :
    ‖b.adjoint z‖ ≤ meanL1 z / κ := by
  apply (adjoint_le_sqrt_meanPair b hb z).trans
  apply (le_div_iff₀ hκ).2
  rw [mul_comm]
  exact hb.2.2.2.2.2 z (Or.inl hz)

theorem adjoint_le_supNorm {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) (z : Coordinates b.N) : ‖b.adjoint z‖ ≤ ‖z‖ := by
  apply (adjoint_le_sqrt_meanPair b hb z).trans
  rw [← Real.sqrt_sq (norm_nonneg z)]
  apply Real.sqrt_le_sqrt
  rw [meanPair, div_le_iff₀ (Nat.cast_pos.mpr b.positive), mul_comm]
  calc
    (∑ t, z t * z t) ≤ ∑ _ : Fin b.N, ‖z‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro t _
      calc
        z t * z t = |z t| ^ 2 := by rw [sq_abs, sq]
        _ ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm z t) 2
    _ = _ := by simp

def blockAdjointLinear {d : ℕ} (b : ACBlock d) : Coordinates b.N →ₗ[ℝ] Hilb ℝ d where
  toFun := b.adjoint
  map_add' x y := by
    simp only [ACBlock.adjoint, Pi.add_apply, add_smul, Finset.sum_add_distrib, smul_add]
  map_smul' a x := by
    simp only [ACBlock.adjoint, RingHom.id_apply, Pi.smul_apply, smul_eq_mul,
      mul_smul, Finset.smul_sum]
    simp only [← mul_smul, mul_left_comm]

theorem block_adjoint_is_leftInverse {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) (x : Hilb ℝ d) : b.adjoint (b.I x) = x := by
  have hnorm := adjoint_le_sqrt_meanPair b hb (b.I x)
  rw [hb.1, Real.sqrt_sq (norm_nonneg _)] at hnorm
  have hinner := inner_adjoint b x (b.I x)
  rw [hb.1] at hinner
  have hsub := norm_sub_sq_real x (b.adjoint (b.I x))
  rw [hinner] at hsub
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have : x - b.adjoint (b.I x) = 0 := norm_eq_zero.mp (by
    nlinarith [norm_nonneg (x - b.adjoint (b.I x))])
  exact (sub_eq_zero.mp this).symm

theorem block_adjoint_zero_on_W {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) {w : Coordinates b.N} (hw : w ∈ b.W) : b.adjoint w = 0 := by
  have h := inner_adjoint b (b.adjoint w) w
  rw [real_inner_self_eq_norm_sq] at h
  have horth := hb.2.2.1 w hw (b.I (b.adjoint w)) (LinearMap.mem_range_self _ _)
  have hsym : meanPair (b.I (b.adjoint w)) w = meanPair w (b.I (b.adjoint w)) := by
    simp only [meanPair, mul_comm]
  rw [hsym, horth] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)

theorem block_sub_I_adjoint_mem_W {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) {x : Coordinates b.N} (hx : x ∈ b.V) :
    x - b.I (b.adjoint x) ∈ b.W := by
  obtain ⟨w, hw, u, hu, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨h, rfl⟩ := hu
  have hadj : b.adjoint (w + b.I h) = h := by
    change blockAdjointLinear b (w + b.I h) = h
    rw [map_add]
    change b.adjoint w + b.adjoint (b.I h) = h
    rw [block_adjoint_zero_on_W b hb hw, block_adjoint_is_leftInverse b hb, zero_add]
  simpa only [hadj, add_sub_cancel_right] using hw

theorem meanL1_nonneg {N : ℕ} (y : Coordinates N) : 0 ≤ meanL1 y := by
  unfold meanL1
  positivity

def meanL1Seminorm (N : ℕ) : Seminorm ℝ (Coordinates N) :=
  Seminorm.of meanL1 (by
    intro x y
    unfold meanL1
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => abs_add_le (x i) (y i)) (by
    intro a x
    unfold meanL1
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum, Real.norm_eq_abs]
    ring)

end ScalarPlusNuclear.Proofs

end

-- Schedule
noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {r : ACRun}

-- Stage n+1 occupies one Hilbert addition followed by (n+1)^2 quotient steps.
private def stageStart : ℕ → ℕ
  | 0 => 0
  | n + 1 => stageStart n + (1 + (n + 1) * (n + 1))

private theorem stageStart_lt_succ (n : ℕ) : stageStart n < stageStart (n + 1) := by
  rw [stageStart]
  omega

private theorem stageStart_increasing : StrictMono stageStart :=
  strictMono_nat_of_lt_succ stageStart_lt_succ

private theorem le_stageStart : ∀ n, n ≤ stageStart n
  | 0 => Nat.zero_le _
  | n + 1 => by
    have h₁ := le_stageStart n
    have h₂ := stageStart_lt_succ n
    omega

private theorem exists_stage (t : ℕ) : ∃ n, t < stageStart (n + 1) :=
  ⟨t, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_stageStart _)⟩

private def stageAt (t : ℕ) : ℕ := Nat.find (exists_stage t)

private theorem stageAt_spec (t : ℕ) :
    stageStart (stageAt t) ≤ t ∧ t < stageStart (stageAt t + 1) := by
  refine ⟨?_, Nat.find_spec (exists_stage t)⟩
  cases hn : stageAt t with
  | zero => simp [stageStart]
  | succ n =>
    have h : n < Nat.find (exists_stage t) := by
      change n < stageAt t
      omega
    exact Nat.le_of_not_gt (Nat.find_min (exists_stage t) h)

private theorem stageAt_eq {t n : ℕ} (h₁ : stageStart n ≤ t)
    (h₂ : t < stageStart (n + 1)) : stageAt t = n := by
  obtain ⟨h₃, h₄⟩ := stageAt_spec t
  apply le_antisymm
  · by_contra! h
    exact (not_lt_of_ge (le_trans (stageStart_increasing.monotone (show n + 1 ≤ stageAt t by omega)) h₃)) h₂
  · by_contra! h
    exact (not_lt_of_ge (le_trans (stageStart_increasing.monotone (show stageAt t + 1 ≤ n by omega)) h₁)) h₄

private def slot (c : Construction r X) (n : ℕ) : ℕ → Submodule ℝ X
  | 0 => c.E (n + 1)
  | k + 1 => c.P (n + 1) (k / (n + 1) + 1) (k % (n + 1))

/-- The intervening spaces, including the Hilbert additions, in construction order. -/
def constructionChain (c : Construction r X) (t : ℕ) : Submodule ℝ X :=
  slot c (stageAt t) (t - stageStart (stageAt t))

private theorem constructionChain_offset (c : Construction r X) (n k : ℕ)
    (hk : k ≤ (n + 1) * (n + 1)) :
    constructionChain c (stageStart n + k) = slot c n k := by
  have hn : stageAt (stageStart n + k) = n := by
    apply stageAt_eq (by omega)
    rw [stageStart]
    omega
  simp [constructionChain, hn]

private theorem constructionChain_stage (c : Construction r X) (n : ℕ) :
    constructionChain c (stageStart n) = c.E (n + 1) := by
  simpa [slot] using constructionChain_offset c n 0 (Nat.zero_le _)

private theorem slot_next_quotient (c : Construction r X) (n k : ℕ)
    (h : k < (n + 1) * (n + 1)) :
    let i := k / (n + 1) + 1
    let j := k % (n + 1)
    Scheduled (n + 1) i j ∧
      constructionChain c (stageStart n + (k + 1) + 1) =
        NextSpace c.E c.P (n + 1) i j := by
  let m := n + 1
  have hm : 0 < m := Nat.succ_pos n
  let i := k / m
  let j := k % m
  have hi : i < m := (Nat.div_lt_iff_lt_mul hm).2 h
  have hj : j < m := Nat.mod_lt _ hm
  have hk : m * i + j = k := by
    simpa [i, j, Nat.add_comm] using Nat.mod_add_div k m
  have hmod (a b : ℕ) : (m * a + b) % m = b % m := by
    simp [Nat.add_mod, Nat.mul_mod_right]
  change Scheduled m (i + 1) j ∧
    constructionChain c (stageStart n + (k + 1) + 1) = NextSpace c.E c.P m (i + 1) j
  refine ⟨⟨Nat.succ_pos i, hi, hj⟩, ?_⟩
  by_cases hsmall : j + 1 < m
  · have hlt : k + 1 < m * m := by
      have hb := Nat.mul_le_mul_left m (show i + 1 ≤ m by omega)
      rw [Nat.mul_add, Nat.mul_one] at hb
      omega
    have heq : k + 1 = m * i + (j + 1) := by omega
    have hd : (k + 1) / m = i := by
      rw [heq, Nat.mul_add_div hm, Nat.div_eq_of_lt hsmall, Nat.add_zero]
    have hrem : (k + 1) % m = j + 1 := by
      rw [heq, hmod, Nat.mod_eq_of_lt hsmall]
    rw [Nat.add_assoc, constructionChain_offset c n (k + 1 + 1) hlt, slot]
    change c.P m ((k + 1) / m + 1) ((k + 1) % m) = _
    simp [NextSpace, hsmall, hd, hrem]
  · have heq : k + 1 = m * (i + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    by_cases hi' : i + 1 < m
    · have hlt : k + 1 < m * m := heq ▸ Nat.mul_lt_mul_of_pos_left hi' hm
      rw [Nat.add_assoc, constructionChain_offset c n (k + 1 + 1) hlt, slot]
      change c.P m ((k + 1) / m + 1) ((k + 1) % m) = _
      simp [NextSpace, hsmall, hi', heq, Nat.mul_comm m (i + 1)]
    · have hlast : i + 1 = m := by omega
      have hnext : stageStart n + (k + 1) + 1 = stageStart (n + 1) := by
        rw [stageStart, heq, hlast]
        change stageStart n + (m * m) + 1 = stageStart n + (1 + m * m)
        omega
      rw [hnext, constructionChain_stage]
      simp [NextSpace, hsmall, hi', m]

private theorem cast_admissible {d e : ℕ} (h : d = e) (b : ACBlock d)
    (hb : b.admissible r.κ) : (cast (congrArg ACBlock h) b).admissible r.κ := by
  subst e
  exact hb

theorem constructionChain_step (c : Construction r X) (t : ℕ) :
    (∃ (d : ℕ) (J : Hilb ℝ d →L[ℝ] X),
      constructionChain c (t + 1) = constructionChain c t ⊔ LinearMap.range J.toLinearMap ∧
      ∀ x ∈ constructionChain c t, ∀ h, ‖x + J h‖ = ‖x‖ + ‖h‖) ∨
    ∃ (d : ℕ) (b : ACBlock d) (D : Hilb ℝ d →L[ℝ] X),
      b.admissible r.κ ∧ QuotientStep c.η b D (constructionChain c t)
        (constructionChain c (t + 1)) := by
  obtain ⟨h₁, h₂⟩ := stageAt_spec t
  let n := stageAt t
  change stageStart n ≤ t at h₁
  change t < stageStart (n + 1) at h₂
  rw [stageStart] at h₂
  obtain ⟨k, hEq⟩ := Nat.exists_eq_add_of_le h₁
  rw [hEq] at h₂ ⊢
  have hk : k ≤ (n + 1) * (n + 1) := by omega
  rw [constructionChain_offset c n k hk]
  cases k with
  | zero =>
    left
    refine ⟨2 * (n + 1), c.J (n + 1), ?_, c.hilbertSum (n + 1) (Nat.succ_pos _)⟩
    rw [Nat.add_assoc, constructionChain_offset c n 1 (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))]
    simpa [slot] using c.first (n + 1) (Nat.succ_pos _)
  | succ k =>
    right
    have hk' : k < (n + 1) * (n + 1) := hk
    obtain ⟨hs, hnext⟩ := slot_next_quotient c n k hk'
    let i := k / (n + 1) + 1
    let j := k % (n + 1)
    let b := cast (congrArg ACBlock (c.agreement _ i j hs)) (r.block (c.idx _ i j))
    refine ⟨_, b, (c.entries i j).operator (c.J i), ?_, ?_⟩
    · exact cast_admissible (c.agreement (n + 1) i j hs) _ (r.valid.1 (c.idx (n + 1) i j))
    · rw [hnext]
      exact c.quotient _ i j hs

theorem constructionChain_monotone (c : Construction r X) : Monotone (constructionChain c) := by
  apply monotone_nat_of_le_succ
  intro t
  rcases constructionChain_step c t with ⟨_, _, h, _⟩ | ⟨_, _, _, _, _, _, C, h, _⟩
  · rw [h]
    exact le_sup_left
  · rw [h]
    exact le_sup_left

theorem construction_stages_monotone (c : Construction r X) :
    Monotone (fun n : ℕ => c.E (n + 1)) := by
  intro i j hij
  change c.E (i + 1) ≤ c.E (j + 1)
  rw [← constructionChain_stage c i, ← constructionChain_stage c j]
  exact constructionChain_monotone c (stageStart_increasing.monotone hij)

theorem construction_stage_le (c : Construction r X) {i j : ℕ}
    (hi : 0 < i) (hij : i ≤ j) : c.E i ≤ c.E j := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show 0 < j by omega).ne'
  exact construction_stages_monotone c (Nat.le_of_succ_le_succ hij)

theorem constructionChain_finite (c : Construction r X) (t : ℕ) :
    FiniteDimensional ℝ (constructionChain c t) := by
  obtain ⟨_, ht⟩ := stageAt_spec t
  have h := constructionChain_monotone c ht.le
  rw [constructionChain_stage] at h
  let _ := c.finiteStage (stageAt t + 1 + 1) (Nat.succ_pos _)
  exact FiniteDimensional.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

theorem constructionChain_dense (c : Construction r X) :
    Dense (↑(⨆ t, constructionChain c t) : Set X) := by
  apply c.dense.mono
  rintro x ⟨n, hn, hx⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact Submodule.mem_iSup_of_mem (stageStart k) (constructionChain_stage c k ▸ hx)

theorem exists_firstFrom (c : Construction r X) (j : ℕ) :
    ∃ n i k, c.firstFrom j n i k := by
  have hmono : StrictMono (fun n : ℕ => c.idx (n + 1) 1 0) := by
    intro a b hab
    have hs (n : ℕ) : Scheduled (n + 1) 1 0 :=
      ⟨Nat.one_pos, Nat.succ_le_succ (Nat.zero_le _), Nat.succ_pos _⟩
    exact c.ordered _ _ _ _ _ _ (hs a) (hs b) (Or.inl (Nat.succ_lt_succ hab))
  let P := fun t => j ≤ t ∧ ∃ n i k, Scheduled n i k ∧ c.idx n i k = t
  have he : ∃ t, P t :=
    ⟨_, hmono.le_apply, j + 1, 1, 0, ⟨by omega, by omega, by omega⟩, rfl⟩
  classical
  obtain ⟨hj, n, i, k, hs, heq⟩ := Nat.find_spec he
  refine ⟨n, i, k, hs, heq ▸ hj, ?_⟩
  intro m p q hmpq hj'
  rw [heq]
  exact Nat.find_min' he ⟨hj', m, p, q, hmpq, rfl⟩

/-- Time immediately before the Hilbert addition at a positive stage. -/
def hilbertTime (n : ℕ) : ℕ := stageStart (n - 1)

/-- Time immediately before a scheduled quotient. -/
def quotientTime (n i k : ℕ) : ℕ := hilbertTime n + ((i - 1) * n + k + 1)

theorem hilbertTime_lt_quotientTime_origin {n i k : ℕ} (h : Scheduled n i k) :
    hilbertTime i < quotientTime n i k := by
  have hi : hilbertTime i ≤ hilbertTime n :=
    stageStart_increasing.monotone (Nat.sub_le_sub_right h.2.1 1)
  unfold quotientTime
  omega

private theorem quotientSlot_lt {n i k : ℕ} (h : Scheduled n i k) :
    (i - 1) * n + k < n * n := by
  have hi : i - 1 + 1 ≤ n := by
    have h₁ := h.1
    have h₂ := h.2.1
    omega
  have hle := Nat.mul_le_mul_right n hi
  rw [Nat.add_mul, one_mul] at hle
  have hk := h.2.2
  omega

private theorem quotientSlot_div_mod {n i k : ℕ} (h : Scheduled n i k) :
    ((i - 1) * n + k) / n + 1 = i ∧ ((i - 1) * n + k) % n = k := by
  have hn := h.1.trans_le h.2.1
  have hi := h.1
  have hk := h.2.2
  refine ⟨?_, ?_⟩
  · rw [Nat.mul_comm (i - 1) n, Nat.mul_add_div hn, Nat.div_eq_of_lt hk]
    omega
  · simp [Nat.add_mod, Nat.mod_eq_of_lt hk]

theorem constructionChain_before_hilbert (c : Construction r X) {n : ℕ} (hn : 0 < n) :
    constructionChain c (hilbertTime n) = c.E n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact constructionChain_stage c n

theorem constructionChain_after_hilbert (c : Construction r X) {n : ℕ} (hn : 0 < n) :
    constructionChain c (hilbertTime n + 1) = c.P n 1 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  change constructionChain c (stageStart n + 1) = _
  rw [constructionChain_offset c n 1 (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))]
  simp [slot]

theorem constructionChain_before_quotient (c : Construction r X) {n i k : ℕ}
    (h : Scheduled n i k) :
    constructionChain c (quotientTime n i k) = c.P n i k := by
  have hn := h.1.trans_le h.2.1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hv := quotientSlot_lt h
  change constructionChain c (stageStart n + ((i - 1) * (n + 1) + k + 1)) = _
  rw [constructionChain_offset c n _ hv, slot]
  obtain ⟨hd, hm⟩ := quotientSlot_div_mod h
  rw [hd, hm]

theorem constructionChain_after_quotient (c : Construction r X) {n i k : ℕ}
    (h : Scheduled n i k) :
    constructionChain c (quotientTime n i k + 1) = NextSpace c.E c.P n i k := by
  have hn := h.1.trans_le h.2.1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hv := quotientSlot_lt h
  change constructionChain c (stageStart n + ((i - 1) * (n + 1) + k + 1) + 1) = _
  obtain ⟨_, hnext⟩ := slot_next_quotient c n _ hv
  obtain ⟨hd, hm⟩ := quotientSlot_div_mod h
  rwa [hd, hm] at hnext

theorem constructionChain_location (t : ℕ) :
    (∃ n, 0 < n ∧ t = hilbertTime n) ∨
      ∃ n i k, Scheduled n i k ∧ t = quotientTime n i k := by
  let n := stageAt t
  obtain ⟨hl, hh⟩ := stageAt_spec t
  change stageStart n ≤ t at hl
  change t < stageStart (n + 1) at hh
  rw [stageStart] at hh
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hl
  rw [hs] at hh
  cases s with
  | zero => exact Or.inl ⟨n + 1, Nat.succ_pos _, by simpa [hilbertTime] using hs⟩
  | succ s =>
    right
    let i := s / (n + 1) + 1
    let k := s % (n + 1)
    have hlt : s < (n + 1) * (n + 1) := by omega
    have hi : i ≤ n + 1 := (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).2 hlt
    have hk : k < n + 1 := Nat.mod_lt _ (Nat.succ_pos n)
    refine ⟨n + 1, i, k, ⟨Nat.succ_pos _, hi, hk⟩, ?_⟩
    have h : (s / (n + 1)) * (n + 1) + s % (n + 1) = s := by
      calc
        _ = s % (n + 1) + (n + 1) * (s / (n + 1)) := by ac_rfl
        _ = s := Nat.mod_add_div s (n + 1)
    simpa only [quotientTime, hilbertTime, Nat.add_sub_cancel, i, k, h] using hs

private theorem quotientTime_lt_nextStage {n i k : ℕ} (h : Scheduled n i k) :
    quotientTime n i k < stageStart n := by
  have hn : 0 < n := h.1.trans_le h.2.1
  have hv := quotientSlot_lt h
  cases n with
  | zero => omega
  | succ n =>
    change stageStart n + ((i - 1) * (n + 1) + k + 1) < stageStart (n + 1)
    rw [stageStart]
    omega

theorem quotientTime_lt_of_lex {n i k m p q : ℕ} (h : Scheduled n i k)
    (h' : Scheduled m p q) (hlex : n < m ∨ (n = m ∧ (i < p ∨ (i = p ∧ k < q)))) :
    quotientTime n i k < quotientTime m p q := by
  rcases hlex with hnm | ⟨rfl, hip | ⟨rfl, hkq⟩⟩
  · exact (quotientTime_lt_nextStage h).trans_le
      ((stageStart_increasing.monotone (show n ≤ m - 1 by omega)).trans (Nat.le_add_right _ _))
  · have hpos := h.1
    have hstep := Nat.mul_le_mul_right n (show i - 1 + 1 ≤ p - 1 by omega)
    have hk := h.2.2
    rw [Nat.add_mul, one_mul] at hstep
    unfold quotientTime
    omega
  · unfold quotientTime
    omega

theorem quotientTime_lex_of_lt {n i k m p q : ℕ} (h : Scheduled n i k)
    (h' : Scheduled m p q) (ht : quotientTime n i k < quotientTime m p q) :
    n < m ∨ (n = m ∧ (i < p ∨ (i = p ∧ k < q))) := by
  by_contra! hlex
  obtain hnm | rfl := lt_or_eq_of_le hlex.1
  · exact (asymm ht) (quotientTime_lt_of_lex h' h (Or.inl hnm))
  have hpi : p ≤ i := (hlex.2 rfl).1
  obtain hpi | rfl := lt_or_eq_of_le hpi
  · exact (asymm ht) (quotientTime_lt_of_lex h' h (Or.inr ⟨rfl, Or.inl hpi⟩))
  have hqk : q ≤ k := (hlex.2 rfl).2 rfl
  obtain hqk | rfl := lt_or_eq_of_le hqk
  · exact (asymm ht) (quotientTime_lt_of_lex h' h (Or.inr ⟨rfl, Or.inr ⟨rfl, hqk⟩⟩))
  exact lt_irrefl _ ht

theorem quotientIndex_lt_of_time_lt (c : Construction r X) {n i k m p q : ℕ}
    (h : Scheduled n i k) (h' : Scheduled m p q)
    (ht : quotientTime n i k < quotientTime m p q) :
    c.idx n i k < c.idx m p q :=
  c.ordered n i k m p q h h' (quotientTime_lex_of_lt h h' ht)

theorem quotientTime_lt_of_index_lt (c : Construction r X) {n i k m p q : ℕ}
    (h : Scheduled n i k) (h' : Scheduled m p q)
    (hidx : c.idx n i k < c.idx m p q) :
    quotientTime n i k < quotientTime m p q := by
  apply quotientTime_lt_of_lex h h'
  by_contra! hlex
  obtain hnm | rfl := lt_or_eq_of_le hlex.1
  · exact (asymm hidx) (c.ordered _ _ _ _ _ _ h' h (Or.inl hnm))
  obtain hpi | rfl := lt_or_eq_of_le (hlex.2 rfl).1
  · exact (asymm hidx) (c.ordered _ _ _ _ _ _ h' h (Or.inr ⟨rfl, Or.inl hpi⟩))
  obtain hqk | rfl := lt_or_eq_of_le ((hlex.2 rfl).2 rfl)
  · exact (asymm hidx) (c.ordered _ _ _ _ _ _ h' h (Or.inr ⟨rfl, Or.inr ⟨rfl, hqk⟩⟩))
  exact lt_irrefl _ hidx

theorem quotientIndex_lt_before_firstFrom (c : Construction r X) {j n i k m p q : ℕ}
    (h : c.firstFrom j n i k) (h' : Scheduled m p q)
    (ht : quotientTime m p q < quotientTime n i k) : c.idx m p q < j := by
  by_contra! hj
  exact (not_le_of_gt (quotientIndex_lt_of_time_lt c h' h.1 ht)) (h.2.2 m p q h' hj)

end ScalarPlusNuclear.Proofs

end

-- MainReduction
noncomputable section

open TopologicalSpace

namespace ScalarPlusNuclear.Proofs

theorem construction_infiniteDimensional {r : ACRun} {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (c : Construction r X) :
    ¬ FiniteDimensional ℝ X := by
  intro h
  let n := Module.finrank ℝ X + 1
  have hnorm (x : Hilb ℝ (2 * n)) : ‖c.J n x‖ = ‖x‖ := by
    simpa using c.hilbertSum n (Nat.succ_pos _) 0 (c.E n).zero_mem x
  let J : Hilb ℝ (2 * n) →ₗᵢ[ℝ] X :=
    { toLinearMap := (c.J n).toLinearMap
      norm_map' := hnorm }
  have hdim := LinearMap.finrank_le_finrank_of_injective J.injective
  rw [finrank_euclideanSpace_fin] at hdim
  dsimp [n] at hdim
  omega


end ScalarPlusNuclear.Proofs

end

-- Lifting
noncomputable section

open scoped InnerProductSpace BigOperators

namespace ScalarPlusNuclear.Proofs

theorem meanPair_swap {N : ℕ} (x y : Coordinates N) :
    meanPair x y = meanPair y x := by
  simp only [meanPair, mul_comm]

theorem meanPair_add {N : ℕ} (x y z : Coordinates N) :
    meanPair (x + y) z = meanPair x z + meanPair y z := by
  simp only [meanPair, Pi.add_apply, add_mul, Finset.sum_add_distrib, add_div]

theorem coord_eq_zero_of_meanPair_eq_zero {N : ℕ} (hN : 0 < N)
    {x : Coordinates N} (hx : meanPair x x = 0) : x = 0 := by
  have hd : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hs : ∑ t, x t * x t = 0 := (div_eq_zero_iff.mp hx).resolve_right hd
  ext t
  have ht := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => mul_self_nonneg (x i))
    (Finset.mem_univ t)
  rw [hs] at ht
  simp only [Pi.zero_apply]
  nlinarith [mul_self_nonneg (x t)]

theorem block_orthogonal_V_R {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) {v z : Coordinates b.N} (hv : v ∈ b.V) (hz : z ∈ b.R) :
    meanPair v z = 0 := by
  obtain ⟨w, hw, h, hh, rfl⟩ := Submodule.mem_sup.mp hv
  rw [meanPair_add, hb.2.2.2.2.1 w hw z hz, hb.2.2.2.1 h hh z hz, add_zero]

theorem block_mem_V_of_orthogonal_R {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) (x : Coordinates b.N)
    (hx : ∀ z ∈ b.R, meanPair x z = 0) : x ∈ b.V := by
  have hx' : x ∈ b.V ⊔ b.R := by rw [hb.2.1]; exact Submodule.mem_top
  obtain ⟨v, hv, z, hz, rfl⟩ := Submodule.mem_sup.mp hx'
  have h := hx z hz
  rw [meanPair_add, block_orthogonal_V_R b hb hv hz, zero_add] at h
  simpa only [coord_eq_zero_of_meanPair_eq_zero b.positive h, add_zero] using hv

theorem coord_sum_single {N : ℕ} (x : Coordinates N) :
    (∑ i : Fin N, x i • (Pi.single i 1 : Coordinates N)) = x := by
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem meanPair_representation {N : ℕ} (hN : 0 < N)
    (g : Coordinates N →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ y, |g y| ≤ C * meanL1 y) :
    ∃ z : Coordinates N, ‖z‖ ≤ C ∧ ∀ y, g y = meanPair y z := by
  let z : Coordinates N := fun i => (N : ℝ) * g (Pi.single i 1)
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨z, (pi_norm_le_iff_of_nonneg hC).2 fun i => ?_, fun y => ?_⟩
  · have h1 : meanL1 (Pi.single i (1 : ℝ) : Coordinates N) = 1 / N := by
      rw [meanL1, Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    have h := hg (Pi.single i 1)
    rw [h1] at h
    change ‖(N : ℝ) * g (Pi.single i 1)‖ ≤ C
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hN']
    calc
      _ ≤ (N : ℝ) * (C * (1 / N)) := mul_le_mul_of_nonneg_left h hN'.le
      _ = C := by field_simp
  · have h := congrArg g (coord_sum_single y)
    simp only [map_sum, map_smul, smul_eq_mul] at h
    rw [← h, meanPair]
    simp only [z, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    field_simp

theorem exists_block_adjoint_preimage {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) (hκ : 0 < κ) (x : Hilb ℝ d) :
    ∃ z : b.V, b.adjoint z.val = x ∧ ‖z‖ ≤ ‖x‖ / κ := by
  let L : b.S →ₗ[ℝ] ℝ :=
    ((innerSL ℝ x).toLinearMap.comp (blockAdjointLinear b)).comp b.S.subtype
  let C := ‖x‖ / κ
  have hC : 0 ≤ C := div_nonneg (norm_nonneg _) hκ.le
  let μ := meanL1Seminorm b.N
  let p := Seminorm.of (fun y => C * μ y)
    (fun y z => (mul_le_mul_of_nonneg_left (map_add_le_add μ y z) hC).trans_eq (mul_add _ _ _))
    (fun a y => by rw [map_smul_eq_mul]; ring)
  have hL (y : b.S) : L y ≤ p y.val := by
    have hbound : ‖b.adjoint y.val‖ ≤ meanL1 y.val / κ := by
      have H := hb.2.2.2.2.2 y.val (Or.inr y.prop)
      exact (adjoint_le_sqrt_meanPair b hb _).trans
        ((le_div_iff₀ hκ).2 (by rwa [mul_comm]))
    change ⟪x, b.adjoint y.val⟫_ℝ ≤ C * meanL1 y.val
    calc
      _ ≤ ‖x‖ * ‖b.adjoint y.val‖ := real_inner_le_norm _ _
      _ ≤ ‖x‖ * (meanL1 y.val / κ) := mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
      _ = _ := by unfold C; ring
  obtain ⟨g, hg, hgn⟩ := Module.Dual.exists_extension_of_le_seminorm_real b.S L hL
  obtain ⟨z, hzn, hzrepr⟩ := meanPair_representation b.positive g hC hgn
  have hgS (y : Coordinates b.N) (hy : y ∈ b.S) :
      meanPair y z = ⟪x, b.adjoint y⟫_ℝ := (hzrepr y).symm.trans (hg ⟨y,hy⟩)
  have hzV : z ∈ b.V := by
    apply block_mem_V_of_orthogonal_R b hb
    intro u hu
    have huS : u ∈ b.S := (show b.R ≤ b.S from le_sup_right) hu
    have hOrth := hb.2.2.2.1 (b.I (b.adjoint u)) (LinearMap.mem_range_self _ _) u hu
    have hzero : b.adjoint u = 0 := by
      rw [← inner_adjoint, real_inner_self_eq_norm_sq] at hOrth
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hOrth)
    rw [meanPair_swap, hgS u huS, hzero, inner_zero_right]
  refine ⟨⟨z,hzV⟩, ?_, hzn⟩
  have hh (h : Hilb ℝ d) : ⟪h, b.adjoint z⟫_ℝ = ⟪h, x⟫_ℝ := by
    have hH : b.I h ∈ b.S := (show b.H ≤ b.S from le_sup_left)
      (LinearMap.mem_range_self _ _)
    rw [inner_adjoint, hgS (b.I h) hH, block_adjoint_is_leftInverse b hb, real_inner_comm]
  apply ext_inner_left ℝ
  exact hh

theorem hilbert_block_lift {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) (hκ : 0 < κ) {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (F : H →L[ℝ] Hilb ℝ d) (hF : CoordinateBound F) :
    ∃ Z : H →L[ℝ] b.V, (∀ x, b.adjoint (Z x).val = F x) ∧ ‖Z‖ ≤ κ⁻¹ := by
  let e := stdOrthonormalBasis ℝ H
  choose z hzadj hzn using fun i => exists_block_adjoint_preimage b hb hκ (F (e i))
  let G := e.toBasis.constr ℝ z
  have hGe (i : Fin (Module.finrank ℝ H)) : G (e i) = z i :=
    e.toBasis.constr_basis ℝ z i
  have hformula (x : H) : G x = ∑ i, e.repr x i • z i := by
    have h := congrArg G (e.sum_repr x)
    simpa only [map_sum, map_smul, hGe] using h.symm
  have hFsum : (∑ i, ‖F (e i)‖ ^ 2) ≤ 1 := by
    have hnorm (x : Hilb ℝ d) : ‖x‖ ^ 2 = ∑ a, x a ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq x
    simp only [hnorm]
    rw [Finset.sum_comm]
    have hn (a : Fin d) : (∑ i, F (e i) a ^ 2) = ‖(EuclideanSpace.proj a).comp F‖ ^ 2 :=
      (e.norm_dual ((EuclideanSpace.proj a).comp F)).symm
    simpa only [CoordinateBound, hn] using hF
  have hzsum : (∑ i, ‖z i‖ ^ 2) ≤ κ⁻¹ ^ 2 := by
    calc
      (∑ i, ‖z i‖ ^ 2) ≤ ∑ i, (‖F (e i)‖ / κ) ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hzn i) 2
      _ ≤ κ⁻¹ ^ 2 := by
        simp only [div_pow, ← Finset.sum_div, inv_pow]
        exact (div_le_div_of_nonneg_right hFsum (sq_nonneg _)).trans_eq (one_div _)
  have hnorm (x : H) : ‖G x‖ ≤ κ⁻¹ * ‖x‖ := by
    rw [hformula]
    have hs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun i => |e.repr x i|) (fun i => ‖z i‖)
    have hfirst : Real.sqrt (∑ i, |e.repr x i| ^ 2) = ‖x‖ := by
      rw [← e.repr.norm_map x, EuclideanSpace.norm_eq]
      simp only [Real.norm_eq_abs]
    have hsecond := Real.sqrt_le_sqrt hzsum
    rw [Real.sqrt_sq (inv_nonneg.mpr hκ.le)] at hsecond
    calc
      ‖∑ i, e.repr x i • z i‖ ≤ ∑ i, |e.repr x i| * ‖z i‖ := by
        simpa only [norm_smul, Real.norm_eq_abs] using
          norm_sum_le Finset.univ (fun i => e.repr x i • z i)
      _ ≤ ‖x‖ * κ⁻¹ := by
        rw [hfirst] at hs
        exact hs.trans (mul_le_mul_of_nonneg_left hsecond (norm_nonneg x))
      _ = _ := mul_comm _ _
  let Z := G.mkContinuous κ⁻¹ hnorm
  refine ⟨Z, ?_, G.mkContinuous_norm_le (inv_nonneg.mpr hκ.le) hnorm⟩
  have hcomp : (blockAdjointLinear b).comp (b.V.subtype.comp G) = F.toLinearMap := by
    apply e.toBasis.ext
    intro i
    change b.adjoint (G (e i)).val = _
    rw [hGe, hzadj]
    rfl
  exact fun x => LinearMap.congr_fun hcomp x

theorem coordinateBound_comp_contraction {d : ℕ} {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : F →L[ℝ] Hilb ℝ d} (hG : CoordinateBound G) {J : E →L[ℝ] F} (hJ : ‖J‖ ≤ 1) :
    CoordinateBound (G.comp J) := by
  refine (Finset.sum_le_sum fun a _ => ?_).trans hG
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [← ContinuousLinearMap.comp_assoc]
  exact (((EuclideanSpace.proj a).comp G).opNorm_comp_le J).trans
    (mul_le_of_le_one_right (norm_nonneg _) hJ)

section SplitSum

variable {P Q H V : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A bounded operator obtained by prescribing maps on the two summands of an ℓ₁ sum. -/
theorem assemble_hilbert_sum (i : P →L[ℝ] Q) (j : H →L[ℝ] Q)
    (hnorm : ∀ x h, ‖i x + j h‖ = ‖x‖ + ‖h‖)
    (hsurj : ∀ q, ∃ x h, i x + j h = q)
    (A : P →L[ℝ] V) (Z : H →L[ℝ] V) {B : ℝ} (hA : ‖A‖ ≤ B) (hZ : ‖Z‖ ≤ B) :
    ∃ W : Q →L[ℝ] V, ‖W‖ ≤ B ∧ ∀ x h, W (i x + j h) = A x + Z h := by
  let C := i.toLinearMap.coprod j.toLinearMap
  have hC (x : P) (h : H) : C (x,h) = i x + j h := rfl
  have hinj : Function.Injective C := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    rintro ⟨x,h⟩ hmem
    have hz : i x + j h = 0 := LinearMap.mem_ker.mp hmem
    have hsum := hnorm x h
    rw [hz, norm_zero] at hsum
    change (x,h) ∈ (⊥ : Submodule ℝ (P × H))
    have hx : x = 0 := norm_le_zero_iff.mp
      ((le_add_of_nonneg_right (norm_nonneg h)).trans_eq hsum.symm)
    have hh : h = 0 := norm_le_zero_iff.mp
      ((le_add_of_nonneg_left (norm_nonneg x)).trans_eq hsum.symm)
    simp [hx, hh]
  have hs : Function.Surjective C := by
    intro q
    obtain ⟨x,h,heq⟩ := hsurj q
    exact ⟨(x,h), heq⟩
  let e := LinearEquiv.ofBijective C ⟨hinj,hs⟩
  let W := (A.toLinearMap.coprod Z.toLinearMap).comp e.symm.toLinearMap
  have hW x h : W (i x + j h) = A x + Z h := by
    rw [← hC x h]
    change (A.toLinearMap.coprod Z.toLinearMap) (e.symm (e (x,h))) = _
    rw [e.symm_apply_apply]
    rfl
  have hB : 0 ≤ B := (norm_nonneg _).trans hA
  have hbound q : ‖W q‖ ≤ B * ‖q‖ := by
    obtain ⟨x,h,rfl⟩ := hsurj q
    rw [hW, hnorm, mul_add]
    exact (norm_add_le _ _).trans
      (add_le_add (A.le_of_opNorm_le hA x) (Z.le_of_opNorm_le hZ h))
  exact ⟨W.mkContinuous B hbound, W.mkContinuous_norm_le hB hbound, hW⟩

end SplitSum

section ChainLift

variable {d : ℕ} {b : ACBlock d} {κ : ℝ} {P Q H : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

omit [FiniteDimensional ℝ H] in
private theorem lift_on_sum_of_components
    (i : P →L[ℝ] Q) (j : H →L[ℝ] Q) (hnorm : ∀ x h, ‖i x + j h‖ = ‖x‖ + ‖h‖)
    (hsurj : ∀ q, ∃ x h, i x + j h = q)
    (F : Q →L[ℝ] Hilb ℝ d) (A : P →L[ℝ] b.V) (Z : H →L[ℝ] b.V)
    (hA : ∀ x, b.adjoint (A x).val = F (i x))
    (hZ : ∀ h, b.adjoint (Z h).val = F (j h))
    {B : ℝ} (hAnorm : ‖A‖ ≤ B) (hZnorm : ‖Z‖ ≤ B) :
    ∃ W : Q →L[ℝ] b.V, ‖W‖ ≤ B ∧
      (∀ q, b.adjoint (W q).val = F q) ∧ ∀ x h, W (i x + j h) = A x + Z h := by
  obtain ⟨W, hWnorm, hW⟩ := assemble_hilbert_sum i j hnorm hsurj A Z hAnorm hZnorm
  refine ⟨W, hWnorm, ?_, hW⟩
  intro q
  obtain ⟨x,h,rfl⟩ := hsurj q
  rw [hW, map_add]
  change blockAdjointLinear b ((A x).val + (Z h).val) = _
  rw [map_add]
  exact congrArg₂ (· + ·) (hA x) (hZ h)

theorem extend_hilbert_sum_lift (hb : b.admissible κ) (hκ : 0 < κ)
    (i : P →L[ℝ] Q) (j : H →L[ℝ] Q) (hnorm : ∀ x h, ‖i x + j h‖ = ‖x‖ + ‖h‖)
    (hsurj : ∀ q, ∃ x h, i x + j h = q)
    (F : Q →L[ℝ] Hilb ℝ d) (hF : CoordinateBound F) (A : P →L[ℝ] b.V)
    (hA : ∀ x, b.adjoint (A x).val = F (i x))
    {B : ℝ} (hAnorm : ‖A‖ ≤ B) (hB : κ⁻¹ ≤ B) :
    ∃ W : Q →L[ℝ] b.V, ‖W‖ ≤ B ∧
      (∀ q, b.adjoint (W q).val = F q) ∧ ∀ x, W (i x) = A x := by
  have hJ : ‖j‖ ≤ 1 := j.opNorm_le_bound zero_le_one fun h => by
    simpa using (hnorm 0 h).le
  obtain ⟨Z, hZ, hZnorm⟩ := hilbert_block_lift b hb hκ (F.comp j)
    (coordinateBound_comp_contraction hF hJ)
  obtain ⟨W, hW, hWadj, heq⟩ := lift_on_sum_of_components i j hnorm hsurj F A Z hA hZ
    hAnorm (hZnorm.trans hB)
  exact ⟨W, hW, hWadj, fun x => by simpa using heq x 0⟩

/-- The lift on a Hilbert addition can be chosen to vanish on one prescribed graph. -/
theorem extend_graph_hilbert_sum_lift (hb : b.admissible κ) (hκ : 0 < κ)
    (i : P →L[ℝ] Q) (j : H →L[ℝ] Q) (hnorm : ∀ x h, ‖i x + j h‖ = ‖x‖ + ‖h‖)
    (hsurj : ∀ q, ∃ x h, i x + j h = q)
    (F : Q →L[ℝ] Hilb ℝ d) (hF : CoordinateBound F) (A : P →L[ℝ] b.V)
    (hA : ∀ x, b.adjoint (A x).val = F (i x))
    (L : Hilb ℝ d →L[ℝ] P) (hL : ‖L‖ ≤ 1)
    (U : Hilb ℝ d →L[ℝ] H) (hU : ∀ h, ‖U h‖ = ‖h‖)
    (hkill : ∀ h, F (i (L h) + j (U h)) = 0)
    {B : ℝ} (hAnorm : ‖A‖ ≤ B) :
    ∃ W : Q →L[ℝ] b.V, ‖W‖ ≤ B + κ⁻¹ ∧
      (∀ q, b.adjoint (W q).val = F q) ∧
      (∀ x, W (i x) = A x) ∧ ∀ h, W (i (L h) + j (U h)) = 0 := by
  have hJ : ‖j‖ ≤ 1 := j.opNorm_le_bound zero_le_one fun h => by
    simpa using (hnorm 0 h).le
  have hinj : Function.Injective U := ((AddMonoidHomClass.isometry_iff_norm U).mpr hU).injective
  let R := LinearMap.range U.toLinearMap
  let O := Rᗮ
  let e := LinearEquiv.ofInjective U.toLinearMap hinj
  have he (x : R) : U (e.symm x) = x.val := congrArg Subtype.val (e.apply_symm_apply x)
  have henorm (x : R) : ‖e.symm x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul, ← hU, he]
    rfl
  let π := (e.symm.toLinearMap.mkContinuous 1 henorm).comp R.orthogonalProjectionOnto
  let πo := O.orthogonalProjectionOnto
  have hπ (h : H) : U (π h) = R.starProjection h := he (R.orthogonalProjectionOnto h)
  have hπnorm : ‖π‖ ≤ 1 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_mul (LinearMap.mkContinuous_norm_le _ zero_le_one _)
      R.orthogonalProjectionOnto_norm_le (norm_nonneg R.orthogonalProjectionOnto) zero_le_one).trans_eq (one_mul _)
  have hπ_left (h : Hilb ℝ d) : π (U h) = h := by
    apply hinj
    rw [hπ]
    exact R.starProjection_eq_self_iff.mpr ⟨h,rfl⟩
  have hπo_zero (h : Hilb ℝ d) : πo (U h) = 0 :=
    R.orthogonalProjectionOnto_orthogonal_apply_eq_zero ⟨h,rfl⟩
  have hdecomp (h : H) : U (π h) + (πo h).val = h := by
    rw [hπ]
    exact R.starProjection_add_starProjection_orthogonal h
  have hsub : ‖O.subtypeL‖ ≤ 1 := O.subtypeL.opNorm_le_bound zero_le_one (fun _ => by simp)
  obtain ⟨Z, hZ, hZnorm⟩ := hilbert_block_lift b hb hκ ((F.comp j).comp O.subtypeL)
    (coordinateBound_comp_contraction (coordinateBound_comp_contraction hF hJ) hsub)
  let W₀ := -(A.comp (L.comp π)) + Z.comp πo
  have hW₀ (h : H) : b.adjoint (W₀ h).val = F (j h) := by
    change ((blockAdjointLinear b).comp b.V.subtype) (-(A (L (π h))) + Z (πo h)) = _
    rw [map_add, map_neg]
    change -b.adjoint (A (L (π h))).val + b.adjoint (Z (πo h)).val = _
    rw [hA, hZ]
    have ht := hkill (π h)
    rw [map_add] at ht
    change -F (i (L (π h))) + F (j (πo h).val) = _
    rw [← eq_neg_of_add_eq_zero_right ht, ← map_add, ← map_add, hdecomp]
  have hW₀norm : ‖W₀‖ ≤ B + κ⁻¹ := by
    have hh : ‖L.comp π‖ ≤ 1 :=
      (L.opNorm_comp_le π).trans
        ((mul_le_mul hL hπnorm (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    unfold W₀
    refine (norm_add_le (-(A.comp (L.comp π))) (Z.comp πo)).trans ?_
    rw [norm_neg (A.comp (L.comp π))]
    exact add_le_add (((A.opNorm_comp_le (L.comp π)).trans
      (mul_le_of_le_one_right (norm_nonneg _) hh)).trans hAnorm)
      (((Z.opNorm_comp_le πo).trans
        (mul_le_of_le_one_right (norm_nonneg _) O.orthogonalProjectionOnto_norm_le)).trans hZnorm)
  obtain ⟨W, hW, hWadj, heq⟩ := lift_on_sum_of_components i j hnorm hsurj F A W₀ hA hW₀
    (hAnorm.trans (le_add_of_nonneg_right (inv_nonneg.mpr hκ.le))) hW₀norm
  refine ⟨W, hW, hWadj, fun x => by simpa using heq x 0, fun h => ?_⟩
  rw [heq]
  change A (L h) + (-A (L (π (U h))) + Z (πo (U h))) = 0
  simp only [hπ_left, hπo_zero, map_zero, add_zero, add_neg_cancel]
end ChainLift

end ScalarPlusNuclear.Proofs

end

-- QuotientOperator
noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Descend a bounded linear formula through the sum map to its range. -/
theorem assemble_operator_on_sum {Z : Type} [AddCommGroup Z] [Module ℝ Z]
    {P Q : Submodule ℝ X} (C : Z →ₗ[ℝ] X) (hQ : Q = P ⊔ LinearMap.range C)
    (f : P →ₗ[ℝ] Y) (p : Z →ₗ[ℝ] Y) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ (x : P) z, ‖f x + p z‖ ≤ B * ‖x.val + C z‖) :
    ∃ F : Q →L[ℝ] Y, ‖F‖ ≤ B ∧
      ∀ (x : P) z (hxz : x.val + C z ∈ Q), F ⟨x.val + C z,hxz⟩ = f x + p z := by
  let S : P × Z →ₗ[ℝ] X := P.subtype.coprod C
  have hmem (xz : P × Z) : S xz ∈ Q := by
    rw [hQ, Submodule.mem_sup]
    exact ⟨xz.1.val, xz.1.prop, C xz.2, ⟨xz.2,rfl⟩, rfl⟩
  let L := S.codRestrict Q hmem
  have hsurj : Function.Surjective L := by
    intro y
    have hy : y.val ∈ P ⊔ LinearMap.range C := hQ.le y.prop
    rw [Submodule.mem_sup] at hy
    rcases hy with ⟨x, hx, _, ⟨z,rfl⟩, heq⟩
    exact ⟨(⟨x,hx⟩,z), Subtype.ext heq⟩
  let G := f.coprod p
  have hG (xz : P × Z) : ‖G xz‖ ≤ B * ‖L xz‖ := hbound xz.1 xz.2
  have hker : LinearMap.ker L ≤ LinearMap.ker G := by
    intro x hx
    have hk := hG x
    rw [LinearMap.mem_ker.mp hx, norm_zero, mul_zero] at hk
    exact LinearMap.mem_ker.mpr (norm_le_zero_iff.mp hk)
  let K := (LinearMap.ker L).liftQ G hker
  let M := K.comp (L.quotKerEquivOfSurjective hsurj).symm.toLinearMap
  have hM (xz : P × Z) : M (L xz) = G xz := by simp [M, K]
  have hMbound (y : Q) : ‖M y‖ ≤ B * ‖y‖ := by
    obtain ⟨xz,rfl⟩ := hsurj y
    simpa only [hM] using hG xz
  exact ⟨M.mkContinuous B hMbound, M.mkContinuous_norm_le hB hMbound,
    fun x z _ => hM (x,z)⟩

/-- Glue bounded pieces across the normalized quotient relation. -/
theorem glue_quotient_operator {d : ℕ} {b : ACBlock d} {η : ℝ}
    {P Q : Submodule ℝ X} {D : Hilb ℝ d →L[ℝ] X}
    (C : Coordinates b.N →ₗ[ℝ] X) (hQ : Q = P ⊔ LinearMap.range C)
    (hD : ∀ h, D h ∈ P) (hC : ∀ v ∈ b.V, C v = η • D (b.adjoint v))
    (hn : ∀ x ∈ P, ∀ y, ‖x + C y‖ =
      ⨅ v : b.V, ‖x - η • D (b.adjoint v.val)‖ + meanL1 (y + v.val))
    (A : P →L[ℝ] Y) (p : Coordinates b.N →ₗ[ℝ] Y) {B : ℝ}
    (hA : ‖A‖ ≤ B) (hp : ∀ y, ‖p y‖ ≤ B * meanL1 y)
    (hglue : ∀ (v : b.V) (hv : C v.val ∈ P), p v.val = A ⟨C v.val,hv⟩) :
    ∃ F : Q →L[ℝ] Y, ‖F‖ ≤ B ∧
      ∀ (x : P) y (hxy : x.val + C y ∈ Q), F ⟨x.val + C y,hxy⟩ = A x + p y := by
  have hB := (norm_nonneg A).trans hA
  refine assemble_operator_on_sum C hQ A.toLinearMap p hB fun x y => ?_
  change ‖A x + p y‖ ≤ _
  rcases hB.eq_or_lt with hz | hpos
  · have h0 : ‖A x‖ ≤ 0 := by simpa only [← hz, zero_mul] using A.le_of_opNorm_le hA x
    have h1 : ‖p y‖ ≤ 0 := by simpa only [← hz, zero_mul] using hp y
    rw [← hz, zero_mul]
    exact (norm_add_le _ _).trans (by linarith)
  rw [mul_comm B]
  apply (div_le_iff₀ hpos).1
  rw [hn x.val x.prop]
  apply le_ciInf
  intro v
  have hv : C v.val ∈ P := by rw [hC _ v.prop]; exact P.smul_mem _ (hD _)
  rw [← hC _ v.prop]
  apply (div_le_iff₀ hpos).2
  let w : P := ⟨C v.val,hv⟩
  have hsum : A x + p y = A (x - w) + p (y + v.val) := by
    rw [map_sub, map_add, hglue v hv]
    change A x + _ = A x - A w + (_ + A w)
    abel
  rw [hsum, mul_comm _ B, mul_add]
  exact (norm_add_le _ _).trans (add_le_add (A.le_of_opNorm_le hA (x - w)) (hp _))

end ScalarPlusNuclear.Proofs

end

-- QuotientLifting
noncomputable section

open scoped InnerProductSpace BigOperators

namespace ScalarPlusNuclear.Proofs

def meanPairLeft {N : ℕ} (y : Coordinates N) : Coordinates N →ₗ[ℝ] ℝ where
  toFun := fun x => meanPair x y
  map_add' x z := meanPair_add x z y
  map_smul' a x := by
    simp only [meanPair, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum, mul_div_assoc]

theorem meanL1_single_one {N : ℕ} (i : Fin N) :
    meanL1 (Pi.single i (1 : ℝ) : Coordinates N) = 1 / N := by
  simp [meanL1, Pi.single_apply, apply_ite abs]

theorem abs_meanPair_le {N : ℕ} (x y : Coordinates N) :
    |meanPair x y| ≤ meanL1 x * ‖y‖ := by
  unfold meanPair meanL1
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg N : 0 ≤ (N : ℝ)), div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm y i) (abs_nonneg _)

theorem eq_of_meanPair_eq {N : ℕ} (hN : 0 < N) {x z : Coordinates N}
    (h : ∀ y, meanPair y x = meanPair y z) : x = z := by
  apply sub_eq_zero.mp
  apply coord_eq_zero_of_meanPair_eq_zero hN
  have hs := h (x - z)
  rw [meanPair_swap, show meanPair (x - z) (x - z) =
    meanPairLeft (x - z) (x - z) from rfl, map_sub]
  change meanPair x (x - z) - meanPair z (x - z) = _
  rw [meanPair_swap x (x - z), meanPair_swap z (x - z), hs, sub_self]

theorem block_mem_R_of_orthogonal_V {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) (x : Coordinates b.N)
    (hx : ∀ v ∈ b.V, meanPair v x = 0) : x ∈ b.R := by
  have hx' : x ∈ b.V ⊔ b.R := by rw [hb.2.1]; exact Submodule.mem_top
  obtain ⟨v, hv, z, hz, rfl⟩ := Submodule.mem_sup.mp hx'
  have h := hx v hv
  rw [meanPair_swap v (v + z), meanPair_add, meanPair_swap z v,
    block_orthogonal_V_R b hb hv hz, add_zero] at h
  simpa only [coord_eq_zero_of_meanPair_eq_zero b.positive h, zero_add] using hz

def meanPairTranspose {M N : ℕ} (A : Coordinates M →ₗ[ℝ] Coordinates N) :
    Coordinates N →ₗ[ℝ] Coordinates M :=
  LinearMap.pi fun i => (M : ℝ) • meanPairLeft (A (Pi.single i 1))

theorem meanPairTranspose_pairing {M N : ℕ} (hM : 0 < M)
    (A : Coordinates M →ₗ[ℝ] Coordinates N) (x : Coordinates M) (y : Coordinates N) :
    meanPair x (meanPairTranspose A y) = meanPair (A x) y := by
  let Λ := (meanPairLeft y).comp A
  have h := congrArg Λ (coord_sum_single x)
  simp only [map_sum, map_smul, smul_eq_mul] at h
  change (∑ i, x i * meanPair (A (Pi.single i 1)) y) = meanPair (A x) y at h
  rw [← h, meanPair, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  change x i * ((M : ℝ) * meanPair y (A (Pi.single i 1))) / M = _
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [meanPair_swap y]
  field_simp

theorem meanPairTranspose_bound {M N : ℕ} (hM : 0 < M)
    (A : Coordinates M →ₗ[ℝ] Coordinates N) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ x, ‖A x‖ ≤ C * meanL1 x) (y : Coordinates N) :
    ‖meanPairTranspose A y‖ ≤ C * meanL1 y := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC (meanL1_nonneg y))).2
  intro i
  have hM' : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  change |(M : ℝ) * meanPair y (A (Pi.single i 1))| ≤ _
  rw [abs_mul, abs_of_pos hM']
  calc
    _ ≤ (M : ℝ) * (meanL1 y * ‖A (Pi.single i 1)‖) :=
      mul_le_mul_of_nonneg_left (abs_meanPair_le _ _) hM'.le
    _ ≤ (M : ℝ) * (meanL1 y * (C * (1 / (M : ℝ)))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (meanL1_nonneg _)) hM'.le
      simpa only [meanL1_single_one] using hA (Pi.single i 1)
    _ = _ := by field_simp

theorem block_adjoint_zero_on_R {d : ℕ} (b : ACBlock d) {κ : ℝ} (hb : b.admissible κ)
    {x : Coordinates b.N} (hx : x ∈ b.R) : b.adjoint x = 0 := by
  have h := hb.2.2.2.1 (b.I (b.adjoint x)) (LinearMap.mem_range_self _ _) x hx
  rw [← inner_adjoint, real_inner_self_eq_norm_sq] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)

theorem meanPair_S_V_eq_inner_adjoint {d : ℕ} (b : ACBlock d) {κ : ℝ}
    (hb : b.admissible κ) {y z : Coordinates b.N} (hy : y ∈ b.S) (hz : z ∈ b.V) :
    meanPair y z = ⟪b.adjoint y, b.adjoint z⟫_ℝ := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨h,rfl⟩ := hu
  have hA : b.adjoint (b.I h + v) = h := by
    change blockAdjointLinear b (b.I h + v) = h
    rw [map_add]
    change b.adjoint (b.I h) + b.adjoint v = h
    rw [block_adjoint_is_leftInverse b hb, block_adjoint_zero_on_R b hb hv, add_zero]
  rw [hA, meanPair_add, meanPair_swap v z, block_orthogonal_V_R b hb hz hv,
    add_zero, inner_adjoint]

private theorem transpose_inner_map {d N : ℕ} (b : ACBlock d) (T : Coordinates N →ₗ[ℝ] Hilb ℝ d)
    (hN : 0 < N) (hT : ∀ x, ‖T x‖ ≤ meanL1 x) {κ : ℝ} (hκ : 0 < κ)
    (hb : b.admissible κ) :
    ∃ p : b.S →ₗ[ℝ] Coordinates N,
      (∀ y x, meanPair x (p y) = ⟪b.adjoint y.val, T x⟫_ℝ) ∧
      ∀ y, ‖p y‖ ≤ κ⁻¹ * meanL1 y.val := by
  let P := LinearMap.pi fun i : Fin N =>
    (N : ℝ) • (innerSL ℝ (T (Pi.single i 1))).toLinearMap
  let p := P.comp ((blockAdjointLinear b).comp b.S.subtype)
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨p, ?_, ?_⟩
  · intro y x
    let Λ := (innerSL ℝ (b.adjoint y.val)).toLinearMap.comp T
    have h := congrArg Λ (coord_sum_single x)
    simp only [map_sum, map_smul, smul_eq_mul] at h
    change (∑ i, x i * ⟪b.adjoint y.val, T (Pi.single i 1)⟫_ℝ) =
      ⟪b.adjoint y.val, T x⟫_ℝ at h
    rw [← h, meanPair, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    change x i * ((N : ℝ) * ⟪T (Pi.single i 1), b.adjoint y.val⟫_ℝ) / N = _
    rw [real_inner_comm (T (Pi.single i 1))]
    field_simp
  · intro y
    have hy : ‖b.adjoint y.val‖ ≤ κ⁻¹ * meanL1 y.val := by
      rw [← div_eq_inv_mul]
      apply (adjoint_le_sqrt_meanPair b hb y.val).trans
      apply (le_div_iff₀ hκ).2
      rw [mul_comm]
      exact hb.2.2.2.2.2 _ (Or.inr y.prop)
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (inv_nonneg.mpr hκ.le)
      (meanL1_nonneg _))).2 fun i => ?_
    change |(N : ℝ) * ⟪T (Pi.single i 1), b.adjoint y.val⟫_ℝ| ≤ _
    rw [abs_mul, abs_of_pos hN']
    calc
      _ ≤ (N : ℝ) * (‖T (Pi.single i 1)‖ * ‖b.adjoint y.val‖) := by
        apply mul_le_mul_of_nonneg_left _ hN'.le
        simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (T (Pi.single i 1)) (b.adjoint y.val)
      _ ≤ (N : ℝ) * ((1 / (N : ℝ)) * ‖b.adjoint y.val‖) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) hN'.le
        simpa only [meanL1_single_one] using hT (Pi.single i 1)
      _ = ‖b.adjoint y.val‖ := by field_simp
      _ ≤ _ := hy

private theorem extend_to_coordinates {d N : ℕ} (b : ACBlock d) (A : b.V →ₗ[ℝ] Coordinates N)
    {C : ℝ} (hC : 0 ≤ C) (hA : ∀ x, ‖A x‖ ≤ C * meanL1 x.val) :
    ∃ Z : Coordinates b.N →ₗ[ℝ] Coordinates N,
      (∀ x : b.V, Z x.val = A x) ∧ ∀ y, ‖Z y‖ ≤ C * meanL1 y := by
  let μ := meanL1Seminorm b.N
  let s := Seminorm.of (fun y => C * μ y)
    (fun y z => (mul_le_mul_of_nonneg_left (map_add_le_add μ y z) hC).trans_eq (mul_add _ _ _))
    (fun a y => by rw [map_smul_eq_mul]; ring)
  have ext (t : Fin N) : ∃ z : Coordinates b.N →ₗ[ℝ] ℝ,
      (∀ x : b.V, z x.val = A x t) ∧ ∀ y, |z y| ≤ C * meanL1 y := by
    apply Module.Dual.exists_extension_of_le_seminorm_real b.V ((LinearMap.proj t).comp A)
      (p := s)
    intro x
    change A x t ≤ C * meanL1 x.val
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (A x) t).trans (hA x)
  choose z hz hz' using ext
  refine ⟨LinearMap.pi z, fun x => funext fun t => hz t x, fun y => ?_⟩
  exact (pi_norm_le_iff_of_nonneg (mul_nonneg hC (meanL1_nonneg y))).2 fun t => hz' t y

/-- Lift the prescribed coordinates on an earlier quotient while respecting its old values. -/
theorem earlier_quotient_coordinate_lift {d e : ℕ} (b : ACBlock d) (c : ACBlock e)
    {κ M a B : ℝ} (hb : b.admissible κ) (hc : c.admissible κ) (hκ : 0 < κ)
    (ha : 0 ≤ a) (hM : 0 ≤ M) (hB : a + M * (κ⁻¹ + a) ≤ B)
    (hext : ACBlock.extension c.S b.R M) (A : b.V →ₗ[ℝ] c.V)
    (hA : ∀ v, ‖A v‖ ≤ a * meanL1 v.val)
    (T : Coordinates b.N →ₗ[ℝ] Hilb ℝ e) (hT : ∀ z, ‖T z‖ ≤ meanL1 z)
    (hcompat : ∀ v : b.V, c.adjoint (A v).val = T v.val) :
    ∃ Z : Coordinates b.N →ₗ[ℝ] c.V,
      (∀ v : b.V, Z v.val = A v) ∧
      (∀ x, c.adjoint (Z x).val = T x) ∧ ∀ x, ‖Z x‖ ≤ B * meanL1 x := by
  obtain ⟨p, hp, hpnorm⟩ := transpose_inner_map c T b.positive hT hκ hc
  obtain ⟨Z₀, hZ₀, hZ₀norm⟩ := extend_to_coordinates b (c.V.subtype.comp A) ha hA
  let p₀ := meanPairTranspose Z₀
  have hp₀ (y : Coordinates c.N) (v : b.V) : meanPair v.val (p₀ y) = meanPair y (A v).val := by
    rw [meanPairTranspose_pairing b.positive Z₀, hZ₀]
    exact meanPair_swap _ _
  have hp₀norm := meanPairTranspose_bound b.positive Z₀ ha hZ₀norm
  let diff : c.S →ₗ[ℝ] Coordinates b.N := p - p₀.comp c.S.subtype
  have hdiff (y : c.S) : diff y ∈ b.R := by
    apply block_mem_R_of_orthogonal_V b hb
    intro v hv
    let w : b.V := ⟨v,hv⟩
    rw [meanPair_swap v]
    change meanPairLeft v (p y - p₀ y.val) = 0
    rw [map_sub]
    change meanPair (p y) v - meanPair (p₀ y.val) v = 0
    rw [meanPair_swap (p y), meanPair_swap (p₀ y.val)]
    rw [hp, hp₀ y.val w, meanPair_S_V_eq_inner_adjoint c hc y.prop (A w).prop]
    rw [hcompat w]
    exact sub_self _
  let dR := diff.codRestrict b.R hdiff
  have hdRnorm (y : c.S) : ‖dR y‖ ≤ (κ⁻¹ + a) * meanL1 y.val := by
    change ‖p y - p₀ y.val‖ ≤ _
    rw [add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hpnorm y) (hp₀norm y.val))
  obtain ⟨p₁, hp₁, hp₁norm⟩ := hext dR (κ⁻¹ + a)
    (add_nonneg (inv_nonneg.mpr hκ.le) ha) hdRnorm
  let pAll := p₀ + b.R.subtype.comp p₁
  have hAllS (y : c.S) : pAll y.val = p y := by
    have h₁ := congrArg Subtype.val (hp₁ y)
    change (p₁ y.val).val = p y - p₀ y.val at h₁
    change p₀ y.val + (p₁ y.val).val = p y
    rw [h₁]
    abel
  have hAllB (y : Coordinates c.N) : ‖pAll y‖ ≤ B * meanL1 y := by
    change ‖p₀ y + (p₁ y).val‖ ≤ _
    calc
      _ ≤ a * meanL1 y + M * (κ⁻¹ + a) * meanL1 y :=
        (norm_add_le _ _).trans (add_le_add (hp₀norm y) (hp₁norm y))
      _ ≤ B * meanL1 y := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right hB (meanL1_nonneg _)
  have B_nonneg : 0 ≤ B :=
    (add_nonneg ha (mul_nonneg hM (add_nonneg (inv_nonneg.mpr hκ.le) ha))).trans hB
  let Zraw := meanPairTranspose pAll
  have hZpair (x : Coordinates b.N) (y : Coordinates c.N) :
      meanPair y (Zraw x) = meanPair x (pAll y) :=
    (meanPairTranspose_pairing c.positive pAll y x).trans (meanPair_swap _ _)
  have hZmem (x : Coordinates b.N) : Zraw x ∈ c.V := by
    apply block_mem_V_of_orthogonal_R c hc
    intro y hy
    have hyS : y ∈ c.S := (show c.R ≤ c.S from le_sup_right) hy
    rw [meanPair_swap, hZpair, hAllS ⟨y,hyS⟩, hp,
      block_adjoint_zero_on_R c hc hy, inner_zero_left]
  let Z := Zraw.codRestrict c.V hZmem
  refine ⟨Z, ?_, ?_, meanPairTranspose_bound c.positive pAll B_nonneg hAllB⟩
  · intro v
    apply Subtype.ext
    apply eq_of_meanPair_eq c.positive
    intro y
    rw [show (Z v.val).val = Zraw v.val from rfl, hZpair]
    rw [meanPair_swap v.val]
    change meanPairLeft v.val (p₀ y + (p₁ y).val) = _
    rw [map_add]
    change meanPair (p₀ y) v.val + meanPair (p₁ y).val v.val = _
    rw [meanPair_swap (p₀ y), meanPair_swap (p₁ y).val]
    rw [hp₀, block_orthogonal_V_R b hb v.prop (p₁ y).prop, add_zero]
  · intro x
    apply ext_inner_left ℝ
    intro y
    have hyS : c.I y ∈ c.S := (show c.H ≤ c.S from le_sup_left)
      (LinearMap.mem_range_self _ _)
    rw [inner_adjoint, show (Z x).val = Zraw x from rfl, hZpair,
      hAllS ⟨c.I y,hyS⟩, hp, block_adjoint_is_leftInverse c hc]

theorem opNorm_le_one_of_coordinateBound {d : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E →L[ℝ] Hilb ℝ d} (hF : CoordinateBound F) :
    ‖F‖ ≤ 1 := by
  apply F.opNorm_le_bound zero_le_one
  intro x
  rw [one_mul, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨norm_nonneg _, ?_⟩
  calc
    (∑ i, ‖F x i‖ ^ 2) ≤ ∑ i : Fin d, (‖(EuclideanSpace.proj i).comp F‖ * ‖x‖) ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (((EuclideanSpace.proj i).comp F).le_opNorm x) 2
    _ = (∑ i : Fin d, ‖(EuclideanSpace.proj i).comp F‖ ^ 2) * ‖x‖ ^ 2 := by
      simp only [mul_pow, Finset.sum_mul]
    _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) hF

theorem extend_earlier_quotient_lift {d e : ℕ} (b : ACBlock d) (c : ACBlock e)
    {κ M η B : ℝ} (hb : b.admissible κ) (hc : c.admissible κ) (hκ : 0 < κ)
    (hM : 0 ≤ M) (hη : 0 ≤ η)
    (hsmall : (1 + M) * (2 * η / κ) ≤ 1 / 2) (hB : 2 * M / κ ≤ B)
    (hext : ACBlock.extension c.S b.R M) {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {P Q : Submodule ℝ X}
    {D : Hilb ℝ d →L[ℝ] X} (hstep : QuotientStep η b D P Q)
    (F : Q →L[ℝ] Hilb ℝ e) (hF : CoordinateBound F)
    (A : P →L[ℝ] c.V) (hAnorm : ‖A‖ ≤ B)
    (hA : ∀ (x : P) (hx : x.val ∈ Q), c.adjoint (A x).val = F ⟨x.val,hx⟩) :
    ∃ W : Q →L[ℝ] c.V, ‖W‖ ≤ B ∧
      (∀ q, c.adjoint (W q).val = F q) ∧
      ∀ (x : P) (hx : x.val ∈ Q), W ⟨x.val,hx⟩ = A x := by
  obtain ⟨hDnorm, hD, C, hQ, hC, hn⟩ := hstep
  have hB₀ := (norm_nonneg A).trans hAnorm
  have hCP (v : b.V) : C v.val ∈ P := by rw [hC _ v.prop]; exact P.smul_mem _ (hD _)
  have hCQ (x : Coordinates b.N) : C x ∈ Q :=
    (show LinearMap.range C ≤ Q from le_sup_right.trans hQ.ge) (LinearMap.mem_range_self _ _)
  have hCp : P ≤ Q := le_sup_left.trans hQ.ge
  let Cₚ := (C.comp b.V.subtype).codRestrict P hCP
  let Cq := C.codRestrict Q hCQ
  let A₁ := A.toLinearMap.comp Cₚ
  let T := F.toLinearMap.comp Cq
  let θ := 2 * η / κ
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  let a := θ * B
  have ha : 0 ≤ a := mul_nonneg hθ hB₀
  have haB : a + M * (κ⁻¹ + a) ≤ B := by
    calc
      _ = M / κ + ((1 + M) * θ) * B := by dsimp [a]; ring
      _ ≤ B / 2 + (1 / 2) * B := by
        apply add_le_add _ (mul_le_mul_of_nonneg_right hsmall hB₀)
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
        rw [show M / κ * 2 = 2 * M / κ by ring]
        exact hB
      _ = _ := by ring
  have hA₁ (v : b.V) : ‖A₁ v‖ ≤ a * meanL1 v.val := by
    have hDθ : ‖C v.val‖ ≤ θ * meanL1 v.val := by
      rw [hC _ v.prop, norm_smul, Real.norm_eq_abs, abs_of_nonneg hη]
      calc
        _ ≤ η * (2 * ‖b.adjoint v.val‖) :=
          mul_le_mul_of_nonneg_left (D.le_of_opNorm_le hDnorm _) hη
        _ ≤ η * (2 * (meanL1 v.val / κ)) := by
          gcongr
          exact adjoint_le_meanL1_div b hb hκ v.prop
        _ = _ := by dsimp [θ]; ring
    exact ((A.le_of_opNorm_le hAnorm (Cₚ v)).trans
      (mul_le_mul_of_nonneg_left hDθ hB₀)).trans_eq (by dsimp [a]; ring)
  have hCnorm (x : Coordinates b.N) : ‖C x‖ ≤ meanL1 x := by
    have h := hn 0 P.zero_mem x
    rw [zero_add] at h
    rw [h]
    have hlow : BddBelow (Set.range (fun v : b.V => ‖(0 : X) - η • D (b.adjoint v.val)‖ +
        meanL1 (x + v.val))) := ⟨0, Set.forall_mem_range.mpr
          (fun _ => add_nonneg (norm_nonneg _) (meanL1_nonneg _))⟩
    have hadj : b.adjoint (0 : Coordinates b.N) = 0 := (blockAdjointLinear b).map_zero
    simpa [hadj] using ciInf_le hlow (0 : b.V)
  have hT (x : Coordinates b.N) : ‖T x‖ ≤ meanL1 x :=
    ((F.le_of_opNorm_le (opNorm_le_one_of_coordinateBound hF) (Cq x)).trans_eq (one_mul _)).trans (hCnorm x)
  have hcompat (v : b.V) : c.adjoint (A₁ v).val = T v.val := hA (Cₚ v) (hCQ v.val)
  obtain ⟨Z, hZold, hZadj, hZnorm⟩ :=
    earlier_quotient_coordinate_lift b c hb hc hκ ha hM haB hext A₁ hA₁ T hT hcompat
  obtain ⟨W, hWnorm, hW⟩ := glue_quotient_operator C hQ hD hC hn A Z hAnorm hZnorm
    (fun v _ => hZold v)
  refine ⟨W, hWnorm, ?_, fun x hx => ?_⟩
  · intro q
    have hq : q.val ∈ P ⊔ LinearMap.range C := hQ.le q.prop
    obtain ⟨x, hx, z, ⟨y,rfl⟩, heq⟩ := Submodule.mem_sup.mp hq
    have hq' : (⟨x + C y, heq.symm ▸ q.prop⟩ : Q) = q := Subtype.ext heq
    rw [← hq', hW ⟨x,hx⟩ y (heq.symm ▸ q.prop)]
    have H : (⟨x + C y, heq.symm ▸ q.prop⟩ : Q) = ⟨x,hCp hx⟩ + Cq y := Subtype.ext rfl
    rw [H, map_add]
    change (blockAdjointLinear c).comp c.V.subtype (A ⟨x,hx⟩ + Z y) = _
    rw [map_add]
    exact congrArg₂ (· + ·) (hA ⟨x,hx⟩ (hCp hx)) (hZadj y)
  · have h0 : x.val + C 0 ∈ Q := by simpa using hx
    have he := hW x 0 h0
    have hh : (⟨x.val + C 0,h0⟩ : Q) = ⟨x.val,hx⟩ := Subtype.ext (by simp)
    simpa [hh] using he

end ScalarPlusNuclear.Proofs

end

-- ConstructionCompletion
noncomputable section

open UniformSpace

namespace ScalarPlusNuclear.Proofs

/-- The normed direct limit and its completion retain every given isometric inclusion. -/
theorem exists_isometric_completion {ι : Type} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (E : ι → Space ℝ)
    (f : ∀ i j, i ≤ j → (E i).carrier →ₗᵢ[ℝ] (E j).carrier)
    [DirectedSystem (fun i => (E i).carrier) (fun i j h => f i j h)] :
    ∃ (X : Space ℝ) (I : ∀ i, (E i).carrier →ₗᵢ[ℝ] X.carrier),
      (∀ i j h x, I j (f i j h x) = I i x) ∧
      Dense {z : X.carrier | ∃ i x, I i x = z} := by
  let G := fun i => (E i).carrier
  let A := DirectLimit G f
  let inc := DirectLimit.Module.of ℝ ι G f
  let normA : A → ℝ := DirectLimit.lift f (fun _ x => ‖x‖)
    (fun i j h x => ((f i j h).norm_map x).symm)
  let _ : Norm A := ⟨normA⟩
  have hnorm (i : ι) (x : G i) : ‖inc i x‖ = ‖x‖ := rfl
  have hcore : NormedSpace.Core ℝ A := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro z
      refine DirectLimit.induction f (fun i x => ?_) z
      change 0 ≤ ‖inc i x‖
      simpa only [hnorm] using norm_nonneg x
    · intro a z
      refine DirectLimit.induction f (fun i x => ?_) z
      change ‖a • inc i x‖ = ‖a‖ * ‖inc i x‖
      rw [← map_smul, hnorm, hnorm, norm_smul]
    · intro z w
      refine DirectLimit.induction₂ f (fun i x y => ?_) z w
      change ‖inc i x + inc i y‖ ≤ ‖inc i x‖ + ‖inc i y‖
      rw [← map_add, hnorm, hnorm, hnorm]
      exact norm_add_le x y
    · intro z
      refine DirectLimit.induction f (fun i x => ?_) z
      change ‖inc i x‖ = 0 ↔ inc i x = 0
      rw [hnorm, norm_eq_zero]
      refine ⟨fun h => h ▸ map_zero _, ?_⟩
      intro h
      have h' : ‖inc i x‖ = 0 := by
        rw [h, ← (inc i).map_zero, hnorm, norm_zero]
      exact norm_eq_zero.mp (hnorm i x ▸ h')
  let _ := NormedAddCommGroup.ofCore hcore
  let _ := NormedSpace.ofCore hcore
  let X : Space ℝ := { carrier := Completion A }
  let inA (i : ι) : (E i).carrier →ₗᵢ[ℝ] A := ⟨inc i, hnorm i⟩
  let I (i : ι) : (E i).carrier →ₗᵢ[ℝ] X.carrier := (Completion.toComplₗᵢ).comp (inA i)
  refine ⟨X, I, ?_, ?_⟩
  · intro i j h x
    change (↑(inc j (f i j h x)) : Completion A) = ↑(inc i x)
    rw [show inc j (f i j h x) = inc i x from DirectLimit.Module.of_f]
  · apply Completion.denseRange_coe.mono
    rintro _ ⟨z, rfl⟩
    refine DirectLimit.induction f (fun i x => ?_) z
    exact ⟨i, x, rfl⟩

end ScalarPlusNuclear.Proofs

end

-- ConstructionTransport
noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem quotientStep_map {d : ℕ} {b : ACBlock d} {η : ℝ}
    {D : Hilb ℝ d →L[ℝ] X} {P Q : Submodule ℝ X}
    (e : X →ₗᵢ[ℝ] Y) (h : QuotientStep η b D P Q) :
    QuotientStep η b (e.toContinuousLinearMap.comp D)
      (P.map e.toLinearMap) (Q.map e.toLinearMap) := by
  obtain ⟨hD, hDP, C, hspan, hrel, hnorm⟩ := h
  refine ⟨e.norm_toContinuousLinearMap_comp.trans_le hD, fun h => ⟨D h, hDP h, rfl⟩,
    e.toLinearMap.comp C, ?_, ?_, ?_⟩
  · rw [hspan, Submodule.map_sup, LinearMap.range_comp]
  · intro v hv
    change e (C v) = η • e (D (b.adjoint v))
    rw [hrel v hv, map_smul]
  · rintro _ ⟨x, hx, rfl⟩ y
    change ‖e x + e (C y)‖ = ⨅ v : b.V,
      ‖e x - η • e (D (b.adjoint v.val))‖ + meanL1 (y + v.val)
    simp only [← map_smul, ← map_sub, ← map_add, e.norm_map, hnorm x hx]

/-- An isometric inclusion changes the first map on a list entry and retains its tag. -/
def entryMap {n : ℕ} (e : X →ₗᵢ[ℝ] Y) (a : Entry X n) : Entry Y n :=
  ⟨a.d, e.toContinuousLinearMap.comp a.L, a.U⟩

theorem entryMap_operator {n : ℕ} (e : X →ₗᵢ[ℝ] Y) (a : Entry X n)
    (J : Hilb ℝ (2 * n) →L[ℝ] X) :
    (entryMap e a).operator (e.toContinuousLinearMap.comp J) =
      e.toContinuousLinearMap.comp (a.operator J) := by
  obtain ⟨d, L, U⟩ := a
  cases U <;> ext h <;> simp [entryMap, Entry.operator] <;> rfl

private theorem contractionInto_map {d : ℕ} (e : X →ₗᵢ[ℝ] Y) (P : Submodule ℝ X)
    (L : Hilb ℝ d →L[ℝ] X) (h : IsContractionInto P L) :
    IsContractionInto (P.map e.toLinearMap) (e.toContinuousLinearMap.comp L) :=
  ⟨e.norm_toContinuousLinearMap_comp.trans_le h.1, fun x => ⟨L x, h.2 x, rfl⟩⟩

private theorem contractionInto_from_map {d : ℕ} (e : X →ₗᵢ[ℝ] Y) (P : Submodule ℝ X)
    (L : Hilb ℝ d →L[ℝ] Y) (h : IsContractionInto (P.map e.toLinearMap) L) :
    ∃ L₀ : Hilb ℝ d →L[ℝ] X, L = e.toContinuousLinearMap.comp L₀ ∧ IsContractionInto P L₀ := by
  have hL (x : Hilb ℝ d) : L x ∈ LinearMap.range e.toLinearMap := by
    obtain ⟨y, hy, he⟩ := h.2 x
    exact ⟨y, he⟩
  let L₀ := e.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (L.codRestrict (LinearMap.range e.toLinearMap) hL)
  have heq (x : Hilb ℝ d) : e (L₀ x) = L x := e.equivRange.apply_symm_apply ⟨L x, hL x⟩
    |> congrArg Subtype.val
  have hL₀ : L = e.toContinuousLinearMap.comp L₀ := by
    ext x
    exact (heq x).symm
  refine ⟨L₀, hL₀, ?_, ?_⟩
  · exact e.norm_toContinuousLinearMap_comp.symm.trans_le (hL₀ ▸ h.1)
  · intro x
    obtain ⟨y, hy, he⟩ := h.2 x
    exact e.injective (he.trans (heq x).symm) ▸ hy

private theorem comp_sub_norm {d : ℕ} (e : X →ₗᵢ[ℝ] Y) (L M : Hilb ℝ d →L[ℝ] X) :
    ‖e.toContinuousLinearMap.comp L - e.toContinuousLinearMap.comp M‖ = ‖L - M‖ := by
  rw [← ContinuousLinearMap.comp_sub]
  exact e.norm_toContinuousLinearMap_comp

theorem stageList_map {n : ℕ} {P : Submodule ℝ X} {s : ℕ → Entry X n}
    (e : X →ₗᵢ[ℝ] Y) (hs : StageList P s) :
    StageList (P.map e.toLinearMap) (fun k => entryMap e (s k)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    change (entryMap e (s k)).allowed _
    have h := hs.1 k
    cases hu : (s k).U with
    | none =>
      simp only [Entry.allowed, hu] at h
      simp only [Entry.allowed, entryMap, hu]
      exact ⟨h.1, h.2.1, contractionInto_map e P _ h.2.2⟩
    | some U =>
      simp only [Entry.allowed, hu, GraphPair] at h
      simp only [Entry.allowed, entryMap, hu, GraphPair]
      exact ⟨h.1, h.2.1, contractionInto_map e P _ h.2.2.1, h.2.2.2⟩
  · intro d L U hpair ε hε
    obtain ⟨L₀, rfl, h₀⟩ := contractionInto_from_map e P L hpair.2.2.1
    obtain ⟨k, L', U', he, hL, hU⟩ := hs.2.1 d L₀ U
      ⟨hpair.1, hpair.2.1, h₀, hpair.2.2.2⟩ ε hε
    refine ⟨k, e.toContinuousLinearMap.comp L', U', ?_, ?_, hU⟩
    · change entryMap e (s k) = _
      rw [he]
      rfl
    · rwa [comp_sub_norm]
  · intro d L hd hdn hL ε hε
    obtain ⟨L₀, rfl, h₀⟩ := contractionInto_from_map e P L hL
    obtain ⟨k, L', he, hh⟩ := hs.2.2 d L₀ hd hdn h₀ ε hε
    refine ⟨k, e.toContinuousLinearMap.comp L', ?_, ?_⟩
    · change entryMap e (s k) = _
      rw [he]
      rfl
    · rwa [comp_sub_norm]

end ScalarPlusNuclear.Proofs

end

-- TreeSchedule
noncomputable section

namespace ScalarPlusNuclear.Proofs

private def prefixCode (α : Branch) (n : ℕ) : Fin (2 ^ n) :=
  Fin.cast (by simp) (Fintype.equivFin (Fin n → Bool) (fun i => α i))

private theorem prefixCode_eq {α β : Branch} {n : ℕ} :
    prefixCode α n = prefixCode β n ↔ CommonPrefix α β n := by
  constructor
  · intro he i hi
    have h := (Fintype.equivFin (Fin n → Bool)).injective (Fin.cast_injective _ he)
    exact congrFun h ⟨i, hi⟩
  · intro h
    have h' : (fun i : Fin n => α i) = fun i : Fin n => β i := funext fun i => h i i.isLt
    unfold prefixCode
    rw [h']

private def treeOffset : ℕ → ℕ
  | 0 => 0
  | n + 1 => treeOffset n + 2 ^ n * (n * n)

private theorem treeOffset_monotone : Monotone treeOffset :=
  monotone_nat_of_le_succ (fun n => by rw [treeOffset]; exact Nat.le_add_right _ _)

/-- Enumerate quotient slots by level, then by node, then by position at that node. -/
def treeQuotientIndex (α : Branch) (n i k : ℕ) : ℕ :=
  treeOffset n + ((prefixCode α n).val * (n * n) + ((i - 1) * n + k))

private theorem slot_lt {n i k : ℕ} (h : Scheduled n i k) :
    (i - 1) * n + k < n * n := by
  have hi := h.1
  have hin := h.2.1
  have hk := h.2.2
  have hmul := Nat.mul_le_mul_right n (show (i - 1) + 1 ≤ n by omega)
  rw [Nat.add_mul, one_mul] at hmul
  omega

private theorem index_lt_nextLevel (α : Branch) {n i k : ℕ} (hs : Scheduled n i k) :
    treeQuotientIndex α n i k < treeOffset (n + 1) := by
  have hslot := slot_lt hs
  have hnum := (prefixCode α n).isLt
  have hmul := Nat.mul_le_mul_right (n * n) hnum
  change ((prefixCode α n).val + 1) * (n * n) ≤ 2 ^ n * (n * n) at hmul
  rw [Nat.add_mul, one_mul] at hmul
  rw [treeQuotientIndex, treeOffset]
  omega

private theorem index_lt_of_level_lt (α β : Branch) {n i k m p q : ℕ}
    (hs : Scheduled n i k) (hnm : n < m) :
    treeQuotientIndex α n i k < treeQuotientIndex β m p q :=
  (index_lt_nextLevel α hs).trans_le
    ((treeOffset_monotone hnm).trans (Nat.le_add_right _ _))

private theorem unpack (l w s : ℕ) (hs : 0 < s) (hw : w < s) :
    (l * s + w) / s = l ∧ (l * s + w) % s = w := by
  refine ⟨?_, ?_⟩
  · rw [Nat.mul_comm l s, Nat.mul_add_div hs, Nat.div_eq_of_lt hw, Nat.add_zero]
  · simp [Nat.add_mod, Nat.mod_eq_of_lt hw]

theorem treeQuotientIndex_eq_iff (α β : Branch) {n i k m p q : ℕ}
    (h : Scheduled n i k) (h' : Scheduled m p q) :
    treeQuotientIndex α n i k = treeQuotientIndex β m p q ↔
      n = m ∧ i = p ∧ k = q ∧ CommonPrefix α β n := by
  constructor
  · intro he
    have hn : n = m := le_antisymm
      (le_of_not_gt fun hlt => (ne_of_gt (index_lt_of_level_lt β α h' hlt)) he)
      (le_of_not_gt fun hlt => (ne_of_lt (index_lt_of_level_lt α β h hlt)) he)
    subst m
    have hpos : 0 < n := h.1.trans_le h.2.1
    have hp := Nat.mul_pos hpos hpos
    have hi := unpack (prefixCode α n).val ((i - 1) * n + k) (n * n) hp (slot_lt h)
    have hi' := unpack (prefixCode β n).val ((p - 1) * n + q) (n * n) hp (slot_lt h')
    have hcmp := Nat.add_left_cancel he
    have hprefix : prefixCode α n = prefixCode β n := Fin.ext
      (hi.1.symm.trans ((congrArg (· / (n * n)) hcmp).trans hi'.1))
    have hslot := hi.2.symm.trans ((congrArg (· % (n * n)) hcmp).trans hi'.2)
    have hj := unpack (i - 1) k n hpos h.2.2
    have hj' := unpack (p - 1) q n hpos h'.2.2
    have hip := hj.1.symm.trans ((congrArg (· / n) hslot).trans hj'.1)
    have hkq := hj.2.symm.trans ((congrArg (· % n) hslot).trans hj'.2)
    have hi := h.1
    have hpp := h'.1
    exact ⟨rfl, by omega, hkq, prefixCode_eq.mp hprefix⟩
  · rintro ⟨rfl, rfl, rfl, hpre⟩
    simp only [treeQuotientIndex, prefixCode_eq.mpr hpre]

theorem treeQuotientIndex_ordered (α : Branch) {n i k m p q : ℕ}
    (h : Scheduled n i k) (h' : Scheduled m p q)
    (hord : n < m ∨ (n = m ∧ (i < p ∨ (i = p ∧ k < q)))) :
    treeQuotientIndex α n i k < treeQuotientIndex α m p q := by
  rcases hord with hnm | ⟨rfl, hip | ⟨rfl, hkq⟩⟩
  · exact index_lt_of_level_lt α α h hnm
  · have hi := h.1
    have hk := h.2.2
    have hm := Nat.mul_le_mul_right n (show i - 1 + 1 ≤ p - 1 by omega)
    rw [Nat.add_mul, one_mul] at hm
    unfold treeQuotientIndex
    omega
  · unfold treeQuotientIndex
    omega

/-- A prescribed positive dimension for each list position fixes a common request sequence. -/
theorem exists_ACRun_for_tree (h21 : ScalarPlusNuclear.Lemma21)
    (dimEntry : ℕ → ℕ → ℕ) (hentry : ∀ i k, 0 < dimEntry i k) :
    ∃ r : ACRun, ∀ (α : Branch) (n i k : ℕ), Scheduled n i k →
      r.dim (treeQuotientIndex α n i k) = dimEntry i k := by
  classical
  let P := fun j (a : Branch × ℕ × ℕ × ℕ) =>
    Scheduled a.2.1 a.2.2.1 a.2.2.2 ∧
      treeQuotientIndex a.1 a.2.1 a.2.2.1 a.2.2.2 = j
  let d (j : ℕ) : ℕ := if h : ∃ a, P j a then dimEntry h.choose.2.2.1 h.choose.2.2.2 else 1
  have hd (j : ℕ) : 0 < d j := by
    unfold d
    split
    · exact hentry _ _
    · exact Nat.one_pos
  obtain ⟨κ, M, hκ, hM, select, hselect⟩ := h21
  refine ⟨⟨κ, M, hκ, hM, d, hd, fun j => select ((List.range j).map d) (d j), hselect d hd⟩, ?_⟩
  intro α n i k hs
  change d (treeQuotientIndex α n i k) = dimEntry i k
  have h : ∃ a, P (treeQuotientIndex α n i k) a := ⟨(α,n,i,k), hs, rfl⟩
  have he := h.choose_spec
  obtain ⟨_, hi, hk, _⟩ := (treeQuotientIndex_eq_iff _ _ he.1 hs).1 he.2
  simp only [d, dif_pos h, hi, hk]

theorem exists_small_quotient_parameter (r : ACRun) :
    ∃ η : ℝ, 0 < η ∧ (1 + r.M) * (2 * η / r.κ) ≤ 1 / 2 := by
  have hM : 0 < 1 + r.M := by linarith [r.M_ge]
  let η := r.κ / (4 * (1 + r.M))
  refine ⟨η, div_pos r.κ_pos (mul_pos (by norm_num) hM), ?_⟩
  have h : (1 + r.M) * (2 * η / r.κ) = 1 / 2 := by
    dsimp [η]
    field_simp [hM.ne', r.κ_pos.ne']
    ring
  exact h.le

end ScalarPlusNuclear.Proofs

end

-- ConstructionAssembly
noncomputable section

namespace ScalarPlusNuclear.Proofs

def nextChart (stage : ℕ → ℕ) (step : ℕ → ℕ → ℕ → ℕ) (n i k : ℕ) : ℕ :=
  if k + 1 < n then step n i (k + 1)
  else if i < n then step n (i + 1) 0
  else stage (n + 1)

/-- Local data on one branch, before embedding the charts in their common completion. -/
structure ConstructionCharts (r : ACRun) (A : ℕ → Space ℝ)
    (f : ∀ i j, i ≤ j → (A i).carrier →ₗᵢ[ℝ] (A j).carrier) where
  η : ℝ
  η_pos : 0 < η
  small : (1 + r.M) * (2 * η / r.κ) ≤ 1 / 2
  stage : ℕ → ℕ
  step : ℕ → ℕ → ℕ → ℕ
  idx : ℕ → ℕ → ℕ → ℕ
  initial : ∀ x : (A (stage 1)).carrier, x = 0
  finiteStage : ∀ n, 0 < n → FiniteDimensional ℝ (A (stage n)).carrier
  cofinal : ∀ j, ∃ n, 0 < n ∧ j ≤ stage n
  stage_le_first : ∀ n, stage n ≤ step n 1 0
  step_le_next : ∀ n i k, Scheduled n i k → step n i k ≤ nextChart stage step n i k
  entry_le_next : ∀ n i k, Scheduled n i k → stage i ≤ nextChart stage step n i k
  hilbert_le_next : ∀ n i k, Scheduled n i k → step i 1 0 ≤ nextChart stage step n i k
  J : ∀ n, Hilb ℝ (2 * n) →L[ℝ] (A (step n 1 0)).carrier
  entries : ∀ n, ℕ → Entry (A (stage n)).carrier n
  hilbertSum : ∀ n, 0 < n → ∀ x h,
    ‖f (stage n) (step n 1 0) (stage_le_first n) x + J n h‖ = ‖x‖ + ‖h‖
  first : ∀ n, 0 < n →
    LinearMap.range (f (stage n) (step n 1 0) (stage_le_first n)).toLinearMap ⊔
      LinearMap.range (J n).toLinearMap = ⊤
  lists : ∀ n, 0 < n → StageList ⊤ (entries n)
  ordered : ∀ n i k m p q, Scheduled n i k → Scheduled m p q →
    (n < m ∨ (n = m ∧ (i < p ∨ (i = p ∧ k < q)))) → idx n i k < idx m p q
  agreement : ∀ n i k, Scheduled n i k → r.dim (idx n i k) = (entries i k).d
  quotient : ∀ n i k (h : Scheduled n i k),
    QuotientStep η (cast (congrArg ACBlock (agreement n i k h)) (r.block (idx n i k)))
      ((entryMap (f (stage i) (nextChart stage step n i k) (entry_le_next n i k h))
        (entries i k)).operator
        ((f (step i 1 0) (nextChart stage step n i k)
          (hilbert_le_next n i k h)).toContinuousLinearMap.comp (J i)))
      (LinearMap.range (f (step n i k) (nextChart stage step n i k)
        (step_le_next n i k h)).toLinearMap) ⊤

/-- Realize all local quotient and Hilbert sum steps in the completion of a branch. -/
theorem exists_construction_of_charts {r : ACRun} {A : ℕ → Space ℝ}
    {f : ∀ i j, i ≤ j → (A i).carrier →ₗᵢ[ℝ] (A j).carrier}
    [DirectedSystem (fun i => (A i).carrier) (fun i j h => f i j h)]
    (a : ConstructionCharts r A f) :
    ∃ (X : Space ℝ) (c : Construction r X.carrier), c.idx = a.idx := by
  obtain ⟨X, I, hI, hdense⟩ := exists_isometric_completion A f
  let chart (j : ℕ) : Submodule ℝ X.carrier := (⊤ : Submodule ℝ (A j).carrier).map
    (I j).toLinearMap
  let E (n : ℕ) := chart (a.stage n)
  let P (n i k : ℕ) := chart (a.step n i k)
  let J (n : ℕ) := (I (a.step n 1 0)).toContinuousLinearMap.comp (a.J n)
  let entries (n k : ℕ) := entryMap (I (a.stage n)) (a.entries n k)
  have hrange {i j} (h : i ≤ j) :
      (LinearMap.range (f i j h).toLinearMap).map (I j).toLinearMap = chart i := by
    ext z
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, Submodule.mem_top, (hI i j h x).symm⟩
    · rintro ⟨x, _, rfl⟩
      exact ⟨f i j h x, ⟨x, rfl⟩, hI i j h x⟩
  have hop {i j t n} (hit : i ≤ t) (hjt : j ≤ t) (e : Entry (A i).carrier n)
      (L : Hilb ℝ (2 * n) →L[ℝ] (A j).carrier) :
      (I t).toContinuousLinearMap.comp
        ((entryMap (f i t hit) e).operator ((f j t hjt).toContinuousLinearMap.comp L)) =
      (entryMap (I i) e).operator ((I j).toContinuousLinearMap.comp L) := by
    obtain ⟨d, D, U⟩ := e
    cases U with
    | none =>
      ext x
      exact hI i t hit (D x)
    | some U =>
      ext x
      change I t (f i t hit (D x) + f j t hjt (L (U x))) = I i (D x) + I j (L (U x))
      rw [map_add, hI, hI]
  have hnext (n i k : ℕ) : chart (nextChart a.stage a.step n i k) = NextSpace E P n i k := by
    unfold nextChart NextSpace E P
    split_ifs <;> rfl
  let c : Construction r X.carrier := {
    η := a.η
    η_pos := a.η_pos
    small := a.small
    E := E
    J := J
    entries := entries
    P := P
    idx := a.idx
    initial := ?_
    finiteStage := ?_
    dense := ?_
    hilbertSum := ?_
    first := ?_
    lists := ?_
    ordered := a.ordered
    agreement := a.agreement
    quotient := ?_ }
  exact ⟨X, c, rfl⟩
  · apply le_antisymm ?_ bot_le
    rintro _ ⟨x, _, rfl⟩
    simp [a.initial x]
  · intro n hn
    let _ := a.finiteStage n hn
    change FiniteDimensional ℝ
      ((⊤ : Submodule ℝ (A (a.stage n)).carrier).map (I _).toLinearMap)
    rw [Submodule.map_top]
    exact LinearMap.finiteDimensional_range _
  · apply hdense.mono
    rintro _ ⟨j, x, rfl⟩
    obtain ⟨n, hn, h⟩ := a.cofinal j
    exact ⟨n, hn, f j (a.stage n) h x, Submodule.mem_top, hI j (a.stage n) h x⟩
  · rintro n hn _ ⟨x, _, rfl⟩ y
    change ‖I (a.stage n) x + I (a.step n 1 0) (a.J n y)‖ = ‖I (a.stage n) x‖ + ‖y‖
    rw [← hI (a.stage n) (a.step n 1 0) (a.stage_le_first n) x, ← map_add]
    simp only [LinearIsometry.norm_map, a.hilbertSum n hn]
  · intro n hn
    change (⊤ : Submodule ℝ (A (a.step n 1 0)).carrier).map (I _).toLinearMap =
      E n ⊔ LinearMap.range (J n).toLinearMap
    rw [← a.first n hn, Submodule.map_sup, hrange]
    congr 1
    exact (LinearMap.range_comp _ _).symm
  · intro n hn
    exact stageList_map (I (a.stage n)) (a.lists n hn)
  · intro n i k h
    have hs := quotientStep_map (I (nextChart a.stage a.step n i k)) (a.quotient n i k h)
    rw [hrange] at hs
    rw [← hnext]
    erw [hop (a.entry_le_next n i k h) (a.hilbert_le_next n i k h) (a.entries i k) (a.J i)] at hs
    exact hs

theorem branchConstructions_of_charts (r : ACRun) (A : Branch → ℕ → Space ℝ)
    (f : ∀ α i j, i ≤ j → (A α i).carrier →ₗᵢ[ℝ] (A α j).carrier)
    (hf : ∀ α, DirectedSystem (fun i => (A α i).carrier) (fun i j h => f α i j h))
    (a : ∀ α, ConstructionCharts r (A α) (f α))
    (ha : ∀ α, (a α).idx = treeQuotientIndex α) : BranchConstructions := by
  have h α := by
    letI := hf α
    exact exists_construction_of_charts (a α)
  choose X c hc using h
  refine ⟨r, X, c, ?_⟩
  intro α β n i k m p q hs ht
  rw [hc α, hc β, ha α, ha β]
  exact treeQuotientIndex_eq_iff α β hs ht

end ScalarPlusNuclear.Proofs

end

-- ChartTimes
namespace ScalarPlusNuclear.Proofs

theorem hilbertTime_one : hilbertTime 1 = 0 := rfl

theorem hilbertTime_succ_of_pos {n : ℕ} (hn : 0 < n) :
    hilbertTime (n + 1) = hilbertTime n + (1 + n * n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rfl

theorem hilbertTime_cofinal (j : ℕ) : ∃ n, 0 < n ∧ j ≤ hilbertTime n := by
  refine ⟨j + 1, Nat.succ_pos j, ?_⟩
  induction j with
  | zero => omega
  | succ j ih =>
    change j ≤ hilbertTime j.succ at ih
    rw [hilbertTime_succ_of_pos (Nat.succ_pos j)]
    omega

theorem quotientTime_first (n : ℕ) : quotientTime n 1 0 = hilbertTime n + 1 := by
  simp [quotientTime]

theorem hilbertTime_le_first (n : ℕ) : hilbertTime n ≤ quotientTime n 1 0 := by
  rw [quotientTime_first]
  exact Nat.le_succ _

theorem nextChart_eq_quotientTime_succ {n i k : ℕ} (h : Scheduled n i k) :
    nextChart hilbertTime quotientTime n i k = quotientTime n i k + 1 := by
  obtain ⟨hi, hin, hkn⟩ := h
  have hn := hi.trans_le hin
  unfold nextChart
  by_cases hnext : k + 1 < n
  · simp [hnext, quotientTime, Nat.add_assoc]
  · have hk : k + 1 = n := by omega
    have hrow : (i - 1) * n + n = i * n := by
      calc
        _ = (i - 1 + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
        _ = i * n := by rw [Nat.sub_add_cancel hi]
    by_cases hrowNext : i < n
    · simp [hnext, hrowNext, quotientTime]
      omega
    · have hlast : i = n := by omega
      simp [hnext, hrowNext]
      rw [hilbertTime_succ_of_pos hn, quotientTime]
      rw [hlast] at hrow ⊢
      omega

theorem quotientTime_le_nextChart {n i k : ℕ} (h : Scheduled n i k) :
    quotientTime n i k ≤ nextChart hilbertTime quotientTime n i k := by
  rw [nextChart_eq_quotientTime_succ h]
  exact Nat.le_succ _

theorem originTime_le_nextChart {n i k : ℕ} (h : Scheduled n i k) :
    hilbertTime i ≤ nextChart hilbertTime quotientTime n i k :=
  (hilbertTime_lt_quotientTime_origin h).le.trans (quotientTime_le_nextChart h)

theorem firstTime_le_quotientTime {n i k : ℕ} (h : Scheduled n i k) :
    quotientTime i 1 0 ≤ quotientTime n i k := by
  rw [quotientTime_first]
  exact hilbertTime_lt_quotientTime_origin h

theorem firstTime_le_nextChart {n i k : ℕ} (h : Scheduled n i k) :
    quotientTime i 1 0 ≤ nextChart hilbertTime quotientTime n i k :=
  (firstTime_le_quotientTime h).trans (quotientTime_le_nextChart h)

end ScalarPlusNuclear.Proofs

-- ChartSlot
namespace ScalarPlusNuclear.Proofs

theorem chartSlot_location (t : ℕ) :
    (∃ n, 0 < n ∧ hilbertTime n = t) ∨
      ∃ n i k, Scheduled n i k ∧ quotientTime n i k = t := by
  rcases constructionChain_location t with ⟨n, hn, ht⟩ | ⟨n, i, k, hs, ht⟩
  · exact Or.inl ⟨n, hn, ht.symm⟩
  · exact Or.inr ⟨n, i, k, hs, ht.symm⟩

private theorem hilbertTime_strictMono_succ : StrictMono (fun n : ℕ => hilbertTime (n + 1)) := by
  apply strictMono_nat_of_lt_succ
  intro a
  change hilbertTime (a + 1) < hilbertTime ((a + 1) + 1)
  rw [hilbertTime_succ_of_pos (n := a + 1) (by omega)]
  exact Nat.lt_add_of_pos_right (by omega)

private theorem hilbertTime_lt_of_pos_of_lt {n m : ℕ} (hn : 0 < n) (h : n < m) :
    hilbertTime n < hilbertTime m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hn.trans h).ne'
  exact hilbertTime_strictMono_succ (show n < m by omega)

private theorem hilbertTime_le_of_pos_of_le {n m : ℕ} (hn : 0 < n) (h : n ≤ m) :
    hilbertTime n ≤ hilbertTime m := by
  rcases lt_or_eq_of_le h with h | rfl
  · exact (hilbertTime_lt_of_pos_of_lt hn h).le
  · exact le_rfl

theorem hilbertTime_inj_of_pos {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (ht : hilbertTime n = hilbertTime m) : n = m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact congrArg Nat.succ (hilbertTime_strictMono_succ.injective ht)

theorem quotientTime_lt_next_hilbertTime {n i k : ℕ} (h : Scheduled n i k) :
    quotientTime n i k < hilbertTime (n + 1) := by
  obtain ⟨hi, hin, hkn⟩ := h
  have hrow := Nat.mul_le_mul_right n (show i - 1 + 1 ≤ n by omega)
  rw [Nat.add_mul, Nat.one_mul] at hrow
  rw [quotientTime, hilbertTime_succ_of_pos (hi.trans_le hin)]
  omega

theorem hilbertTime_ne_quotientTime {n m i k : ℕ} (hn : 0 < n) (hs : Scheduled m i k) :
    hilbertTime n ≠ quotientTime m i k := by
  intro ht
  by_cases h : n ≤ m
  · have hnle := hilbertTime_le_of_pos_of_le hn h
    have hmq : hilbertTime m < quotientTime m i k := by
      unfold quotientTime
      omega
    exact (hnle.trans_lt hmq).ne ht
  · have hmn := hilbertTime_le_of_pos_of_le (Nat.succ_pos m) (show m + 1 ≤ n by omega)
    exact ((quotientTime_lt_next_hilbertTime hs).trans_le hmn).ne ht.symm

theorem quotientTime_inj_of_scheduled {n i k m p q : ℕ}
    (hs : Scheduled n i k) (ht : Scheduled m p q)
    (heq : quotientTime n i k = quotientTime m p q) : n = m ∧ i = p ∧ k = q := by
  have hnm : n = m := by
    rcases lt_trichotomy n m with hnm | hnm | hmn
    · exact ((quotientTime_lt_of_lex hs ht (Or.inl hnm)).ne heq).elim
    · exact hnm
    · exact ((quotientTime_lt_of_lex ht hs (Or.inl hmn)).ne heq.symm).elim
  subst m
  have hip : i = p := by
    rcases lt_trichotomy i p with hip | hip | hpi
    · exact ((quotientTime_lt_of_lex hs ht (Or.inr ⟨rfl, Or.inl hip⟩)).ne heq).elim
    · exact hip
    · exact ((quotientTime_lt_of_lex ht hs (Or.inr ⟨rfl, Or.inl hpi⟩)).ne heq.symm).elim
  subst p
  refine ⟨rfl, rfl, ?_⟩
  unfold quotientTime at heq
  omega

end ScalarPlusNuclear.Proofs

-- SequentialIsometries
noncomputable section

namespace ScalarPlusNuclear.Proofs

variable (A : ℕ → Space ℝ) (f : ∀ n, (A n).carrier →ₗᵢ[ℝ] (A (n + 1)).carrier)

/-- Compose an isometric sequence from one level to a later level. -/
def sequentialIsometry {i j : ℕ} (h : i ≤ j) : (A i).carrier →ₗᵢ[ℝ] (A j).carrier :=
  Nat.leRecOn h (fun {n} e => (f n).comp e)
    (LinearIsometry.id : (A i).carrier →ₗᵢ[ℝ] (A i).carrier)

@[simp]
theorem sequentialIsometry_self (i : ℕ) :
    sequentialIsometry A f (le_rfl : i ≤ i) = LinearIsometry.id := by
  rw [sequentialIsometry, Nat.leRecOn_self]

theorem sequentialIsometry_succ {i j : ℕ} (h : i ≤ j) :
    sequentialIsometry A f (h.trans (Nat.le_succ j)) =
      (f j).comp (sequentialIsometry A f h) := by
  simp only [sequentialIsometry, Nat.leRecOn_succ h]

@[simp]
theorem sequentialIsometry_adjacent (n : ℕ) :
    sequentialIsometry A f (Nat.le_succ n) = f n := by
  rw [sequentialIsometry_succ A f le_rfl, sequentialIsometry_self]
  rfl

theorem sequentialIsometry_trans {i j k : ℕ} (h : i ≤ j) (h' : j ≤ k) :
    (sequentialIsometry A f h').comp (sequentialIsometry A f h) =
      sequentialIsometry A f (h.trans h') := by
  induction k, h' using Nat.le_induction with
  | base => simp
  | succ k h' ih =>
    rw [sequentialIsometry_succ A f h', sequentialIsometry_succ A f (h.trans h')]
    exact congrArg ((f k).comp) ih

instance sequentialIsometry_directed :
    DirectedSystem (fun i => (A i).carrier)
      (fun i j h => sequentialIsometry A f (i := i) (j := j) h) where
  map_self i x := by rw [sequentialIsometry_self]; rfl
  map_map _ _ _ hij hjk x :=
    DFunLike.congr_fun (sequentialIsometry_trans A f hij hjk) x

theorem exists_sequential_completion :
    ∃ (X : Space ℝ) (I : ∀ n, (A n).carrier →ₗᵢ[ℝ] X.carrier),
      (∀ n x, I (n + 1) (f n x) = I n x) ∧
      Dense {z : X.carrier | ∃ n x, I n x = z} := by
  obtain ⟨X, I, hI, hdense⟩ := exists_isometric_completion A
    (fun i j h => sequentialIsometry A f (i := i) (j := j) h)
  exact ⟨X, I, fun n x => by simpa using hI n (n + 1) (Nat.le_succ n) x, hdense⟩

end ScalarPlusNuclear.Proofs

end

-- FiniteChartHistory
noncomputable section

namespace ScalarPlusNuclear.Proofs

/-- Finite models of the charts, with their isometric inclusions in order. -/
structure FiniteChartHistory (n : ℕ) where
  model : Fin (n + 1) → Space ℝ
  finite : ∀ i, FiniteDimensional ℝ (model i).carrier
  adjacent : ∀ i : Fin n, (model i.castSucc).carrier →ₗᵢ[ℝ] (model i.succ).carrier

namespace FiniteChartHistory

def chartIsometryCast {A B C D : Space ℝ} (h₁ : A = C) (h₂ : B = D)
    (f : A.carrier →ₗᵢ[ℝ] B.carrier) : C.carrier →ₗᵢ[ℝ] D.carrier := by
  cases h₁
  cases h₂
  exact f

theorem chartIsometryCast_heq {A B C D : Space ℝ} (h₁ : A = C) (h₂ : B = D)
    (f : A.carrier →ₗᵢ[ℝ] B.carrier) : HEq (chartIsometryCast h₁ h₂ f) f := by
  cases h₁
  cases h₂
  rfl

def initial (A : Space ℝ) (hA : FiniteDimensional ℝ A.carrier) : FiniteChartHistory 0 where
  model := fun _ => A
  finite := fun _ => hA
  adjacent := Fin.elim0

private def appendModel {n : ℕ} (a : FiniteChartHistory n) (B : Space ℝ) :
    Fin (n + 2) → Space ℝ :=
  Fin.lastCases B a.model

@[simp] private theorem appendModel_earlier {n : ℕ} (a : FiniteChartHistory n)
    (B : Space ℝ) (i : Fin (n + 1)) : appendModel a B i.castSucc = a.model i := by
  exact Fin.lastCases_castSucc i

@[simp] private theorem appendModel_last {n : ℕ} (a : FiniteChartHistory n)
    (B : Space ℝ) : appendModel a B (Fin.last (n + 1)) = B := by
  exact Fin.lastCases_last

def append {n : ℕ} (a : FiniteChartHistory n) (B : Space ℝ)
    (hB : FiniteDimensional ℝ B.carrier)
    (e : (a.model (Fin.last n)).carrier →ₗᵢ[ℝ] B.carrier) : FiniteChartHistory (n + 1) where
  model := appendModel a B
  finite i := Fin.lastCases
    (motive := fun i => FiniteDimensional ℝ (appendModel a B i).carrier)
    (cast (congrArg (fun C : Space ℝ => FiniteDimensional ℝ C.carrier)
      (appendModel_last a B).symm) hB)
    (fun i => cast (congrArg (fun C : Space ℝ => FiniteDimensional ℝ C.carrier)
      (appendModel_earlier a B i).symm) (a.finite i)) i
  adjacent i := Fin.lastCases
    (motive := fun i => (appendModel a B i.castSucc).carrier →ₗᵢ[ℝ]
      (appendModel a B i.succ).carrier)
    (chartIsometryCast (appendModel_earlier a B (Fin.last n)).symm
      (appendModel_last a B).symm e)
    (fun i => chartIsometryCast (appendModel_earlier a B i.castSucc).symm
      (appendModel_earlier a B i.succ).symm (a.adjacent i)) i

@[simp]
theorem append_model_earlier {n : ℕ} (a : FiniteChartHistory n) (B : Space ℝ)
    (hB : FiniteDimensional ℝ B.carrier)
    (e : (a.model (Fin.last n)).carrier →ₗᵢ[ℝ] B.carrier) (i : Fin (n + 1)) :
    (a.append B hB e).model i.castSucc = a.model i := appendModel_earlier a B i

@[simp]
theorem append_model_last {n : ℕ} (a : FiniteChartHistory n) (B : Space ℝ)
    (hB : FiniteDimensional ℝ B.carrier)
    (e : (a.model (Fin.last n)).carrier →ₗᵢ[ℝ] B.carrier) :
    (a.append B hB e).model (Fin.last (n + 1)) = B := appendModel_last a B

theorem append_adjacent_earlier {n : ℕ} (a : FiniteChartHistory n) (B : Space ℝ)
    (hB : FiniteDimensional ℝ B.carrier)
    (e : (a.model (Fin.last n)).carrier →ₗᵢ[ℝ] B.carrier) (i : Fin n) :
    HEq ((a.append B hB e).adjacent i.castSucc) (a.adjacent i) := by
  unfold append
  simp only [Fin.lastCases_castSucc]
  exact chartIsometryCast_heq _ _ _

theorem append_adjacent_last {n : ℕ} (a : FiniteChartHistory n) (B : Space ℝ)
    (hB : FiniteDimensional ℝ B.carrier)
    (e : (a.model (Fin.last n)).carrier →ₗᵢ[ℝ] B.carrier) :
    HEq ((a.append B hB e).adjacent (Fin.last n)) e := by
  unfold append
  simp only [Fin.lastCases_last]
  exact chartIsometryCast_heq _ _ _

end FiniteChartHistory

end ScalarPlusNuclear.Proofs

end

-- ConstructQuotient
noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
/-- Realize a single quotient step on a finite-dimensional space with its normalized norm. -/
theorem exists_quotient_step [FiniteDimensional ℝ E] {d : ℕ} (b : ACBlock d)
    (D : Hilb ℝ d →L[ℝ] E) (hD : ‖D‖ ≤ 2) {κ η : ℝ}
    (hκ : 0 < κ) (hη : 0 ≤ η) (hsmall : 2 * η / κ ≤ 1) (hb : b.admissible κ) :
    ∃ (X : Space ℝ) (J : E →ₗᵢ[ℝ] X.carrier),
      FiniteDimensional ℝ X.carrier ∧
      QuotientStep η b (J.toContinuousLinearMap.comp D) (LinearMap.range J.toLinearMap) ⊤ := by
  let N := (b.N : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr b.positive
  let L := PiLp 1 (fun _ : Fin b.N => ℝ)
  let A := η • (D.toLinearMap.comp ((blockAdjointLinear b).comp b.V.subtype))
  let scale : Coordinates b.N ≃ₗ[ℝ] L :=
    (LinearEquiv.smulOfNeZero ℝ (Coordinates b.N) N⁻¹ (inv_ne_zero hN.ne')).trans
      (WithLp.linearEquiv 1 ℝ (Coordinates b.N)).symm
  let pack := (LinearEquiv.refl ℝ E).prodCongr scale |>.trans
    (WithLp.linearEquiv 1 ℝ (E × L)).symm
  have hpack (x : E) (y : Coordinates b.N) : ‖pack (x, y)‖ = ‖x‖ + meanL1 y := by
    rw [WithLp.prod_norm_eq_of_L1]
    change ‖x‖ + ‖scale y‖ = _
    rw [PiLp.norm_eq_of_L1, meanL1]
    congr 1
    have hscale (t : Fin b.N) : ‖scale y t‖ = |y t| / N := by
      change |N⁻¹ * y t| = _
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hN.le), div_eq_inv_mul]
    simp only [hscale, ← Finset.sum_div, N]
  let R := pack.toLinearMap.comp (A.prod (-b.V.subtype))
  let G := LinearMap.range R
  let _ : FiniteDimensional ℝ G := LinearMap.finiteDimensional_range R
  let _ : IsClosed (G : Set (WithLp 1 (E × L))) := Submodule.closed_of_finiteDimensional G
  let F := WithLp 1 (E × L) ⧸ G
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let q : WithLp 1 (E × L) →ₗ[ℝ] F := G.mkQ
  let J₀ := q.comp (pack.toLinearMap.comp (LinearMap.inl ℝ E (Coordinates b.N)))
  let C := q.comp (pack.toLinearMap.comp (LinearMap.inr ℝ E (Coordinates b.N)))
  have hsum (x : E) (y : Coordinates b.N) : J₀ x + C y = q (pack (x, y)) := by
    change q (pack (x, 0)) + q (pack (0, y)) = _
    rw [← map_add, ← map_add]
    simp only [Prod.mk_add_mk, add_zero, zero_add]
  have hnorm (x : E) (y : Coordinates b.N) :
      ‖q (pack (x, y))‖ = ⨅ v : b.V, ‖x - A v‖ + meanL1 (y + v.val) := by
    have hdist (v : b.V) :
        dist (pack (x, y)) (R v) = ‖x - A v‖ + meanL1 (y + v.val) := by
      change dist (pack (x, y)) (pack (A v, -v.val)) = _
      rw [dist_eq_norm, ← map_sub]
      exact hpack _ _ |>.trans (by simp only [sub_neg_eq_add])
    have hq : ‖q (pack (x, y))‖ = Metric.infDist (pack (x, y)) (G : Set _) :=
      QuotientAddGroup.norm_mk (pack (x, y))
    rw [hq, Metric.infDist_eq_iInf]
    have hn (v : b.V) : 0 ≤ ‖x - A v‖ + meanL1 (y + v.val) :=
      add_nonneg (norm_nonneg _) (div_nonneg
        (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _))
    let f := fun w : G => dist (pack (x, y)) w.val
    have hbelow : BddBelow (Set.range f) :=
      ⟨0, by rintro _ ⟨w, rfl⟩; exact dist_nonneg⟩
    apply le_antisymm
    · apply le_ciInf
      intro v
      rw [← hdist]
      exact ciInf_le hbelow ⟨R v, ⟨v, rfl⟩⟩
    · apply le_ciInf
      rintro ⟨z, v, rfl⟩
      rw [hdist]
      exact ciInf_le ⟨0, by rintro _ ⟨v, rfl⟩; exact hn v⟩ v
  have hA (v : b.V) : ‖A v‖ ≤ meanL1 v.val := by
    have hv := adjoint_le_meanL1_div b hb hκ v.property
    change ‖η • D (b.adjoint v.val)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hη]
    have hy : 0 ≤ meanL1 v.val :=
      div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)
    calc
      η * ‖D (b.adjoint v.val)‖ ≤ η * (‖D‖ * ‖b.adjoint v.val‖) :=
        mul_le_mul_of_nonneg_left (D.le_opNorm _) hη
      _ ≤ η * (2 * (meanL1 v.val / κ)) := by gcongr
      _ = (2 * η / κ) * meanL1 v.val := by ring
      _ ≤ meanL1 v.val := mul_le_of_le_one_left hy hsmall
  have hJ₀ (x : E) : ‖J₀ x‖ = ‖x‖ := by
    change ‖q (pack (x, 0))‖ = _
    rw [hnorm]
    simp only [zero_add]
    apply le_antisymm
    · refine (ciInf_le ⟨0, ?_⟩ (0 : b.V)).trans_eq ?_
      · rintro _ ⟨v, rfl⟩
        exact (norm_nonneg _).trans ((hA v).trans (le_add_of_nonneg_left (norm_nonneg _)))
      · simp [meanL1]
    · apply le_ciInf
      intro v
      calc
        ‖x‖ = ‖x - A v + A v‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - A v‖ + ‖A v‖ := norm_add_le _ _
        _ ≤ ‖x - A v‖ + meanL1 v.val := add_le_add_right (hA v) _
  let J : E →ₗᵢ[ℝ] F := ⟨J₀, hJ₀⟩
  let X : Space ℝ := { carrier := F }
  refine ⟨X, J, inferInstance, ?_, ?_, C, ?_, ?_, ?_⟩
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_right J.norm_toContinuousLinearMap_le (norm_nonneg D)).trans
        (by simpa using hD))
  · intro v
    exact ⟨D v, rfl⟩
  · symm
    apply eq_top_iff.mpr
    intro z _
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective G z
    obtain ⟨⟨x, y⟩, rfl⟩ := pack.surjective u
    change q (pack (x, y)) ∈ _
    rw [← hsum]
    exact Submodule.mem_sup.2 ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
  · intro v hv
    have hzero : q (R ⟨v, hv⟩) = 0 := (Submodule.Quotient.mk_eq_zero G).mpr ⟨_, rfl⟩
    change q (pack (A ⟨v, hv⟩, -v)) = 0 at hzero
    rw [← hsum, map_neg, ← sub_eq_add_neg, sub_eq_zero] at hzero
    change C v = η • J₀ (D (b.adjoint v))
    rw [← map_smul]
    exact hzero.symm
  · rintro z ⟨x, rfl⟩ y
    change ‖J₀ x + C y‖ = ⨅ v : b.V,
      ‖J₀ x - η • J₀ (D (b.adjoint v.val))‖ + meanL1 (y + v.val)
    rw [hsum, hnorm]
    simp only [← J₀.map_smul, ← map_sub, hJ₀]
    rfl

/-- A finite-dimensional Hilbert addition realizing the prescribed ℓ₁ norm. -/
theorem exists_hilbert_sum [FiniteDimensional ℝ E] (d : ℕ) :
    ∃ (X : Space ℝ) (I : E →ₗᵢ[ℝ] X.carrier) (J : Hilb ℝ d →ₗᵢ[ℝ] X.carrier),
      FiniteDimensional ℝ X.carrier ∧
      LinearMap.range I.toLinearMap ⊔ LinearMap.range J.toLinearMap = ⊤ ∧
      ∀ x h, ‖I x + J h‖ = ‖x‖ + ‖h‖ := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let H := Hilb ℝ d
  let X : Space ℝ := { carrier := WithLp 1 (E × H) }
  let B := (WithLp.linearEquiv 1 ℝ (E × H)).symm
  let I : E →ₗᵢ[ℝ] X.carrier :=
    { toLinearMap := B.toLinearMap.comp (LinearMap.inl ℝ E H)
      norm_map' := fun x => by
        change ‖WithLp.toLp 1 (x, (0 : H))‖ = ‖x‖
        rw [WithLp.prod_norm_eq_of_L1]
        simp }
  let J : H →ₗᵢ[ℝ] X.carrier :=
    { toLinearMap := B.toLinearMap.comp (LinearMap.inr ℝ E H)
      norm_map' := fun h => by
        change ‖WithLp.toLp 1 ((0 : E), h)‖ = ‖h‖
        rw [WithLp.prod_norm_eq_of_L1]
        simp }
  have hsum (x : E) (h : H) : I x + J h = B (x, h) := by
    change B (x, 0) + B (0, h) = _
    rw [← map_add]
    simp
  refine ⟨X, I, J, inferInstance, ?_, ?_⟩
  · apply eq_top_iff.mpr
    intro z _
    obtain ⟨⟨x, h⟩, rfl⟩ := B.surjective z
    rw [← hsum]
    exact Submodule.mem_sup.2 ⟨_, ⟨x, rfl⟩, _, ⟨h, rfl⟩, rfl⟩
  · intro x h
    rw [hsum]
    exact WithLp.prod_norm_eq_of_L1 _

end ScalarPlusNuclear.Proofs

end

-- StageLists
noncomputable section
open scoped RealInnerProductSpace
namespace ScalarPlusNuclear.Proofs
def isometryOfOrthonormal {n m : ℕ} (v : Fin n → Hilb ℝ m)
    (hv : Orthonormal ℝ v) : Hilb ℝ n →ₗᵢ[ℝ] Hilb ℝ m := by
  let F : Hilb ℝ n →L[ℝ] Hilb ℝ m := ∑ i, (EuclideanSpace.proj i).smulRight (v i)
  have hf (x : Hilb ℝ n) : F x = ∑ i, (x i) • v i := by
    simp [F, sum_apply]
  refine F.toLinearMap.isometryOfInner fun x y => ?_
  change ⟪F x, F y⟫ = ⟪x, y⟫
  calc
    _ = ∑ i, (x i) * (y i) := by
      rw [hf x, hf y]
      simp only [sum_inner, real_inner_smul_left, hv.inner_right_fintype]
    _ = _ := by rw [PiLp.inner_apply]; simp [RCLike.inner_apply, mul_comm]

theorem isometryOfOrthonormal_apply {n m : ℕ} (v : Fin n → Hilb ℝ m)
    (hv : Orthonormal ℝ v) (x : Hilb ℝ n) :
    isometryOfOrthonormal v hv x = ∑ i, (x i) • v i := by
  change (∑ i, (EuclideanSpace.proj i).smulRight (v i)) x = _
  simp [sum_apply]

theorem isometryOfOrthonormal_unitVec {n m : ℕ} (v : Fin n → Hilb ℝ m)
    (hv : Orthonormal ℝ v) (i : Fin n) :
    isometryOfOrthonormal v hv (unitVec ℝ i) = v i := by
  classical
  rw [isometryOfOrthonormal_apply]
  simp [unitVec, EuclideanSpace.single, ite_smul]


variable {n m : ℕ}
theorem padded_orthonormal (e : Fin n ↪ Fin m) :
    Orthonormal ℝ (fun i => unitVec ℝ (e i)) :=
  by simpa only [Function.comp_def, EuclideanSpace.basisFun_apply, unitVec] using
    (EuclideanSpace.basisFun (Fin m) ℝ).orthonormal.comp e e.injective

def padded (e : Fin n ↪ Fin m) : Hilb ℝ n →ₗᵢ[ℝ] Hilb ℝ m :=
  isometryOfOrthonormal _ (padded_orthonormal e)

theorem padded_coord (e : Fin n ↪ Fin m) (x : Hilb ℝ n) (j : Fin m) :
    padded e x j = ∑ i, (if j = e i then x i else 0) := by
  rw [padded, isometryOfOrthonormal_apply]
  simp [unitVec, EuclideanSpace.single, Pi.single_apply, mul_ite]

theorem padded_outside {e : Fin n ↪ Fin m} {j : Fin m}
    (h : j ∉ Set.range e) (x : Hilb ℝ n) : padded e x j = 0 := by
  rw [padded_coord]
  exact Finset.sum_eq_zero fun i _ => if_neg (fun he => h ⟨i,he.symm⟩)

theorem padded_unit (e : Fin n ↪ Fin m) (i : Fin n) :
    padded e (unitVec ℝ i) = unitVec ℝ (e i) :=
  isometryOfOrthonormal_unitVec _ (padded_orthonormal e) i

end ScalarPlusNuclear.Proofs
end

noncomputable section

open TopologicalSpace

namespace ScalarPlusNuclear.Proofs

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem operator_dist {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A B : E →L[ℝ] F) :
    dist A B = ‖A - B‖ := by
  change ‖-A + B‖ = ‖A - B‖
  rw [← ContinuousLinearMap.opNorm_neg, neg_add, neg_neg, sub_eq_add_neg]

private theorem exists_contraction_pairs (E : Submodule ℝ X) [FiniteDimensional ℝ E]
    (d : ℕ) :
    ∃ L : ℕ → Hilb ℝ d →L[ℝ] E, (∀ k, ‖L k‖ ≤ 1) ∧
      ∀ (T : Hilb ℝ d →L[ℝ] E), ‖T‖ ≤ 1 → ∀ ε > 0, ∃ k, ‖T - L k‖ < ε := by
  let S : Set (Hilb ℝ d →L[ℝ] E) := {T | ‖T‖ ≤ 1}
  have : Nonempty ↥S := ⟨⟨0, ContinuousLinearMap.opNorm_zero.trans_le zero_le_one⟩⟩
  let L := denseSeq ↥S
  refine ⟨fun k => (L k).val, fun k => (L k).property, ?_⟩
  intro T hT ε hε
  have hL : DenseRange L := denseRange_denseSeq ↥S
  obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hL (⟨T, hT⟩ : ↥S) ε hε
  exact ⟨k, by simpa only [Subtype.dist_eq, operator_dist] using hk⟩

private theorem exists_graph_pairs (E : Submodule ℝ X) [FiniteDimensional ℝ E]
    (d n : ℕ) (hdn : d ≤ 2 * n) :
    ∃ (L : ℕ → Hilb ℝ d →L[ℝ] E) (U : ℕ → Hilb ℝ d →L[ℝ] Hilb ℝ (2 * n)),
      (∀ k, ‖L k‖ ≤ 1 ∧ ∀ h, ‖U k h‖ = ‖h‖) ∧
      ∀ (T : Hilb ℝ d →L[ℝ] E) (V : Hilb ℝ d →L[ℝ] Hilb ℝ (2 * n)),
        ‖T‖ ≤ 1 → (∀ h, ‖V h‖ = ‖h‖) →
        ∀ ε > 0, ∃ k, ‖T - L k‖ < ε ∧ ‖V - U k‖ < ε := by
  let S : Set ((Hilb ℝ d →L[ℝ] E) × (Hilb ℝ d →L[ℝ] Hilb ℝ (2 * n))) := {p |
    ‖p.1‖ ≤ 1 ∧ ∀ h, ‖p.2 h‖ = ‖h‖}
  let V := padded (Fin.castLEEmb hdn)
  have : Nonempty ↥S := ⟨⟨((0 : Hilb ℝ d →L[ℝ] E), V.toContinuousLinearMap),
    ⟨ContinuousLinearMap.opNorm_zero.trans_le zero_le_one, V.norm_map⟩⟩⟩
  let p := denseSeq ↥S
  refine ⟨fun k => (p k).val.1, fun k => (p k).val.2, fun k => (p k).property, ?_⟩
  intro T U hT hU ε hε
  have hp : DenseRange p := denseRange_denseSeq ↥S
  obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hp (⟨(T, U), hT, hU⟩ : ↥S) ε hε
  change dist (T, U) (p k).val < ε at hk
  rw [Prod.dist_eq] at hk
  change max (dist T (p k).val.1) (dist U (p k).val.2) < ε at hk
  rw [operator_dist, operator_dist] at hk
  exact ⟨k, (le_max_left _ _).trans_lt hk, (le_max_right _ _).trans_lt hk⟩

private def stageMap (E : Submodule ℝ X) {d : ℕ} (D : Hilb ℝ d →L[ℝ] E) :
    Hilb ℝ d →L[ℝ] X :=
  E.subtypeL.comp D

private theorem stageMap_norm (E : Submodule ℝ X) {d : ℕ} (D : Hilb ℝ d →L[ℝ] E) :
    ‖stageMap E D‖ = ‖D‖ :=
  E.subtypeₗᵢ.norm_toContinuousLinearMap_comp

private theorem stageMap_contracts (E : Submodule ℝ X) {d : ℕ} (D : Hilb ℝ d →L[ℝ] E)
    (hD : ‖D‖ ≤ 1) : IsContractionInto E (stageMap E D) :=
  ⟨(stageMap_norm E D).trans_le hD, fun h => (D h).property⟩

private theorem stageMap_sub_norm (E : Submodule ℝ X) {d : ℕ}
    (D T : Hilb ℝ d →L[ℝ] E) : ‖stageMap E D - stageMap E T‖ = ‖D - T‖ := by
  rw [← stageMap_norm E (D - T)]
  rfl

/-- Entry dimensions depend only on the stage and the list position. -/
def stageListDimension (n k : ℕ) : ℕ :=
  match Encodable.decode (α := Bool × ℕ × ℕ) k with
  | some (kind, d, _) => if 0 < d ∧ d ≤ (if kind then 2 * n else n) then d else 1
  | none => 1

theorem stageListDimension_pos (n k : ℕ) : 0 < stageListDimension n k := by
  have hpos (d m : ℕ) : 0 < (if 0 < d ∧ d ≤ m then d else 1) := by
    split
    · exact (‹0 < d ∧ d ≤ m›).1
    · exact Nat.zero_lt_one
  unfold stageListDimension
  split
  · exact hpos _ _
  · exact Nat.zero_lt_one

theorem exists_stage_list_with_dimensions (E : Submodule ℝ X) [FiniteDimensional ℝ E]
    (n : ℕ) (hn : 0 < n) :
    ∃ l : ℕ → Entry X n, StageList E l ∧ ∀ k, (l k).d = stageListDimension n k := by
  classical
  choose f hf hfd using exists_contraction_pairs E
  choose L U hLU hLUd using exists_graph_pairs E
  let entry (kind : Bool) (d k : ℕ) : Entry X n :=
    if kind then
      if h : 0 < d ∧ d ≤ 2 * n then
        ⟨d, stageMap E (L d n h.2 k), some (U d n h.2 k)⟩
      else ⟨1, 0, none⟩
    else if 0 < d ∧ d ≤ n then ⟨d, stageMap E (f d k), none⟩
    else ⟨1, 0, none⟩
  let l := fun k : ℕ => match Encodable.decode (α := Bool × ℕ × ℕ) k with
    | some (kind, d, k') => entry kind d k'
    | none => ⟨1, 0, none⟩
  have hfallback : (⟨1, 0, none⟩ : Entry X n).allowed E := by
    simp [Entry.allowed, IsContractionInto, Nat.succ_le_of_lt hn]
  have hl (kind : Bool) (d k : ℕ) : l (Encodable.encode (kind, d, k)) = entry kind d k := by
    simp [l, Encodable.encodek]
  have hD (d : ℕ) (D : Hilb ℝ d →L[ℝ] X) (h : IsContractionInto E D) :
      ∃ D₀ : Hilb ℝ d →L[ℝ] E, stageMap E D₀ = D ∧ ‖D₀‖ ≤ 1 := by
    let D₀ := D.codRestrict E h.2
    have heq : stageMap E D₀ = D := rfl
    exact ⟨D₀, heq, by rw [← stageMap_norm E D₀, heq]; exact h.1⟩
  refine ⟨l, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro k
    unfold l
    split
    · rename_i kind d j heq
      cases kind
      · by_cases h : 0 < d ∧ d ≤ n
        · have he : entry false d j = ⟨d, stageMap E (f d j), none⟩ := by simp [entry, h]
          rw [he]
          exact ⟨h.1, h.2, stageMap_contracts E (f d j) (hf d j)⟩
        · simpa [entry, h] using hfallback
      · by_cases h : 0 < d ∧ d ≤ 2 * n
        · have hpair := hLU d n h.2 j
          have he : entry true d j =
              ⟨d, stageMap E (L d n h.2 j), some (U d n h.2 j)⟩ := by simp [entry, h]
          rw [he]
          exact ⟨h.1, h.2, stageMap_contracts E _ hpair.1, hpair.2⟩
        · simpa [entry, h] using hfallback
    · exact hfallback
  · intro d D V hg ε hε
    rcases hg with ⟨hd, hdn, hDE, hV⟩
    obtain ⟨D₀, rfl, hD₀⟩ := hD d D hDE
    obtain ⟨j, hDL, hVU⟩ := hLUd d n hdn D₀ V hD₀ hV ε hε
    refine ⟨Encodable.encode (true, d, j), stageMap E (L d n hdn j), U d n hdn j,
      ?_, ?_, hVU⟩
    · rw [hl]
      simp [entry, show 0 < d ∧ d ≤ 2 * n from ⟨hd, hdn⟩]
    · rwa [stageMap_sub_norm]
  · intro d D hd hdn hDE ε hε
    obtain ⟨D₀, rfl, hD₀⟩ := hD d D hDE
    obtain ⟨j, hj⟩ := hfd d D₀ hD₀ ε hε
    refine ⟨Encodable.encode (false, d, j), stageMap E (f d j), ?_, ?_⟩
    · rw [hl]
      simp [entry, show 0 < d ∧ d ≤ n from ⟨hd, hdn⟩]
    · rwa [stageMap_sub_norm]
  · intro k
    unfold l stageListDimension
    split
    · rename_i kind d j heq
      cases kind <;> simp [entry] <;> split <;> rfl
    · rfl

theorem exists_stage_list (E : Submodule ℝ X) [FiniteDimensional ℝ E]
    (n : ℕ) (hn : 0 < n) : ∃ l, StageList (n := n) E l := by
  obtain ⟨l, hl, _⟩ := exists_stage_list_with_dimensions E n hn
  exact ⟨l, hl⟩

end ScalarPlusNuclear.Proofs

end

-- HilbertChartStep
noncomputable section

namespace ScalarPlusNuclear.Proofs

/-- The Hilbert addition at the start of a stage, together with the list born there. -/
structure HilbertChartStep (A : Space ℝ) (n : ℕ) where
  next : Space ℝ
  finite : FiniteDimensional ℝ next.carrier
  I : A.carrier →ₗᵢ[ℝ] next.carrier
  J : Hilb ℝ (2 * n) →L[ℝ] next.carrier
  norm_J : ‖J‖ ≤ 1
  sum : ∀ x h, ‖I x + J h‖ = ‖x‖ + ‖h‖
  spans : LinearMap.range I.toLinearMap ⊔ LinearMap.range J.toLinearMap = ⊤
  entries : ℕ → Entry A.carrier n
  lists : StageList ⊤ entries
  dimensions : ∀ k, (entries k).d = stageListDimension n k

theorem exists_hilbert_chart_step (A : Space ℝ) [FiniteDimensional ℝ A.carrier]
    {n : ℕ} (hn : 0 < n) : Nonempty (HilbertChartStep A n) := by
  obtain ⟨B, I, J, hB, hspan, hsum⟩ := exists_hilbert_sum (E := A.carrier) (2 * n)
  obtain ⟨l, hl, hd⟩ := exists_stage_list_with_dimensions
    (⊤ : Submodule ℝ A.carrier) n hn
  exact ⟨⟨B, hB, I, J.toContinuousLinearMap, J.norm_toContinuousLinearMap_le,
    hsum, hspan, l, hl, hd⟩⟩

/-- Choose the step using only the birth chart and its stage number. -/
def hilbertChartStep (A : Space ℝ) (hA : FiniteDimensional ℝ A.carrier)
    {n : ℕ} (hn : 0 < n) : HilbertChartStep A n :=
  let _ := hA
  Classical.choice (exists_hilbert_chart_step A hn)

end ScalarPlusNuclear.Proofs

end

-- ChartBirths
noncomputable section

namespace ScalarPlusNuclear.Proofs

open FiniteChartHistory

/-- The list and Hilbert map at each earlier stage come from its birth chart. -/
def ChartBirths {t : ℕ} (a : FiniteChartHistory t) : Prop :=
  ∀ n (hn : 0 < n) (ht : hilbertTime n < t),
    let i : Fin (t + 1) := ⟨hilbertTime n, by omega⟩
    let j : Fin (t + 1) := ⟨hilbertTime n + 1, by omega⟩
    (hilbertChartStep (a.model i) (a.finite i) hn).next = a.model j

theorem hilbertChartStep_next_congr {A B : Space ℝ} (h : A = B)
    (hA : FiniteDimensional ℝ A.carrier) (hB : FiniteDimensional ℝ B.carrier)
    {n : ℕ} (hn : 0 < n) :
    (hilbertChartStep A hA hn).next = (hilbertChartStep B hB hn).next := by
  subst B
  rfl

theorem chartBirths_initial (A : Space ℝ) (hA : FiniteDimensional ℝ A.carrier) :
    ChartBirths (initial A hA) := by
  intro n hn ht
  omega

theorem chartBirths_append {t : ℕ} {a : FiniteChartHistory t} (ha : ChartBirths a)
    (B : Space ℝ) (hB : FiniteDimensional ℝ B.carrier)
    (e : (a.model (Fin.last t)).carrier →ₗᵢ[ℝ] B.carrier)
    (hnew : ∀ n (hn : 0 < n), hilbertTime n = t →
      (hilbertChartStep (a.model (Fin.last t)) (a.finite (Fin.last t)) hn).next = B) :
    ChartBirths (a.append B hB e) := by
  intro n hn ht
  dsimp only
  by_cases hold : hilbertTime n < t
  · let i : Fin (t + 1) := ⟨hilbertTime n, by omega⟩
    let j : Fin (t + 1) := ⟨hilbertTime n + 1, by omega⟩
    change (hilbertChartStep ((a.append B hB e).model i.castSucc) _ hn).next =
      (a.append B hB e).model j.castSucc
    exact (hilbertChartStep_next_congr (a.append_model_earlier B hB e i) _ _ hn).trans
      ((ha n hn hold).trans (a.append_model_earlier B hB e j).symm)
  · have heq : hilbertTime n = t := by omega
    have hi : (⟨hilbertTime n, by omega⟩ : Fin (t + 2)) = (Fin.last t).castSucc := Fin.ext heq
    have hj : (⟨hilbertTime n + 1, by omega⟩ : Fin (t + 2)) = Fin.last (t + 1) :=
      Fin.ext (congrArg (· + 1) heq)
    have hm : (a.append B hB e).model ⟨hilbertTime n, by omega⟩ = a.model (Fin.last t) :=
      (congrArg (a.append B hB e).model hi).trans (a.append_model_earlier B hB e _)
    have hp : (a.append B hB e).model ⟨hilbertTime n + 1, by omega⟩ = B :=
      (congrArg (a.append B hB e).model hj).trans (a.append_model_last B hB e)
    exact (hilbertChartStep_next_congr hm _ _ hn).trans ((hnew n hn heq).trans hp.symm)

end ScalarPlusNuclear.Proofs

end

-- FiniteChartPath
noncomputable section

namespace ScalarPlusNuclear.Proofs

namespace FiniteChartHistory

variable {n : ℕ} (a : FiniteChartHistory n)

/-- Extend a finite history by repeating its final chart indefinitely. -/
def paddedModel (j : ℕ) : Space ℝ :=
  a.model ⟨min j n, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem paddedModel_of_le {j : ℕ} (hj : j ≤ n) :
    a.paddedModel j = a.model ⟨j, Nat.lt_succ_of_le hj⟩ :=
  congrArg a.model (Fin.ext (min_eq_left hj))

theorem paddedModel_of_ge {j : ℕ} (hj : n ≤ j) :
    a.paddedModel j = a.model (Fin.last n) :=
  congrArg a.model (Fin.ext (min_eq_right hj))

def paddedAdjacent (j : ℕ) : (a.paddedModel j).carrier →ₗᵢ[ℝ]
    (a.paddedModel (j + 1)).carrier :=
  if hj : j < n then
    chartIsometryCast (a.paddedModel_of_le hj.le).symm
      (a.paddedModel_of_le (Nat.succ_le_of_lt hj)).symm (a.adjacent ⟨j, hj⟩)
  else
    chartIsometryCast (a.paddedModel_of_ge (Nat.le_of_not_gt hj)).symm
      (a.paddedModel_of_ge (by omega)).symm LinearIsometry.id

theorem paddedAdjacent_of_lt {j : ℕ} (hj : j < n) :
    HEq (a.paddedAdjacent j) (a.adjacent ⟨j, hj⟩) := by
  rw [paddedAdjacent, dif_pos hj]
  exact chartIsometryCast_heq _ _ _

def paddedPath {i j : ℕ} (h : i ≤ j) :
    (a.paddedModel i).carrier →ₗᵢ[ℝ] (a.paddedModel j).carrier :=
  sequentialIsometry a.paddedModel a.paddedAdjacent h

@[simp]
theorem paddedPath_self (j : ℕ) :
    a.paddedPath (le_rfl : j ≤ j) = LinearIsometry.id :=
  sequentialIsometry_self _ _ _

theorem paddedPath_succ {i j : ℕ} (h : i ≤ j) :
    a.paddedPath (h.trans (Nat.le_succ j)) = (a.paddedAdjacent j).comp (a.paddedPath h) :=
  sequentialIsometry_succ _ _ h

theorem paddedPath_adjacent_of_lt {j : ℕ} (hj : j < n) :
    HEq (a.paddedPath (Nat.le_succ j)) (a.adjacent ⟨j, hj⟩) := by
  change HEq (sequentialIsometry a.paddedModel a.paddedAdjacent (Nat.le_succ j)) _
  rw [sequentialIsometry_adjacent]
  exact a.paddedAdjacent_of_lt hj

/-- The path between original charts, with both endpoints bounded by the history. -/
def boundedPath {i j : ℕ} (h : i ≤ j) (hj : j ≤ n) :
    (a.model ⟨i, Nat.lt_succ_of_le (h.trans hj)⟩).carrier →ₗᵢ[ℝ]
      (a.model ⟨j, Nat.lt_succ_of_le hj⟩).carrier :=
  Nat.leRecOn (C := fun k => ∀ hk : k ≤ n,
    (a.model ⟨i, Nat.lt_succ_of_le (h.trans hj)⟩).carrier →ₗᵢ[ℝ]
      (a.model ⟨k, Nat.lt_succ_of_le hk⟩).carrier) h
    (fun {k} f hk => (a.adjacent ⟨k, Nat.lt_of_succ_le hk⟩).comp
      (f ((Nat.le_succ k).trans hk))) (fun _ => LinearIsometry.id) hj

@[simp]
theorem boundedPath_self {j : ℕ} (hj : j ≤ n) :
    a.boundedPath (le_rfl : j ≤ j) hj = LinearIsometry.id := by
  rw [boundedPath, Nat.leRecOn_self]

theorem boundedPath_succ {i j : ℕ} (h : i ≤ j) (hj : j < n) :
    a.boundedPath (h.trans (Nat.le_succ j)) (Nat.succ_le_of_lt hj) =
      (a.adjacent ⟨j, hj⟩).comp (a.boundedPath h hj.le) := by
  rw [boundedPath, Nat.leRecOn_succ h]
  rfl

@[simp]
theorem boundedPath_adjacent {j : ℕ} (hj : j < n) :
    a.boundedPath (Nat.le_succ j) (Nat.succ_le_of_lt hj) = a.adjacent ⟨j, hj⟩ := by
  rw [boundedPath_succ a le_rfl hj, boundedPath_self]
  rfl

theorem chartIsometryComp_heq {A B C A' B' C' : Space ℝ}
    (hA : A = A') (hB : B = B') (hC : C = C')
    {g : B.carrier →ₗᵢ[ℝ] C.carrier} {f : A.carrier →ₗᵢ[ℝ] B.carrier}
    {g' : B'.carrier →ₗᵢ[ℝ] C'.carrier} {f' : A'.carrier →ₗᵢ[ℝ] B'.carrier}
    (hg : HEq g g') (hf : HEq f f') : HEq (g.comp f) (g'.comp f') := by
  subst A' B' C'
  cases hg
  cases hf
  rfl

theorem chartIsometryId_heq {A B : Space ℝ} (h : A = B) :
    HEq (LinearIsometry.id : A.carrier →ₗᵢ[ℝ] A.carrier)
      (LinearIsometry.id : B.carrier →ₗᵢ[ℝ] B.carrier) := by
  cases h
  rfl

theorem paddedPath_heq_boundedPath {i j : ℕ} (h : i ≤ j) (hj : j ≤ n) :
    HEq (a.paddedPath h) (a.boundedPath h hj) := by
  induction j, h using Nat.le_induction with
  | base =>
    rw [paddedPath_self, boundedPath_self]
    exact chartIsometryId_heq (a.paddedModel_of_le hj)
  | succ j h ih =>
    have hj' : j < n := Nat.lt_of_succ_le hj
    rw [paddedPath_succ a h, boundedPath_succ a h hj']
    exact chartIsometryComp_heq (a.paddedModel_of_le (h.trans hj'.le)) (a.paddedModel_of_le hj'.le)
      (a.paddedModel_of_le hj) (a.paddedAdjacent_of_lt hj') (ih hj'.le)

theorem boundedPath_append_earlier (B : Space ℝ) (hB : FiniteDimensional ℝ B.carrier)
    (e : (a.model (Fin.last n)).carrier →ₗᵢ[ℝ] B.carrier) {i j : ℕ}
    (h : i ≤ j) (hj : j ≤ n) :
    HEq ((a.append B hB e).boundedPath h (hj.trans (Nat.le_succ n))) (a.boundedPath h hj) := by
  induction j, h using Nat.le_induction with
  | base =>
    rw [boundedPath_self, boundedPath_self]
    exact chartIsometryId_heq (a.append_model_earlier B hB e ⟨i, Nat.lt_succ_of_le hj⟩)
  | succ j h ih =>
    have hj' : j < n := Nat.lt_of_succ_le hj
    rw [boundedPath_succ _ h (hj'.trans (Nat.lt_succ_self n)), boundedPath_succ a h hj']
    exact chartIsometryComp_heq
      (a.append_model_earlier B hB e ⟨i, Nat.lt_succ_of_le (h.trans hj'.le)⟩)
      (a.append_model_earlier B hB e ⟨j, Nat.lt_succ_of_le hj'.le⟩)
      (a.append_model_earlier B hB e ⟨j + 1, Nat.lt_succ_of_le hj⟩)
      (a.append_adjacent_earlier B hB e ⟨j, hj'⟩) (ih hj'.le)

theorem boundedPath_append_last (B : Space ℝ) (hB : FiniteDimensional ℝ B.carrier)
    (e : (a.model (Fin.last n)).carrier →ₗᵢ[ℝ] B.carrier) {i : ℕ} (hi : i ≤ n) :
    HEq ((a.append B hB e).boundedPath (hi.trans (Nat.le_succ n)) le_rfl)
      (e.comp (a.boundedPath hi le_rfl)) := by
  rw [boundedPath_succ _ hi (Nat.lt_succ_self n)]
  exact chartIsometryComp_heq (a.append_model_earlier B hB e ⟨i, Nat.lt_succ_of_le hi⟩)
    (a.append_model_earlier B hB e (Fin.last n)) (a.append_model_last B hB e)
    (a.append_adjacent_last B hB e) (a.boundedPath_append_earlier B hB e hi le_rfl)

end FiniteChartHistory

end ScalarPlusNuclear.Proofs

end

-- LocalQuotientStep
noncomputable section

namespace ScalarPlusNuclear.Proofs

theorem exists_construction_scale (r : ACRun) :
    ∃ η : ℝ, 0 < η ∧ (1 + r.M) * (2 * η / r.κ) ≤ 1 / 2 ∧ 2 * η / r.κ ≤ 1 := by
  let η := r.κ / (4 * (1 + r.M))
  have hM : 0 < 1 + r.M := by linarith [r.M_ge]
  have hη : 0 < η := div_pos r.κ_pos (mul_pos (by norm_num) hM)
  have hbound : (1 + r.M) * (2 * η / r.κ) = 1 / 2 := by
    dsimp [η]
    field_simp [r.κ_pos.ne', hM.ne']
    norm_num
  refine ⟨η, hη, hbound.le, ?_⟩
  have hM' : 0 ≤ r.M := by linarith [r.M_ge]
  have hp : 0 ≤ 2 * η / r.κ := div_nonneg (by positivity) r.κ_pos.le
  nlinarith [mul_nonneg hM' hp]

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A listed contraction or graph yields a map of norm at most two. -/
theorem entryMap_operator_norm_le_two {n : ℕ} (e : Entry E n)
    (he : e.allowed ⊤) (A : E →ₗᵢ[ℝ] P)
    (B : Hilb ℝ (2 * n) →L[ℝ] P) (hB : ‖B‖ ≤ 1) :
    ‖(entryMap A e).operator B‖ ≤ 2 := by
  obtain ⟨d, D, U⟩ := e
  cases U with
  | none =>
    change 0 < d ∧ d ≤ n ∧ IsContractionInto ⊤ D at he
    change ‖A.toContinuousLinearMap.comp D‖ ≤ 2
    rw [A.norm_toContinuousLinearMap_comp]
    exact he.2.2.1.trans (by norm_num)
  | some U =>
    change GraphPair (n := n) ⊤ D U at he
    obtain ⟨_, _, hD, hU⟩ := he
    have hU' : ‖U‖ ≤ 1 := U.opNorm_le_bound (by norm_num) (fun x => by rw [hU, one_mul])
    have hBU : ‖B.comp U‖ ≤ 1 := by
      calc
        _ ≤ ‖B‖ * ‖U‖ := B.opNorm_comp_le U
        _ ≤ 1 * 1 := mul_le_mul hB hU' (norm_nonneg U) zero_le_one
        _ = 1 := one_mul 1
    change ‖A.toContinuousLinearMap.comp D + B.comp U‖ ≤ 2
    calc
      _ ≤ ‖A.toContinuousLinearMap.comp D‖ + ‖B.comp U‖ := norm_add_le _ _
      _ ≤ 1 + 1 := add_le_add (A.norm_toContinuousLinearMap_comp.trans_le hD.1) hBU
      _ = 2 := by norm_num

/-- Realize the next space when the entry's maps have been transported into the current chart. -/
theorem exists_local_quotient_step [FiniteDimensional ℝ P] {n : ℕ} (e : Entry E n)
    (he : e.allowed ⊤) (A : E →ₗᵢ[ℝ] P)
    (B : Hilb ℝ (2 * n) →L[ℝ] P) (hB : ‖B‖ ≤ 1)
    (b : ACBlock e.d) {κ η : ℝ}
    (hκ : 0 < κ) (hη : 0 ≤ η) (hsmall : 2 * η / κ ≤ 1) (hb : b.admissible κ) :
    ∃ (Q : Space ℝ) (I : P →ₗᵢ[ℝ] Q.carrier), FiniteDimensional ℝ Q.carrier ∧
      QuotientStep η b
        ((entryMap (I.comp A) e).operator (I.toContinuousLinearMap.comp B))
        (LinearMap.range I.toLinearMap) ⊤ := by
  obtain ⟨Q, I, hQ, hs⟩ := exists_quotient_step b ((entryMap A e).operator B)
    (entryMap_operator_norm_le_two e he A B hB) hκ hη hsmall hb
  have hcomp :
      (entryMap (I.comp A) e).operator (I.toContinuousLinearMap.comp B) =
        I.toContinuousLinearMap.comp ((entryMap A e).operator B) :=
    entryMap_operator I (entryMap A e) B
  exact ⟨Q, I, hQ, hcomp.symm ▸ hs⟩

end ScalarPlusNuclear.Proofs

end

-- QuotientChartStep
noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}

/-- The local quotient chart and the inclusion of its predecessor. -/
structure QuotientChartStep (e : Entry E n) (A : E →ₗᵢ[ℝ] P)
    (B : Hilb ℝ (2 * n) →L[ℝ] P) (η : ℝ) (b : ACBlock e.d) where
  next : Space ℝ
  finite : FiniteDimensional ℝ next.carrier
  I : P →ₗᵢ[ℝ] next.carrier
  quotient : QuotientStep η b
    ((entryMap (I.comp A) e).operator (I.toContinuousLinearMap.comp B))
    (LinearMap.range I.toLinearMap) ⊤

/-- Choose the next chart using its local data and the block prescribed by the run. -/
def quotientChartStep [FiniteDimensional ℝ P] (e : Entry E n)
    (he : e.allowed ⊤) (A : E →ₗᵢ[ℝ] P) (B : Hilb ℝ (2 * n) →L[ℝ] P)
    (hB : ‖B‖ ≤ 1) (b : ACBlock e.d) {κ η : ℝ}
    (hκ : 0 < κ) (hη : 0 ≤ η) (hsmall : 2 * η / κ ≤ 1) (hb : b.admissible κ) :
    QuotientChartStep e A B η b :=
  Classical.choice (by
    obtain ⟨Q, I, hQ, hstep⟩ := exists_local_quotient_step e he A B hB b hκ hη hsmall hb
    exact ⟨⟨Q, hQ, I, hstep⟩⟩)

end ScalarPlusNuclear.Proofs

end

-- ChartRecursion
noncomputable section

namespace ScalarPlusNuclear.Proofs

open FiniteChartHistory

inductive ChartSlotAt (t : ℕ) where
  | hilbert (n : ℕ) (hn : 0 < n) (ht : hilbertTime n = t)
  | quotient (n i k : ℕ) (hs : Scheduled n i k) (ht : quotientTime n i k = t)

def chartSlotAt (t : ℕ) : ChartSlotAt t := Classical.choice (by
  rcases chartSlot_location t with ⟨n, hn, ht⟩ | ⟨n, i, k, hs, ht⟩
  · exact ⟨.hilbert n hn ht⟩
  · exact ⟨.quotient n i k hs ht⟩)

theorem chartSlotAt_hilbert (n : ℕ) (hn : 0 < n) :
    chartSlotAt (hilbertTime n) = .hilbert n hn rfl := by
  generalize chartSlotAt (hilbertTime n) = s
  cases s with
  | hilbert m hm heq =>
    obtain rfl := hilbertTime_inj_of_pos hm hn heq
    rfl
  | quotient m i k hs heq =>
    exact (hilbertTime_ne_quotientTime hn hs heq.symm).elim

theorem chartSlotAt_quotient {n i k : ℕ} (hs : Scheduled n i k) :
    chartSlotAt (quotientTime n i k) = .quotient n i k hs rfl := by
  generalize chartSlotAt (quotientTime n i k) = s
  cases s with
  | hilbert m hm heq =>
    exact (hilbertTime_ne_quotientTime hm hs heq).elim
  | quotient m p q hq heq =>
    obtain ⟨rfl, rfl, rfl⟩ := quotientTime_inj_of_scheduled hq hs heq
    rfl

def chartMapCast {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A B : Space ℝ} (h : A = B) (J : V →L[ℝ] A.carrier) : V →L[ℝ] B.carrier := by
  cases h
  exact J

@[simp] theorem chartMapCast_norm {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A B : Space ℝ} (h : A = B) (J : V →L[ℝ] A.carrier) : ‖chartMapCast h J‖ = ‖J‖ := by
  cases h
  rfl

/-- Data fixed before forming the normed quotients of one branch. -/
structure BranchChartParameters (r : ACRun) (α : Branch) where
  η : ℝ
  η_pos : 0 < η
  small : (1 + r.M) * (2 * η / r.κ) ≤ 1 / 2
  small_quotient : 2 * η / r.κ ≤ 1
  dimensions : ∀ n i k, Scheduled n i k →
    r.dim (treeQuotientIndex α n i k) = stageListDimension i k

def chartZero : Space ℝ := { carrier := Hilb ℝ 0 }

theorem chartZero_eq_zero (x : chartZero.carrier) : x = 0 := by
  apply (WithLp.equiv 2 (Fin 0 → ℝ)).injective
  funext i
  exact Fin.elim0 i

theorem chartZero_finite : FiniteDimensional ℝ chartZero.carrier := by
  change FiniteDimensional ℝ (Hilb ℝ 0)
  infer_instance

structure ChartAppend {t : ℕ} (a : FiniteChartHistory t) where
  next : Space ℝ
  finite : FiniteDimensional ℝ next.carrier
  I : (a.model (Fin.last t)).carrier →ₗᵢ[ℝ] next.carrier

def ChartAppend.history {t : ℕ} {a : FiniteChartHistory t} (s : ChartAppend a) :
    FiniteChartHistory (t + 1) := a.append s.next s.finite s.I

section Quotient

variable {n i k : ℕ} (hs : Scheduled n i k)
  (a : FiniteChartHistory (quotientTime n i k))

def quotientOrigin : Fin (quotientTime n i k + 1) :=
  ⟨hilbertTime i, (hilbertTime_lt_quotientTime_origin hs).trans_le (Nat.le_succ _)⟩

def quotientBirth : Fin (quotientTime n i k + 1) :=
  ⟨hilbertTime i + 1, Nat.succ_lt_succ (hilbertTime_lt_quotientTime_origin hs)⟩

def quotientOriginStep : HilbertChartStep (a.model (quotientOrigin hs)) i :=
  hilbertChartStep (a.model (quotientOrigin hs)) (a.finite (quotientOrigin hs)) hs.1

def quotientOriginMap :=
  a.boundedPath (hilbertTime_lt_quotientTime_origin hs).le le_rfl

def quotientBirthMap (ha : ChartBirths a) :
    Hilb ℝ (2 * i) →L[ℝ] (a.model (Fin.last (quotientTime n i k))).carrier :=
  let birthPath := a.boundedPath (hilbertTime_lt_quotientTime_origin hs) le_rfl
  let hbirth : (quotientOriginStep hs a).next = a.model (quotientBirth hs) :=
    ha i hs.1 (hilbertTime_lt_quotientTime_origin hs)
  birthPath.toContinuousLinearMap.comp (chartMapCast hbirth (quotientOriginStep hs a).J)

def quotientEntry := (quotientOriginStep hs a).entries k

theorem quotientBirthMap_norm (ha : ChartBirths a) : ‖quotientBirthMap hs a ha‖ ≤ 1 := by
  let I := a.boundedPath (hilbertTime_lt_quotientTime_origin hs) le_rfl
  let hb : (quotientOriginStep hs a).next = a.model (quotientBirth hs) :=
    ha i hs.1 (hilbertTime_lt_quotientTime_origin hs)
  exact I.norm_toContinuousLinearMap_comp.trans_le
    ((chartMapCast_norm hb _).trans_le (quotientOriginStep hs a).norm_J)

theorem quotientDimension {r : ACRun} {α : Branch} (p : BranchChartParameters r α) :
    r.dim (treeQuotientIndex α n i k) = (quotientEntry hs a).d :=
  (p.dimensions n i k hs).trans ((quotientOriginStep hs a).dimensions k).symm

def quotientChosenBlock {r : ACRun} {α : Branch} (p : BranchChartParameters r α) :
    ACBlock (quotientEntry hs a).d :=
  cast (congrArg ACBlock (quotientDimension hs a p)) (r.block (treeQuotientIndex α n i k))

private theorem castBlockAdmissible {d e : ℕ} (h : d = e) (b : ACBlock d)
    {κ : ℝ} (hb : b.admissible κ) : (cast (congrArg ACBlock h) b).admissible κ := by
  subst e
  exact hb

def quotientAt {r : ACRun} {α : Branch} (p : BranchChartParameters r α) (ha : ChartBirths a) :
    QuotientChartStep (quotientEntry hs a) (quotientOriginMap hs a)
      (quotientBirthMap hs a ha) p.η (quotientChosenBlock hs a p) :=
  let _ : FiniteDimensional ℝ (a.model ⟨quotientTime n i k, Nat.lt_succ_self _⟩).carrier :=
    a.finite _
  quotientChartStep (quotientEntry hs a) ((quotientOriginStep hs a).lists.1 k)
    (quotientOriginMap hs a) (quotientBirthMap hs a ha) (quotientBirthMap_norm hs a ha)
    (quotientChosenBlock hs a p) r.κ_pos p.η_pos.le p.small_quotient
    (castBlockAdmissible (quotientDimension hs a p) _ (r.valid.1 (treeQuotientIndex α n i k)))

end Quotient

def appendAt {r : ACRun} {α : Branch} (p : BranchChartParameters r α)
    {t : ℕ} (a : FiniteChartHistory t) (ha : ChartBirths a) (s : ChartSlotAt t) :
    {b : ChartAppend a // ChartBirths b.history} := by
  cases s with
  | hilbert n hn ht =>
    let b := hilbertChartStep (a.model (Fin.last t)) (a.finite (Fin.last t)) hn
    refine ⟨⟨b.next, b.finite, b.I⟩, chartBirths_append ha _ _ _ ?_⟩
    intro m hm heq
    obtain rfl := hilbertTime_inj_of_pos hm hn (heq.trans ht.symm)
    rfl
  | quotient n i k hs ht =>
    subst t
    let b := quotientAt hs a p ha
    refine ⟨⟨b.next, b.finite, b.I⟩, chartBirths_append ha _ _ _ ?_⟩
    intro m hm heq
    exact (hilbertTime_ne_quotientTime hm hs heq).elim

/-- The finite construction at a time, with the earlier Hilbert births retained. -/
def branchChartHistory {r : ACRun} {α : Branch} (p : BranchChartParameters r α) :
    ∀ t : ℕ, {a : FiniteChartHistory t // ChartBirths a}
  | 0 => ⟨initial chartZero chartZero_finite, chartBirths_initial chartZero _⟩
  | t + 1 =>
    let previous := branchChartHistory p t
    let step := appendAt p previous.1 previous.2 (chartSlotAt t)
    ⟨step.1.history, step.2⟩

end ScalarPlusNuclear.Proofs

end

-- ChartTransport
noncomputable section

namespace ScalarPlusNuclear.Proofs

theorem acBlock_cast_heq {d d' : ℕ} (h : d = d') (b : ACBlock d) :
    HEq (cast (congrArg ACBlock h) b) b := by
  cases h
  rfl

theorem chartMap_cast_heq {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A B : Space ℝ} (h : A = B) (J : V →L[ℝ] A.carrier) :
    HEq (h ▸ J : V →L[ℝ] B.carrier) J := by
  cases h
  rfl

theorem chartIsometry_comp_continuous_heq {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {A B A' B' : Space ℝ}
    (hA : A = A') (hB : B = B')
    {I : A.carrier →ₗᵢ[ℝ] B.carrier} {I' : A'.carrier →ₗᵢ[ℝ] B'.carrier}
    {J : V →L[ℝ] A.carrier} {J' : V →L[ℝ] A'.carrier}
    (hI : HEq I I') (hJ : HEq J J') :
    HEq (I.toContinuousLinearMap.comp J) (I'.toContinuousLinearMap.comp J') := by
  subst A' B'
  cases hI
  cases hJ
  rfl

theorem chartStageList_transport {A A' : Space ℝ} {n : ℕ} (hA : A = A')
    {entries : ℕ → Entry A.carrier n} {entries' : ℕ → Entry A'.carrier n}
    (he : ∀ k, HEq (entries k) (entries' k)) (hl : StageList ⊤ entries) :
    StageList ⊤ entries' := by
  subst A'
  have h : entries = entries' := funext (fun k => eq_of_heq (he k))
  exact h ▸ hl

theorem chartHilbertSum_transport {A B A' B' : Space ℝ} {d : ℕ}
    (hA : A = A') (hB : B = B')
    {I : A.carrier →ₗᵢ[ℝ] B.carrier} {I' : A'.carrier →ₗᵢ[ℝ] B'.carrier}
    {J : Hilb ℝ d →L[ℝ] B.carrier} {J' : Hilb ℝ d →L[ℝ] B'.carrier}
    (hI : HEq I I') (hJ : HEq J J')
    (hsum : ∀ x y, ‖I x + J y‖ = ‖x‖ + ‖y‖)
    (hspan : LinearMap.range I.toLinearMap ⊔ LinearMap.range J.toLinearMap = ⊤) :
    (∀ x y, ‖I' x + J' y‖ = ‖x‖ + ‖y‖) ∧
      LinearMap.range I'.toLinearMap ⊔ LinearMap.range J'.toLinearMap = ⊤ := by
  subst A' B'
  cases hI
  cases hJ
  exact ⟨hsum, hspan⟩

theorem chartQuotientStep_transport_maps {E P Q E' P' Q' : Space ℝ} {n : ℕ} {η : ℝ}
    (hE : E = E') (hP : P = P') (hQ : Q = Q')
    {e : Entry E.carrier n} {e' : Entry E'.carrier n}
    {b : ACBlock e.d} {b' : ACBlock e'.d}
    {A : E.carrier →ₗᵢ[ℝ] Q.carrier} {A' : E'.carrier →ₗᵢ[ℝ] Q'.carrier}
    {I : P.carrier →ₗᵢ[ℝ] Q.carrier} {I' : P'.carrier →ₗᵢ[ℝ] Q'.carrier}
    {J : Hilb ℝ (2 * n) →L[ℝ] Q.carrier} {J' : Hilb ℝ (2 * n) →L[ℝ] Q'.carrier}
    (hA : HEq A A') (hI : HEq I I') (hJ : HEq J J') (he : HEq e e') (hb : HEq b b')
    (hs : QuotientStep η b ((entryMap A e).operator J)
      (LinearMap.range I.toLinearMap) ⊤) :
    QuotientStep η b' ((entryMap A' e').operator J')
      (LinearMap.range I'.toLinearMap) ⊤ := by
  subst E' P' Q'
  cases hA
  cases hI
  cases hJ
  cases he
  cases hb
  exact hs

theorem chartQuotientStep_transport {E P Q E' P' Q' : Space ℝ} {n : ℕ} {η : ℝ}
    (hE : E = E') (hP : P = P') (hQ : Q = Q')
    {e : Entry E.carrier n} {e' : Entry E'.carrier n}
    {b : ACBlock e.d} {b' : ACBlock e'.d}
    {A : E.carrier →ₗᵢ[ℝ] P.carrier} {A' : E'.carrier →ₗᵢ[ℝ] P'.carrier}
    {I : P.carrier →ₗᵢ[ℝ] Q.carrier} {I' : P'.carrier →ₗᵢ[ℝ] Q'.carrier}
    {J : Hilb ℝ (2 * n) →L[ℝ] P.carrier} {J' : Hilb ℝ (2 * n) →L[ℝ] P'.carrier}
    (hA : HEq A A') (hI : HEq I I') (hJ : HEq J J') (he : HEq e e') (hb : HEq b b')
    (hs : QuotientStep η b
      ((entryMap (I.comp A) e).operator (I.toContinuousLinearMap.comp J))
      (LinearMap.range I.toLinearMap) ⊤) :
    QuotientStep η b'
      ((entryMap (I'.comp A') e').operator (I'.toContinuousLinearMap.comp J'))
      (LinearMap.range I'.toLinearMap) ⊤ := by
  have hIA : HEq (I.comp A) (I'.comp A') := by
    subst E' P' Q'
    cases hA
    cases hI
    rfl
  exact chartQuotientStep_transport_maps hE hP hQ hIA hI
    (chartIsometry_comp_continuous_heq hP hQ hI hJ) he hb hs

end ScalarPlusNuclear.Proofs

end

-- GlobalChartHistory
noncomputable section

namespace ScalarPlusNuclear.Proofs

/-- A sequence of finite chart histories, each formed by extending the preceding one. -/
structure ChartSequence where
  history : ∀ t, FiniteChartHistory t
  next : ℕ → Space ℝ
  nextFinite : ∀ t, FiniteDimensional ℝ (next t).carrier
  inclusion : ∀ t, ((history t).model (Fin.last t)).carrier →ₗᵢ[ℝ] (next t).carrier
  extend_eq : ∀ t, history (t + 1) = (history t).append (next t) (nextFinite t) (inclusion t)

namespace ChartSequence

open FiniteChartHistory

variable (s : ChartSequence)

def model (j : ℕ) : Space ℝ := (s.history j).model (Fin.last j)

theorem finite (j : ℕ) : FiniteDimensional ℝ (s.model j).carrier :=
  (s.history j).finite (Fin.last j)

theorem model_succ_eq_next (j : ℕ) : s.model (j + 1) = s.next j := by
  unfold model
  rw [s.extend_eq j]
  exact (s.history j).append_model_last _ _ _

private theorem history_model_succ {j t : ℕ} (h : j ≤ t) :
    (s.history (t + 1)).model ⟨j, Nat.lt_succ_of_le (h.trans (Nat.le_succ t))⟩ =
      (s.history t).model ⟨j, Nat.lt_succ_of_le h⟩ := by
  rw [s.extend_eq t]
  exact (s.history t).append_model_earlier _ _ _ ⟨j, Nat.lt_succ_of_le h⟩

theorem history_model_eq {j t : ℕ} (h : j ≤ t) :
    (s.history t).model ⟨j, Nat.lt_succ_of_le h⟩ = s.model j := by
  induction t, h using Nat.le_induction with
  | base => rfl
  | succ t h ih => exact (s.history_model_succ h).trans ih

def adj (j : ℕ) : (s.model j).carrier →ₗᵢ[ℝ] (s.model (j + 1)).carrier :=
  chartIsometryCast rfl (s.model_succ_eq_next j).symm (s.inclusion j)

theorem adj_heq_inclusion (j : ℕ) : HEq (s.adj j) (s.inclusion j) :=
  chartIsometryCast_heq _ _ _

private theorem history_adjacent_last (j : ℕ) :
    HEq ((s.history (j + 1)).adjacent (Fin.last j)) (s.inclusion j) := by
  rw [s.extend_eq j]
  exact (s.history j).append_adjacent_last _ _ _

private theorem history_adjacent_succ {j t : ℕ} (h : j < t) :
    HEq ((s.history (t + 1)).adjacent ⟨j, h.trans (Nat.lt_succ_self t)⟩)
      ((s.history t).adjacent ⟨j, h⟩) := by
  rw [s.extend_eq t]
  exact (s.history t).append_adjacent_earlier _ _ _ ⟨j, h⟩

theorem history_adjacent_heq {j t : ℕ} (h : j < t) :
    HEq ((s.history t).adjacent ⟨j, h⟩) (s.adj j) := by
  change j + 1 ≤ t at h
  induction t, h using Nat.le_induction with
  | base => exact (s.history_adjacent_last j).trans (s.adj_heq_inclusion j).symm
  | succ t h ih => exact (s.history_adjacent_succ (Nat.lt_of_succ_le h)).trans ih

def path {i j : ℕ} (h : i ≤ j) : (s.model i).carrier →ₗᵢ[ℝ] (s.model j).carrier :=
  sequentialIsometry s.model s.adj h

instance path_directed :
    DirectedSystem (fun i => (s.model i).carrier) (fun i j h => s.path (i := i) (j := j) h) :=
  sequentialIsometry_directed s.model s.adj

@[simp] theorem path_self (j : ℕ) : s.path (le_rfl : j ≤ j) = LinearIsometry.id :=
  sequentialIsometry_self _ _ _

theorem path_succ {i j : ℕ} (h : i ≤ j) :
    s.path (h.trans (Nat.le_succ j)) = (s.adj j).comp (s.path h) :=
  sequentialIsometry_succ _ _ h

@[simp] theorem path_adjacent (j : ℕ) : s.path (Nat.le_succ j) = s.adj j :=
  sequentialIsometry_adjacent _ _ j

theorem history_path_heq {i j t : ℕ} (h : i ≤ j) (hj : j ≤ t) :
    HEq ((s.history t).boundedPath h hj) (s.path h) := by
  induction j, h using Nat.le_induction with
  | base =>
    rw [boundedPath_self, path_self]
    exact chartIsometryId_heq (s.history_model_eq hj)
  | succ j h ih =>
    have hj' : j < t := Nat.lt_of_succ_le hj
    rw [boundedPath_succ _ h hj', s.path_succ h]
    exact chartIsometryComp_heq (s.history_model_eq (h.trans hj'.le))
      (s.history_model_eq hj'.le) (s.history_model_eq hj)
      (s.history_adjacent_heq hj') (ih hj'.le)

end ChartSequence

end ScalarPlusNuclear.Proofs

end

-- BranchCharts
noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {r : ACRun} {α : Branch} (p : BranchChartParameters r α)

def branchAppend (t : ℕ) : ChartAppend (branchChartHistory p t).1 :=
  (appendAt p (branchChartHistory p t).1 (branchChartHistory p t).2 (chartSlotAt t)).1

def branchChartSequence : ChartSequence where
  history t := (branchChartHistory p t).1
  next t := (branchAppend p t).next
  nextFinite t := (branchAppend p t).finite
  inclusion t := (branchAppend p t).I
  extend_eq _ := rfl

private abbrev seq := branchChartSequence p

def branchHilbertStep {n : ℕ} (hn : 0 < n) : HilbertChartStep ((seq p).model (hilbertTime n)) n :=
  hilbertChartStep ((seq p).model (hilbertTime n)) ((seq p).finite (hilbertTime n)) hn

private theorem branchAppend_hilbert {n : ℕ} (hn : 0 < n) :
    branchAppend p (hilbertTime n) = ⟨(branchHilbertStep p hn).next,
      (branchHilbertStep p hn).finite, (branchHilbertStep p hn).I⟩ := by
  unfold branchAppend
  rw [chartSlotAt_hilbert n hn]
  rfl

private theorem branchHilbert_next {n : ℕ} (hn : 0 < n) :
    (branchHilbertStep p hn).next = (seq p).model (hilbertTime n + 1) :=
  (((seq p).model_succ_eq_next (hilbertTime n)).trans
    (congrArg ChartAppend.next (branchAppend_hilbert p hn))).symm

private theorem branchHilbert_first {n : ℕ} (hn : 0 < n) :
    (branchHilbertStep p hn).next = (seq p).model (quotientTime n 1 0) :=
  (branchHilbert_next p hn).trans (congrArg (seq p).model (quotientTime_first n).symm)

def branchEntries (n : ℕ) : ℕ → Entry ((seq p).model (hilbertTime n)).carrier n :=
  if h : 0 < n then (branchHilbertStep p h).entries else fun _ => ⟨1, 0, none⟩

def branchJ (n : ℕ) : Hilb ℝ (2 * n) →L[ℝ] ((seq p).model (quotientTime n 1 0)).carrier :=
  if h : 0 < n then chartMapCast (branchHilbert_first p h) (branchHilbertStep p h).J else 0

theorem chartMapCast_heq {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A B : Space ℝ} (h : A = B) (J : V →L[ℝ] A.carrier) : HEq (chartMapCast h J) J := by
  cases h
  rfl

private theorem branchJ_heq {n : ℕ} (hn : 0 < n) :
    HEq ((branchHilbertStep p hn).J) (branchJ p n) := by
  rw [branchJ, dif_pos hn]
  exact (chartMapCast_heq _ _).symm

theorem chartSequencePath_congr (s : ChartSequence) {i j k l : ℕ}
    (hsource : i = k) (htarget : j = l) (h : i ≤ j) (h' : k ≤ l) :
    HEq (s.path h) (s.path h') := by
  subst k l
  rfl

private theorem branchHilbert_path {n : ℕ} (hn : 0 < n) :
    HEq (branchHilbertStep p hn).I ((seq p).path (hilbertTime_le_first n)) := by
  have h : HEq ((seq p).inclusion (hilbertTime n)) (branchHilbertStep p hn).I := by
    change HEq (branchAppend p (hilbertTime n)).I _
    rw [branchAppend_hilbert p hn]
    rfl
  have h' := chartSequencePath_congr (seq p) rfl (quotientTime_first n).symm
    (Nat.le_succ (hilbertTime n)) (hilbertTime_le_first n)
  rw [(seq p).path_adjacent] at h'
  exact (h.symm.trans ((seq p).adj_heq_inclusion _).symm).trans h'

private theorem branchHilbertGeometry {n : ℕ} (hn : 0 < n) :
    (∀ x y, ‖(seq p).path (hilbertTime_le_first n) x + branchJ p n y‖ = ‖x‖ + ‖y‖) ∧
      LinearMap.range ((seq p).path (hilbertTime_le_first n)).toLinearMap ⊔
        LinearMap.range (branchJ p n).toLinearMap = ⊤ :=
  chartHilbertSum_transport rfl (branchHilbert_first p hn) (branchHilbert_path p hn)
    (branchJ_heq p hn) (branchHilbertStep p hn).sum (branchHilbertStep p hn).spans

private theorem branchEntries_list {n : ℕ} (hn : 0 < n) : StageList ⊤ (branchEntries p n) := by
  rw [branchEntries, dif_pos hn]
  exact (branchHilbertStep p hn).lists

private theorem branchEntry_dim {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (branchEntries p n k).d = stageListDimension n k := by
  rw [branchEntries, dif_pos hn]
  exact (branchHilbertStep p hn).dimensions k

private theorem hilbertStep_entry_heq {A B : Space ℝ} (h : A = B)
    (hA : FiniteDimensional ℝ A.carrier) (hB : FiniteDimensional ℝ B.carrier)
    {n : ℕ} (hn : 0 < n) (k : ℕ) :
    HEq ((hilbertChartStep A hA hn).entries k) ((hilbertChartStep B hB hn).entries k) := by
  subst B
  rfl

private theorem hilbertStep_J_heq {A B : Space ℝ} (h : A = B)
    (hA : FiniteDimensional ℝ A.carrier) (hB : FiniteDimensional ℝ B.carrier)
    {n : ℕ} (hn : 0 < n) :
    HEq (hilbertChartStep A hA hn).J (hilbertChartStep B hB hn).J := by
  subst B
  rfl

private abbrev quotientHistory (n i k : ℕ) := (branchChartHistory p (quotientTime n i k)).1

private abbrev branchQuotient {n i k : ℕ} (hs : Scheduled n i k) :=
  quotientAt hs (quotientHistory p n i k) p (branchChartHistory p (quotientTime n i k)).2

private theorem branchAppend_quotient {n i k : ℕ} (hs : Scheduled n i k) :
    branchAppend p (quotientTime n i k) = ⟨(branchQuotient p hs).next,
      (branchQuotient p hs).finite, (branchQuotient p hs).I⟩ := by
  unfold branchAppend
  rw [chartSlotAt_quotient hs]
  rfl

private theorem branchQuotient_path {n i k : ℕ} (hs : Scheduled n i k) :
    HEq (branchQuotient p hs).I ((seq p).path (quotientTime_le_nextChart hs)) := by
  have h : HEq ((seq p).inclusion (quotientTime n i k)) (branchQuotient p hs).I := by
    change HEq (branchAppend p (quotientTime n i k)).I _
    rw [branchAppend_quotient p hs]
  have h' := chartSequencePath_congr (seq p) rfl (nextChart_eq_quotientTime_succ hs).symm
    (Nat.le_succ (quotientTime n i k)) (quotientTime_le_nextChart hs)
  rw [(seq p).path_adjacent] at h'
  exact (h.symm.trans ((seq p).adj_heq_inclusion _).symm).trans h'

private theorem branchQuotient_next {n i k : ℕ} (hs : Scheduled n i k) :
    (branchQuotient p hs).next = (seq p).model (nextChart hilbertTime quotientTime n i k) :=
  (congrArg ChartAppend.next (branchAppend_quotient p hs)).symm.trans
    (((seq p).model_succ_eq_next (quotientTime n i k)).symm.trans
      (congrArg (seq p).model (nextChart_eq_quotientTime_succ hs).symm))

private theorem branchQuotient_entry {n i k : ℕ} (hs : Scheduled n i k) :
    HEq (quotientEntry hs (quotientHistory p n i k)) (branchEntries p i k) := by
  rw [branchEntries, dif_pos hs.1]
  exact hilbertStep_entry_heq ((seq p).history_model_eq (hilbertTime_lt_quotientTime_origin hs).le)
    _ _ hs.1 k

private theorem branchQuotient_J {n i k : ℕ} (hs : Scheduled n i k) :
    HEq (quotientBirthMap hs (quotientHistory p n i k) (branchChartHistory p (quotientTime n i k)).2)
      (((seq p).path (firstTime_le_quotientTime hs)).toContinuousLinearMap.comp (branchJ p i)) := by
  let h₁ := hilbertTime_lt_quotientTime_origin hs
  have hA := (seq p).history_model_eq h₁
  have hB := congrArg (seq p).model (quotientTime_first i).symm
  have hpath := ((seq p).history_path_heq h₁ le_rfl).trans
    (chartSequencePath_congr (seq p) (quotientTime_first i).symm rfl h₁
      (firstTime_le_quotientTime hs))
  unfold quotientBirthMap
  dsimp only
  exact chartIsometry_comp_continuous_heq (hA.trans hB) rfl hpath
    ((chartMapCast_heq _ _).trans
      ((hilbertStep_J_heq ((seq p).history_model_eq h₁.le) _ _ hs.1).trans
        (branchJ_heq p hs.1)))

private theorem chartPath_comp_next (s : ChartSequence) {i t u : ℕ} (hnext : u = t + 1)
    (hcur : t ≤ u) (hprev : i ≤ t) (hend : i ≤ u) :
    (s.path hcur).comp (s.path hprev) = s.path hend := by
  subst u
  rw [s.path_adjacent]
  exact (s.path_succ hprev).symm

private theorem chartPath_comp_next_map (s : ChartSequence) {i t u : ℕ} (hnext : u = t + 1)
    (hcur : t ≤ u) (hprev : i ≤ t) (hend : i ≤ u) {d : ℕ}
    (J : Hilb ℝ d →L[ℝ] (s.model i).carrier) :
    (s.path hcur).toContinuousLinearMap.comp ((s.path hprev).toContinuousLinearMap.comp J) =
      (s.path hend).toContinuousLinearMap.comp J := by
  ext x
  exact DFunLike.congr_fun (chartPath_comp_next s hnext hcur hprev hend) (J x)

private theorem branchAgreement {n i k : ℕ} (hs : Scheduled n i k) :
    r.dim (treeQuotientIndex α n i k) = (branchEntries p i k).d :=
  (p.dimensions n i k hs).trans (branchEntry_dim p hs.1 k).symm

private theorem branchQuotientGeometry {n i k : ℕ} (hs : Scheduled n i k) :
    QuotientStep p.η (cast (congrArg ACBlock (branchAgreement p hs)) (r.block (treeQuotientIndex α n i k)))
      ((entryMap ((seq p).path (originTime_le_nextChart hs)) (branchEntries p i k)).operator
        (((seq p).path (firstTime_le_nextChart hs)).toContinuousLinearMap.comp (branchJ p i)))
      (LinearMap.range ((seq p).path (quotientTime_le_nextChart hs)).toLinearMap) ⊤ := by
  have hE := (seq p).history_model_eq (hilbertTime_lt_quotientTime_origin hs).le
  have hA := (seq p).history_path_heq (hilbertTime_lt_quotientTime_origin hs).le le_rfl
  have hb := (acBlock_cast_heq (quotientDimension hs (quotientHistory p n i k) p) _).trans
    (acBlock_cast_heq (branchAgreement p hs) (r.block (treeQuotientIndex α n i k))).symm
  have h := chartQuotientStep_transport hE rfl (branchQuotient_next p hs) hA
    (branchQuotient_path p hs) (branchQuotient_J p hs) (branchQuotient_entry p hs) hb
    (branchQuotient p hs).quotient
  erw [chartPath_comp_next (seq p) (nextChart_eq_quotientTime_succ hs)
      (quotientTime_le_nextChart hs) (hilbertTime_lt_quotientTime_origin hs).le (originTime_le_nextChart hs),
    chartPath_comp_next_map (seq p) (nextChart_eq_quotientTime_succ hs)
      (quotientTime_le_nextChart hs) (firstTime_le_quotientTime hs) (firstTime_le_nextChart hs) (branchJ p i)] at h
  exact h

/-- The recursively chosen local charts have the exact data used by the completion. -/
def branchConstructionCharts : ConstructionCharts r (seq p).model (fun _ _ h => (seq p).path h) where
  η := p.η
  η_pos := p.η_pos
  small := p.small
  stage := hilbertTime
  step := quotientTime
  idx := treeQuotientIndex α
  initial := by
    rw [hilbertTime_one]
    exact chartZero_eq_zero
  finiteStage n _ := (seq p).finite (hilbertTime n)
  cofinal := hilbertTime_cofinal
  stage_le_first := hilbertTime_le_first
  step_le_next _ _ _ := quotientTime_le_nextChart
  entry_le_next _ _ _ := originTime_le_nextChart
  hilbert_le_next _ _ _ := firstTime_le_nextChart
  J := branchJ p
  entries := branchEntries p
  hilbertSum _ hn := (branchHilbertGeometry p hn).1
  first _ hn := (branchHilbertGeometry p hn).2
  lists _ hn := branchEntries_list p hn
  ordered _ _ _ _ _ _ := treeQuotientIndex_ordered α
  agreement _ _ _ := branchAgreement p
  quotient _ _ _ := branchQuotientGeometry p

/-- One run with the scheduled dimensions suffices to realize all branches. -/
theorem branchConstructions_of_run (r : ACRun)
    (hdim : ∀ (α : Branch) (n i k : ℕ), Scheduled n i k →
      r.dim (treeQuotientIndex α n i k) = stageListDimension i k) : BranchConstructions := by
  obtain ⟨η, hη, hsmall, hq⟩ := exists_construction_scale r
  let p (α : Branch) : BranchChartParameters r α := ⟨η, hη, hsmall, hq, hdim α⟩
  exact branchConstructions_of_charts r (fun α => (seq (p α)).model)
    (fun α _ _ h => (seq (p α)).path h) (fun α => (seq (p α)).path_directed)
    (fun α => branchConstructionCharts (p α)) (fun _ => rfl)

/-- The adaptive finite-block lemma provides the common scheduled run. -/
theorem branchConstructions_of_lemma21 (h21 : Lemma21) : BranchConstructions := by
  obtain ⟨r, hdim⟩ := exists_ACRun_for_tree h21 stageListDimension stageListDimension_pos
  exact branchConstructions_of_run r hdim

end ScalarPlusNuclear.Proofs

end

-- ChainOperators
noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- A uniformly bounded sequence of compatible restrictions determines a map on the completion. -/
theorem extend_operator_along_chain (U : ℕ → Submodule ℝ X) (hU : Monotone U)
    (hdense : Dense (↑(⨆ n, U n) : Set X)) (B : ℝ)
    (f : U 0 →L[ℝ] Y) (hf : ‖f‖ ≤ B)
    (step : ∀ (n : ℕ) (A : U n →L[ℝ] Y), ‖A‖ ≤ B →
      ∃ A' : U (n + 1) →L[ℝ] Y, ‖A'‖ ≤ B ∧
        ∀ x, A' (Submodule.inclusion (hU (Nat.le_succ n)) x) = A x) :
    ∃ F : X →L[ℝ] Y, ‖F‖ ≤ B ∧ ∀ x : U 0, F x.val = f x := by
  classical
  have hB := (norm_nonneg f).trans hf
  let A : (n : ℕ) → {A : U n →L[ℝ] Y // ‖A‖ ≤ B} :=
    Nat.rec ⟨f, hf⟩ fun n x => ⟨(step n x.val x.property).choose,
      (step n x.val x.property).choose_spec.1⟩
  have hA (n : ℕ) (x : U n) :
      (A (n + 1)).val (Submodule.inclusion (hU (Nat.le_succ n)) x) = (A n).val x :=
    (step n (A n).val (A n).property).choose_spec.2 x
  have heq {n m : ℕ} (hm : n ≤ m) (x : U n) :
      (A m).val (Submodule.inclusion (hU hm) x) = (A n).val x := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      exact (hA m (Submodule.inclusion (hU hm) x)).trans ih
  let V := ⨆ n, U n
  have hex (x : V) : ∃ n, x.val ∈ U n :=
    (Submodule.mem_iSup_of_directed U hU.directed_le).mp x.property
  let value (x : V) := (A (hex x).choose).val ⟨x.val, (hex x).choose_spec⟩
  have value_eq (x : V) (n : ℕ) (hx : x.val ∈ U n) : value x = (A n).val ⟨x.val, hx⟩ := by
    exact (heq (le_max_left (hex x).choose n) ⟨x.val, (hex x).choose_spec⟩).symm.trans
      (heq (le_max_right (hex x).choose n) ⟨x.val, hx⟩)
  let L : V →ₗ[ℝ] Y := {
    toFun := value
    map_add' x y := by
      obtain ⟨i, hi⟩ := hex x
      obtain ⟨j, hj⟩ := hex y
      have hx := hU (le_max_left i j) hi
      have hy := hU (le_max_right i j) hj
      rw [value_eq (x + y) (max i j) ((U _).add_mem hx hy),
        value_eq x (max i j) hx, value_eq y (max i j) hy]
      exact map_add (A (max i j)).val ⟨x.val, hx⟩ ⟨y.val, hy⟩
    map_smul' a x := by
      obtain ⟨i, hi⟩ := hex x
      rw [value_eq (a • x) i ((U i).smul_mem a hi), value_eq x i hi]
      exact map_smul (A i).val a ⟨x.val, hi⟩ }
  have hL (x : V) : ‖L x‖ ≤ B * ‖V.subtype x‖ :=
    (A (hex x).choose).val.le_of_opNorm_le (A (hex x).choose).property
      ⟨x.val, (hex x).choose_spec⟩
  have hd : DenseRange V.subtype := by
    apply hdense.mono
    intro x hx
    exact ⟨⟨x, hx⟩, rfl⟩
  let F := L.extendOfNorm V.subtype
  refine ⟨F, LinearMap.opNorm_extendOfNorm_le hd hB hL, ?_⟩
  intro x
  let x' : V := ⟨x.val, le_iSup U 0 x.property⟩
  exact (LinearMap.extendOfNorm_eq (f := L) hd ⟨B, hL⟩ x').trans (value_eq x' 0 x.property)

end ScalarPlusNuclear.Proofs

end

-- BranchEstimates
noncomputable section

namespace ScalarPlusNuclear.Proofs

theorem trace_eq_sum_coordinates {d : ℕ} (A : Hilb ℝ d →L[ℝ] Hilb ℝ d) :
    LinearMap.trace ℝ (Hilb ℝ d) A.toLinearMap =
      ∑ a : Fin d, A (unitVec ℝ a) a := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, unitVec]
  rfl

def assembleCoordinates {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {d : ℕ} (f : Fin d → Dual ℝ Y) : Y →L[ℝ] Hilb ℝ d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi f)

@[simp]
theorem assembleCoordinates_apply {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {d : ℕ} (f : Fin d → Dual ℝ Y) (y : Y) (i : Fin d) :
    assembleCoordinates f y i = f i y := rfl

theorem coordinateBound_assemble {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {d : ℕ} (f : Fin d → Dual ℝ Y) (hf : (∑ i, ‖f i‖ ^ 2) ≤ 1) :
    CoordinateBound (assembleCoordinates f) := by
  have heq (i : Fin d) : (EuclideanSpace.proj i).comp (assembleCoordinates f) = f i := by
    ext y
    rfl
  simpa only [CoordinateBound, heq] using hf

theorem exists_coordinate_test {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {d : ℕ} (y : Fin d → Y) :
    ∃ F : Y →L[ℝ] Hilb ℝ d, CoordinateBound F ∧
      (∑ a : Fin d, F (y a) a) = Real.sqrt (∑ a : Fin d, ‖y a‖ ^ 2) := by
  classical
  let B := Real.sqrt (∑ a : Fin d, ‖y a‖ ^ 2)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hs : B ^ 2 = ∑ a : Fin d, ‖y a‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  by_cases hz : B = 0
  · exact ⟨0, by simp [CoordinateBound], by simpa only [zero_apply,
      PiLp.zero_apply, Finset.sum_const_zero] using hz.symm⟩
  have hp : 0 < B := lt_of_le_of_ne hB (Ne.symm hz)
  choose g hg hg' using fun a : Fin d => exists_dual_vector'' ℝ (y a)
  let f : Fin d → Dual ℝ Y := fun a => (‖y a‖ / B) • g a
  have hn (a : Fin d) : ‖f a‖ ≤ ‖y a‖ / B := by
    have hw : 0 ≤ ‖y a‖ / B := div_nonneg (norm_nonneg _) hB
    simp only [f, norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
    exact mul_le_of_le_one_right hw (hg a)
  refine ⟨assembleCoordinates f, coordinateBound_assemble f ?_, ?_⟩
  · calc
      (∑ a, ‖f a‖ ^ 2) ≤ ∑ a, (‖y a‖ / B) ^ 2 :=
        Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hn a) 2
      _ = 1 := by simp_rw [div_pow, ← Finset.sum_div, ← hs, div_self (pow_ne_zero _ hz)]
  · simp only [assembleCoordinates_apply, f, smul_apply, smul_eq_mul, hg']
    calc
      (∑ a : Fin d, ‖y a‖ / B * ‖y a‖) = (∑ a : Fin d, ‖y a‖ ^ 2) / B := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun a _ => by ring
      _ = B := by rw [← hs, sq, mul_div_cancel_right₀ _ hz]

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem column_bound_of_traceBound {d : ℕ} (D : Hilb ℝ d →L[ℝ] X)
    (T : X →L[ℝ] Y) (K : ℝ)
    (ht : ∀ (F : Y →L[ℝ] Hilb ℝ d), CoordinateBound F → TraceBound D T F K) :
    Real.sqrt (∑ a : Fin d, ‖T (D (unitVec ℝ a))‖ ^ 2) ≤ K * ‖T‖ := by
  obtain ⟨F, hF, htest⟩ := exists_coordinate_test (fun a : Fin d => T (D (unitVec ℝ a)))
  have h := ht F hF
  rw [TraceBound, trace_eq_sum_coordinates] at h
  change |∑ a : Fin d, F (T (D (unitVec ℝ a))) a| ≤ K * ‖T‖ at h
  exact htest ▸ (le_abs_self _).trans h

theorem infinite_skipped_occurrences {r : ACRun} {spaces : Branch → Space ℝ}
    {c : ∀ α, Construction r (spaces α).carrier} (hc : TreeIndices (X := spaces) c)
    {α β : Branch} (hab : α ≠ β) (i k : ℕ) (hi : 0 < i) :
    Set.Infinite {j | (c β).skips j ∧ ∃ n, Scheduled n i k ∧ (c α).idx n i k = j} := by
  classical
  obtain ⟨l, hl⟩ : ∃ l, α l ≠ β l := by
    by_contra! hn
    exact hab (funext hn)
  let n := fun t : ℕ => max (max i (k + 1)) (l + 1) + t
  let φ := fun t => (c α).idx (n t) i k
  have hsch (t : ℕ) : Scheduled (n t) i k := by
    dsimp [Scheduled, n]
    omega
  have hl' (t : ℕ) : l < n t := by
    dsimp [n]
    omega
  have hmono : StrictMono φ := by
    intro t u htu
    have hlt : n t < n u := Nat.add_lt_add_left htu _
    exact (c α).ordered _ _ _ _ _ _ (hsch t) (hsch u) (Or.inl hlt)
  apply Set.infinite_of_injective_forall_mem hmono.injective
  intro t
  refine ⟨?_, n t, hsch t, rfl⟩
  intro m p q hmpq heq
  exact hl ((hc α β _ _ _ _ _ _ (hsch t) hmpq).1 heq.symm |>.2.2.2 l (hl' t))

end ScalarPlusNuclear.Proofs

end

-- TraceReduction
noncomputable section

open Filter Topology

namespace ScalarPlusNuclear.Proofs

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem coordinate_trace_eq {N : ℕ} (A : Module.End ℝ (Coordinates N)) :
    LinearMap.trace ℝ (Coordinates N) A = ∑ t : Fin N, A (Pi.single t 1) t := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin N))]
  simp [Matrix.trace, Matrix.diag]

theorem adjoint_trace_identity {d : ℕ} {κ : ℝ} (b : ACBlock d) (hb : b.admissible κ)
    (D : Hilb ℝ d →L[ℝ] X) (T : X →L[ℝ] Y) (L : Y →L[ℝ] b.V)
    (C : Coordinates b.N →ₗ[ℝ] X) (η : ℝ)
    (hW : ∀ w ∈ b.W, C w = 0) (hI : ∀ x, C (b.I x) = η • D x) :
    let A := b.V.subtype.comp (L.toLinearMap.comp (T.toLinearMap.comp C))
    let H := (blockAdjointLinear b).comp
      (b.V.subtype.comp (L.toLinearMap.comp (T.toLinearMap.comp D.toLinearMap)))
    LinearMap.trace ℝ _ A = η * LinearMap.trace ℝ _ H := by
  dsimp only
  let A := b.V.subtype.comp (L.toLinearMap.comp (T.toLinearMap.comp C))
  let L₁ := (blockAdjointLinear b).comp A
  let H₁ := b.I.comp L₁
  let W₁ := (A - H₁).codRestrict b.W
    (fun x => block_sub_I_adjoint_mem_W b hb (L (T (C x))).property)
  have hAW : A - H₁ = b.W.subtype.comp W₁ := rfl
  have hW₁ : W₁.comp b.W.subtype = 0 := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    have hw := hW w.1 w.2
    change (A - H₁) w.1 = 0
    simp [A, H₁, L₁, hw]
  have htr : LinearMap.trace ℝ _ (A - H₁) = 0 := by
    rw [hAW, LinearMap.trace_comp_comm', hW₁, map_zero]
  change LinearMap.trace ℝ _ A = _
  rw [map_sub, sub_eq_zero] at htr
  rw [htr, LinearMap.trace_comp_comm']
  have hL₁ : L₁.comp b.I =
      η • ((blockAdjointLinear b).comp
        (b.V.subtype.comp (L.toLinearMap.comp (T.toLinearMap.comp D.toLinearMap)))) := by
    ext x
    simp [L₁, A, hI]
  rw [hL₁, map_smul, smul_eq_mul]

theorem coordinate_trace_bound {d : ℕ} (b : ACBlock d)
    (T : X →L[ℝ] Y) (L : Y →L[ℝ] b.V)
    (C : Coordinates b.N →ₗ[ℝ] X)
    (hC : ∀ z, ‖C z‖ ≤ meanL1 z) :
    |LinearMap.trace ℝ _ (b.V.subtype.comp (L.toLinearMap.comp (T.toLinearMap.comp C)))|
      ≤ ‖L‖ * ‖T‖ := by
  classical
  rw [coordinate_trace_eq]
  have hs (t : Fin b.N) : meanL1 (Pi.single t (1 : ℝ)) = 1 / (b.N : ℝ) := by
    simp [meanL1, Pi.single_apply, apply_ite abs]
  have hle (t : Fin b.N) :
      |((b.V.subtype.comp (L.toLinearMap.comp (T.toLinearMap.comp C))) (Pi.single t 1)) t|
      ≤ ‖L‖ * ‖T‖ * (1 / (b.N : ℝ)) := by
    let z : Coordinates b.N := Pi.single t 1
    calc
      |(L (T (C z))).val t| ≤ ‖L (T (C z))‖ := by
        change _ ≤ ‖(L (T (C z))).val‖
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm (L (T (C z))).val t
      _ ≤ ‖L‖ * ‖T (C z)‖ := L.le_opNorm _
      _ ≤ ‖L‖ * (‖T‖ * ‖C z‖) :=
        mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg L)
      _ ≤ ‖L‖ * (‖T‖ * (1 / (b.N : ℝ))) := by
        gcongr
        exact (hC z).trans_eq (hs t)
      _ = _ := (mul_assoc _ _ _).symm
  calc
    |∑ t, ((b.V.subtype.comp (L.toLinearMap.comp (T.toLinearMap.comp C))) (Pi.single t 1)) t|
      ≤ ∑ t, |((b.V.subtype.comp (L.toLinearMap.comp (T.toLinearMap.comp C))) (Pi.single t 1)) t| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin b.N, ‖L‖ * ‖T‖ * (1 / (b.N : ℝ)) :=
      Finset.sum_le_sum fun t _ => hle t
    _ = ‖L‖ * ‖T‖ := by
      have hn : (b.N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr b.positive.ne'
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp

theorem quotient_coordinate_bounds {d : ℕ} {κ η : ℝ} (b : ACBlock d) (hb : b.admissible κ)
    (D : Hilb ℝ d →L[ℝ] X) (P Q : Submodule ℝ X) (h : QuotientStep η b D P Q) :
    ∃ C : Coordinates b.N →ₗ[ℝ] X, (∀ z, ‖C z‖ ≤ meanL1 z) ∧
      (∀ w ∈ b.W, C w = 0) ∧ (∀ x, C (b.I x) = η • D x) := by
  obtain ⟨_, _, C, _, hcompat, hnorm⟩ := h
  refine ⟨C, ?_, ?_, ?_⟩
  · intro z
    have hz := hnorm 0 P.zero_mem z
    rw [zero_add] at hz
    rw [hz]
    have hbelow : BddBelow (Set.range (fun v : b.V =>
        ‖(0 : X) - η • D (b.adjoint v.val)‖ + meanL1 (z + v.val))) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨v, rfl⟩
      exact add_nonneg (norm_nonneg _) (div_nonneg
        (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _))
    refine (ciInf_le hbelow 0).trans_eq ?_
    have hadj : b.adjoint 0 = 0 := (blockAdjointLinear b).map_zero
    simp [hadj]
  · intro w hw
    rw [hcompat w (Submodule.mem_sup_left hw), block_adjoint_zero_on_W b hb hw, map_zero, smul_zero]
  · intro x
    rw [hcompat _ (Submodule.mem_sup_right (LinearMap.mem_range_self _ x)),
      block_adjoint_is_leftInverse b hb]

theorem traceBound_of_block_lifts {d : ℕ} {κ η B : ℝ} (hη : 0 < η)
    (b : ℕ → ACBlock d) (hb : ∀ j, (b j).admissible κ)
    (D : Hilb ℝ d →L[ℝ] X) (T : X →L[ℝ] Y) (F : Y →L[ℝ] Hilb ℝ d)
    (P Q : ℕ → Submodule ℝ X) (hStep : ∀ j, QuotientStep η (b j) D (P j) (Q j))
    (L : ∀ j, Y →L[ℝ] (b j).V) (hL : ∀ j, ‖L j‖ ≤ B)
    (hlim : ∀ y, Tendsto (fun j => (b j).adjoint (L j y).val) atTop (𝓝 (F y))) :
    TraceBound D T F (B / η) := by
  let τ := fun j => ∑ a : Fin d, (b j).adjoint (L j (T (D (unitVec ℝ a)))).val a
  have htend : Tendsto τ atTop (𝓝 (LinearMap.trace ℝ _ (F.comp (T.comp D)).toLinearMap)) := by
    rw [trace_eq_sum_coordinates]
    apply tendsto_finsetSum
    intro a _
    exact (EuclideanSpace.proj a).continuous.tendsto _ |>.comp (hlim _)
  apply le_of_tendsto (f := fun j => |τ j|) htend.abs
  apply Eventually.of_forall
  intro j
  obtain ⟨C, hC, hW, hI⟩ := quotient_coordinate_bounds (b j) (hb j) D (P j) (Q j) (hStep j)
  have h := coordinate_trace_bound (b j) T (L j) C hC
  rw [adjoint_trace_identity (b j) (hb j) D T (L j) C η hW hI, abs_mul, abs_of_pos hη] at h
  have heq : LinearMap.trace ℝ _
      ((blockAdjointLinear (b j)).comp ((b j).V.subtype.comp
        ((L j).toLinearMap.comp (T.toLinearMap.comp D.toLinearMap)))) = τ j := by
    let A := ((blockAdjointLinear (b j)).comp ((b j).V.subtype.comp
        ((L j).toLinearMap.comp (T.toLinearMap.comp D.toLinearMap))))
    let A' := LinearMap.toContinuousLinearMap A
    exact trace_eq_sum_coordinates A'
  rw [heq] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hη, mul_comm _ η]
  exact h.trans (mul_le_mul_of_nonneg_right (hL j) (norm_nonneg _))

end ScalarPlusNuclear.Proofs

end

-- ExtendBlockOperators
noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem extend_operator_over_hilbert_sum {d : ℕ}
    (P Q : Submodule ℝ X) (hPQ : P ≤ Q) (J : Hilb ℝ d →L[ℝ] X)
    (hspan : Q = P ⊔ LinearMap.range J.toLinearMap)
    (hnorm : ∀ x ∈ P, ∀ h, ‖x + J h‖ = ‖x‖ + ‖h‖)
    (F : P →L[ℝ] Y) {B : ℝ} (hF : ‖F‖ ≤ B) :
    ∃ F' : Q →L[ℝ] Y, ‖F'‖ ≤ B ∧ ∀ x : P, F' (Submodule.inclusion hPQ x) = F x := by
  have hB := (norm_nonneg F).trans hF
  obtain ⟨F', hF', hres⟩ := assemble_operator_on_sum J.toLinearMap hspan F.toLinearMap 0 hB
    (fun x z => by
      change ‖F x + (0 : Hilb ℝ d →ₗ[ℝ] Y) z‖ ≤ B * ‖x.val + J z‖
      rw [LinearMap.zero_apply, add_zero, hnorm x.val x.property]
      exact (F.le_of_opNorm_le hF x).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg z)) hB))
  refine ⟨F', hF', ?_⟩
  intro x
  have hx : x.val + J.toLinearMap 0 ∈ Q := by simpa using hPQ x.property
  have heq : (⟨x.val + J.toLinearMap 0, hx⟩ : Q) = Submodule.inclusion hPQ x :=
    Subtype.ext (by simp)
  have h := hres x 0 hx
  rw [heq, map_zero, add_zero] at h
  exact h

theorem extend_operator_over_later_block {d e : ℕ} (b : ACBlock d) (a : ACBlock e)
    {κ M η B : ℝ} (hb : b.admissible κ) (hκ : 0 < κ)
    (hη : 0 ≤ η) (_hM : 0 ≤ M) (hsmall : M * (2 * η / κ) ≤ 1)
    (hExt : ACBlock.extension b.V a.V M)
    (D : Hilb ℝ d →L[ℝ] X) (P Q : Submodule ℝ X) (hPQ : P ≤ Q)
    (hquot : QuotientStep η b D P Q) (F : P →L[ℝ] a.V) (hF : ‖F‖ ≤ B) :
    ∃ F' : Q →L[ℝ] a.V, ‖F'‖ ≤ B ∧ ∀ x : P, F' (Submodule.inclusion hPQ x) = F x := by
  have hB : 0 ≤ B := (norm_nonneg F).trans hF
  obtain ⟨hD, hDP, C, hspan, hcomp, hnorm⟩ := hquot
  let D₀ := D.codRestrict P hDP
  let G : b.V →ₗ[ℝ] a.V :=
    (η • F.toLinearMap.comp (D₀.toLinearMap.comp (blockAdjointLinear b))).comp b.V.subtype
  have hcoef : 0 ≤ B * (2 * η / κ) :=
    mul_nonneg hB (div_nonneg (mul_nonneg (by norm_num) hη) hκ.le)
  have hG (v : b.V) : ‖G v‖ ≤ (B * (2 * η / κ)) * meanL1 v.val := by
    change ‖η • F (D₀ (b.adjoint v.val))‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hη]
    calc
      η * ‖F (D₀ (b.adjoint v.val))‖ ≤ η * (B * ‖D (b.adjoint v.val)‖) :=
        mul_le_mul_of_nonneg_left (F.le_of_opNorm_le hF _) hη
      _ ≤ η * (B * (2 * (meanL1 v.val / κ))) := by
        apply mul_le_mul_of_nonneg_left _ hη
        apply mul_le_mul_of_nonneg_left _ hB
        exact (D.le_of_opNorm_le hD _).trans
          (mul_le_mul_of_nonneg_left (adjoint_le_meanL1_div b hb hκ v.property) (by norm_num))
      _ = _ := by ring
  obtain ⟨p, hp, hpB⟩ := hExt G (B * (2 * η / κ)) hcoef hG
  have hpB' (z : Coordinates b.N) : ‖p z‖ ≤ B * meanL1 z := by
    refine (hpB z).trans ?_
    have hmul := mul_le_mul_of_nonneg_left hsmall hB
    rw [mul_one] at hmul
    apply mul_le_mul_of_nonneg_right _ (meanL1_nonneg z)
    calc
      M * (B * (2 * η / κ)) = B * (M * (2 * η / κ)) := by ring
      _ ≤ B := hmul
  have hglue (v : b.V) (hv : C v.val ∈ P) : p v.val = F ⟨C v.val, hv⟩ := by
    rw [hp]
    change η • F (D₀ (b.adjoint v.val)) = _
    rw [← map_smul]
    congr 1
    apply Subtype.ext
    exact (hcomp _ v.property).symm
  obtain ⟨F', hF', hres⟩ := glue_quotient_operator C hspan hDP hcomp hnorm F p hF hpB' hglue
  refine ⟨F', hF', ?_⟩
  intro x
  have hx : x.val + C 0 ∈ Q := by simpa using hPQ x.property
  have heq : (⟨x.val + C 0, hx⟩ : Q) = Submodule.inclusion hPQ x :=
    Subtype.ext (by simp)
  have h := hres x 0 hx
  rw [heq, map_zero, add_zero] at h
  exact h

theorem extend_operator_over_annihilated_block {d : ℕ} (b : ACBlock d) {η B : ℝ}
    (D : Hilb ℝ d →L[ℝ] X) (P Q : Submodule ℝ X) (hPQ : P ≤ Q)
    (hquot : QuotientStep η b D P Q) (F : P →L[ℝ] Y) (hF : ‖F‖ ≤ B)
    (hzero : KillsRange D F) :
    ∃ F' : Q →L[ℝ] Y, ‖F'‖ ≤ B ∧ ∀ x : P, F' (Submodule.inclusion hPQ x) = F x := by
  have hB := (norm_nonneg F).trans hF
  obtain ⟨_, hDP, C, hspan, hcomp, hnorm⟩ := hquot
  let D₀ := D.codRestrict P hDP
  have hglue (v : b.V) (hv : C v.val ∈ P) :
      (0 : Coordinates b.N →ₗ[ℝ] Y) v.val = F ⟨C v.val, hv⟩ := by
    have heq : (⟨C v.val, hv⟩ : P) = η • D₀ (b.adjoint v.val) := by
      apply Subtype.ext
      exact hcomp _ v.property
    rw [heq, map_smul, hzero _ ⟨b.adjoint v.val, rfl⟩, smul_zero, LinearMap.zero_apply]
  obtain ⟨F', hF', hres⟩ := glue_quotient_operator C hspan hDP hcomp hnorm F 0 hF
    (fun y => by simpa using mul_nonneg hB (meanL1_nonneg y)) hglue
  refine ⟨F', hF', ?_⟩
  intro x
  have hx : x.val + C 0 ∈ Q := by simpa using hPQ x.property
  have heq : (⟨x.val + C 0, hx⟩ : Q) = Submodule.inclusion hPQ x :=
    Subtype.ext (by simp)
  have h := hres x 0 hx
  rw [heq, map_zero, add_zero] at h
  exact h

end ScalarPlusNuclear.Proofs

end

-- TraceExtension
noncomputable section

open Filter Topology

namespace ScalarPlusNuclear.Proofs

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {r : ACRun}

private theorem extend_at_later_quotient (c : Construction r X)
    {j n i k : ℕ} (hs : Scheduled n i k) (hj : j < c.idx n i k)
    (hPQ : c.P n i k ≤ NextSpace c.E c.P n i k)
    (A : c.P n i k →L[ℝ] (r.block j).V) (hA : ‖A‖ ≤ r.B) :
    ∃ F : NextSpace c.E c.P n i k →L[ℝ] (r.block j).V, ‖F‖ ≤ r.B ∧
      ∀ x, F (Submodule.inclusion hPQ x) = A x := by
  let l := c.idx n i k
  have h := c.agreement n i k hs
  let b := cast (congrArg ACBlock h) (r.block l)
  have hb : b.admissible r.κ ∧ ACBlock.extension b.V (r.block j).V r.M := by
    have hbk := r.valid.1 l
    have hext := (r.valid.2 j l hj).2
    have lift {d e : ℕ} (h : d = e) (b₀ : ACBlock d) :
        b₀.admissible r.κ → ACBlock.extension b₀.V (r.block j).V r.M →
          (cast (congrArg ACBlock h) b₀).admissible r.κ ∧
            ACBlock.extension (cast (congrArg ACBlock h) b₀).V (r.block j).V r.M := by
      subst e
      exact And.intro
    exact lift h _ hbk hext
  have hM : 0 ≤ r.M := zero_le_one.trans r.M_ge
  have hsmall : r.M * (2 * c.η / r.κ) ≤ 1 := by
    have ha : 0 ≤ 2 * c.η / r.κ :=
      div_nonneg (mul_nonneg (by norm_num) c.η_pos.le) r.κ_pos.le
    have hs := c.small
    nlinarith
  exact extend_operator_over_later_block b (r.block j) hb.1 r.κ_pos c.η_pos.le
    hM hsmall hb.2 _ _ _ hPQ (c.quotient n i k hs) A hA

theorem extend_lift_from_firstFrom (c : Construction r X) {j n i k : ℕ}
    (hs : c.firstFrom j n i k) (A : c.P n i k →L[ℝ] (r.block j).V)
    (hA : ‖A‖ ≤ r.B)
    (hzero : j = c.idx n i k → KillsRange ((c.entries i k).operator (c.J i)) A) :
    ∃ F : X →L[ℝ] (r.block j).V, ‖F‖ ≤ r.B ∧ ∀ x : c.P n i k, F x.val = A x := by
  let t₀ := quotientTime n i k
  have hpre := constructionChain_before_quotient c hs.1
  have hpost := constructionChain_after_quotient c hs.1
  have hPQ : c.P n i k ≤ NextSpace c.E c.P n i k := by
    rw [← hpre, ← hpost]
    exact constructionChain_monotone c (Nat.le_succ _)
  have hmid : ∃ F : NextSpace c.E c.P n i k →L[ℝ] (r.block j).V, ‖F‖ ≤ r.B ∧
      ∀ x, F (Submodule.inclusion hPQ x) = A x := by
    rcases hs.2.1.eq_or_lt with he | hlt
    · exact extend_operator_over_annihilated_block _ _ _ _ hPQ (c.quotient n i k hs.1)
        A hA (hzero he)
    · exact extend_at_later_quotient c hs.1 hlt hPQ A hA
  obtain ⟨A₁, hA₁, hres₁⟩ := hmid
  let U := fun m => constructionChain c (t₀ + 1 + m)
  have hU : Monotone U := fun _ _ h => constructionChain_monotone c (Nat.add_le_add_left h _)
  have hd : Dense (↑(⨆ m, U m) : Set X) := by
    apply (constructionChain_dense c).mono
    intro x hx
    obtain ⟨m, hm⟩ := (Submodule.mem_iSup_of_directed _ (constructionChain_monotone c).directed_le).mp hx
    exact Submodule.mem_iSup_of_mem m (constructionChain_monotone c (Nat.le_add_left _ _) hm)
  have hq : U 0 = NextSpace c.E c.P n i k := hpost
  let inc : U 0 →ₗᵢ[ℝ] NextSpace c.E c.P n i k :=
    { toLinearMap := Submodule.inclusion hq.le
      norm_map' := fun _ => rfl }
  let A₀ := A₁.comp inc.toContinuousLinearMap
  have hA₀ : ‖A₀‖ ≤ r.B := by
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg A₁) inc.norm_toContinuousLinearMap_le).trans hA₁)
  have hstep (t : ℕ) (ht : t₀ < t) :
      ∀ (hle : constructionChain c t ≤ constructionChain c (t + 1))
        (F : constructionChain c t →L[ℝ] (r.block j).V), ‖F‖ ≤ r.B →
        ∃ F' : constructionChain c (t + 1) →L[ℝ] (r.block j).V, ‖F'‖ ≤ r.B ∧
          ∀ x, F' (Submodule.inclusion hle x) = F x := by
    rcases constructionChain_location t with ⟨m, hm, rfl⟩ | ⟨m, p, q, hsch, rfl⟩
    · rw [constructionChain_before_hilbert c hm, constructionChain_after_hilbert c hm]
      intro hle F hF
      exact extend_operator_over_hilbert_sum _ _ hle (c.J m) (c.first m hm)
        (c.hilbertSum m hm) F hF
    · have hj : j < c.idx m p q := hs.2.1.trans_lt (quotientIndex_lt_of_time_lt c hs.1 hsch ht)
      rw [constructionChain_before_quotient c hsch, constructionChain_after_quotient c hsch]
      exact fun hle F hF => extend_at_later_quotient c hsch hj hle F hF
  have hstepU (m : ℕ) (F : U m →L[ℝ] (r.block j).V) (hF : ‖F‖ ≤ r.B) :
      ∃ F' : U (m + 1) →L[ℝ] (r.block j).V, ‖F'‖ ≤ r.B ∧
        ∀ x, F' (Submodule.inclusion (hU (Nat.le_succ m)) x) = F x :=
    hstep (t₀ + 1 + m) (by omega) _ F hF
  let _ : CompleteSpace (r.block j).V := FiniteDimensional.complete ℝ _
  obtain ⟨F, hF, hres⟩ := extend_operator_along_chain U hU hd r.B A₀ hA₀ hstepU
  refine ⟨F, hF, ?_⟩
  intro x
  have hx : x.val ∈ U 0 := hq.ge (hPQ x.property)
  exact (hres ⟨x.val, hx⟩).trans (hres₁ x)

end ScalarPlusNuclear.Proofs

namespace ScalarPlusNuclear.Proofs

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem tendsto_apply_of_dense_eventual_agreement (S : Set X) (hd : Dense S)
    (A : ℕ → X →L[ℝ] Y) (F : X →L[ℝ] Y) {B : ℝ} (hB : ∀ n, ‖A n‖ ≤ B)
    (heq : ∀ x ∈ S, ∀ᶠ n in atTop, A n x = F x) (x : X) :
    Tendsto (fun n => A n x) atTop (𝓝 (F x)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hB₀ := (norm_nonneg (A 0)).trans (hB 0)
  let C := B + ‖F‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp (hd x) (ε / C) (div_pos hε hC)
  have hclose : ‖x - y‖ * C < ε := (lt_div_iff₀ hC).1 (by rwa [dist_eq_norm] at hxy)
  filter_upwards [heq y hy] with n hn
  rw [dist_eq_norm]
  have ha : A n x - F x = A n (x - y) + F (y - x) := by
    rw [map_sub, map_sub, hn]
    abel
  calc
    ‖A n x - F x‖ = ‖A n (x - y) + F (y - x)‖ := congrArg norm ha
    _ ≤ ‖A n (x - y)‖ + ‖F (y - x)‖ := norm_add_le _ _
    _ ≤ B * ‖x - y‖ + ‖F‖ * ‖y - x‖ :=
      add_le_add ((A n).le_of_opNorm_le (hB n) _) (F.le_opNorm _)
    _ ≤ ‖x - y‖ * C := by rw [norm_sub_rev y x]; dsimp [C]; nlinarith [norm_nonneg (x - y)]
    _ < ε := hclose

end ScalarPlusNuclear.Proofs

end

-- LiftingSchedule
noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {r : ACRun}

private def inclusionCLM {P Q : Submodule ℝ X} (h : P ≤ Q) : P →L[ℝ] Q :=
  P.subtypeL.codRestrict Q fun x => h x.prop

private theorem inclusionCLM_norm_le {P Q : Submodule ℝ X} (h : P ≤ Q) :
    ‖inclusionCLM h‖ ≤ 1 := by
  refine (inclusionCLM h).opNorm_le_bound zero_le_one fun x => ?_
  change ‖x‖ ≤ 1 * ‖x‖
  rw [one_mul]

private theorem cast_block_admissible {d e : ℕ} (h : d = e) (b : ACBlock d)
    {κ : ℝ} (hb : b.admissible κ) : (cast (congrArg ACBlock h) b).admissible κ := by
  subst e
  exact hb

private theorem cast_block_extend {d e f : ℕ} (h : d = e)
    (b : ACBlock d) (a : ACBlock f) {M : ℝ} (hExt : ACBlock.extension a.S b.R M) :
    ACBlock.extension a.S (cast (congrArg ACBlock h) b).R M := by
  subst e
  exact hExt

private theorem split_stage_maps (c : Construction r X) {m : ℕ} (hm : 0 < m)
    {P Q : Submodule ℝ X} (hP : P = c.E m) (hQ : Q = c.P m 1 0) :
    ∃ (I : P →L[ℝ] Q) (J : Hilb ℝ (2 * m) →L[ℝ] Q),
      (∀ x : P, (I x).val = x.val) ∧ (∀ h, (J h).val = c.J m h) ∧
      (∀ (x : P) h, ‖I x + J h‖ = ‖x‖ + ‖h‖) ∧
      ∀ q : Q, ∃ x h, I x + J h = q := by
  have hs : Q = P ⊔ LinearMap.range (c.J m).toLinearMap := by rw [hP, hQ, c.first m hm]
  have hPQ : P ≤ Q := le_sup_left.trans hs.ge
  let I := inclusionCLM hPQ
  let J := (c.J m).codRestrict Q fun h =>
    (show LinearMap.range (c.J m).toLinearMap ≤ Q from le_sup_right.trans hs.ge)
      (LinearMap.mem_range_self _ _)
  refine ⟨I,J,fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · intro x h
    exact c.hilbertSum m hm x.val (hP.le x.prop) h
  · intro q
    have hq : q.val ∈ P ⊔ LinearMap.range (c.J m).toLinearMap := hs.le q.prop
    obtain ⟨x,hx,_,⟨h,rfl⟩,heq⟩ := Submodule.mem_sup.mp hq
    exact ⟨⟨x,hx⟩, h, Subtype.ext heq⟩

private theorem reindex_graph {n d d' : ℕ} (hd : d = d') {E : Submodule ℝ X}
    (L : Hilb ℝ d' →L[ℝ] X) (U : Hilb ℝ d' →L[ℝ] Hilb ℝ (2 * n))
    (J : Hilb ℝ (2 * n) →L[ℝ] X) (hG : GraphPair E L U) :
    ∃ (L' : Hilb ℝ d →L[ℝ] X) (U' : Hilb ℝ d →L[ℝ] Hilb ℝ (2 * n)),
      GraphPair E L' U' ∧ Set.range (L + J.comp U) = Set.range (L' + J.comp U') := by
  subst d
  exact ⟨L,U,hG,rfl⟩

private theorem lift_before (c : Construction r X) {j n i k d : ℕ}
    (hfirst : c.firstFrom j n i k)
    (b : ACBlock d) (hb : b.admissible r.κ)
    (hex : ∀ l, l < j → ACBlock.extension b.S (r.block l).R r.M)
    (F : c.P n i k →L[ℝ] Hilb ℝ d) (hF : CoordinateBound F)
    (G : Set X) (active : Prop)
    (hGraph : active → ∃ (L : Hilb ℝ d →L[ℝ] X) (U : Hilb ℝ d →L[ℝ] Hilb ℝ (2 * i)),
      GraphPair (c.E i) L U ∧ G = Set.range (L + (c.J i).comp U))
    (hFzero : active → ∀ x : c.P n i k, x.val ∈ G → F x = 0) :
    ∃ A : c.P n i k →L[ℝ] b.V, (∀ x, b.adjoint (A x).val = F x) ∧
      ‖A‖ ≤ r.B ∧ (active → ∀ x : c.P n i k, x.val ∈ G → A x = 0) := by
  classical
  let T := quotientTime n i k
  let t₀ := hilbertTime i
  let B₀ := 2 * r.M / r.κ
  let bound (t : ℕ) := if active ∧ t₀ < t then B₀ + r.κ⁻¹ else B₀
  have hm : 0 ≤ r.M := zero_le_one.trans r.M_ge
  have hB₀ : 0 ≤ B₀ := div_nonneg (mul_nonneg (by norm_num) hm) r.κ_pos.le
  have hinv : 0 ≤ r.κ⁻¹ := inv_nonneg.mpr r.κ_pos.le
  have hBmin (t : ℕ) : B₀ ≤ bound t := by
    unfold bound
    split <;> linarith
  have hinvB (t : ℕ) : r.κ⁻¹ ≤ bound t := by
    refine le_trans ?_ (hBmin t)
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by linarith [r.M_ge]) r.κ_pos.le
  have hBmax (t : ℕ) : bound t ≤ r.B := by
    have hmax : B₀ + r.κ⁻¹ ≤ r.B := by
      unfold B₀ ACRun.B
      rw [inv_eq_one_div, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) r.κ_pos.le
    unfold bound
    split
    · exact hmax
    · linarith
  have hT : constructionChain c T = c.P n i k := constructionChain_before_quotient c hfirst.1
  have htarget {t : ℕ} (ht : t ≤ T) : constructionChain c t ≤ c.P n i k :=
    (constructionChain_monotone c ht).trans hT.le
  let Ft (t : ℕ) (ht : t ≤ T) := F.comp (inclusionCLM (htarget ht))
  have hFt (t : ℕ) (ht : t ≤ T) : CoordinateBound (Ft t ht) :=
    coordinateBound_comp_contraction hF (inclusionCLM_norm_le _)
  have hGmem (ha : active) {t : ℕ} (ht : t₀ < t) {x : X} (hx : x ∈ G) :
      x ∈ constructionChain c t := by
    obtain ⟨L,U,hLU,rfl⟩ := hGraph ha
    rcases hx with ⟨u,rfl⟩
    apply constructionChain_monotone c (Nat.succ_le_of_lt ht)
    rw [constructionChain_after_hilbert c hfirst.1.1, c.first i hfirst.1.1, Submodule.mem_sup]
    exact ⟨L u, hLU.2.2.1.2 u, c.J i (U u), ⟨U u,rfl⟩, rfl⟩
  have hbase : constructionChain c 0 = ⊥ := by
    have hh : hilbertTime 1 = 0 := rfl
    exact (hh ▸ constructionChain_before_hilbert c (n := 1) (by decide)).trans c.initial
  have hrun (t : ℕ) (ht : t ≤ T) :
      ∃ A : constructionChain c t →L[ℝ] b.V,
        ‖A‖ ≤ bound t ∧ (∀ x, b.adjoint (A x).val = Ft t ht x) ∧
        (active → t₀ < t → ∀ x : constructionChain c t, x.val ∈ G → A x = 0) := by
    induction t with
    | zero =>
      refine ⟨(0 : constructionChain c 0 →L[ℝ] b.V), ?_, ?_, fun _ ht' => (Nat.not_lt_zero _ ht').elim⟩
      · exact ContinuousLinearMap.opNorm_zero.trans_le (hB₀.trans (hBmin 0))
      · intro x
        have hx : x = 0 := Subtype.ext (by simpa [hbase] using x.prop)
        rw [hx, map_zero, map_zero]
        exact (blockAdjointLinear b).map_zero
    | succ t ih =>
      have ht' := Nat.le_of_succ_le ht
      obtain ⟨A,hA,hAadj,hAg⟩ := ih ht'
      have hPQ : constructionChain c t ≤ constructionChain c (t + 1) :=
        constructionChain_monotone c (Nat.le_succ t)
      have hrest (x : constructionChain c t) (hx : x.val ∈ constructionChain c (t + 1)) :
          b.adjoint (A x).val = Ft (t + 1) ht ⟨x.val,hx⟩ := hAadj x
      by_cases hs : active ∧ t = t₀
      · obtain ⟨hactive,rfl⟩ := hs
        obtain ⟨L,U,hLU,hGR⟩ := hGraph hactive
        have hi := hfirst.1.1
        have hP := constructionChain_before_hilbert c hi
        have hQ := constructionChain_after_hilbert c hi
        obtain ⟨I,J,hI,hJ,hN,hS⟩ := split_stage_maps c hi hP hQ
        let L₀ := L.codRestrict (constructionChain c t₀) (fun x => hP.ge (hLU.2.2.1.2 x))
        have hL₀ : ‖L₀‖ ≤ 1 := L₀.opNorm_le_bound zero_le_one
          fun x => L.le_of_opNorm_le hLU.2.2.1.1 x
        have hKA x : Ft (t₀ + 1) ht (I (L₀ x) + J (U x)) = 0 := by
          apply hFzero hactive
          change (I (L₀ x) + J (U x)).val ∈ G
          rw [Submodule.coe_add, hI,hJ,hGR]
          exact ⟨x,rfl⟩
        have hAa (x : constructionChain c t₀) :
            b.adjoint (A x).val = Ft (t₀ + 1) ht (I x) := by
          have he : I x = ⟨x.val,hPQ x.prop⟩ := Subtype.ext (hI x)
          rw [he]
          exact hrest x _
        have hAB : ‖A‖ ≤ B₀ := by simpa only [bound, lt_irrefl, and_false, ite_false] using hA
        obtain ⟨W,hW,hWadj,_,hWzero⟩ :=
          extend_graph_hilbert_sum_lift hb r.κ_pos I J hN hS (Ft (t₀ + 1) ht)
            (hFt _ ht) A hAa L₀ hL₀ U hLU.2.2.2 hKA hAB
        refine ⟨W, ?_, hWadj, fun _ _ x hx => ?_⟩
        · simpa only [bound, hactive, true_and, Nat.lt_succ_self, ite_true] using hW
        · rw [hGR] at hx
          obtain ⟨u,hu⟩ := hx
          have he : I (L₀ u) + J (U u) = x := by
            apply Subtype.ext
            rw [Submodule.coe_add, hI,hJ]
            exact hu
          rw [← he]
          exact hWzero u
      · have hkeep : active → t₀ < t + 1 → t₀ < t := by
          intro ha ht₀
          by_contra! hn'
          have ht₀' : t = t₀ := by omega
          exact hs ⟨ha,ht₀'⟩
        have hsB : bound (t + 1) = bound t := by
          unfold bound
          have he : (active ∧ t₀ < t + 1) ↔ (active ∧ t₀ < t) :=
            ⟨fun h => ⟨h.1,hkeep h.1 h.2⟩, fun h => ⟨h.1,h.2.trans (Nat.lt_succ_self _)⟩⟩
          simp only [he]
        have done (W : constructionChain c (t + 1) →L[ℝ] b.V)
            (hw : ‖W‖ ≤ bound t)
            (hwadj : ∀ q, b.adjoint (W q).val = Ft (t + 1) ht q)
            (hwres : ∀ (x : constructionChain c t)
              (hx : x.val ∈ constructionChain c (t + 1)), W ⟨x.val,hx⟩ = A x) :
            ∃ A' : constructionChain c (t + 1) →L[ℝ] b.V, ‖A'‖ ≤ bound (t + 1) ∧
              (∀ x, b.adjoint (A' x).val = Ft (t + 1) ht x) ∧
              (active → t₀ < t + 1 → ∀ x : constructionChain c (t + 1),
                x.val ∈ G → A' x = 0) := by
          refine ⟨W, by rwa [hsB], hwadj, fun ha hlt x hx => ?_⟩
          let x₀ : constructionChain c t := ⟨x.val,hGmem ha (hkeep ha hlt) hx⟩
          have he : x = ⟨x₀.val,x.prop⟩ := Subtype.ext rfl
          rw [he, hwres x₀ x.prop]
          exact hAg ha (hkeep ha hlt) x₀ hx
        rcases constructionChain_location t with ⟨m,hm,htm⟩ | ⟨m,p,q,hsched,htm⟩
        · have hP : constructionChain c t = c.E m := htm ▸ constructionChain_before_hilbert c hm
          have hQ : constructionChain c (t + 1) = c.P m 1 0 :=
            htm ▸ constructionChain_after_hilbert c hm
          obtain ⟨I,J,hI,_,hN,hS⟩ := split_stage_maps c hm hP hQ
          have hAa (x : constructionChain c t) :
              b.adjoint (A x).val = Ft (t + 1) ht (I x) := by
            have he : I x = ⟨x.val,hPQ x.prop⟩ := Subtype.ext (hI x)
            rw [he]
            exact hrest x _
          obtain ⟨W,hW,hWadj,hWres⟩ :=
            extend_hilbert_sum_lift hb r.κ_pos I J hN hS (Ft (t + 1) ht)
              (hFt _ ht) A hAa hA (hinvB t)
          exact done W hW hWadj fun x hx =>
            (congrArg W (Subtype.ext (hI x).symm : ⟨x.val,hx⟩ = I x)).trans (hWres x)
        · have hlt : c.idx m p q < j := quotientIndex_lt_before_firstFrom c hfirst hsched
            (by rw [← htm]; exact Nat.lt_of_succ_le ht)
          let b' := cast (congrArg ACBlock (c.agreement m p q hsched)) (r.block (c.idx m p q))
          let D' := (c.entries p q).operator (c.J p)
          have hb' : b'.admissible r.κ := cast_block_admissible (c.agreement m p q hsched) _ (r.valid.1 _)
          have hExt' : ACBlock.extension b.S b'.R r.M := cast_block_extend (c.agreement m p q hsched) _ _ (hex _ hlt)
          have hquot : QuotientStep c.η b' D' (constructionChain c t)
              (constructionChain c (t + 1)) := by
            rw [htm, constructionChain_before_quotient c hsched,
              constructionChain_after_quotient c hsched]
            exact c.quotient m p q hsched
          obtain ⟨W,hW,hWadj,hWres⟩ := extend_earlier_quotient_lift b' b hb' hb r.κ_pos
            hm c.η_pos.le c.small (hBmin t) hExt' hquot (Ft (t + 1) ht)
            (hFt _ ht) A hA hrest
          exact done W hW hWadj hWres
  obtain ⟨A,hA,hAadj,hAg⟩ := hrun T le_rfl
  let res := A.comp (inclusionCLM hT.ge)
  refine ⟨res, ?_, ?_, fun ha x hx => ?_⟩
  · intro x
    have h := hAadj (inclusionCLM hT.ge x)
    have he : inclusionCLM (htarget (show T ≤ T from le_rfl)) (inclusionCLM hT.ge x) = x :=
      Subtype.ext rfl
    change b.adjoint (res x).val = _
    exact h.trans (congrArg F he)
  · exact ((A.opNorm_comp_le _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (inclusionCLM_norm_le _))).trans (hA.trans (hBmax T))
  · exact hAg ha (hilbertTime_lt_quotientTime_origin hfirst.1) (inclusionCLM hT.ge x) hx

theorem lemma41 : ScalarPlusNuclear.Lemma41 := by
  intro r X _ _ _ c j n i k hfirst F hF
  let e := c.entries i k
  let D := e.operator (c.J i)
  let G := Set.range D
  let active := c.idx n i k = j ∧ e.U.isSome = true ∧ KillsRange D F
  have hGraph : active → ∃ (L : Hilb ℝ (r.dim j) →L[ℝ] X)
      (U : Hilb ℝ (r.dim j) →L[ℝ] Hilb ℝ (2 * i)),
      GraphPair (c.E i) L U ∧ G = Set.range (L + (c.J i).comp U) := by
    intro ha
    have hd : r.dim j = e.d := by rw [← ha.1]; exact c.agreement n i k hfirst.1
    have ha' := ha.2.1
    have hallowed := (c.lists i hfirst.1.1).1 k
    change e.allowed (c.E i) at hallowed
    cases hU : e.U with
    | none => simp [hU] at ha'
    | some U =>
      have hGp : GraphPair (c.E i) e.L U := by simpa only [Entry.allowed, hU] using hallowed
      have hG : G = Set.range (e.L + (c.J i).comp U) := by simp only [G,D,Entry.operator,hU]
      rw [hG]
      exact reindex_graph hd e.L U (c.J i) hGp
  obtain ⟨A,hA,hAfilled,hAg⟩ := lift_before c hfirst (r.block j) (r.valid.1 j)
    (fun l hl => (r.valid.2 l j hl).1) F hF G active hGraph (fun ha => ha.2.2)
  exact ⟨A,hA,hAfilled, fun hij hsome hzero => hAg ⟨hij,hsome,hzero⟩⟩

end ScalarPlusNuclear.Proofs

end

-- GraphDistances
noncomputable section

open Metric
namespace ScalarPlusNuclear.Proofs

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem distance_from_trace {d : ℕ} (D : Hilb ℝ d →L[ℝ] X)
    (T : X →L[ℝ] X) (K : ℝ)
    (ht : ∀ F : X →L[ℝ] Hilb ℝ d, CoordinateBound F → F.comp D = 0 → TraceBound D T F K) :
    Real.sqrt (∑ a : Fin d, infDist (T (D (unitVec ℝ a))) (Set.range D) ^ 2) ≤ K * ‖T‖ := by
  let G := LinearMap.range D.toLinearMap
  have : FiniteDimensional ℝ G := by dsimp [G]; infer_instance
  have : IsClosed (G : Set X) := G.closed_of_finiteDimensional
  let Q : X →L[ℝ] X ⧸ G := G.mkQL
  have hQ : ‖Q‖ ≤ 1 := Q.opNorm_le_bound zero_le_one fun x =>
    (Submodule.Quotient.norm_mk_le G x).trans_eq (one_mul _).symm
  have hnorm (x : X) : ‖Q x‖ = infDist x (Set.range D) :=
    QuotientAddGroup.norm_mk x
  obtain ⟨F, hF, htest⟩ := exists_coordinate_test
    (fun a : Fin d => Q (T (D (unitVec ℝ a))))
  have hbound : CoordinateBound (F.comp Q) := by
    refine (Finset.sum_le_sum fun a _ => ?_).trans hF
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [← ContinuousLinearMap.comp_assoc]
    exact (((EuclideanSpace.proj a).comp F).opNorm_comp_le Q).trans
      (mul_le_of_le_one_right (norm_nonneg _) hQ)
  have hkill : (F.comp Q).comp D = 0 := by
    ext x
    have hz : Q (D x) = 0 := (Submodule.Quotient.mk_eq_zero G).mpr ⟨x, rfl⟩
    simp [hz]
  have h := ht (F.comp Q) hbound hkill
  rw [TraceBound, trace_eq_sum_coordinates] at h
  change |∑ a : Fin d, F (Q (T (D (unitVec ℝ a)))) a| ≤ K * ‖T‖ at h
  rw [htest] at h
  simpa only [hnorm, abs_of_nonneg (Real.sqrt_nonneg _)] using h

private theorem infDist_range_le_norm {d : ℕ} (D : Hilb ℝ d →L[ℝ] X) (x : X) :
    infDist x (Set.range D) ≤ ‖x‖ := by
  rw [← dist_zero_right]
  apply infDist_le_dist_of_mem
  exact ⟨0, map_zero _⟩

private theorem graphDist_compare {d : ℕ} (D D' : Hilb ℝ d →L[ℝ] X)
    (hD' : ∀ h, ‖h‖ ≤ ‖D' h‖) (x x' : X) :
    infDist x (Set.range D) ≤
      infDist x' (Set.range D') + ‖x - x'‖ + ‖D - D'‖ * (2 * ‖x'‖) := by
  have hδ : 0 < 1 + ‖D - D'‖ := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ := ε / (1 + ‖D - D'‖)
  have hδpos : 0 < δ := div_pos hε hδ
  obtain ⟨_, ⟨h,rfl⟩, hnear⟩ := (infDist_lt_iff
    (show (Set.range D').Nonempty from ⟨D' 0, 0, rfl⟩)).mp
      (lt_add_of_pos_right (infDist x' (Set.range D')) hδpos)
  rw [dist_eq_norm] at hnear
  have hhl : ‖h‖ ≤ 2 * ‖x'‖ + δ := by
    have H := norm_sub_le x' (x' - D' h)
    rw [sub_sub_cancel] at H
    linarith [hD' h, infDist_range_le_norm D' x']
  have h1 := norm_sub_le (x - D' h) (D h - D' h)
  rw [sub_sub_sub_cancel_right] at h1
  have h2 := norm_sub_le (x - x') (D' h - x')
  rw [sub_sub_sub_cancel_right, norm_sub_rev (D' h)] at h2
  have h3 : ‖D h - D' h‖ ≤ ‖D - D'‖ * (2 * ‖x'‖ + δ) := by
    have H := (D - D').le_opNorm h
    change ‖D h - D' h‖ ≤ _ at H
    exact H.trans (mul_le_mul_of_nonneg_left hhl (norm_nonneg _))
  have h4 : δ * (1 + ‖D - D'‖) = ε := div_mul_cancel₀ _ hδ.ne'
  have h5 := infDist_le_dist_of_mem (show D h ∈ Set.range D from ⟨h,rfl⟩)
    (x := x)
  rw [dist_eq_norm] at h5
  nlinarith

private theorem unitVec_norm {d : ℕ} (a : Fin d) : ‖unitVec ℝ a‖ = 1 := by
  simp [unitVec]

private theorem graph_bounds {r : ACRun} (c : Construction r X) {n d : ℕ} (hn : 0 < n)
    {L : Hilb ℝ d →L[ℝ] X} {U : Hilb ℝ d →L[ℝ] Hilb ℝ (2 * n)}
    (hG : GraphPair (c.E n) L U) :
    let D := L + (c.J n).comp U
    ‖D‖ ≤ 2 ∧ ∀ h, ‖h‖ ≤ ‖D h‖ := by
  dsimp only
  have hnorm (h : Hilb ℝ d) : ‖(L + (c.J n).comp U) h‖ = ‖L h‖ + ‖h‖ := by
    change ‖L h + c.J n (U h)‖ = _
    rw [c.hilbertSum n hn _ (hG.2.2.1.2 h), hG.2.2.2]
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun h => ?_, fun h => ?_⟩
  · rw [hnorm]
    linarith [L.le_of_opNorm_le hG.2.2.1.1 h]
  · rw [hnorm]
    exact le_add_of_nonneg_left (norm_nonneg _)

private theorem graph_dist_bound {d : ℕ} (D : Hilb ℝ d →L[ℝ] X) (hD : ‖D‖ ≤ 2)
    (T : X →L[ℝ] X) (i : Fin d) :
    infDist (T (D (unitVec ℝ i))) (Set.range D) ≤ 2 * ‖T‖ := by
  refine (infDist_range_le_norm _ _).trans ((T.le_opNorm _).trans ?_)
  have h := D.le_of_opNorm_le hD (unitVec ℝ i)
  rw [unitVec_norm, mul_one] at h
  simpa only [mul_comm (‖T‖) (2 : ℝ)] using mul_le_mul_of_nonneg_left h (norm_nonneg T)

theorem corollary52_of_lemma51 (h51 : ScalarPlusNuclear.Lemma51) :
    ScalarPlusNuclear.Corollary52 := by
  intro r X _ _ _ c n d L U hn hG T
  let D := L + (c.J n).comp U
  change Real.sqrt (∑ a : Fin d, infDist (T (D (unitVec ℝ a))) (Set.range D) ^ 2) ≤ _
  have hK : 0 ≤ c.K := by
    unfold Construction.K ACRun.B
    have := r.M_ge
    have := r.κ_pos
    have := c.η_pos
    positivity
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg hK (norm_nonneg _), le_of_forall_pos_le_add fun ε hε => ?_⟩
  let B := 1 + 40 * (d : ℝ) * ‖T‖ ^ 2
  have hB : 0 < B := by unfold B; positivity
  let δ := ε / B
  have hδ : 0 < δ := div_pos hε hB
  obtain ⟨k, L', U', hk, hL', hU'⟩ := (c.lists n hn).2.1 d L U hG δ hδ
  let D' := L' + (c.J n).comp U'
  have hG' : GraphPair (c.E n) L' U' := by
    have H := (c.lists n hn).1 k
    rw [hk] at H
    exact H
  have htrace := (h51 r X c n k hn).1
  have hlisted : ∀ F : X →L[ℝ] Hilb ℝ d, CoordinateBound F →
      F.comp D' = 0 → TraceBound D' T F c.K := by
    rw [hk] at htrace
    exact htrace rfl T
  have hsum := (Real.sqrt_le_iff.mp (distance_from_trace D' T c.K hlisted)).2
  have hJ : ‖c.J n‖ ≤ 1 := (c.J n).opNorm_le_bound zero_le_one fun h => by
    simpa using (c.hilbertSum n hn 0 (c.E n).zero_mem h).le
  have hDdif : ‖D - D'‖ ≤ 2 * δ := by
    have heq : D - D' = (L - L') + (c.J n).comp (U - U') := by
      ext x
      change L x + c.J n (U x) - (L' x + c.J n (U' x)) =
        L x - L' x + c.J n (U x - U' x)
      rw [map_sub]
      abel
    rw [heq]
    have h := ((c.J n).opNorm_comp_le (U - U')).trans
      (mul_le_of_le_one_left (norm_nonneg _) hJ)
    linarith [norm_add_le (L - L') ((c.J n).comp (U - U'))]
  have hD := (graph_bounds c hn hG).1
  obtain ⟨hD'norm, hD'lower⟩ := graph_bounds c hn hG'
  let t := ‖T‖
  let distD (a : Fin d) := infDist (T (D (unitVec ℝ a))) (Set.range D)
  let distD' (a : Fin d) := infDist (T (D' (unitVec ℝ a))) (Set.range D')
  have hcomp (a : Fin d) : distD a ≤ distD' a + 10 * t * δ := by
    let e := unitVec ℝ a
    have hcol : ‖T (D e) - T (D' e)‖ ≤ t * ‖D - D'‖ := by
      rw [← map_sub]
      apply (T.le_opNorm _).trans
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simpa only [sub_apply, e, unitVec_norm, mul_one] using
        (D - D').le_opNorm e
    have hz' : ‖T (D' e)‖ ≤ 2 * t := by
      refine (T.le_opNorm _).trans ?_
      have h := D'.le_of_opNorm_le hD'norm e
      have he : ‖e‖ = 1 := unitVec_norm a
      rw [he, mul_one] at h
      simpa only [t, mul_comm (‖T‖) (2 : ℝ)] using
        mul_le_mul_of_nonneg_left h (norm_nonneg T)
    have hlast := mul_le_mul (show ‖D - D'‖ ≤ 2 * δ from hDdif)
      (show 2 * ‖T (D' e)‖ ≤ 4 * t by linarith) (by positivity) (by positivity)
    have hcol' := hcol.trans (mul_le_mul_of_nonneg_left hDdif (norm_nonneg T))
    have h := graphDist_compare D D' hD'lower (T (D e)) (T (D' e))
    change distD a ≤ distD' a + _ + _ at h
    nlinarith
  have hsq (a : Fin d) : distD a ^ 2 ≤ distD' a ^ 2 + 40 * t ^ 2 * δ := by
    have ha : 0 ≤ distD a := infDist_nonneg
    have ha' : 0 ≤ distD' a := infDist_nonneg
    have hsum_upper : distD a + distD' a ≤ 4 * t := by
      linarith [graph_dist_bound D hD T a, graph_dist_bound D' hD'norm T a]
    have hgap : distD a - distD' a ≤ 10 * t * δ := by linarith [hcomp a]
    have hmul := mul_le_mul hgap hsum_upper (add_nonneg ha ha') (by positivity)
    nlinarith
  have heps : 40 * (d : ℝ) * t ^ 2 * δ ≤ ε := by
    have heq : δ * B = ε := div_mul_cancel₀ _ hB.ne'
    dsimp only [B, t] at heq ⊢
    nlinarith
  change ∑ a : Fin d, distD a ^ 2 ≤ _
  calc
    (∑ a : Fin d, distD a ^ 2) ≤ ∑ a : Fin d, (distD' a ^ 2 + 40 * t ^ 2 * δ) :=
      Finset.sum_le_sum fun a _ => hsq a
    _ = (∑ a : Fin d, distD' a ^ 2) + 40 * (d : ℝ) * t ^ 2 * δ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    _ ≤ (c.K * ‖T‖) ^ 2 + ε := add_le_add hsum heps

end ScalarPlusNuclear.Proofs

end

-- ScalarReduction
noncomputable section

open Filter Topology

namespace ScalarPlusNuclear.Proofs

def columnNorm {d : ℕ} (f : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i, f i ^ 2)

private theorem columnNorm_eq {d : ℕ} (f : Fin d → ℝ) :
    columnNorm f = ‖(WithLp.toLp 2 f : Hilb ℝ d)‖ := by
  unfold columnNorm
  rw [← EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 f : Hilb ℝ d)]
  exact Real.sqrt_sq (norm_nonneg _)

theorem columnNorm_mono {d : ℕ} {f g : Fin d → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) :
    columnNorm f ≤ columnNorm g := by
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
    (sq_le_sq₀ (hf i) ((hf i).trans (hfg i))).2 (hfg i))

theorem columnNorm_add_le {d : ℕ} (f g : Fin d → ℝ) :
    columnNorm (f + g) ≤ columnNorm f + columnNorm g := by
  simp only [columnNorm_eq]
  exact norm_add_le (WithLp.toLp 2 f : Hilb ℝ d) (WithLp.toLp 2 g : Hilb ℝ d)

private theorem columnNorm_mul {d : ℕ} (t : ℝ) (ht : 0 ≤ t) (f : Fin d → ℝ) :
    columnNorm (t • f) = t * columnNorm f := by
  simp only [columnNorm_eq]
  exact (norm_smul t (WithLp.toLp (2 : ENNReal) f : Hilb ℝ d)).trans
    (congrArg (· * _) (Real.norm_of_nonneg ht))

private theorem sum_sq_embedding_le {d m : ℕ} (e : Fin d ↪ Fin m) (f : Fin m → ℝ) :
    ∑ i, (f (e i)) ^ 2 ≤ ∑ i, (f i) ^ 2 := by
  rw [← Finset.sum_map Finset.univ e (fun i => (f i) ^ 2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => sq_nonneg _

private theorem extendByZero_value {d m : ℕ} (e : Fin d ↪ Fin m) (x : Hilb ℝ d)
    (i : Fin d) : (padded e x) (e i) = x i := by
  rw [padded_coord]
  simp [e.injective.eq_iff]

private theorem norm_le_of_disjoint_embeddings {d m : ℕ} (e₁ e₂ : Fin d ↪ Fin m)
    (he : ∀ i, e₁ i ∉ Set.range e₂) (h₁ h₂ : Hilb ℝ d) :
    ‖h₁‖ ≤ ‖padded e₁ h₁ -
      padded e₂ h₂‖ := by
  let x := padded e₁ h₁ -
    padded e₂ h₂
  have hx : ∀ i, x (e₁ i) = h₁ i := by
    intro i
    change (padded e₁ h₁) (e₁ i) -
      (padded e₂ h₂) (e₁ i) = _
    rw [extendByZero_value, padded_outside (he i), sub_zero]
  change ‖h₁‖ ≤ ‖x‖
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  simpa only [hx] using sum_sq_embedding_le e₁ (WithLp.ofLp x)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem norm_le_infDistances {d : ℕ} (D₁ D₂ : Hilb ℝ d →L[ℝ] X)
    (hsep : ∀ h₁ h₂, ‖D₁ h₁‖ ≤ 2 * ‖D₁ h₁ - D₂ h₂‖) (x : X) :
    ‖x‖ ≤ 3 * Metric.infDist x (Set.range D₁) + 2 * Metric.infDist x (Set.range D₂) := by
  let a := Metric.infDist x (Set.range D₁)
  let b := Metric.infDist x (Set.range D₂)
  have hdist (h₁ h₂ : Hilb ℝ d) : ‖x‖ ≤ 3 * dist x (D₁ h₁) + 2 * dist x (D₂ h₂) := by
    have h₁' : ‖x‖ ≤ ‖x - D₁ h₁‖ + ‖D₁ h₁‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x - D₁ h₁) (D₁ h₁)
    have h₂' : ‖D₁ h₁ - D₂ h₂‖ ≤ ‖x - D₁ h₁‖ + ‖x - D₂ h₂‖ := by
      simpa only [← dist_eq_norm] using dist_triangle_left (D₁ h₁) (D₂ h₂) x
    rw [dist_eq_norm, dist_eq_norm]
    linarith [hsep h₁ h₂]
  have hfirst (h₂ : Hilb ℝ d) : (‖x‖ - 2 * dist x (D₂ h₂)) / 3 ≤ a := by
    refine (Metric.le_infDist (Set.range_nonempty D₁)).2 ?_
    rintro _ ⟨h₁, rfl⟩
    linarith [hdist h₁ h₂]
  have hsecond : (‖x‖ - 3 * a) / 2 ≤ b := by
    refine (Metric.le_infDist (Set.range_nonempty D₂)).2 ?_
    rintro _ ⟨h₂, rfl⟩
    linarith [hfirst h₂]
  change ‖x‖ ≤ 3 * a + 2 * b
  linarith

private theorem shifted_graph_distance {d : ℕ} (L B : Hilb ℝ d →L[ℝ] X)
    (T : X →L[ℝ] X) (a : ℝ) (u : Hilb ℝ d) :
    let S := T - a • ContinuousLinearMap.id ℝ X
    let D := L + B
    Metric.infDist (S (L u)) (Set.range D) ≤
      Metric.infDist (T (D u)) (Set.range D) + ‖S (B u)‖ := by
  dsimp only
  let S := T - a • ContinuousLinearMap.id ℝ X
  let D := L + B
  let x := S (L u)
  change Metric.infDist x (Set.range D) ≤ Metric.infDist (T (D u)) (Set.range D) + ‖S (B u)‖
  have h : Metric.infDist x (Set.range D) - ‖S (B u)‖ ≤ Metric.infDist (T (D u)) (Set.range D) := by
    refine (Metric.le_infDist (Set.range_nonempty D)).2 ?_
    rintro z ⟨v, rfl⟩
    have hs : x - D (v - a • u) = (T (D u) - D v) - S (B u) := by
      simp only [x, D, S, map_sub, map_smul, add_apply,
        sub_apply, smul_apply, ContinuousLinearMap.id_apply,
        map_add, smul_add]
      abel
    have h₁ := Metric.infDist_le_dist_of_mem (Set.mem_range_self (v - a • u) (f := D))
      (x := x)
    rw [dist_eq_norm, hs] at h₁
    rw [dist_eq_norm]
    linarith [norm_sub_le (T (D u) - D v) (S (B u))]
  linarith

/-- The scalar estimate on a Hilbert summand controls all contractions into the same stage. -/
theorem summing_bound_at_stage [CompleteSpace X] (h52 : ScalarPlusNuclear.Corollary52)
    {r : ACRun} (c : Construction r X) (T : X →L[ℝ] X) {n : ℕ} (hn : 0 < n)
    {a : ℝ}
    (ha : Real.sqrt (∑ i : Fin (2 * n), ‖(T - a • ContinuousLinearMap.id ℝ X)
      (c.J n (unitVec ℝ i))‖ ^ 2) ≤ 17 * c.K * ‖T‖)
    {d : ℕ} (hd : d ≤ n) (L : Hilb ℝ d →L[ℝ] X) (hL : IsContractionInto (c.E n) L) :
    Real.sqrt (∑ i : Fin d, ‖(T - a • ContinuousLinearMap.id ℝ X) (L (unitVec ℝ i))‖ ^ 2) ≤
      90 * c.K * ‖T‖ := by
  have hK : 0 ≤ c.K := by
    unfold Construction.K ACRun.B
    have hM := r.M_ge
    have hκ := r.κ_pos
    have hη := c.η_pos
    positivity
  by_cases hd₀ : d = 0
  · subst d
    simp
    positivity
  let e₁ : Fin d ↪ Fin (2 * n) := Fin.castLEEmb (by omega)
  let e₂ : Fin d ↪ Fin (2 * n) :=
    ⟨fun i => ⟨i.val + n, by have := i.isLt; omega⟩,
      fun i j h => Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))⟩
  let U (e : Fin d ↪ Fin (2 * n)) := padded e
  let B (e : Fin d ↪ Fin (2 * n)) := (c.J n).comp (U e).toContinuousLinearMap
  let D (e : Fin d ↪ Fin (2 * n)) := L + B e
  let S := T - a • ContinuousLinearMap.id ℝ X
  let x := fun i : Fin d => S (L (unitVec ℝ i))
  let δ (e : Fin d ↪ Fin (2 * n)) := fun i : Fin d => Metric.infDist (x i) (Set.range (D e))
  have hsep (h₁ h₂ : Hilb ℝ d) : ‖D e₁ h₁‖ ≤ 2 * ‖D e₁ h₁ - D e₂ h₂‖ := by
    have he (i : Fin d) : e₁ i ∉ Set.range e₂ := by
      rintro ⟨j, hj⟩
      have hj' : j.val + n = i.val := congrArg Fin.val hj
      have hi := i.isLt
      omega
    have hUd := norm_le_of_disjoint_embeddings e₁ e₂ he h₁ h₂
    have hloc : D e₁ h₁ - D e₂ h₂ = L (h₁ - h₂) + c.J n (U e₁ h₁ - U e₂ h₂) := by
      simp only [D, B, add_apply, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, map_sub]
      abel
    rw [hloc, c.hilbertSum n hn _ (hL.2 _)]
    change ‖L h₁ + c.J n (U e₁ h₁)‖ ≤ 2 * (‖L (h₁ - h₂)‖ + ‖U e₁ h₁ - U e₂ h₂‖)
    rw [c.hilbertSum n hn _ (hL.2 _), (U e₁).norm_map]
    have hcon : ‖L h₁‖ ≤ ‖h₁‖ :=
      (L.le_opNorm h₁).trans (by simpa using mul_le_mul_of_nonneg_right hL.1 (norm_nonneg h₁))
    linarith [norm_nonneg (L (h₁ - h₂))]
  have hδ (e : Fin d ↪ Fin (2 * n)) : columnNorm (δ e) ≤ 18 * c.K * ‖T‖ := by
    have hg : GraphPair (c.E n) L (U e).toContinuousLinearMap :=
      ⟨Nat.pos_of_ne_zero hd₀, by omega, hL, (U e).norm_map⟩
    let p (i : Fin d) := Metric.infDist (T (D e (unitVec ℝ i))) (Set.range (D e))
    let q (i : Fin d) := ‖S (B e (unitVec ℝ i))‖
    have hp : columnNorm p ≤ c.K * ‖T‖ := h52 r X c n d L (U e).toContinuousLinearMap hn hg T
    have hq : columnNorm q ≤ 17 * c.K * ‖T‖ := by
      have he (i : Fin d) : U e (unitVec ℝ i) = unitVec ℝ (e i) :=
        padded_unit e i
      apply le_trans _ ha
      apply Real.sqrt_le_sqrt
      simpa only [q, B, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, he]
        using sum_sq_embedding_le e (fun i : Fin (2 * n) => ‖S (c.J n (unitVec ℝ i))‖)
    have hmono : columnNorm (δ e) ≤ columnNorm (p + q) :=
      columnNorm_mono (fun _ => Metric.infDist_nonneg)
        (fun i => shifted_graph_distance L (B e) T a (unitVec ℝ i))
    linarith [columnNorm_add_le p q]
  have hfinal : columnNorm (fun i => ‖x i‖) ≤ columnNorm ((3 : ℝ) • δ e₁ + (2 : ℝ) • δ e₂) :=
    columnNorm_mono (fun _ => norm_nonneg _) (fun i => norm_le_infDistances _ _ hsep (x i))
  change columnNorm (fun i => ‖x i‖) ≤ _
  have := columnNorm_add_le ((3 : ℝ) • δ e₁) ((2 : ℝ) • δ e₂)
  rw [columnNorm_mul 3 (by norm_num), columnNorm_mul 2 (by norm_num)] at this
  linarith [hδ e₁, hδ e₂]

end ScalarPlusNuclear.Proofs

end

-- CutAverages
noncomputable section

namespace ScalarPlusNuclear.Proofs

private def toggle {ι : Type} [DecidableEq ι] (i : ι) : (ι → Bool) ≃ (ι → Bool) := by
  let flip (f : ι → Bool) (j : ι) := if j = i then !f j else f j
  have hflip : Function.Involutive flip := by
    intro f
    funext j
    by_cases h : j = i <;> simp [flip, h]
  exact ⟨flip, flip, hflip, hflip⟩

/-- The squared entries across a uniformly chosen cut count each off-diagonal entry
once among the four assignments of signs to its two indices. -/
theorem off_diagonal_le_four_mul_cut_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℝ) {C : ℝ}
    (hC : ∀ f : ι → Bool, (∑ k, ∑ i, if f i = true ∧ f k = false then A k i else 0) ≤ C) :
    (∑ k, ∑ i, if i = k then 0 else A k i) ≤ 4 * C := by
  classical
  let N : ℝ := Fintype.card (ι → Bool)
  let cut (k i : ι) (f : ι → Bool) := if f i = true ∧ f k = false then A k i else 0
  have hentry (k i : ι) :
      4 * (∑ f, cut k i f) = N * (if i = k then 0 else A k i) := by
    by_cases e : i = k
    · subst i
      simp [cut]
    · let a := toggle i
      let b := toggle k
      let F := cut k i
      have h₁ : (∑ f, F (a f)) = ∑ f, F f := a.sum_comp F
      have h₂ : (∑ f, F (b f)) = ∑ f, F f := b.sum_comp F
      have h₃ : (∑ f, F (a (b f))) = ∑ f, F f := (b.trans a).sum_comp F
      have h₄ (f : ι → Bool) : F f + F (a f) + F (b f) + F (a (b f)) = A k i := by
        cases hi : f i <;> cases hk : f k <;>
          simp [F, cut, a, b, toggle, e, Ne.symm e, hi, hk]
      rw [if_neg e]
      change 4 * (∑ f, F f) = _
      calc
        _ = (∑ f, F f) + (∑ f, F (a f)) + (∑ f, F (b f)) + ∑ f, F (a (b f)) := by
          rw [h₁, h₂, h₃]
          ring
        _ = ∑ f : ι → Bool, A k i := by simp_rw [← Finset.sum_add_distrib, h₄]
        _ = N * A k i := by simp [N, nsmul_eq_mul]
  have hcount :
      N * (∑ k, ∑ i, if i = k then 0 else A k i) = 4 * (∑ f, ∑ k, ∑ i, cut k i f) := by
    calc
      _ = ∑ k, ∑ i, N * (if i = k then 0 else A k i) := by simp_rw [Finset.mul_sum]
      _ = ∑ k, ∑ i, 4 * (∑ f, cut k i f) := by simp_rw [hentry]
      _ = 4 * (∑ k, ∑ i, ∑ f, cut k i f) := by simp_rw [Finset.mul_sum]
      _ = 4 * (∑ k, ∑ f, ∑ i, cut k i f) := by
        congr 1
        exact Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
      _ = 4 * (∑ f, ∑ k, ∑ i, cut k i f) := congrArg (4 * ·) Finset.sum_comm
  have hcuts : (∑ f, ∑ k, ∑ i, cut k i f) ≤ N * C := by
    simpa [N, nsmul_eq_mul] using
      Finset.sum_le_sum (s := (Finset.univ : Finset (ι → Bool))) (fun f _ => hC f)
  have hN : 0 < N := by
    change (0 : ℝ) < (Fintype.card (ι → Bool) : ℝ)
    exact_mod_cast Fintype.card_pos (α := ι → Bool)
  apply le_of_mul_le_mul_left ?_ hN
  rw [hcount]
  calc
    _ ≤ 4 * (N * C) := mul_le_mul_of_nonneg_left hcuts (by norm_num)
    _ = N * (4 * C) := by ring

end ScalarPlusNuclear.Proofs

end

-- DiagonalApproximation
noncomputable section

namespace ScalarPlusNuclear.Proofs

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem exists_nearest_coordinate {m : ℕ} (J : Hilb ℝ m →ₗᵢ[ℝ] X) (x : X) :
    ∃ y, ‖y‖ ≤ 2 * ‖x‖ ∧ ‖x - J y‖ = Metric.infDist x (Set.range J) := by
  let K := J '' Metric.closedBall (0 : Hilb ℝ m) (2 * ‖x‖)
  have hK : IsCompact K := (isCompact_closedBall _ _).image J.continuous
  have h0 : (0 : X) ∈ K := ⟨0, by simp [Metric.mem_closedBall, dist_self], map_zero _⟩
  obtain ⟨z, ⟨y, hy, rfl⟩, hdist⟩ := hK.exists_infDist_eq_dist ⟨0, h0⟩ x
  have hy' : ‖y‖ ≤ 2 * ‖x‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  refine ⟨y, hy', ?_⟩
  rw [← dist_eq_norm, ← hdist]
  refine le_antisymm ?_ (Metric.infDist_le_infDist_of_subset (Set.image_subset_range _ _) ⟨0, h0⟩)
  refine (Metric.le_infDist (Set.range_nonempty J)).2 ?_
  rintro _ ⟨v, rfl⟩
  by_cases hv : ‖v‖ ≤ 2 * ‖x‖
  · exact Metric.infDist_le_dist_of_mem ⟨v, by simpa [Metric.mem_closedBall, dist_eq_norm] using hv, rfl⟩
  · have hx : Metric.infDist x K ≤ ‖x‖ := by
      simpa only [dist_zero_right] using Metric.infDist_le_dist_of_mem h0 (x := x)
    have hJv : ‖v‖ ≤ dist x (J v) + ‖x‖ := by
      rw [← J.norm_map, dist_eq_norm, norm_sub_rev]
      simpa only [sub_add_cancel] using norm_add_le (J v - x) x
    linarith

private theorem partial_sq_le {m : ℕ} (s : Fin m → Bool) (x y : Hilb ℝ m)
    (hy : ∀ k, s k = false → y k = 0) :
    Real.sqrt (∑ k, if s k = false then (x k) ^ 2 else 0) ≤ ‖x - y‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (x - y)), EuclideanSpace.real_norm_sq_eq]
  apply Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => ?_)
  by_cases hs : s k = false
  · simp [hs, hy k hs]
  · simp only [if_neg hs]
    exact sq_nonneg _

/-- The graph estimates for coordinate subspaces force a diagonal approximation
on each stage Hilbert space, with the column error bounded by (5K|T|). -/
theorem diagonal_approx_at_stage [CompleteSpace X] (h52 : ScalarPlusNuclear.Corollary52)
    {r : ACRun} (c : Construction r X) (T : X →L[ℝ] X) {n : ℕ} (hn : 0 < n) :
    ∃ a : Fin (2 * n) → ℝ, (∀ i, |a i| ≤ 2 * ‖T‖) ∧
      columnNorm (fun i => ‖T (c.J n (unitVec ℝ i)) - a i • c.J n (unitVec ℝ i)‖) ≤
        5 * c.K * ‖T‖ := by
  classical
  let J : Hilb ℝ (2 * n) →ₗᵢ[ℝ] X :=
    ⟨(c.J n).toLinearMap, fun h => by simpa using c.hilbertSum n hn 0 (c.E n).zero_mem h⟩
  let u := fun i : Fin (2 * n) => J (unitVec ℝ i)
  let b := c.K * ‖T‖
  have hb : 0 ≤ b := by
    dsimp [b, Construction.K, ACRun.B]
    have hM := r.M_ge
    have hκ := r.κ_pos
    have hη := c.η_pos
    positivity
  choose A hA hAr using fun i => exists_nearest_coordinate J (T (u i))
  let v := fun i : Fin (2 * n) => ‖T (u i) - J (A i)‖
  have hv : columnNorm v ≤ b := by
    let I := ContinuousLinearMap.id ℝ (Hilb ℝ (2 * n))
    have hp : GraphPair (c.E n) 0 I := ⟨by omega, le_rfl, ⟨by simp, by simp⟩, by simp [I]⟩
    have h52' := h52 r X c n (2 * n) 0 I hn hp T
    rw [columnNorm]
    simp only [v, hAr]
    simpa only [zero_add, ContinuousLinearMap.comp_id, I] using! h52'
  have hcut (s : Fin (2 * n) → Bool) :
      (∑ k, ∑ i, if s i = true ∧ s k = false then ((A i) k) ^ 2 else 0) ≤ (2 * b) ^ 2 := by
    let σ := {i : Fin (2 * n) // s i = true}
    let d := Fintype.card σ
    let e₀ := (Fintype.equivFin σ).symm
    let e : Fin d ↪ Fin (2 * n) := e₀.toEmbedding.trans (Function.Embedding.subtype _)
    let U : Hilb ℝ d →ₗᵢ[ℝ] Hilb ℝ (2 * n) := padded e
    let D := J.toContinuousLinearMap.comp U.toContinuousLinearMap
    let q (i : Fin (2 * n)) := Real.sqrt (∑ k, if s k = false then ((A i) k) ^ 2 else 0)
    have hq_nonneg (i : Fin (2 * n)) :
        0 ≤ ∑ k, if s k = false then ((A i) k) ^ 2 else 0 :=
      Finset.sum_nonneg (fun k _ => by split <;> positivity)
    have hd : d ≤ 2 * n := by simpa [d, σ] using Fintype.card_subtype_le (fun i => s i = true)
    have hD (j : Fin d) : D (unitVec ℝ j) = u (e j) := by
      change J (U (unitVec ℝ j)) = _
      exact congrArg J (padded_unit e j)
    have hp (j : Fin d) : q (e j) ≤ Metric.infDist (T (u (e j))) (Set.range D) + v (e j) := by
      have hpart : q (e j) ≤ Metric.infDist (J (A (e j))) (Set.range D) := by
        refine (Metric.le_infDist (Set.range_nonempty D)).2 ?_
        rintro _ ⟨h, rfl⟩
        rw [dist_eq_norm]
        change q (e j) ≤ ‖J (A (e j)) - J (U h)‖
        rw [← map_sub, J.norm_map]
        refine partial_sq_le s (A (e j)) (U h) fun k hk => ?_
        apply padded_outside
        rintro ⟨i, rfl⟩
        have hsi : s (e i) = true := (e₀ i).2
        simp [hsi] at hk
      apply hpart.trans
      have hh := Metric.infDist_le_infDist_add_dist (x := J (A (e j)))
        (y := T (u (e j))) (s := Set.range D)
      rw [dist_eq_norm, norm_sub_rev] at hh
      exact hh
    let f (j : Fin d) := Metric.infDist (T (u (e j))) (Set.range D)
    let v' (j : Fin d) := v (e j)
    have hf : columnNorm f ≤ b := by
      by_cases hd₀ : d = 0
      · have hzero : (∑ i : Fin d, f i ^ 2) = 0 :=
          Finset.sum_eq_zero fun i _ => False.elim (by have := i.isLt; omega)
        rw [columnNorm, hzero, Real.sqrt_zero]
        exact hb
      · have hgp : GraphPair (c.E n) 0 U.toContinuousLinearMap :=
          ⟨Nat.pos_of_ne_zero hd₀, hd, ⟨by simp, by simp⟩, U.norm_map⟩
        have h := h52 r X c n d 0 U.toContinuousLinearMap hn hgp T
        simp only [zero_add] at h
        change columnNorm (fun j => Metric.infDist (T (D (unitVec ℝ j))) (Set.range D)) ≤ b at h
        simpa only [hD, f] using h
    have hv' : columnNorm v' ≤ b := by
      apply le_trans _ hv
      apply Real.sqrt_le_sqrt
      change (∑ i, (v (e i)) ^ 2) ≤ ∑ i, (v i) ^ 2
      rw [← Finset.sum_map Finset.univ e (fun i => (v i) ^ 2)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    have hq : columnNorm (q ∘ e) ≤ 2 * b := by
      have hmono : columnNorm (q ∘ e) ≤ columnNorm (f + v') :=
        columnNorm_mono (fun _ => Real.sqrt_nonneg _) hp
      linarith [columnNorm_add_le f v']
    have hsum :
        (∑ j : Fin d, (q (e j)) ^ 2) =
          ∑ k, ∑ i, if s i = true ∧ s k = false then ((A i) k) ^ 2 else 0 := by
      have hs₁ : (∑ j : Fin d, (q (e j)) ^ 2) = ∑ j : σ, (q j.val) ^ 2 :=
        Equiv.sum_comp e₀ (fun j : σ => (q j.val) ^ 2)
      rw [hs₁, Finset.sum_comm]
      simp_rw [q, Real.sq_sqrt (hq_nonneg _)]
      calc
        _ = ∑ i with s i = true, ∑ k, if s k = false then ((A i) k) ^ 2 else 0 :=
          (Finset.sum_subtype _ (by simp) _).symm
        _ = ∑ i, if s i = true then (∑ k, if s k = false then ((A i) k) ^ 2 else 0) else 0 :=
          Finset.sum_filter _ _
        _ = _ := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          by_cases h : s i = true <;> simp [h]
    exact hsum ▸ ((Real.sqrt_le_iff).mp hq).2
  have hoff := off_diagonal_le_four_mul_cut_bound (fun k i => ((A i) k) ^ 2) hcut
  let a (i : Fin (2 * n)) := A i i
  let v' (i : Fin (2 * n)) := ‖A i - a i • unitVec ℝ i‖
  have hv' : columnNorm v' ≤ 4 * b := by
    have hs (i : Fin (2 * n)) : v' i ^ 2 = ∑ k, if i = k then 0 else ((A i) k) ^ 2 := by
      dsimp only [v']
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      change ((A i) k - a i * (unitVec ℝ i) k) ^ 2 = _
      by_cases hk : i = k
      · subst k
        simp [a, unitVec, EuclideanSpace.single]
      · simp [a, hk, unitVec, EuclideanSpace.single]
    unfold columnNorm
    simp_rw [hs]
    rw [Finset.sum_comm]
    exact (Real.sqrt_le_iff).2 ⟨by positivity, by linarith only [hoff]⟩
  refine ⟨a, fun i => ?_, ?_⟩
  · have hau : |a i| ≤ ‖A i‖ := by simpa only [a, Real.norm_eq_abs] using PiLp.norm_apply_le (A i) i
    have hui : ‖u i‖ = 1 := by simp [u, unitVec, EuclideanSpace.single]
    exact hau.trans ((hA i).trans (by linarith [(T.le_opNorm (u i)).trans_eq (by rw [hui, mul_one])]))
  · let w (i : Fin (2 * n)) := ‖T (u i) - a i • u i‖
    have hmono : columnNorm w ≤ columnNorm (v + v') := by
      refine columnNorm_mono (fun _ => norm_nonneg _) fun i => ?_
      change ‖T (u i) - a i • u i‖ ≤ ‖T (u i) - J (A i)‖ + ‖A i - a i • unitVec ℝ i‖
      rw [← J.norm_map (A i - a i • unitVec ℝ i), map_sub, map_smul]
      simpa only [← dist_eq_norm] using dist_triangle (T (u i)) (J (A i)) (a i • u i)
    change columnNorm w ≤ _
    dsimp only [b] at hv hv'
    linarith [columnNorm_add_le v v']

end ScalarPlusNuclear.Proofs

end

-- PairGeometry
noncomputable section

open scoped RealInnerProductSpace

namespace ScalarPlusNuclear.Proofs

private theorem unit_inner {d : ℕ} (i j : Fin d) :
    ⟪unitVec ℝ i, unitVec ℝ j⟫ = if i = j then 1 else 0 := by
  simpa only [EuclideanSpace.basisFun_apply, unitVec] using
    (orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal i j)

private def pairFactor : ℝ := (Real.sqrt 2)⁻¹

private theorem pairFactor_pos : 0 < pairFactor := by unfold pairFactor; positivity

private theorem pairFactor_sq : pairFactor ^ 2 = 1 / 2 := by
  rw [pairFactor, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem pair_sums_sq_le {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x y : X) : ‖pairFactor • (x + y)‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have h₁ : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (norm_add_le x y)
  rw [norm_smul, Real.norm_of_nonneg pairFactor_pos.le, mul_pow, pairFactor_sq]
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

private theorem orthonormal_pairs {n m : ℕ} (l r : Fin n ↪ Fin m) (h : ∀ i j, l i ≠ r j) :
    let plus (i : Fin n) := pairFactor • (unitVec ℝ (l i) + unitVec ℝ (r i))
    let minus (i : Fin n) := pairFactor • (unitVec ℝ (l i) - unitVec ℝ (r i))
    Orthonormal ℝ plus ∧ Orthonormal ℝ minus ∧ ∀ i j, ⟪minus i, plus j⟫ = 0 := by
  have hl : ∀ i j, (l i = l j) ↔ i = j := fun _ _ => l.injective.eq_iff
  have hr : ∀ i j, (r i = r j) ↔ i = j := fun _ _ => r.injective.eq_iff
  have h' (i j : Fin n) : r i ≠ l j := Ne.symm (h j i)
  dsimp only
  refine ⟨orthonormal_iff_ite.mpr (fun i j => ?_), orthonormal_iff_ite.mpr (fun i j => ?_), ?_⟩
  · simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
      unit_inner, hl, hr, if_neg (h i j), if_neg (h' i j)]
    split <;> nlinarith [pairFactor_sq]
  · simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
      unit_inner, hl, hr, if_neg (h i j), if_neg (h' i j)]
    split <;> nlinarith [pairFactor_sq]
  · intro i j
    simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_add_right,
      unit_inner, hl, hr, if_neg (h i j), if_neg (h' i j)]
    ring

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A matching of coordinate vectors bounds the pairwise differences of the
diagonal scalars by the graph estimate and their column errors. -/
theorem squared_differences_of_pairs {n m : ℕ} (J : Hilb ℝ m →ₗᵢ[ℝ] X)
    (T : X →L[ℝ] X) (a : Fin m → ℝ) (l r : Fin n ↪ Fin m)
    (hlr : ∀ i j, l i ≠ r j) {B₁ B₂ : ℝ}
    (hgraph : ∀ U : Hilb ℝ n →ₗᵢ[ℝ] Hilb ℝ m,
      columnNorm (fun i => Metric.infDist (T (J (U (unitVec ℝ i))))
        (Set.range (J.comp U))) ≤ B₁)
    (hverr : ∑ i : Fin n, (‖T (J (unitVec ℝ (l i))) - a (l i) • J (unitVec ℝ (l i))‖ ^ 2 +
      ‖T (J (unitVec ℝ (r i))) - a (r i) • J (unitVec ℝ (r i))‖ ^ 2) ≤ B₂ ^ 2)
    (hB₂ : 0 ≤ B₂) :
    (∑ i : Fin n, (a (l i) - a (r i)) ^ 2) ≤ (2 * (B₁ + B₂)) ^ 2 := by
  let plus (i : Fin n) := pairFactor • (unitVec ℝ (l i) + unitVec ℝ (r i))
  let minus (i : Fin n) := pairFactor • (unitVec ℝ (l i) - unitVec ℝ (r i))
  let y (i : Fin n) := pairFactor •
    (a (l i) • unitVec ℝ (l i) + a (r i) • unitVec ℝ (r i))
  obtain ⟨hp, hm, hmp⟩ := orthonormal_pairs l r hlr
  change ∀ i j, ⟪minus i, plus j⟫ = 0 at hmp
  let U := isometryOfOrthonormal plus hp
  let D := J.comp U
  let p (i : Fin n) := Metric.infDist (T (D (unitVec ℝ i))) (Set.range D)
  let q (i : Fin n) := ‖T (D (unitVec ℝ i)) - J (y i)‖
  let s (i : Fin n) := |a (l i) - a (r i)| / 2
  have hu (i : Fin n) : U (unitVec ℝ i) = plus i := isometryOfOrthonormal_unitVec plus hp i
  have hinner (i : Fin n) : ⟪minus i, y i⟫ = (a (l i) - a (r i)) / 2 := by
    simp only [minus, y, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
      inner_add_right, unit_inner, ite_true,
      if_neg (hlr i i), if_neg (Ne.symm (hlr i i))]
    calc
      _ = pairFactor ^ 2 * (a (l i) - a (r i)) := by ring
      _ = _ := by rw [pairFactor_sq]; ring
  have hdist (i : Fin n) : s i ≤ Metric.infDist (J (y i)) (Set.range D) := by
    refine (Metric.le_infDist (Set.range_nonempty D)).2 ?_
    rintro _ ⟨h, rfl⟩
    rw [dist_eq_norm]
    change s i ≤ ‖J (y i) - J (U h)‖
    rw [← map_sub, J.norm_map]
    have hz : ⟪minus i, U h⟫ = 0 := by
      change ⟪minus i, isometryOfOrthonormal plus hp h⟫ = 0
      simp only [isometryOfOrthonormal_apply, inner_sum, real_inner_smul_right, hmp, mul_zero,
        Finset.sum_const_zero]
    have hh := abs_real_inner_le_norm (minus i) (y i - U h)
    rw [inner_sub_right, hz, sub_zero, hinner, hm.1 i, one_mul, abs_div, abs_of_pos (by norm_num : 0 < (2 : ℝ))] at hh
    exact hh
  have hmono : columnNorm s ≤ columnNorm (p + q) := by
    refine columnNorm_mono (fun _ => by dsimp [s]; positivity) fun i => ?_
    have hi := Metric.infDist_le_infDist_add_dist (x := J (y i)) (y := T (D (unitVec ℝ i)))
      (s := Set.range D)
    rw [dist_comm (J (y i)), dist_eq_norm] at hi
    exact (hdist i).trans hi
  have hq : columnNorm q ≤ B₂ := by
    unfold columnNorm
    refine (Real.sqrt_le_iff).2 ⟨hB₂, le_trans ?_ hverr⟩
    apply Finset.sum_le_sum
    intro i _
    have h := pair_sums_sq_le
      (T (J (unitVec ℝ (l i))) - a (l i) • J (unitVec ℝ (l i)))
      (T (J (unitVec ℝ (r i))) - a (r i) • J (unitVec ℝ (r i)))
    have heq : T (D (unitVec ℝ i)) - J (y i) =
      pairFactor • ((T (J (unitVec ℝ (l i))) - a (l i) • J (unitVec ℝ (l i))) +
        (T (J (unitVec ℝ (r i))) - a (r i) • J (unitVec ℝ (r i)))) := by
      change T (J (U (unitVec ℝ i))) - J (y i) = _
      simp only [hu, plus, y, map_smul, map_add, smul_sub, smul_add]
      abel
    simpa only [q, heq] using h
  have hs : columnNorm s ≤ B₁ + B₂ := by
    have hgp : columnNorm p ≤ B₁ := hgraph U
    linarith [hmono, columnNorm_add_le p q]
  have hh := ((Real.sqrt_le_iff).mp hs).2
  simp only [s, div_pow, sq_abs, ← Finset.sum_div] at hh
  nlinarith

end ScalarPlusNuclear.Proofs

end

-- ShiftAverages
noncomputable section

namespace ScalarPlusNuclear.Proofs

/-- A cyclic shift joins each index in the first half with one index in the
second half. Averaging bounds the variance around the overall mean. -/
theorem exists_center_of_shift_bounds {n : ℕ} (hn : 0 < n) (a b : Fin n → ℝ)
    {B C : ℝ} (ha : ∀ i, |a i| ≤ B) (hb : ∀ i, |b i| ≤ B)
    (hshift : ∀ s : Fin n, (∑ i, (a i - b (i + s)) ^ 2) ≤ C) :
    ∃ μ : ℝ, |μ| ≤ B ∧ (∑ i, (a i - μ) ^ 2) + (∑ i, (b i - μ) ^ 2) ≤ C := by
  have : NeZero n := ⟨hn.ne'⟩
  let N : ℝ := n
  have hN : 0 < N := by positivity
  let μ : ℝ := ((∑ i, a i) + (∑ i, b i)) / (2 * N)
  have hbound (f : Fin n → ℝ) (hf : ∀ i, |f i| ≤ B) : |∑ i, f i| ≤ N * B := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa [N, nsmul_eq_mul] using
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ => hf i)
  have habs : |μ| ≤ B := by
    dsimp only [μ]
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * N), div_le_iff₀ (by positivity)]
    linarith [abs_add_le (∑ i, a i) (∑ i, b i), hbound a ha, hbound b hb]
  let p (i : Fin n) := a i - μ
  let q (i : Fin n) := b i - μ
  have hzero : (∑ i, p i) + (∑ j, q j) = 0 := by
    simp only [p, q, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← show N = (n : ℝ) from rfl]
    have hl : μ * (2 * N) = (∑ i, a i) + (∑ i, b i) := by
      dsimp only [μ]
      exact div_mul_cancel₀ _ (by positivity)
    linarith
  have hrot (i : Fin n) : (∑ s, (a i - b (i + s)) ^ 2) = ∑ j, (a i - b j) ^ 2 :=
    Equiv.sum_comp (Equiv.addLeft i) (fun j => (a i - b j) ^ 2)
  have hadd : (∑ i, ∑ j, (a i - b j) ^ 2) ≤ N * C := by
    calc
      _ = ∑ i, ∑ s, (a i - b (i + s)) ^ 2 := Finset.sum_congr rfl fun i _ => (hrot i).symm
      _ = ∑ s, ∑ i, (a i - b (i + s)) ^ 2 := Finset.sum_comm
      _ ≤ N * C := by
        simpa [N, nsmul_eq_mul] using
          Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun s _ => hshift s)
  have hform :
      (∑ i, ∑ j, (a i - b j) ^ 2) =
        N * ((∑ i, (p i) ^ 2) + ∑ j, (q j) ^ 2) - 2 * (∑ i, p i) * (∑ j, q j) := by
    calc
      _ = ∑ i, ∑ j, ((p i) ^ 2 + (q j) ^ 2 - (2 * p i) * q j) := by
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ => ?_)
        dsimp [p, q]
        ring
      _ = _ := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hcross :
            (∑ i, ∑ j, (2 * p i) * q j) = (2 * ∑ i, p i) * ∑ j, q j := by
          simp_rw [← Finset.mul_sum]
          rw [← Finset.sum_mul, ← Finset.mul_sum]
        rw [hcross, ← Finset.mul_sum]
        dsimp only [N]
        ring
  have hprod : (∑ i, p i) * (∑ j, q j) ≤ 0 := by
    have hh : ∑ i, p i = -(∑ j, q j) := by linarith
    rw [hh, neg_mul]
    exact neg_nonpos.mpr (mul_self_nonneg _)
  exact ⟨μ, habs, le_of_mul_le_mul_left (by linarith [hadd, hform]) hN⟩

end ScalarPlusNuclear.Proofs

end

-- StageDensity
noncomputable section

open Filter Topology

namespace ScalarPlusNuclear.Proofs

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Contractions from a fixed finite Euclidean space can be approximated in operator norm
by contractions with image in a single positive stage. -/
theorem finite_stage_contractions_dense {r : ACRun} (c : Construction r X)
    {d : ℕ} (L : Hilb ℝ d →L[ℝ] X) (hL : ‖L‖ ≤ 1) :
    L ∈ closure {M : Hilb ℝ d →L[ℝ] X | ∃ n, 0 < n ∧ IsContractionInto (c.E n) M} := by
  classical
  have hseq (i : Fin d) := mem_closure_iff_seq_limit.mp (c.dense (L (unitVec ℝ i)))
  choose y hy hlim using hseq
  let A (k : ℕ) : Hilb ℝ d →L[ℝ] X :=
    ∑ i, ContinuousLinearMap.smulRightL ℝ (Hilb ℝ d) X (EuclideanSpace.proj i) (y i k)
  have hA : Tendsto A atTop (𝓝 L) := by
    have hsum := tendsto_finsetSum Finset.univ (fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) =>
      (ContinuousLinearMap.smulRightL ℝ (Hilb ℝ d) X (EuclideanSpace.proj i)).continuous.tendsto
        (L (unitVec ℝ i)) |>.comp (hlim i))
    have hrepr :
        (∑ i : Fin d,
          ContinuousLinearMap.smulRightL ℝ (Hilb ℝ d) X (EuclideanSpace.proj i)
            (L (unitVec ℝ i))) = L := by
      ext x
      simp only [sum_apply, ContinuousLinearMap.smulRightL_apply_apply]
      change ∑ i : Fin d, x i • L (unitVec ℝ i) = L x
      have hx : ∑ i : Fin d, x i • unitVec ℝ i = x := by
        simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, unitVec] using
          (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x
      simpa only [map_smul, map_sum] using congrArg L hx
    rw [hrepr] at hsum
    exact hsum
  let b (k : ℕ) : ℝ := max ‖A k‖ 1
  have hb : Tendsto b atTop (𝓝 1) := by
    simpa only [b, max_eq_right hL] using
      hA.norm.max (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop))
  let M (k : ℕ) : Hilb ℝ d →L[ℝ] X := (b k)⁻¹ • A k
  have hM : Tendsto M atTop (𝓝 L) := by
    simpa only [M, Function.comp_apply, inv_one, one_smul] using
      ((tendsto_inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)).comp hb).smul hA
  refine mem_closure_of_tendsto hM (Eventually.of_forall fun k => ?_)
  have hstage : ∀ i : Fin d, ∃ n : ℕ, y i k ∈ c.E (n + 1) := by
    intro i
    obtain ⟨n, hn, hmem⟩ := hy i k
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact ⟨n, hmem⟩
  choose n hn using hstage
  let N := Finset.univ.sup n
  refine ⟨N + 1, Nat.succ_pos _, ?_, ?_⟩
  · have hAk : ‖A k‖ ≤ b k := le_max_left _ _
    have hbk : 0 < b k := zero_lt_one.trans_le (le_max_right _ _)
    calc
      ‖M k‖ = (b k)⁻¹ * ‖A k‖ := norm_smul _ _ |>.trans
        (congrArg (· * ‖A k‖) (Real.norm_of_nonneg (inv_nonneg.mpr hbk.le)))
      _ ≤ (b k)⁻¹ * b k := mul_le_mul_of_nonneg_left hAk (inv_nonneg.mpr hbk.le)
      _ = 1 := inv_mul_cancel₀ hbk.ne'
  · intro u
    change ((b k)⁻¹ • A k) u ∈ c.E (N + 1)
    rw [smul_apply]
    apply Submodule.smul_mem
    simp only [A, sum_apply, ContinuousLinearMap.smulRightL_apply_apply]
    apply Submodule.sum_mem
    intro i hi
    exact Submodule.smul_mem _ _ (construction_stages_monotone c (Finset.le_sup hi) (hn i))

end ScalarPlusNuclear.Proofs

end

-- SummingReduction
noncomputable section

open Filter Topology

namespace ScalarPlusNuclear.Proofs

/-- Lemma 6.1 provides one bounded sequence of stage scalars. A convergent subsequence
gives a single scalar valid for all finite-dimensional tests in Proposition 6.2. -/
theorem proposition62_of_scalar_and_graph_bounds (h61 : ScalarPlusNuclear.Lemma61)
    (h52 : ScalarPlusNuclear.Corollary52) : ScalarPlusNuclear.Proposition62 := by
  intro r X _ _ _ c T
  choose a hbound hcol using fun n : ℕ => h61 r X c T (n + 1) (Nat.succ_pos n)
  have ha (n : ℕ) : a n ∈ Set.Icc (-(2 * ‖T‖)) (2 * ‖T‖) :=
    abs_le.mp (hbound n)
  obtain ⟨limit, _, σ, hσmono, hσ⟩ := isCompact_Icc.tendsto_subseq ha
  refine ⟨limit, ?_, ?_⟩
  · have hK : 0 ≤ c.K := by
      unfold Construction.K ACRun.B
      have hM := r.M_ge
      have hκ := r.κ_pos
      have hη := c.η_pos
      positivity
    positivity
  intro d L hL
  let F (t : ℝ) (M : Hilb ℝ d →L[ℝ] X) :=
    Real.sqrt (∑ i : Fin d, ‖(T - t • ContinuousLinearMap.id ℝ X) (M (unitVec ℝ i))‖ ^ 2)
  have hcont (M : Hilb ℝ d →L[ℝ] X) : Continuous (fun t => F t M) := by
    unfold F
    fun_prop
  have hStage (M : Hilb ℝ d →L[ℝ] X) (n : ℕ) (hn : 0 < n)
      (hM : IsContractionInto (c.E n) M) : F limit M ≤ 90 * c.K * ‖T‖ := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have ht : Tendsto (fun k => F (a (σ k)) M) atTop (𝓝 (F limit M)) :=
      (hcont M).continuousAt.tendsto.comp hσ
    refine le_of_tendsto ht ?_
    filter_upwards [(tendsto_atTop.mp hσmono.tendsto_atTop) (max n d)] with k hk
    have hn' : n ≤ σ k := (le_max_left n d).trans hk
    have hd' : d ≤ σ k + 1 := (le_max_right n d).trans (hk.trans (Nat.le_succ _))
    exact summing_bound_at_stage h52 c T (Nat.succ_pos _) (hcol (σ k)) hd' M
      ⟨hM.1, fun u => construction_stages_monotone c hn' (hM.2 u)⟩
  have hClosed : IsClosed {M : Hilb ℝ d →L[ℝ] X | F limit M ≤ 90 * c.K * ‖T‖} :=
    isClosed_le (by unfold F; fun_prop) continuous_const
  apply closure_minimal _ hClosed (finite_stage_contractions_dense c L hL)
  intro M hM
  obtain ⟨n, hn, hM⟩ := hM
  exact hStage M n hn hM



end ScalarPlusNuclear.Proofs

end

-- ScalarEstimate
noncomputable section

namespace ScalarPlusNuclear.Proofs

/-- Corollary 5.2 implies the scalar estimate of Lemma 6.1, by testing
coordinate cuts and cyclic pairings of the two halves. -/
theorem lemma61_of_corollary52 (h52 : ScalarPlusNuclear.Corollary52) : ScalarPlusNuclear.Lemma61 := by
  intro r X _ _ _ c T n hn
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨a, ha, hdiag⟩ := diagonal_approx_at_stage h52 c T hn
  let J : Hilb ℝ (2 * n) →ₗᵢ[ℝ] X :=
    ⟨(c.J n).toLinearMap, fun h => by simpa using c.hilbertSum n hn 0 (c.E n).zero_mem h⟩
  let u (i : Fin (2 * n)) := J (unitVec ℝ i)
  let v (i : Fin (2 * n)) := ‖T (u i) - a i • u i‖
  let b := c.K * ‖T‖
  have hb : 0 ≤ b := by
    dsimp [b, Construction.K, ACRun.B]
    have hM := r.M_ge
    have hκ := r.κ_pos
    have hη := c.η_pos
    positivity
  have hv : columnNorm v ≤ 5 * b := by
    simpa [v, u, J, b, mul_assoc] using hdiag
  let e := finCongr (show n + n = 2 * n by omega)
  let l : Fin n ↪ Fin (2 * n) := (Fin.castAddEmb n).trans e.toEmbedding
  let k : Fin n ↪ Fin (2 * n) := (Fin.natAddEmb n).trans e.toEmbedding
  have hsplit (f : Fin (2 * n) → ℝ) : (∑ i, f (l i)) + (∑ i, f (k i)) = ∑ i, f i := by
    exact (Fin.sum_univ_add (fun i => f (e i))).symm.trans (Equiv.sum_comp e f)
  have hlk (i j : Fin n) : l i ≠ k j := by
    intro hij
    have h := congrArg Fin.val (e.injective hij)
    change i.val = n + j.val at h
    have := i.isLt
    omega
  have hgraph (U : Hilb ℝ n →ₗᵢ[ℝ] Hilb ℝ (2 * n)) :
      columnNorm (fun i => Metric.infDist (T (J (U (unitVec ℝ i))))
        (Set.range (J.comp U))) ≤ b := by
    have h : GraphPair (c.E n) 0 U.toContinuousLinearMap :=
      ⟨hn, by omega, ⟨by simp, by simp⟩, U.norm_map⟩
    unfold columnNorm
    simpa only [zero_add] using! h52 r X c n n 0 U.toContinuousLinearMap hn h T
  have hpair (s : Fin n) : (∑ i, (a (l i) - a (k (i + s))) ^ 2) ≤ (12 * b) ^ 2 := by
    let ks := (Equiv.addRight s).toEmbedding.trans k
    have hsum :
        (∑ i : Fin n, ((v (l i)) ^ 2 + (v (ks i)) ^ 2)) = ∑ i : Fin (2 * n), (v i) ^ 2 := by
      rw [Finset.sum_add_distrib]
      have hs : (∑ i, (v (ks i)) ^ 2) = ∑ i, (v (k i)) ^ 2 :=
        Equiv.sum_comp (Equiv.addRight s) (fun i => (v (k i)) ^ 2)
      rw [hs]
      exact hsplit (fun i => (v i) ^ 2)
    have hh : (∑ i : Fin n, ((v (l i)) ^ 2 + (v (ks i)) ^ 2)) ≤ (5 * b) ^ 2 := by
      rw [hsum]
      exact ((Real.sqrt_le_iff).mp hv).2
    have ht := squared_differences_of_pairs J T a l ks (fun i j => hlk i (j + s)) hgraph hh
      (show 0 ≤ 5 * b by positivity)
    change (∑ i, (a (l i) - a (k (i + s))) ^ 2) ≤ _ at ht
    convert ht using 1
    ring
  obtain ⟨μ, hμ, hvar⟩ := exists_center_of_shift_bounds hn (a ∘ l) (a ∘ k)
    (fun i => ha (l i)) (fun i => ha (k i)) hpair
  let δ (i : Fin (2 * n)) := |a i - μ|
  have hδ : columnNorm δ ≤ 12 * b := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    simp only [δ, sq_abs]
    change (∑ i, (a (l i) - μ) ^ 2) + (∑ i, (a (k i) - μ) ^ 2) ≤ _ at hvar
    rwa [hsplit (fun i => (a i - μ) ^ 2)] at hvar
  let w (i : Fin (2 * n)) := ‖(T - μ • ContinuousLinearMap.id ℝ X) (u i)‖
  have hmono : columnNorm w ≤ columnNorm (v + δ) := by
    refine columnNorm_mono (fun _ => norm_nonneg _) ?_
    intro i
    have hnorm : ‖u i‖ = 1 := by simp [u, unitVec, EuclideanSpace.single]
    have hcomp : (T - μ • ContinuousLinearMap.id ℝ X) (u i) =
        (T (u i) - a i • u i) + (a i - μ) • u i := by
      simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, sub_smul]
      abel
    change ‖(T - μ • ContinuousLinearMap.id ℝ X) (u i)‖ ≤ v i + δ i
    rw [hcomp]
    simpa only [v, δ, norm_smul, hnorm, mul_one, Real.norm_eq_abs] using
      norm_add_le (T (u i) - a i • u i) ((a i - μ) • u i)
  refine ⟨μ, hμ, ?_⟩
  change columnNorm w ≤ _
  dsimp only [b] at hv hδ
  linarith [columnNorm_add_le v δ]

theorem proposition62_of_corollary52 (h52 : ScalarPlusNuclear.Corollary52) :
    ScalarPlusNuclear.Proposition62 :=
  proposition62_of_scalar_and_graph_bounds (lemma61_of_corollary52 h52) h52


end ScalarPlusNuclear.Proofs

end

-- TraceEstimate
noncomputable section

open Filter Topology

namespace ScalarPlusNuclear.Proofs

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {r : ACRun}

private theorem lift_for_trace (h41 : ScalarPlusNuclear.Lemma41) (c : Construction r Y)
    {j n i k d : ℕ} (hs : c.firstFrom j n i k) (hd : r.dim j = d)
    (F : Y →L[ℝ] Hilb ℝ d) (hF : CoordinateBound F)
    (hgraph : j = c.idx n i k →
      (c.entries i k).U.isSome = true ∧ ∀ x, F ((c.entries i k).operator (c.J i) x) = 0) :
    let b := cast (congrArg ACBlock hd) (r.block j)
    ∃ A : Y →L[ℝ] b.V, ‖A‖ ≤ r.B ∧
      ∀ x ∈ c.P n i k, b.adjoint (A x).val = F x := by
  subst d
  let V := c.P n i k
  let F₀ := F.comp V.subtypeL
  have hV : ‖V.subtypeL‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp)
  obtain ⟨A, hcoord, hA, hkill⟩ :=
    h41 r Y c j n i k hs F₀ (coordinateBound_comp_contraction hF hV)
  have hz (he : j = c.idx n i k) : KillsRange ((c.entries i k).operator (c.J i)) A := by
    apply hkill he.symm (hgraph he).1
    rintro x ⟨h, heq⟩
    change F x.val = 0
    rw [← heq]
    exact (hgraph he).2 h
  obtain ⟨L, hL, heq⟩ := extend_lift_from_firstFrom c hs A hA hz
  exact ⟨L, hL, fun x hx => by rw [heq ⟨x,hx⟩]; exact hcoord ⟨x,hx⟩⟩

omit [CompleteSpace Y] in
private theorem stage_le_prequotient (c : Construction r Y) {j n i k m : ℕ}
    (hs : c.firstFrom j n i k) (hm : 0 < m) (hj : c.idx m 1 0 < j) :
    c.E m ≤ c.P n i k := by
  have hsch : Scheduled m 1 0 := ⟨Nat.one_pos, hm, hm⟩
  have ht := quotientTime_lt_of_index_lt c hsch hs.1 (hj.trans_le hs.2.1)
  have hm' : hilbertTime m < quotientTime m 1 0 := by simp [quotientTime]
  have ht' := hm'.trans ht
  rw [← constructionChain_before_hilbert c hm, ← constructionChain_before_quotient c hs.1]
  exact constructionChain_monotone c ht'.le

omit [CompleteSpace X] in
private theorem trace_along_occurrences (h41 : ScalarPlusNuclear.Lemma41)
    (c : Construction r X) (c' : Construction r Y) (i k : ℕ)
    (T : X →L[ℝ] Y) (F : Y →L[ℝ] Hilb ℝ (c.entries i k).d) (hF : CoordinateBound F)
    (u : ℕ → ℕ) (hu : StrictMono u)
    (hocc : ∀ l, ∃ n, Scheduled n i k ∧ c.idx n i k = u l)
    (hgraph : ∀ (l n' i' k' : ℕ), c'.firstFrom (u l) n' i' k' →
      u l = c'.idx n' i' k' → (c'.entries i' k').U.isSome = true ∧
        ∀ x, F ((c'.entries i' k').operator (c'.J i') x) = 0) :
    TraceBound ((c.entries i k).operator (c.J i)) T F c.K := by
  classical
  choose n hn he using hocc
  have hd (l : ℕ) : r.dim (u l) = (c.entries i k).d := he l ▸ c.agreement (n l) i k (hn l)
  let b := fun l => cast (congrArg ACBlock (hd l)) (r.block (u l))
  have hb (l : ℕ) : (b l).admissible r.κ := by
    have hp {s t : ℕ} (h : s = t) (a : ACBlock s) (ha : a.admissible r.κ) :
        (cast (congrArg ACBlock h) a).admissible r.κ := by subst t; exact ha
    exact hp (hd l) _ (r.valid.1 (u l))
  have hquot (l : ℕ) : QuotientStep c.η (b l) ((c.entries i k).operator (c.J i))
      (c.P (n l) i k) (NextSpace c.E c.P (n l) i k) := by
    have hsource := c.quotient (n l) i k (hn l)
    have hcoh {a a' : ℕ} (h : a = a') {d : ℕ} (e : r.dim a = d) (e' : r.dim a' = d) :
        cast (congrArg ACBlock e) (r.block a) = cast (congrArg ACBlock e') (r.block a') := by
      subst a'
      rfl
    have hEq : cast (congrArg ACBlock (c.agreement (n l) i k (hn l)))
        (r.block (c.idx (n l) i k)) = b l :=
      hcoh (he l) (c.agreement (n l) i k (hn l)) (hd l)
    exact hEq ▸ hsource
  choose n' i' k' hs using fun l => exists_firstFrom c' (u l)
  choose L hL hres using fun l =>
    lift_for_trace h41 c' (hs l) (hd l) F hF (hgraph l _ _ _ (hs l))
  let G (l : ℕ) : Y →L[ℝ] Hilb ℝ (c.entries i k).d :=
    ((LinearMap.toContinuousLinearMap (blockAdjointLinear (b l))).comp (b l).V.subtypeL).comp (L l)
  have hG (l : ℕ) : ‖G l‖ ≤ r.B := by
    apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg (L l)).trans (hL l))
    intro x
    exact (adjoint_le_supNorm (b l) (hb l) _).trans ((L l).le_of_opNorm_le (hL l) x)
  have hg (y : Y) : Tendsto (fun l => (b l).adjoint (L l y).val) atTop (𝓝 (F y)) := by
    apply tendsto_apply_of_dense_eventual_agreement _ c'.dense G F hG _ y
    rintro x ⟨m, hm, hxm⟩
    have hlate : ∀ᶠ l in atTop, c'.idx m 1 0 < u l :=
      hu.tendsto_atTop.eventually (eventually_gt_atTop _)
    filter_upwards [hlate] with l hl
    exact hres l x (stage_le_prequotient c' (hs l) hm hl hxm)
  exact traceBound_of_block_lifts c.η_pos b hb _ T F _ _ hquot L hL hg

omit [CompleteSpace X] in
private theorem same_position_of_same_index (c : Construction r X) {n i k m p q : ℕ}
    (h : Scheduled n i k) (h' : Scheduled m p q) (he : c.idx n i k = c.idx m p q) :
    n = m ∧ i = p ∧ k = q := by
  have hn : n = m := le_antisymm
    (le_of_not_gt fun hlt => (ne_of_gt (c.ordered _ _ _ _ _ _ h' h (Or.inl hlt))) he)
    (le_of_not_gt fun hlt => (ne_of_lt (c.ordered _ _ _ _ _ _ h h' (Or.inl hlt))) he)
  subst m
  have hi : i = p := le_antisymm
    (le_of_not_gt fun hlt => (ne_of_gt (c.ordered _ _ _ _ _ _ h' h
      (Or.inr ⟨rfl, Or.inl hlt⟩))) he)
    (le_of_not_gt fun hlt => (ne_of_lt (c.ordered _ _ _ _ _ _ h h'
      (Or.inr ⟨rfl, Or.inl hlt⟩))) he)
  subst p
  have hk : k = q := le_antisymm
    (le_of_not_gt fun hlt => (ne_of_gt (c.ordered _ _ _ _ _ _ h' h
      (Or.inr ⟨rfl, Or.inr ⟨rfl, hlt⟩⟩))) he)
    (le_of_not_gt fun hlt => (ne_of_lt (c.ordered _ _ _ _ _ _ h h'
      (Or.inr ⟨rfl, Or.inr ⟨rfl, hlt⟩⟩))) he)
  exact ⟨rfl, rfl, hk⟩

private theorem strictMono_sequence_in_infinite {S : Set ℕ} (hS : S.Infinite) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ n, u n ∈ S := by
  classical
  have h (n : ℕ) : ∃ m ∈ S, n < m := by
    by_contra! hn
    exact hS.not_bddAbove ⟨n, hn⟩
  let u : ℕ → ℕ := Nat.rec (h 0).choose (fun _ n => (h n).choose)
  refine ⟨u, strictMono_nat_of_lt_succ (fun n => (h (u n)).choose_spec.2), ?_⟩
  intro n
  cases n with
  | zero => exact (h 0).choose_spec.1
  | succ n => exact (h (u n)).choose_spec.1

theorem lemma51_of_lemma41 (h41 : ScalarPlusNuclear.Lemma41) : ScalarPlusNuclear.Lemma51 := by
  intro r X _ _ _ c i k hi
  dsimp only
  constructor
  · intro hU T F hF hD
    let n := fun l : ℕ => max i (k + 1) + l
    let u := fun l => c.idx (n l) i k
    have hs (l : ℕ) : Scheduled (n l) i k := by
      unfold Scheduled n
      omega
    have hu : StrictMono u := by
      intro s t hst
      exact c.ordered _ _ _ _ _ _ (hs s) (hs t) (Or.inl (Nat.add_lt_add_left hst _))
    apply trace_along_occurrences h41 c c i k T F hF u hu (fun l => ⟨n l, hs l, rfl⟩)
    intro l n' i' k' hfirst he
    obtain ⟨_, rfl, rfl⟩ := same_position_of_same_index c (hs l) hfirst.1 he
    exact ⟨hU, fun h => congrArg
      (fun G : Hilb ℝ (c.entries i k).d →L[ℝ] Hilb ℝ (c.entries i k).d => G h) hD⟩
  · intro Y _ _ _ c' hiocc T F hF
    obtain ⟨u, hu, hs⟩ := strictMono_sequence_in_infinite hiocc
    apply trace_along_occurrences h41 c c' i k T F hF u hu (fun l => (hs l).2)
    intro l n' i' k' hfirst he
    exact False.elim ((hs l).1 n' i' k' hfirst.1 he.symm)

theorem lemma51 : ScalarPlusNuclear.Lemma51 := lemma51_of_lemma41 lemma41

theorem corollary52 : ScalarPlusNuclear.Corollary52 := corollary52_of_lemma51 lemma51

theorem lemma61 : ScalarPlusNuclear.Lemma61 := lemma61_of_corollary52 corollary52

theorem proposition62 : ScalarPlusNuclear.Proposition62 := proposition62_of_corollary52 corollary52


end ScalarPlusNuclear.Proofs

end

namespace ScalarPlusNuclear.Proofs

/-- 用任意有限族的弱平方和控制其合成算子，再应用欧氏空间测试界。 -/
theorem weak_family_bound {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X →L[ℝ] X) {C : ℝ} (h : PiTwoBound T C)
    {d : ℕ} (x : Fin d → X) {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ f : X →L[ℝ] ℝ, ‖f‖ ≤ 1 → ∑ i, f (x i) ^ 2 ≤ M) :
    ∑ i, ‖T (x i)‖ ^ 2 ≤ C ^ 2 * M := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let L : Hilb ℝ d →L[ℝ] X := LinearMap.toContinuousLinearMap (b.constr ℝ x)
  have hLi (i : Fin d) : L (unitVec ℝ i) = x i := by
    rw [show unitVec ℝ i = b i from (EuclideanSpace.basisFun_apply (𝕜 := ℝ) (Fin d) i).symm]
    exact b.constr_basis ℝ x i
  have hbound : ‖L‖ ≤ Real.sqrt M := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro z
    obtain ⟨f,hf,hfz⟩ := exists_dual_vector'' ℝ (L z)
    have hs : ‖f.comp L‖ ^ 2 ≤ M := by
      rw [(EuclideanSpace.basisFun (Fin d) ℝ).norm_dual (f.comp L)]
      simpa only [EuclideanSpace.basisFun_apply, ContinuousLinearMap.comp_apply,
        ← show ∀ i : Fin d, unitVec ℝ i = EuclideanSpace.single i 1 from fun _ => rfl,
        hLi, Real.norm_eq_abs, sq_abs] using hw f hf
    have hn : ‖f.comp L‖ ≤ Real.sqrt M := by
      simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hs
    calc
      _ = ‖f (L z)‖ := by rw [hfz]; simp
      _ ≤ _ := ((f.comp L).le_opNorm z).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  have hhom : Real.sqrt (∑ i, ‖T (x i)‖ ^ 2) ≤ C * ‖L‖ := by
    by_cases hz : L = 0
    · simp [← hLi, hz]
    have hn := norm_pos_iff.mpr hz
    have hh := h.2 d (‖L‖⁻¹ • L) (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne'])
    simp only [ContinuousLinearMap.smul_apply, hLi, map_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hn.le), mul_pow, ← Finset.mul_sum,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hn.le)] at hh
    simpa only [mul_comm ‖L‖ C] using (inv_mul_le_iff₀ hn).mp hh
  have hsq := (Real.sqrt_le_iff.mp (hhom.trans (mul_le_mul_of_nonneg_left hbound h.1))).2
  rwa [mul_pow, Real.sq_sqrt hM] at hsq

theorem build_from_blocks
    (construct : Lemma21 → BranchConstructions) (estimate : Proposition62) :
    OMA.R_mo_13394_R2.H2 := by
  rintro ⟨κ,M,hκ,hM,f,hf⟩
  have input : Lemma21 := by
    refine ⟨κ,M,hκ,hM,fun p n =>
      ⟨(f p n).1.val,(f p n).1.property,(f p n).2.1,(f p n).2.2.1,(f p n).2.2.2⟩,?_⟩
    exact hf
  obtain ⟨r,Y,c,_⟩ := construct input
  let α : Branch := fun _ => false
  let X := (Y α).carrier
  refine ⟨X, inferInstance, inferInstance, inferInstance,
    construction_infiniteDimensional (c α), ?_⟩
  intro A
  obtain ⟨a,ha⟩ := estimate r X (c α) A
  refine ⟨a, (90 * (c α).K * ‖A‖)^2, sq_nonneg _, ?_⟩
  intro ι s x N hN hw
  let e : ↥s ≃ Fin s.card := s.equivFin
  let y : Fin s.card → X := fun j => x (e.symm j).1
  have he (g : X → ℝ) : (∑ j, g (y j)) = ∑ i ∈ s, g (x i) := by
    calc
      _ = ∑ u : ↥s, g (x u.1) := Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
      _ = _ := Finset.sum_coe_sort s (fun i => g (x i))
  rw [← he (fun z => ‖A z - a • z‖ ^ 2)]
  apply weak_family_bound (A - a • ContinuousLinearMap.id ℝ X) ha y hN
  intro g hg
  rw [he (fun z => g z ^ 2)]
  exact hw g hg

end ScalarPlusNuclear.Proofs

open ScalarPlusNuclear.Proofs

theorem OMA.solution : OMA.R_mo_13394_R2.H2 :=
  build_from_blocks branchConstructions_of_lemma21 proposition62
