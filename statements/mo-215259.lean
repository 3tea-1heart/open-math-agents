import Mathlib

namespace OMA.S_mo_215259

/-- 可数序数的类型。 -/
abbrev CountableOrd := (Ordinal.omega 1 : Ordinal.{0}).ToType

/-- 同时记录模型中的布尔值、ω₁ 索引的布尔值族和可数序数。 -/
abbrev Param (B : Type) := B ⊕ (CountableOrd → B) ⊕ CountableOrd

/-- 在一个 club 上成立，用对可数多个有限元运算的封闭性表示。 -/
def OnClub {X : Type} (P : Set X → Prop) : Prop :=
  ∃ F : List X → Set X, (∀ l, (F l).Countable) ∧
    ∀ M : Set X, M.Countable → (∀ l, (∀ x ∈ l, x ∈ M) → F l ⊆ M) → P M

variable {B : Type} [CompleteBooleanAlgebra B]

/-- 各级完全子代数由上投影的固定点给出。线程是其投影之下确界。 -/
def IsThread (π : ℕ → ClosureOperator B) (p : B) : Prop :=
  (⨅ n, π n p) ≤ p

/-- ω 长逆极限的布尔代数表述。线程稠密，且每个相容的尾线程都可实现。 -/
structure IsInverseLimit (π : ℕ → ClosureOperator B) : Prop where
  joins : ∀ n (s : Set B), π n (sSup s) = ⨆ b ∈ s, π n b
  cut : ∀ n x y, π n (x ⊓ π n y) = π n x ⊓ π n y
  nested : ∀ n m, n ≤ m → ∀ b, π m b ≤ π n b
  dense : ∀ b : B, b ≠ ⊥ → ∃ t : B, t ≠ ⊥ ∧ t ≤ b ∧ IsThread π t
  realize : ∀ k (x : ℕ → B), (∀ n, π (k + n) (x (n + 1)) = x n) →
    π k (⨅ n, x n) = x 0

/-- 半泛度。对模型中的每个 ω₁ 覆盖，要求落在模型内的某个指标上。
    覆盖包括序数名的布尔分割，也允许有重叠的覆盖。 -/
noncomputable def sg (M : Set (Param B)) (ρ : B → B) : B :=
  ⨅ A : CountableOrd → B, ⨅ (_ : Sum.inr (Sum.inl A) ∈ M ∧
    iSup A = ⊤ ∧ ∀ i, ρ (A i) = A i), ⨆ i, ⨆ (_ : Sum.inr (Sum.inr i) ∈ M), A i

def Semiproper (ρ : B → B) : Prop :=
  OnClub fun M : Set (Param B) =>
    ∀ p : B, Sum.inl p ∈ M → ρ p = p → p ≠ ⊥ → p ⊓ sg M ρ ≠ ⊥

/-- 由 ρ 的固定点代数到 σ 的固定点代数的半适当嵌入。 -/
def SemiproperEmbedding (ρ σ : B → B) : Prop :=
  OnClub fun M : Set (Param B) =>
    ∀ p : B, Sum.inl p ∈ M → σ p = p → ρ (p ⊓ sg M σ) = ρ p ⊓ sg M ρ

/-- η = 1 的 ω 长 RCS 极限步骤。初级半适当且逐步嵌入半适当，
    则逆极限半适当，并且各级到极限的嵌入都半适当。 -/
theorem main :
    ∀ (B : Type) [CompleteBooleanAlgebra B] (π : ℕ → ClosureOperator B),
      IsInverseLimit π → Semiproper (π 0) →
      (∀ n, SemiproperEmbedding (π n) (π (n + 1))) →
      Semiproper (B := B) id ∧ ∀ k, SemiproperEmbedding (π k) id := by sorry

end OMA.S_mo_215259
