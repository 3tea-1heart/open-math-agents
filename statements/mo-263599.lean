import Mathlib

namespace OMA.S_mo_263599

/-- Givental 的算子按自然数移位编号，`mode z A k` 表示 ℓ_{k-1}。
其中 ℓ_{-1} = z⁻¹，ℓ₀ = A，允许分次算子 A 作用在参数系数上。 -/
def mode {R H : Type} [CommRing R] [AddCommGroup H] [Module R H]
    (z : H ≃ₗ[R] H) (A : AddMonoid.End H) (k : ℕ) : AddMonoid.End H :=
  let Z : AddMonoid.End H := z.toLinearMap.toAddMonoidHom
  let B : AddMonoid.End H := z.symm.toLinearMap.toAddMonoidHom
  (A * Z) ^ k * B

/-- 参数环上的亏格零 Virasoro 判据，采用 Givental 的锥表述
（《Symplectic geometry of Frobenius structures》，定理 6）。
T 表示沿 zT 不变的各向同性切空间，S 是它作为 R[z] 模的生成集。
允许参数环上有导子 D。除了半支 Virasoro 交换关系，还证明了只需在
zS 上检查分次向量场的相切性，就能在整个 zT 上得到所有模式的
相切性与二次型消失。这里不假定任意几何族都已经具有这种锥结构。 -/
theorem main :
    ∀ (R H : Type) [CommRing R] [AddCommGroup H] [Module R H]
      (D : Derivation ℤ R R) (z : H ≃ₗ[R] H) (A : AddMonoid.End H)
      (Ω : H →ₗ[R] H →ₗ[R] R) (T : Submodule R H) (S : Set H),
    (∀ (r : R) (x : H), A (r • x) = r • A x + D r • x) →
    (∀ x : H, A (z x) = z (A x) + z x) →
    (∀ x ∈ T, ∀ y ∈ T, Ω x y = 0) →
    T = Submodule.span R {x | ∃ s ∈ S, ∃ n : ℕ, (z ^ n) s = x} →
    (∀ m n : ℕ, mode z A m * mode z A n - mode z A n * mode z A m =
      ((n : ℤ) - (m : ℤ)) • mode z A (m + n - 1)) ∧
    ((∀ s ∈ S, A (z s) ∈ T) ↔
      ∀ k : ℕ, ∀ f ∈ T.map z.toLinearMap,
        mode z A k f ∈ T ∧ Ω (mode z A k f) f = 0) := by sorry

end OMA.S_mo_263599
