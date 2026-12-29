import Mathlib

namespace OMA.S_mo_259902

open Polynomial UniqueFactorizationMonoid

/-- 首一多项式的最高次项已知，只需插值次数小于 d 的余项。 -/
noncomputable def reconstruct (x : ℕ → ℤ) (d : ℕ) (y : Fin d → ℤ) : ℚ[X] :=
  X ^ d + Lagrange.interpolate Finset.univ (fun i : Fin d => (x i : ℚ))
    (fun i => (y i : ℚ) - (x i : ℚ) ^ d)

/-- 对每个允许的次数，枚举各采样值的带符号整数因子。 -/
noncomputable def candidates (f : ℤ[X]) (x : ℕ → ℤ) (D : Finset ℕ) : Finset ℚ[X] :=
  D.biUnion fun d =>
    (Fintype.piFinset fun i : Fin d => (f.eval (x i)).divisors).image (reconstruct x d)

/-- 仅用余式检验保留整除 F 且没有其他候选真因子的多项式。 -/
noncomputable def sift (F : ℚ[X]) (S : Finset ℚ[X]) : Finset ℚ[X] :=
  S.filter fun g => F % g = 0 ∧ ∀ h ∈ S, g % h = 0 → h = g

/-- 已知不可约因子次数范围时，Kronecker 插值搜索的精确候选数、严格缩减及正确性。 -/
theorem main :
    ∀ (f : ℤ[X]) (x : ℕ → ℤ) (D : Finset ℕ),
      let F := f.map (algebraMap ℤ ℚ)
      f.Monic → Squarefree F →
      Function.Injective x → (∀ i < f.natDegree, f.eval (x i) ≠ 0) →
      D ⊆ Finset.Icc 1 f.natDegree →
      (∀ g : ℚ[X], g.Monic → Irreducible g → g ∣ F → g.natDegree ∈ D) →
      (candidates f x D).card = ∑ d ∈ D, ∏ i : Fin d, (f.eval (x i)).divisors.card ∧
      (D ⊂ Finset.Icc 1 f.natDegree →
        (candidates f x D).card < (candidates f x (Finset.Icc 1 f.natDegree)).card) ∧
      (sift F (candidates f x D)).val = normalizedFactors F := by sorry

end OMA.S_mo_259902
