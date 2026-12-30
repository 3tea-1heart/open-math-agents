import OMAReductions.R_mo_48669_c2_R1

/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Authors: Jason Hickey, Claude
Released under the Apache License 2.0 as described in the repository LICENSE.
选自 https://github.com/jyh/salt/tree/eb3349e44a748f605c99826d5140cfdf061c75e8
按引理依赖裁剪和重组，调整了证明及其接口，以适配 Lean 4.33.1。

分别证明实特征的 Siegel 零点界与本原特征、主特征的加权和估计。
第三步利用正交性合并特征和，再用差分去掉权重。
-/

open DirichletCharacter
namespace OMA.R_mo_48669_c2_R1_H1_R1

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 →
      ∀ {β : ℝ}, LFunction χ (β : ℂ) = 0 → β < 1 → β ≤ 1 - C / (q : ℝ) ^ ε

def H2 : Prop :=
  let psi1Chi := fun {q : ℕ} (x : ℝ) (χ : DirichletCharacter ℂ q) =>
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) * ((x : ℂ) - n)
  (∃ c₄ K₄ : ℝ, 0 < c₄ ∧ 0 < K₄ ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 →
        ∀ {x T : ℝ}, 3 ≤ x → T = Real.exp (Real.sqrt (Real.log x)) →
          Real.log ((q : ℝ) * (T + 4)) ≤ 2 * Real.sqrt (Real.log x) →
          (‖psi1Chi x χ‖ ≤ K₄ * x ^ 2 * Real.exp (-(c₄ * Real.sqrt (Real.log x))))
          ∨ (∃ β₁ : ℝ, LFunction χ (β₁ : ℂ) = 0 ∧
              analyticOrderAt (LFunction χ) (β₁ : ℂ) = 1 ∧ χ ^ 2 = 1 ∧
              (9 / 10 ≤ β₁ ∧ β₁ < 1) ∧
              1 - (1 / 5000) / Real.log (4 * (q : ℝ)) ≤ β₁ ∧
              ‖psi1Chi x χ + (x : ℂ) ^ ((β₁ : ℂ) + 1) / ((β₁ : ℂ) * ((β₁ : ℂ) + 1))‖
                ≤ K₄ * x ^ 2 * Real.exp (-(c₄ * Real.sqrt (Real.log x))))) ∧
  (∃ c₄ K₄ : ℝ, 0 < c₄ ∧ 0 < K₄ ∧
      ∀ (q : ℕ) [NeZero q], ∀ {x T : ℝ}, 3 ≤ x → T = Real.exp (Real.sqrt (Real.log x)) →
        Real.log ((q : ℝ) * (T + 4)) ≤ 2 * Real.sqrt (Real.log x) →
        ‖psi1Chi x (1 : DirichletCharacter ℂ q) - (x : ℂ) ^ 2 / 2‖
          ≤ K₄ * x ^ 2 * Real.exp (-(c₄ * Real.sqrt (Real.log x))))

def H3 : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 →
      ∀ {β : ℝ}, LFunction χ (β : ℂ) = 0 → β < 1 → β ≤ 1 - C / (q : ℝ) ^ ε) →
  (let psi1Chi := fun {q : ℕ} (x : ℝ) (χ : DirichletCharacter ℂ q) =>
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) * ((x : ℂ) - n)
  (∃ c₄ K₄ : ℝ, 0 < c₄ ∧ 0 < K₄ ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 →
        ∀ {x T : ℝ}, 3 ≤ x → T = Real.exp (Real.sqrt (Real.log x)) →
          Real.log ((q : ℝ) * (T + 4)) ≤ 2 * Real.sqrt (Real.log x) →
          (‖psi1Chi x χ‖ ≤ K₄ * x ^ 2 * Real.exp (-(c₄ * Real.sqrt (Real.log x))))
          ∨ (∃ β₁ : ℝ, LFunction χ (β₁ : ℂ) = 0 ∧
              analyticOrderAt (LFunction χ) (β₁ : ℂ) = 1 ∧ χ ^ 2 = 1 ∧
              (9 / 10 ≤ β₁ ∧ β₁ < 1) ∧
              1 - (1 / 5000) / Real.log (4 * (q : ℝ)) ≤ β₁ ∧
              ‖psi1Chi x χ + (x : ℂ) ^ ((β₁ : ℂ) + 1) / ((β₁ : ℂ) * ((β₁ : ℂ) + 1))‖
                ≤ K₄ * x ^ 2 * Real.exp (-(c₄ * Real.sqrt (Real.log x))))) ∧
  (∃ c₄ K₄ : ℝ, 0 < c₄ ∧ 0 < K₄ ∧
      ∀ (q : ℕ) [NeZero q], ∀ {x T : ℝ}, 3 ≤ x → T = Real.exp (Real.sqrt (Real.log x)) →
        Real.log ((q : ℝ) * (T + 4)) ≤ 2 * Real.sqrt (Real.log x) →
        ‖psi1Chi x (1 : DirichletCharacter ℂ q) - (x : ℂ) ^ 2 / 2‖
          ≤ K₄ * x ^ 2 * Real.exp (-(c₄ * Real.sqrt (Real.log x))))) →
  ∀ A C : ℝ, 0 < A → 0 < C → ∃ K : ℝ, 0 ≤ K ∧ ∀ x q a : ℕ, 2 ≤ x →
    0 < q → (q : ℝ) ≤ (Real.log x) ^ C → Nat.Coprime a q →
    |(∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % q = a % q), ArithmeticFunction.vonMangoldt n)
       - (x : ℝ) / q.totient| ≤ K * x / (Real.log x) ^ A

theorem main : H1 → H2 → H3 → OMA.R_mo_48669_c2_R1.H1 := fun a b h => h a b

end OMA.R_mo_48669_c2_R1_H1_R1
