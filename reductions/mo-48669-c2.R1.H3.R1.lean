import OMAReductions.R_mo_48669_c2_R1

/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Authors: Jason Hickey, Claude
Released under the Apache License 2.0 as described in the repository LICENSE.
选自 https://github.com/jyh/salt/tree/eb3349e44a748f605c99826d5140cfdf061c75e8
按引理依赖裁剪和重组，调整了证明及其接口，以适配 Lean 4.33.1。

H1 给出 Maynard 筛中无交叉公因子的二次型下界。
H2 将这个下界、分布估计和筛权重的总质量上界合并，推出有界素数间隙。
-/

open Filter Finset Real
open scoped ArithmeticFunction.Moebius
namespace OMA.R_mo_48669_c2_R1_H3_R1

def H1 : Prop :=
  ∀ k : ℕ, 3072 ≤ k → 300 ≤ log k → ∀ᶠ N : ℕ in atTop, ∀ m : Fin k,
    let R := ⌊(N : ℝ) ^ (1/5 : ℝ)⌋₊
    let T := (k : ℝ) ^ (1/8 : ℝ) / log k
    let P := fun i : Fin k => Nat.nth Nat.Prime (Nat.count Nat.Prime (k+1) + i.val)
    let W := primorial (max (k^3) ((univ.image P).sup id))
    let S := (range ⌊(R : ℝ) ^ (T/k)⌋₊).filter fun r => Squarefree r ∧ r.Coprime W
    let f := fun r : ℕ => 1 / (1 + log k * (k * log r / log R))
    let B := ∑ r ∈ S, f r / r.totient
    let A := ∑ r ∈ S, (f r)^2 / r.totient
    let I := (Fintype.piFinset (fun _ : Fin k => range R)).filter fun r =>
      (∀ i, Squarefree (r i)) ∧ (∀ i j, i ≠ j → Nat.Coprime (r i) (r j)) ∧
      (∀ i, Nat.Coprime (r i) W) ∧ (∏ i, r i < R)
    let y := fun r : Fin k → ℕ => if r ∈ I then ∏ i, (if r i ∈ S then f (r i) else 0) else 0
    let J := I.filter fun d => d m = 1
    let L := fun d : Fin k → ℕ => (∏ i, (μ (d i) : ℝ) * d i) *
      ∑ r ∈ I, (if ∀ i, d i ∣ r i then y r / ∏ i, ((r i).totient : ℝ) else 0)
    (1/16 : ℝ)*B^2*A^(k-1) ≤ ∑ d ∈ J, ∑ e ∈ J,
      if ∃ i j, i ≠ j ∧ ¬Nat.Coprime (d i) (e j) then 0
      else L d * L e / ∏ i, ((Nat.lcm (d i) (e i)).totient : ℝ)

def H2 : Prop :=
  (∀ k : ℕ, 3072 ≤ k → 300 ≤ log k → ∀ᶠ N : ℕ in atTop, ∀ m : Fin k,
    let R := ⌊(N : ℝ) ^ (1/5 : ℝ)⌋₊
    let T := (k : ℝ) ^ (1/8 : ℝ) / log k
    let P := fun i : Fin k => Nat.nth Nat.Prime (Nat.count Nat.Prime (k+1) + i.val)
    let W := primorial (max (k^3) ((univ.image P).sup id))
    let S := (range ⌊(R : ℝ) ^ (T/k)⌋₊).filter fun r => Squarefree r ∧ r.Coprime W
    let f := fun r : ℕ => 1 / (1 + log k * (k * log r / log R))
    let B := ∑ r ∈ S, f r / r.totient
    let A := ∑ r ∈ S, (f r)^2 / r.totient
    let I := (Fintype.piFinset (fun _ : Fin k => range R)).filter fun r =>
      (∀ i, Squarefree (r i)) ∧ (∀ i j, i ≠ j → Nat.Coprime (r i) (r j)) ∧
      (∀ i, Nat.Coprime (r i) W) ∧ (∏ i, r i < R)
    let y := fun r : Fin k → ℕ => if r ∈ I then ∏ i, (if r i ∈ S then f (r i) else 0) else 0
    let J := I.filter fun d => d m = 1
    let L := fun d : Fin k → ℕ => (∏ i, (μ (d i) : ℝ) * d i) *
      ∑ r ∈ I, (if ∀ i, d i ∣ r i then y r / ∏ i, ((r i).totient : ℝ) else 0)
    (1/16 : ℝ)*B^2*A^(k-1) ≤ ∑ d ∈ J, ∑ e ∈ J,
      if ∃ i j, i ≠ j ∧ ¬Nat.Coprime (d i) (e j) then 0
      else L d * L e / ∏ i, ((Nat.lcm (d i) (e i)).totient : ℝ)) →
  (let P := fun x q a : ℕ => Nat.count (fun p => p.Prime ∧ p % q = a) (x + 1)
  let D := fun x q : ℕ => if hq : q = 0 then (0 : ℝ)
    else ((Finset.range q).filter (fun a => Nat.Coprime a q)).sup'
      (OMA.R_mo_48669_c2_R1.nonempty_reduced hq) (fun a => |(P x q a : ℝ) - (P x 1 0 : ℝ) / (q.totient : ℝ)|)
  ∀ A : ℝ, 0 < A → ∃ (B C : ℝ), 0 ≤ B ∧ ∀ x : ℕ, 2 ≤ x →
    (∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ (1 / 2 : ℝ) / (Real.log x) ^ B⌋₊, D x q)
      ≤ C * (x : ℝ) / (Real.log x) ^ A) →
  ∃ C : ℕ, ∀ N : ℕ, ∃ p q : ℕ, N < p ∧ N < q ∧ p ≠ q ∧
    p.Prime ∧ q.Prime ∧ (q : ℤ) - (p : ℤ) ∈ Set.Icc (-(C : ℤ)) (C : ℤ)

theorem main : H1 → H2 → OMA.R_mo_48669_c2_R1.H3 := fun h f => f h

end OMA.R_mo_48669_c2_R1_H3_R1
