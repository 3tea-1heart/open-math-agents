import OMAStatements.S_mo_48669_c2

/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Authors: Jason Hickey, Claude
Released under the Apache License 2.0 as described in the repository LICENSE.
选自 https://github.com/jyh/salt/tree/eb3349e44a748f605c99826d5140cfdf061c75e8
按引理依赖裁剪和重组，调整了证明及其接口，以适配 Lean 4.33.1。

H1 是 Siegel–Walfisz 估计。H2 将它提升为素数的平均分布估计，H3 用 Maynard 筛产生有界间隙。
若每个正平移的素数值集都有限，则前 B 个值集的并也有限。取两个超过这个并集上界、
距离不超过 B 的不同素数，较大的素数就给出矛盾。
-/

open Polynomial OMA.S_mo_48669_c2
namespace OMA.R_mo_48669_c2_R1

lemma nonempty_reduced {q : ℕ} (hq : q ≠ 0) :
    ((Finset.range q).filter (fun a => Nat.Coprime a q)).Nonempty := by
  by_cases hq1 : q = 1
  · exact ⟨0, by subst hq1; decide⟩
  · have hq2 : 1 < q := by omega
    exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq2, Nat.coprime_one_left q⟩⟩

def H1 : Prop :=
  ∀ A C : ℝ, 0 < A → 0 < C → ∃ K : ℝ, 0 ≤ K ∧ ∀ x q a : ℕ, 2 ≤ x →
    0 < q → (q : ℝ) ≤ (Real.log x) ^ C → Nat.Coprime a q →
    |(∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % q = a % q), ArithmeticFunction.vonMangoldt n)
       - (x : ℝ) / q.totient| ≤ K * x / (Real.log x) ^ A

def H2 : Prop :=
  (∀ A C : ℝ, 0 < A → 0 < C → ∃ K : ℝ, 0 ≤ K ∧ ∀ x q a : ℕ, 2 ≤ x →
    0 < q → (q : ℝ) ≤ (Real.log x) ^ C → Nat.Coprime a q →
    |(∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % q = a % q), ArithmeticFunction.vonMangoldt n)
       - (x : ℝ) / q.totient| ≤ K * x / (Real.log x) ^ A) →
  let P := fun x q a : ℕ => Nat.count (fun p => p.Prime ∧ p % q = a) (x + 1)
  let D := fun x q : ℕ => if hq : q = 0 then (0 : ℝ)
    else ((Finset.range q).filter (fun a => Nat.Coprime a q)).sup'
      (nonempty_reduced hq) (fun a => |(P x q a : ℝ) - (P x 1 0 : ℝ) / (q.totient : ℝ)|)
  ∀ A : ℝ, 0 < A → ∃ (B C : ℝ), 0 ≤ B ∧ ∀ x : ℕ, 2 ≤ x →
    (∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ (1 / 2 : ℝ) / (Real.log x) ^ B⌋₊, D x q)
      ≤ C * (x : ℝ) / (Real.log x) ^ A

def H3 : Prop :=
  (let P := fun x q a : ℕ => Nat.count (fun p => p.Prime ∧ p % q = a) (x + 1)
  let D := fun x q : ℕ => if hq : q = 0 then (0 : ℝ)
    else ((Finset.range q).filter (fun a => Nat.Coprime a q)).sup'
      (nonempty_reduced hq) (fun a => |(P x q a : ℝ) - (P x 1 0 : ℝ) / (q.totient : ℝ)|)
  ∀ A : ℝ, 0 < A → ∃ (B C : ℝ), 0 ≤ B ∧ ∀ x : ℕ, 2 ≤ x →
    (∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ (1 / 2 : ℝ) / (Real.log x) ^ B⌋₊, D x q)
      ≤ C * (x : ℝ) / (Real.log x) ^ A) →
  ∃ C : ℕ, ∀ N : ℕ, ∃ p q : ℕ, N < p ∧ N < q ∧ p ≠ q ∧
    p.Prime ∧ q.Prime ∧ (q : ℤ) - (p : ℤ) ∈ Set.Icc (-(C : ℤ)) (C : ℤ)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_48669_c2.main := by
  intro hSW hBV hMaynard
  obtain ⟨B, hb⟩ := hMaynard (hBV hSW)
  classical
  let f := fun i : Fin B => (X + C ((i.val : ℤ) + 1) : ℤ[X])
  suffices ∃ i, (A (f i)).Infinite by
    obtain ⟨i, hi⟩ := this
    refine ⟨f i, by dsimp only [f]; rw [natDegree_X_add_C]; exact Nat.zero_lt_one, ?_, hi⟩
    intro e
    have h := congrArg (Polynomial.eval (0 : ℤ)) e
    simp [f] at h
    omega
  by_contra! h
  have hf : (⋃ i, A (f i)).Finite := Set.finite_iUnion (fun i => h i)
  obtain ⟨N, hN⟩ := hf.bddAbove
  have aux (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
      (hlt : p < q) (hbd : q ≤ p + B) (hn : N < q) : False := by
    let i : Fin B := ⟨q - p - 1, by omega⟩
    apply (Nat.not_le.mpr hn)
    apply hN
    refine Set.mem_iUnion.mpr ⟨i, hq, p, hp, ?_⟩
    simp only [f, eval_add, eval_X, eval_C, i]
    omega
  obtain ⟨p,q,hp,hq,hne,pp,pq,hl,hu⟩ := hb N
  rcases lt_or_gt_of_ne hne with e | e
  · exact aux p q pp pq e (by omega) hq
  · exact aux q p pq pp e (by omega) hp

end OMA.R_mo_48669_c2_R1
