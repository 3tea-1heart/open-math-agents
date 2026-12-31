import OMAStatements.S_mo_303516
/- 
SPDX-License-Identifier: Apache-2.0
Left to Solve (https://lefttosolve.com)
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
原 Lean 证明作者 @XZZXUX，低比值引理来自 @Topgrace（PR 273799）。
移位与筛法参考 @zhoubobby 和 @brennanmceachran 的讨论。
https://www.apache.org/licenses/LICENSE-2.0
本文件改编自 XZZXUX 的 SunProof（含 Topgrace 的低比值部分）和该项目移植的
Miyamoto-Renya/ABC-RESEARCH。原始证明、作者说明及许可证见
https://github.com/XZZXUX/open-math-agents/tree/760de54ac53da71765d6819c3d6e90b3cf158e86/research/mo-303516
此版本按素数范围提取依赖，以实对数与二进对数的共同逼近取代格基证书。
-/ 

namespace OMA.R_mo_303516_R3

def H1 : Prop := ∀ {n : ℕ}, 2 ≤ n → ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ {q : Fin n → ℕ},
    Function.Injective q → (∀ i, (q i).Prime) → (∀ i, ¬ p ∣ q i) →
    ∀ {u v : Fin n → ℕ} {B : ℕ}, 2 ≤ B → (∀ i, u i ≤ B) → (∀ i, v i ≤ B) →
    (∏ i, q i ^ u i) ≠ (∏ i, q i ^ v i) →
    let A := ∏ i, Real.log (q i : ℝ)
    let W := Real.log (2*(B:ℝ)+2) + Real.log (A+2) +
      Real.log ((p:ℝ)+2) + Real.log ((n:ℝ)+2) + 4
    (padicValInt p ((∏ i, (q i:ℤ)^u i) - ∏ i, (q i:ℤ)^v i) : ℝ) ≤
      (2:ℝ)^(54+24*n) * p * A * (W+n*Real.log (n*W+2))^(5+n)

def H2 : Prop := ∀ {n : ℕ}, 2 ≤ n → ∀ {p : ℕ}, p.Prime → (p = 2 ∨ p = 3) → ∀ {q : Fin n → ℕ},
    Function.Injective q → (∀ i, (q i).Prime) → (∀ i, ¬ p ∣ q i) →
    ∀ {u v : Fin n → ℕ} {B : ℕ}, 2 ≤ B → (∀ i, u i ≤ B) → (∀ i, v i ≤ B) →
    (∏ i, q i ^ u i) ≠ (∏ i, q i ^ v i) →
    let A := ∏ i, Real.log (q i : ℝ)
    let W := Real.log (2*(B:ℝ)+2) + Real.log (A+2) +
      Real.log ((p:ℝ)+2) + Real.log ((n:ℝ)+2) + 4
    (padicValInt p ((∏ i, (q i:ℤ)^u i) - ∏ i, (q i:ℤ)^v i) : ℝ) ≤
      (2:ℝ)^(54+24*n) * p * A * (W+n*Real.log (n*W+2))^(5+n)

def H3 : Prop := ∀ P b E : ℕ, (P = 564 ∧ b = 655360 ∧ E = 5240) ∨
    (P = 96 ∧ b = 36864 ∧ E = 1365) → ∀ x y : ℕ,
    (Odd x ∧ ∀ p ∈ x.primeFactors, p ≤ P ∧ x.factorization p ≤ 2^E) →
    (Odd y ∧ ∀ p ∈ y.primeFactors, p ≤ P ∧ y.factorization p ≤ 2^E) →
    x ≡ y [MOD 2^(b+2)] → 1025*y ≤ 1024*x → x ≤ 2*y → False

def H4 : Prop := (∀ {n : ℕ}, 2 ≤ n → ∀ {p : ℕ}, p.Prime → ∀ {q : Fin n → ℕ},
    Function.Injective q → (∀ i, (q i).Prime) → (∀ i, ¬ p ∣ q i) →
    ∀ {u v : Fin n → ℕ} {B : ℕ}, 2 ≤ B → (∀ i, u i ≤ B) → (∀ i, v i ≤ B) →
    (∏ i, q i ^ u i) ≠ (∏ i, q i ^ v i) →
    let A := ∏ i, Real.log (q i : ℝ)
    let W := Real.log (2*(B:ℝ)+2) + Real.log (A+2) +
      Real.log ((p:ℝ)+2) + Real.log ((n:ℝ)+2) + 4
    (padicValInt p ((∏ i, (q i:ℤ)^u i) - ∏ i, (q i:ℤ)^v i) : ℝ) ≤
      (2:ℝ)^(54+24*n) * p * A * (W+n*Real.log (n*W+2))^(5+n)) →
   (∀ P b E : ℕ, (P = 564 ∧ b = 655360 ∧ E = 5240) ∨
    (P = 96 ∧ b = 36864 ∧ E = 1365) → ∀ x y : ℕ,
    (Odd x ∧ ∀ p ∈ x.primeFactors, p ≤ P ∧ x.factorization p ≤ 2^E) →
    (Odd y ∧ ∀ p ∈ y.primeFactors, p ≤ P ∧ y.factorization p ≤ 2^E) →
    x ≡ y [MOD 2^(b+2)] → 1025*y ≤ 1024*x → x ≤ 2*y → False) →
   ∀ m : ℕ, 42 < m → Squarefree m → (∃ n : ℕ, 0 < n ∧ n < m*m ∧ (m+n) ∣ m.totient * n.totient)

theorem lift_one {p m : ℕ} (hp : p.Prime) (hpm : p ∣ m)
    (hm : (∃ n : ℕ, 0 < n ∧ n < m*m ∧ (m+n) ∣ m.totient * n.totient)) : (∃ n : ℕ, 0 < n ∧ n < (p*m)*(p*m) ∧ (p*m+n) ∣ (p*m).totient * n.totient) := by
  obtain ⟨n, hn, hlt, hd⟩ := hm
  refine ⟨p*n, Nat.mul_pos hp.pos hn, ?_, ?_⟩
  · apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlt hp.pos)
    rw [← Nat.mul_assoc p m m]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left m hp.pos)
  · rw [← Nat.mul_add, Nat.totient_mul_of_prime_of_dvd hp hpm, Nat.mul_assoc]
    apply Nat.mul_dvd_mul_left
    exact dvd_trans hd (Nat.mul_dvd_mul_left _
      (Nat.totient_dvd_of_dvd (Nat.dvd_mul_left n p)))
set_option maxHeartbeats 1200000 in
theorem initial_range {m : ℕ} (hm : 6 < m) (h : m ≤ 42) : (∃ n : ℕ, 0 < n ∧ n < m*m ∧ (m+n) ∣ m.totient * n.totient) := by
  interval_cases m
  · exact ⟨5, by decide +kernel⟩
  · exact ⟨8, by decide +kernel⟩
  · exact ⟨3, by decide +kernel⟩
  · exact ⟨14, by decide +kernel⟩
  · exact ⟨9, by decide +kernel⟩
  · exact ⟨20, by decide +kernel⟩
  · exact ⟨11, by decide +kernel⟩
  · exact ⟨10, by decide +kernel⟩
  · exact ⟨9, by decide +kernel⟩
  · exact ⟨16, by decide +kernel⟩
  · exact ⟨7, by decide +kernel⟩
  · exact ⟨18, by decide +kernel⟩
  · exact ⟨5, by decide +kernel⟩
  · exact ⟨12, by decide +kernel⟩
  · exact ⟨3, by decide +kernel⟩
  · exact ⟨38, by decide +kernel⟩
  · exact ⟨21, by decide +kernel⟩
  · exact ⟨8, by decide +kernel⟩
  · exact ⟨15, by decide +kernel⟩
  · exact ⟨58, by decide +kernel⟩
  · exact ⟨9, by decide +kernel⟩
  · exact ⟨20, by decide +kernel⟩
  · exact ⟨11, by decide +kernel⟩
  · exact ⟨18, by decide +kernel⟩
  · exact ⟨14, by decide +kernel⟩
  · exact ⟨32, by decide +kernel⟩
  · exact ⟨7, by decide +kernel⟩
  · exact ⟨14, by decide +kernel⟩
  · exact ⟨13, by decide +kernel⟩
  · exact ⟨12, by decide +kernel⟩
  · exact ⟨35, by decide +kernel⟩
  · exact ⟨22, by decide +kernel⟩
  · exact ⟨9, by decide +kernel⟩
  · exact ⟨24, by decide +kernel⟩
  · exact ⟨7, by decide +kernel⟩
  · exact ⟨46, by decide +kernel⟩
theorem reduce_to_squarefree
    (squarecase : ∀ m : ℕ, 42 < m → Squarefree m → (∃ n : ℕ, 0 < n ∧ n < m*m ∧ (m+n) ∣ m.totient * n.totient)) :
    ∀ m : ℕ, 6 < m → (∃ n : ℕ, 0 < n ∧ n < m*m ∧ (m+n) ∣ m.totient * n.totient) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hs : m ≤ 42
    · exact initial_range hm hs
    by_cases hsf : Squarefree m
    · exact squarecase m (by omega) hsf
    rw [Nat.squarefree_iff_prime_squarefree] at hsf
    push Not at hsf
    obtain ⟨p, hp, a, ha⟩ := hsf
    let t := p*a
    have hmt : m = p*t := by rw [ha, Nat.mul_assoc]
    have ht : 0 < t := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, mul_zero] at hmt
      omega
    have hpt : p ∣ t := Nat.dvd_mul_right _ _
    have h6 : 6 < t := by
      by_contra! hz
      have hp6 := le_trans (Nat.le_of_dvd ht hpt) hz
      have h36 := Nat.mul_le_mul hp6 hz
      omega
    have hlt : t < m := by
      rw [hmt]
      have hh := Nat.mul_le_mul_right t hp.two_le
      omega
    rw [hmt]
    exact lift_one hp hpt (ih t hlt h6)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_303516.main := by
  intro h₁ h₂ h₃ h₄ m hm
  have hs := h₄ (by
    intro n hn p hp q
    by_cases h : 5 ≤ p
    · exact @h₁ n hn p hp h q
    · have := hp.two_le
      have h4 : p ≠ 4 := fun he => by subst p; exact absurd hp (by decide)
      exact @h₂ n hn p hp (by omega) q) h₃
  obtain ⟨n,hn,_,hd⟩ := reduce_to_squarefree hs m hm
  exact ⟨n,hn,hd⟩

end OMA.R_mo_303516_R3
