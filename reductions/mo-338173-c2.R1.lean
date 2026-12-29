import OMAStatements.S_mo_338173_c2

open OMA.S_mo_338173_c2

namespace OMA.R_mo_338173_c2_R1

/-- 有理数上的 abc 不等式。 -/
def H1 : Prop := ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε)

/-- 将 abc 用于一个立方项、一个平方项和一个高次幂项。 -/
def H2 : Prop := (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε)) →
  ∃ C : ℕ, ∀ (n D J G : ℕ) (U V : ℤ),
    0 < D → 0 < J → 0 < G → Nat.Coprime U.natAbs D →
    4 * U + 27 * (D : ℤ) ^ n + V = 0 →
    (∃ m : ℕ, U.natAbs * J ^ n = m ^ 3) →
    (∃ k : ℕ, V.natAbs * G * D ^ n = k ^ 2) →
    max (D ^ n) U.natAbs ≤ C * (D * J * G) ^ 42

/-- 由扭曲因子的估计得到统一的有限覆盖。 -/
def H3 : Prop := ∀ C : ℕ, (∀ (n D J G : ℕ) (U V : ℤ),
    0 < D → 0 < J → 0 < G → Nat.Coprime U.natAbs D →
    4 * U + 27 * (D : ℤ) ^ n + V = 0 →
    (∃ m : ℕ, U.natAbs * J ^ n = m ^ 3) →
    (∃ k : ℕ, V.natAbs * G * D ^ n = k ^ 2) →
    max (D ^ n) U.natAbs ≤ C * (D * J * G) ^ 42) →
  ∃ N : ℕ, ∃ T : Set (ℚ × ℚ × ℚ), T.Finite ∧
    ∀ n ≥ N, ∀ e : ℚ × ℚ × ℚ, e ≠ 0 → p e.1 e.2.1 e.2.2 n = 0 →
      ∃ a ∈ T, SamePoint a e

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_338173_c2.main := by
  intro h1 h2 h3
  obtain ⟨C, hC⟩ := h2 h1
  obtain ⟨N, T, ht, h⟩ := h3 C hC
  refine ⟨N, ht.toFinset, ?_⟩
  simpa only [Set.Finite.mem_toFinset] using h

end OMA.R_mo_338173_c2_R1
