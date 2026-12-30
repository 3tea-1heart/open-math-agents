import OMAStatements.S_oeis_a230107

namespace OMA.R_oeis_a230107_R3

open OMA.S_oeis_a230107

/-- 模 9 的六元循环汇入 1 的轨迹。 -/
def H1 : Prop := ∀ n : ℕ, n % 3 ≠ 0 → ∃ i j : ℕ, step^[i] n = step^[j] 1

/-- 模 9 的二元循环汇入 3 的轨迹。 -/
def H2 : Prop := ∀ n : ℕ, n % 9 = 3 ∨ n % 9 = 6 → ∃ i j : ℕ, step^[i] n = step^[j] 3

/-- 正的 9 的倍数汇入 9 的轨迹。 -/
def H3 : Prop := ∀ n : ℕ, 0 < n → 9 ∣ n → ∃ i j : ℕ, step^[i] n = step^[j] 9

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a230107.main := by
  intro h₁ h₂ h₃ n
  by_cases z : n = 0
  · exact Or.inl z
  right
  by_cases u : n % 3 = 0
  · by_cases v : n % 9 = 0
    · exact ⟨9, by decide, h₃ n (by omega) (Nat.dvd_of_mod_eq_zero v)⟩
    exact ⟨3, by decide, h₂ n (by omega)⟩
  exact ⟨1, by decide, h₁ n u⟩

end OMA.R_oeis_a230107_R3
