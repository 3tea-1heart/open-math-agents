import Mathlib

namespace OMA.S_mo_86990

open NumberField

/-- 设 p ≡ 3 (mod 4)，p + t² = 4mⁿ 且 t 与 m 互素。若在辅助素数 q = nd + 1 处，
X² - tX + mⁿ 的两根之商的 d 次幂具有阶 n，且 2p 整除 d，则 n 整除圆分域的类数。
后三项给出 p = 23、47、751 时的无条件结论。 -/
theorem main :
    ∀ (K : Type) [Field K] [NumberField K],
    (∀ (p n m t q d : ℕ) [Fact p.Prime] [Fact q.Prime] [IsCyclotomicExtension {p} ℚ K]
        (r s : ZMod q),
      p % 4 = 3 → p + t ^ 2 = 4 * m ^ n → t.Coprime m →
      q - 1 = n * d → 2 * p ∣ d →
      r + s = (t : ZMod q) → r * s = (m : ZMod q) ^ n →
      IsPrimitiveRoot ((r / s) ^ d) n →
      n ∣ classNumber K ∧ n ≤ classNumber K) ∧
    (IsCyclotomicExtension {23} ℚ K → 3 ∣ classNumber K ∧ 3 ≤ classNumber K) ∧
    (IsCyclotomicExtension {47} ℚ K → 5 ∣ classNumber K ∧ 5 ≤ classNumber K) ∧
    (IsCyclotomicExtension {751} ℚ K → 15 ∣ classNumber K ∧ 15 ≤ classNumber K) := by sorry

end OMA.S_mo_86990
