import Mathlib

namespace OMA.S_mo_116135

/-- 用一次整数开方和回代检验得到所有带符号的整数平方根。 -/
def squareRoots (n : ℤ) : Finset ℤ :=
  let r := Int.sqrt n
  if r ^ 2 = n then {r, -r} else ∅

/-- 枚举最简横坐标 a/d²。先用各模数的平方剩余筛选，再对幸存者精确开方。 -/
def search (k : ℤ) (H : ℕ) (mods : Finset ℕ+) : Finset (ℚ × ℚ) :=
  ((Finset.range (Nat.sqrt H + 1)).erase 0).biUnion fun d : ℕ =>
    (((Finset.range (2 * H + 1)).image fun i : ℕ => (i : ℤ) - H).filter fun a : ℤ =>
      a.natAbs.Coprime d ∧ ∀ m ∈ mods,
        (a : ZMod (m : ℕ)) ^ 3 + (k : ZMod (m : ℕ)) * (d : ZMod (m : ℕ)) ^ 6 ∈
          Finset.univ.image (fun r : ZMod (m : ℕ) => r ^ 2)).biUnion fun a =>
      (squareRoots (a ^ 3 + k * (d : ℤ) ^ 6)).image fun b : ℤ =>
        ((a : ℚ) / (d : ℚ) ^ 2, (b : ℚ) / (d : ℚ) ^ 3)

/-- 对任意有限组正模数，搜索恰好给出横坐标朴素高度不超过 H 的全部仿射有理点。 -/
theorem main :
    ∀ (k : ℤ) (H : ℕ) (mods : Finset ℕ+) (x y : ℚ),
      (x, y) ∈ search k H mods ↔
        y ^ 2 = x ^ 3 + (k : ℚ) ∧ max x.num.natAbs x.den ≤ H := by sorry

end OMA.S_mo_116135
