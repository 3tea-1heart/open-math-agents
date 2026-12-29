import Mathlib

/-!
# 确定性动态成员查询的非自适应下界

原题 https://lefttosolve.com/p/deterministic-linear-space-dynamic-membership-exponent

考虑先插入 N 个不同的键、再查询 N 次的合法序列。只限制单次查询内部的
地址选择。探测地址可以依赖当前键和此前所有查询键，但不能依赖内存内容。
只要求在此前答案全为否时正确，并允许在两次查询之间免费重建整张表。
-/

namespace OMA.S_deterministic_linear_space_dynamic_membership_exponent

abbrev Word (N : ℕ) := Fin (2 ^ (2 * Nat.clog 2 N))

/-- 历史以最近的查询为表头。同一地址在一次查询内只计一次。 -/
abbrev Probes (N C : ℕ) := List (Word N) → Word N → Finset (Fin (C * N))

/-- 对每段全否历史 q，任意与它不相交的 N 元插入集均可编码到 C*N 个字中。
解码器只能看到指定地址的字。允许编码与解码都随 q 改变。 -/
def Supports {N C : ℕ} (p : Probes N C) : Prop :=
  ∀ q : List (Word N), q.length < N →
    ∃ (store : Finset (Word N) → Fin (C * N) → Word N)
      (read : (x : Word N) → (↥(p q x) → Word N) → Bool),
      ∀ A : Finset (Word N), A.card = N → (∀ y ∈ q, y ∉ A) →
        ∀ x : Word N, read x (fun i => store A i.val) = true ↔ x ∈ A

def queryCost {N C : ℕ} (p : Probes N C) : List (Word N) → ℕ
  | [] => 0
  | x :: q => queryCost p q + (p q x).card

/-- 每步至多一半的键既未问过又可低成本查询。对每个插入集，都有 N 个互异的
否查询，使查询总成本严格超过 N * ⌈log₂ N⌉ / (4 * ⌈log₂ (8C)⌉)。 -/
theorem main :
    ∀ (N C : ℕ), 256 ≤ N → 1 ≤ C → ∀ p : Probes N C, Supports p →
      (∀ q : List (Word N), q.length < N →
        2 * (Finset.univ.filter (fun x : Word N =>
          x ∉ q ∧ 4 * Nat.clog 2 (8 * C) * (p q x).card ≤ Nat.clog 2 N)).card
          ≤ 2 ^ (2 * Nat.clog 2 N)) ∧
      ∀ A : Finset (Word N), A.card = N →
        ∃ q : List (Word N), q.length = N ∧ q.Nodup ∧ (∀ x ∈ q, x ∉ A) ∧
          N * Nat.clog 2 N < 4 * Nat.clog 2 (8 * C) * queryCost p q := by sorry

end OMA.S_deterministic_linear_space_dynamic_membership_exponent
