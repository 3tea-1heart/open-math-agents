import Mathlib

/-!
长度 10、GC 含量 5、最小距离 7 的反向互补码的规模界。
题目来源 https://lefttosolve.com/p/constant-gc-reverse-complement-code-size
-/

namespace OMA.S_constant_gc_reverse_complement_code_size

/-- 按 A、C、G、T 的顺序将四个字母编号为 0、1、2、3。 -/
abbrev Word := Fin 10 → Fin 4

def isGC (b : Fin 4) : Bool := b == 1 || b == 2

def gcCount (x : Word) : ℕ :=
  (Finset.univ.filter fun i => isGC (x i)).card

/-- 反转位置，并交换 A 与 T、C 与 G。 -/
def rc (x : Word) : Word := fun i => (x i.rev).rev

def IsCode (S : Finset Word) : Prop :=
  (∀ x ∈ S, gcCount x = 5) ∧
  (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 7 ≤ hammingDist x y) ∧
  (∀ x ∈ S, ∀ y ∈ S, 7 ≤ hammingDist x (rc y))

theorem main :
    (∃ S : Finset Word, IsCode S ∧ S.card = 20) ∧
    (∀ S : Finset Word, IsCode S → S.card ≤ 48) := by sorry

end OMA.S_constant_gc_reverse_complement_code_size
