import Mathlib

namespace OMA.S_mo_445898

open MvPolynomial

/-- 私钥中的一次剪切。输入可以是其他签名坐标或消息坐标。 -/
structure Shear (K : Type) (n m : ℕ) where
  dst : Fin n
  u : Fin n ⊕ Fin m
  v : Fin n ⊕ Fin m
  hu : u ≠ Sum.inl dst
  hv : v ≠ Sum.inl dst
  a : K
  b : K

/-- 公开方程由逆剪切复合而成，变量依次为签名和消息。 -/
noncomputable def equations {K : Type} [Field K] {n m : ℕ} :
    List (Shear K n m) → Fin n → MvPolynomial (Fin n ⊕ Fin m) K
  | [] => fun i => X (.inl i)
  | g :: gs =>
    let p := equations gs
    let w := Sum.elim p (fun j => X (.inr j))
    Function.update p g.dst (p g.dst - (w g.u * w g.v * C g.a + C g.b))

inductive Operand (K : Type) (n m : ℕ) where
  | wire (j : Fin n ⊕ Fin m)
  | lit (a : K)
  | tmp

/-- 每条指令执行一次域运算，写入一个签名坐标或临时寄存器。 -/
inductive Instr (K : Type) (n m : ℕ) where
  | add (dst : Option (Fin n)) (u v : Operand K n m)
  | mul (dst : Option (Fin n)) (u v : Operand K n m)

def step {K : Type} [Field K] {n m : ℕ} (y : Fin m → K) (s : (Fin n → K) × K)
    (op : Instr K n m) : (Fin n → K) × K :=
  let read : Operand K n m → K
    | .wire j => Sum.elim s.1 y j
    | .lit a => a
    | .tmp => s.2
  let write : Option (Fin n) → K → (Fin n → K) × K
    | none, a => (s.1, a)
    | some i, a => (Function.update s.1 i a, s.2)
  match op with
  | .add d u v => write d (read u + read v)
  | .mul d u v => write d (read u * read v)

/-- 对每把私钥，存在一个适用于所有消息的线性长度签名程序。
公开方程的公共零点恰为该程序的图像。 -/
theorem main :
    ∀ (K : Type) [Field K] (n m : ℕ) (key : List (Shear K n m)),
      (∀ i, (equations key i).totalDegree ≤ 2 ^ key.length) ∧
      ∃ prog : List (Instr K n m), prog.length ≤ 4 * key.length ∧
        ∀ (y : Fin m → K) (x : Fin n → K),
          (∀ i, eval (Sum.elim x y) (equations key i) = 0) ↔
            x = (prog.foldl (step y) (0, 0)).1 := by sorry

end OMA.S_mo_445898
