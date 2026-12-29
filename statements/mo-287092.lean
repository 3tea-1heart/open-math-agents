import Mathlib

namespace OMA.S_mo_287092

/- 四边界球面，映射类逐点固定边界。采用 Lekili 的
   Planar open books with four binding components 第 2、3 节的群坐标。
   四个中心坐标是边界扭转，两个自由生成元是灯笼关系中的前两个内部扭转。 -/
abbrev Mod04 := Multiplicative (Fin 4 → ℤ) × FreeGroup Bool

def boundary (k : Fin 4 → ℤ) : Mod04 := (Multiplicative.ofAdd k, 1)

def innerTwist (b : Bool) : Mod04 := (1, FreeGroup.of b)

/-- 灯笼关系使前两个内部扭转与第三个的乘积等于四个边界扭转之积。 -/
def thirdTwist : Mod04 :=
  (Multiplicative.ofAdd (fun _ => 1), (FreeGroup.of false * FreeGroup.of true)⁻¹)

/-- 沿非零伦简单闭曲线的正 Dehn twist，共四个边界类型和三个内部共轭类。 -/
def IsRightTwist (t : Mod04) : Prop :=
  (∃ i : Fin 4, t = boundary (fun j => if j = i then 1 else 0)) ∨
  (∃ b : Bool, IsConj (innerTwist b) t) ∨ IsConj thirdTwist t

def HasPositiveLength (f : Mod04) (ℓ : ℕ) : Prop :=
  ∃ w : List Mod04, (∀ t ∈ w, IsRightTwist t) ∧ w.prod = f ∧ w.length = ℓ

/-- 自由周期由某个正幂为边界多重扭转表示。由 Honda–Kazez–Matić I 命题 3.2，
    各边界的分数 Dehn 扭转系数 kᵢ/n 非负恰为全局右旋判据。
    在上述群坐标中证明此判据等价于正分解存在，并确定全部可取的长度。 -/
theorem main :
    ∀ (f : Mod04) (n : ℕ) (k : Fin 4 → ℤ), 0 < n → f ^ n = boundary k →
      ((∀ i, 0 ≤ k i) ↔ ∃ ℓ, HasPositiveLength f ℓ) ∧
      (∀ ℓ : ℕ, HasPositiveLength f ℓ ↔
        (n : ℤ) * ℓ ≤ ∑ i, k i ∧
        ∀ i, (∑ j, k j) ≤ (n : ℤ) * ℓ + k i) := by sorry

end OMA.S_mo_287092
