import OMAStatements.S_wp_volume_conjecture
import Mathlib

/-
反例取 Haibin Hang, arXiv:2611.09063, Corollary 2 中的卫星结。
下文至 Hang.no_growth 的量子不变量计算改编自 Søren Fuglede Jørgensen
https://github.com/fuglede/volume-conjecture-counterexample/tree/1cc3e8c
对颜色 100k+1 和 100k+2 得到严格的对数增长间隔。后文把它与题面的
Laurent 多项式定义对应起来，并构造管状邻域和外部的整系数相对基本类。
-/

section
-- Statement
open Filter Topology
namespace Volume
structure Crossing where
  index : ℕ
  positive : Bool
structure Braid where
  width : ℕ
  word : List Crossing
def swapAt (i j : ℕ) := if j = i then i+1 else if j = i+1 then i else j
def endpoint (b : Braid) (j : ℕ) := b.word.foldl (fun k c => swapAt c.index k) j
def IsKnot (b : Braid) : Prop :=
  0 < b.width ∧ (∀ c ∈ b.word, c.index + 1 < b.width) ∧
  (List.range b.width).all (fun j =>
    (List.range b.width).any fun k => (endpoint b)^[k] 0 == j) = true
def cable (b : Braid) (k : ℕ) : Braid :=
  ⟨b.width*k, b.word.flatMap fun c =>
    (List.range k).flatMap fun row =>
      (List.range k).map fun col =>
        ⟨c.index*k + k - 1 - col + row, c.positive⟩⟩
def merge (labels : List ℕ) (i j : ℕ) :=
  labels.map fun x => if x = labels[i]! then labels[j]! else x
def states {R : Type} [Add R] (weight : ℤ → ℕ → R) (n : ℕ) :
    List Crossing → List ℕ → ℤ → R
  | [], s, e =>
    let closed := (List.range n).foldl (fun t i => merge t i (t.length-n+i)) s
    weight e closed.eraseDups.length
  | c :: cs, s, e =>
    let sign : ℤ := if c.positive then 1 else -1
    let i := s.length - n + c.index
    let cap := merge s i (i+1)
    let cup := (List.range n).map fun j =>
      if j = c.index || j = c.index+1 then s.length else cap[s.length-n+j]!
    states weight n cs s (e+sign) + states weight n cs (cap ++ cup) (e-sign)
def stateSum {R : Type} [Add R] (b : Braid) (weight : ℤ → ℕ → R) :=
  states weight b.width b.word (List.range b.width ++ List.range b.width) 0
noncomputable section
def bracket (b : Braid) (A : ℂ) :=
  stateSum b fun e loops => A^e * (-A^2 - (A⁻¹)^2) ^ loops
def colored (b : Braid) (A : ℂ) : ℕ → ℕ → ℂ
  | 0, k => bracket (cable b k) A
  | 1, k => bracket (cable b (k+1)) A
  | n+2, k => colored b A (n+1) (k+1) - colored b A n k
def unknot : Braid := ⟨1, []⟩
def magnitude (b : Braid) (N : ℕ) : ℝ :=
  if b.word.isEmpty then 1 else
  let root := Complex.exp (-(Real.pi : ℂ) * Complex.I / (2*N))
  ‖limUnder (𝓝[≠] root) (fun A => colored b A (N-1) 0 / colored unknot A (N-1) 0)‖
def Growth (a : ℕ → ℝ) (v : ℝ) : Prop :=
  (∀ᶠ N in atTop, 0 < a N) ∧
  Tendsto (fun N : ℕ => 2 * Real.pi * Real.log (a N) / N) atTop (𝓝 v)

end
end Volume
end

section
-- Examples
namespace Volume
def figureEight : Braid := ⟨3, [⟨0,true⟩, ⟨1,false⟩, ⟨0,true⟩, ⟨1,false⟩]⟩
end Volume
end

section
-- Hang.Formula
open Filter Topology Finset
namespace Hang
open Volume
def companion : Braid :=
  ⟨5, figureEight.word ++ figureEight.word.map (fun c => { c with index := c.index + 2 })⟩
def witness : Braid :=
  let b := cable companion 2
  ⟨b.width, b.word ++ [⟨0, true⟩]⟩
noncomputable section
def root (N : ℕ) : ℂ := Complex.exp (-(Real.pi : ℂ) * Complex.I / (2*N))
def x (m : ℕ) (A : ℂ) := A^(4*m) + (A^(4*m))⁻¹
def term (m j : ℕ) (A : ℂ) := ∏ s ∈ range j, (x m A - x (s+1) A)
def J (m : ℕ) (A : ℂ) := ∑ j ∈ range m, term m j A
def brace (m : ℕ) (A : ℂ) := A^(2*m) - (A^(2*m))⁻¹
def weight (l : ℕ) (A : ℂ) := (-1 : ℂ)^l * A^(2*l*(l+1))
def channel (l : ℕ) (A : ℂ) :=
  weight l A * brace (2*l+1) A * (J (2*l+1) A)^2
def numerator (N : ℕ) (A : ℂ) := ∑ l ∈ range N, channel l A
def cableJones (N : ℕ) (A : ℂ) :=
  A / A^(N^2) * (numerator N A / brace N A)
def cableMagnitude (N : ℕ) := ‖limUnder (𝓝[≠] (root N)) (cableJones N)‖
end
end Hang
end

section
-- Hang.Basic
open Filter Topology Finset
namespace Hang
noncomputable section
set_option maxHeartbeats 1000000 in
theorem witness_isKnot : Volume.IsKnot witness := by
  unfold Volume.IsKnot
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  simp [witness, Volume.cable, companion, Volume.figureEight, List.range_succ]
end
end Hang
end

section
-- Hang.Stack
noncomputable section
namespace Hang
abbrev Tape := ℕ → Bool
abbrev Obs := Tape → ℂ
abbrev Op := Module.End ℂ Obs
namespace Stack
def cons (i : Bool) (s : Tape) : Tape
  | 0 => i
  | n+1 => s n
def tail (s : Tape) : Tape := fun n => s (n+1)
@[simp] theorem head_cons (i : Bool) (s : Tape) : cons i s 0 = i := rfl
@[simp] theorem tail_cons (i : Bool) (s : Tape) : tail (cons i s) = s := rfl
@[simp] theorem cons_tail (s : Tape) : cons (s 0) (tail s) = s := by
  funext n; cases n <;> rfl
def put (i : Bool) : Op where
  toFun f s := f (cons i s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def pop (i : Bool) : Op where
  toFun f s := if s 0 = i then f (tail s) else 0
  map_add' f g := by funext s; simp only [Pi.add_apply]; split <;> simp
  map_smul' c f := by funext s; simp only [Pi.smul_apply, RingHom.id_apply]; split <;> simp
@[simp] theorem put_apply (i : Bool) (f : Obs) (s : Tape) : put i f s = f (cons i s) := rfl
@[simp] theorem pop_apply (i : Bool) (f : Obs) (s : Tape) :
    pop i f s = if s 0 = i then f (tail s) else 0 := rfl
theorem put_pop (i j : Bool) : put i * pop j = if i = j then 1 else 0 := by
  apply LinearMap.ext
  intro f
  funext s
  change (if i = j then f s else 0) = _
  by_cases h : i=j <;> simp [h]
@[simp] theorem put_pop_same (i : Bool) : put i * pop i = 1 := by simp [put_pop]
@[simp] theorem put_pop_ft : put false * pop true = 0 := by simp [put_pop]
@[simp] theorem put_pop_tf : put true * pop false = 0 := by simp [put_pop]
theorem complete : pop false * put false + pop true * put true = 1 := by
  apply LinearMap.ext
  intro f
  funext s
  change (if s 0 = false then f (cons false (tail s)) else 0) + (if s 0 = true then f (cons true (tail s)) else 0) = f s
  cases h : s 0
  · simpa using congrArg f ((congrArg (fun b => cons b (tail s)) h.symm).trans (cons_tail s))
  · simpa using congrArg f ((congrArg (fun b => cons b (tail s)) h.symm).trans (cons_tail s))
theorem in_ext {X Y : Op} (hf : put false * X = put false * Y)
    (ht : put true * X = put true * Y) : X = Y := by
  calc
    X = (pop false * put false + pop true * put true) * X := by rw [complete, one_mul]
    _ = (pop false * put false + pop true * put true) * Y := by
      simp only [add_mul, mul_assoc, hf, ht]
    _ = Y := by rw [complete, one_mul]
theorem pp_same (i : Bool) (X : Op) : put i * (pop i * X) = X := by rw [← mul_assoc, put_pop_same, one_mul]
theorem pp_ft (X : Op) : put false * (pop true * X) = 0 := by rw [← mul_assoc, put_pop_ft, zero_mul]
theorem pp_tf (X : Op) : put true * (pop false * X) = 0 := by rw [← mul_assoc, put_pop_tf, zero_mul]
def lift : Op →ₐ[ℂ] Op where
  toFun X := pop false * X * put false + pop true * X * put true
  map_zero' := by simp
  map_one' := by simpa using complete
  map_add' X Y := by simp only [mul_add, add_mul]; abel
  map_mul' X Y := by simp [mul_add, add_mul, mul_assoc, pp_same, pp_ft, pp_tf]
  commutes' z := by
    change pop false * (z • (1:Op)) * put false + pop true * (z • (1:Op)) * put true =
      z • (1:Op)
    simp only [mul_smul_comm, smul_mul_assoc, mul_one, ← smul_add, complete]
theorem lift_eq (X : Op) :
    lift X = pop false * X * put false + pop true * X * put true := rfl
@[simp] theorem put_lift (i : Bool) (X : Op) : put i * lift X = X * put i := by
  cases i <;> simp [lift_eq, mul_add, mul_assoc, pp_same, pp_ft, pp_tf]
@[simp] theorem lift_pop (i : Bool) (X : Op) : lift X * pop i = pop i * X := by
  cases i <;> simp [lift_eq, add_mul, mul_assoc]
theorem put_lift_mul (i : Bool) (X Y : Op) : put i * (lift X * Y) = X * (put i * Y) := by
  rw [← mul_assoc, put_lift, mul_assoc]
theorem lift_pop_mul (i : Bool) (X Y : Op) : lift X * (pop i * Y) = pop i * (X * Y) := by
  rw [← mul_assoc, lift_pop, mul_assoc]
def up : ℕ → Op →ₐ[ℂ] Op
  | 0 => AlgHom.id _ _
  | n+1 => lift.comp (up n)
@[simp] theorem up_zero (X : Op) : up 0 X = X := rfl
theorem up_succ (n : ℕ) (X : Op) : up (n+1) X = lift (up n X) := rfl
@[simp] theorem up_one (X : Op) : up 1 X = lift X := rfl
theorem up_add (m n : ℕ) (X : Op) : up (m+n) X = up m (up n X) := by
  induction m with
  | zero => rw [zero_add, up_zero]
  | succ m ih => rw [Nat.succ_add, up_succ, ih, up_succ]
def Local (a b : ℕ) (X : Op) := ∀ Y, up a Y * X = X * up b Y
namespace Local
variable {a b r : ℕ} {X Y : Op}
theorem one (n : ℕ) : Local n n 1 := by intro; simp
theorem zero (a b : ℕ) : Local a b 0 := by intro; simp
theorem put (i : Bool) : Local 0 1 (Stack.put i) := by intro; simp
theorem pop (i : Bool) : Local 1 0 (Stack.pop i) := by intro; simp
theorem mul (hX : Local a b X) (hY : Local b r Y) : Local a r (X*Y) := by
  intro Z
  rw [← mul_assoc, hX, mul_assoc, hY, mul_assoc]
theorem add (hX : Local a b X) (hY : Local a b Y) : Local a b (X+Y) := by
  intro Z; rw [mul_add, add_mul, hX, hY]
theorem sub (hX : Local a b X) (hY : Local a b Y) : Local a b (X-Y) := by
  intro Z; rw [mul_sub, sub_mul, hX, hY]
theorem smul (hX : Local a b X) (c : ℂ) : Local a b (c • X) := by
  intro Z; rw [mul_smul_comm, smul_mul_assoc, hX]
theorem sum {ι : Type*} (s : Finset ι) (f : ι → Op) (h : ∀ i ∈ s, Local a b (f i)) :
    Local a b (∑ i ∈ s, f i) := by
  intro Z; rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun i hi => h i hi _
theorem left (hX : Local a b X) (n : ℕ) : Local (n+a) (n+b) (up n X) := by
  intro Z; rw [up_add, up_add, ← map_mul, hX, map_mul]
theorem right (hX : Local a b X) (n : ℕ) : Local (a+n) (b+n) X := by
  intro Z; rw [up_add, up_add, hX]
theorem push (hX : Local 0 b X) (Y : Op) : X * up b Y = Y * X := (hX Y).symm
theorem pull (hX : Local a 0 X) (Y : Op) : up a Y * X = X * Y := hX Y
theorem pair (hX : Local 0 b X) (hY : Local 0 r Y) : Local 0 (r+b) (X*Y) := by
  exact hX.mul (by simpa using hY.right b)
end Local
def tr (μ : Bool → ℂ) : Op →ₗ[ℂ] Op where
  toFun X := μ false • (put false * X * pop false) + μ true • (put true * X * pop true)
  map_add' X Y := by simp only [mul_add, add_mul, smul_add]; abel
  map_smul' c X := by
    simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply, smul_add]
    rw [smul_comm (μ false), smul_comm (μ true)]
theorem tr_eq (μ : Bool → ℂ) (X : Op) :
    tr μ X = μ false • (put false * X * pop false) + μ true • (put true * X * pop true) := rfl
theorem tr_lift (μ : Bool → ℂ) (X : Op) : tr μ (lift X) = (μ false + μ true) • X := by
  simp [tr_eq, mul_assoc, add_smul]
theorem tr_lift_left (μ : Bool → ℂ) (X Y : Op) : tr μ (lift X * Y) = X * tr μ Y := by
  simp only [tr_eq, mul_add, mul_smul_comm, mul_assoc, put_lift_mul]
theorem tr_lift_right (μ : Bool → ℂ) (X Y : Op) : tr μ (X * lift Y) = tr μ X * Y := by
  simp only [tr_eq, add_mul, smul_mul_assoc, mul_assoc, lift_pop]
def close (μ : Bool → ℂ) : ℕ → Op →ₗ[ℂ] Op
  | 0 => LinearMap.id
  | n+1 => (close μ n).comp (tr μ)
@[simp] theorem close_zero (μ : Bool → ℂ) (X : Op) : close μ 0 X = X := rfl
theorem close_succ (μ : Bool → ℂ) (n : ℕ) (X : Op) :
    close μ (n+1) X = close μ n (tr μ X) := rfl
theorem close_add (μ : Bool → ℂ) (m n : ℕ) (X : Op) :
    close μ (m+n) X = close μ n (close μ m X) := by
  induction m generalizing X with
  | zero => rw [zero_add, close_zero]
  | succ m ih => rw [Nat.succ_add, close_succ, ih, close_succ]
theorem scalar_inj {x y : ℂ} (h : x • (1:Op) = y • (1:Op)) : x = y := by
  have e := congrArg (fun Z : Op => Z (fun _ => 1) (fun _ => false)) h
  simpa using e
end Stack
end Hang
end
end

section
-- Hang.Parameter
noncomputable section
namespace Hang
open Stack Finset
structure Gen where
  A : ℂ
  ne : A ≠ 0
  generic : ‖A‖ ≠ 1
namespace Gen
variable (p : Gen)
def a (t : ℤ) := p.A ^ t
def v (t : ℤ) := p.a (2*t)
def D := p.v 1 - p.v (-1)
def num (t : ℤ) := (p.v t - p.v (-t)) / p.D
@[simp] theorem a_zero : p.a 0 = 1 := zpow_zero _
@[simp] theorem a_one : p.a 1 = p.A := zpow_one _
@[simp] theorem v_zero : p.v 0 = 1 := by simp [v]
@[simp] theorem v_one : p.v 1 = p.A^2 := by simp [v,a]
theorem a_ne (t : ℤ) : p.a t ≠ 0 := zpow_ne_zero t p.ne
theorem v_ne (t : ℤ) : p.v t ≠ 0 := p.a_ne _
theorem a_add (i j : ℤ) : p.a (i+j) = p.a i * p.a j := zpow_add₀ p.ne _ _
theorem v_add (i j : ℤ) : p.v (i+j) = p.v i * p.v j := by
  rw [v, mul_add, a_add]; rfl
theorem a_neg (i : ℤ) : p.a (-i) = (p.a i)⁻¹ := zpow_neg _ _
theorem v_neg (i : ℤ) : p.v (-i) = (p.v i)⁻¹ := by rw [v,mul_neg,a_neg]; rfl
theorem a_pow (i : ℤ) (j : ℕ) : p.a i ^ j = p.a (i*j) := by
  rw [a, a, zpow_mul, zpow_natCast]
theorem v_pow (i : ℤ) (j : ℕ) : p.v i ^ j = p.v (i*j) := by
  rw [v, v, a_pow, mul_assoc]
theorem v_mul_neg (i : ℤ) : p.v i * p.v (-i) = 1 := by rw [← v_add,add_neg_cancel,v_zero]
theorem v_sub (i j : ℤ) : p.v (i-j) = p.v i / p.v j := by
  rw [sub_eq_add_neg, v_add, v_neg, div_eq_mul_inv]
theorem a_inj : Function.Injective p.a := by
  intro i j h
  have he := congrArg norm h
  rw [a, a, norm_zpow, norm_zpow] at he
  exact zpow_right_injective₀ (norm_pos_iff.mpr p.ne) p.generic he
theorem v_inj : Function.Injective p.v := by
  intro i j h
  have he : 2*i = 2*j := p.a_inj h
  omega
theorem D_ne : p.D ≠ 0 := sub_ne_zero.mpr (p.v_inj.ne (by decide))
theorem num_ne {t : ℤ} (ht : t ≠ 0) : p.num t ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr (p.v_inj.ne (by omega))) p.D_ne
@[simp] theorem num_zero : p.num 0 = 0 := by simp [num]
@[simp] theorem num_one : p.num 1 = 1 := div_self p.D_ne
theorem num_neg (i : ℤ) : p.num (-i) = -p.num i := by
  rw [num,neg_neg,num,← neg_div,neg_sub]
theorem num_add (i j : ℤ) :
    p.num (i+j) = p.num i * p.v j + p.v (-i) * p.num j := by
  simp only [num, neg_add, v_add]
  ring
theorem num_D (i : ℤ) : p.num i * p.D = p.v i - p.v (-i) := div_mul_cancel₀ _ p.D_ne
theorem num_step (i j : ℤ) :
    p.num (i+1) * p.num j - p.num i * p.num (j+1) = p.num (j-i) := by
  rw [num_add, p.num_add j, num_one]
  have he := p.num_add j (-i)
  rw [num_neg, ← sub_eq_add_neg] at he
  rw [he]
  ring
theorem num_stride (i j : ℤ) :
    p.num (i+1) * p.num (j-i) = p.num i * p.num (j-i+1) + p.num (j-2*i) := by
  rw [← sub_eq_iff_eq_add', ← show j-i-i = j-2*i by ring, num_step]
def coeff : ℕ → ℂ
  | 0 => 1
  | i+1 => coeff i * p.D * p.v i / p.num (i+1)
@[simp] theorem coeff_zero : p.coeff 0 = 1 := rfl
theorem coeff_succ (i : ℕ) :
    p.coeff (i+1) = p.coeff i * p.D * p.v i / p.num (i+1) := rfl
@[simp] theorem coeff_one : p.coeff 1 = p.D := by rw [coeff_succ]; simp
def inc (i : ℕ) := p.num i * p.v (1-(i:ℤ))
@[simp] theorem inc_zero : p.inc 0 = 0 := by simp [inc]
theorem inc_ne (i : ℕ) : p.inc (i+1) ≠ 0 :=
  mul_ne_zero (p.num_ne (by omega)) (p.v_ne _)
theorem inc_add (i j : ℕ) :
    p.inc (i+j) = p.inc i + p.v (-2*i) * p.inc j := by
  rw [inc, Nat.cast_add, num_add, add_mul, mul_assoc, ← v_add, mul_assoc,
    mul_left_comm (p.v (-(i:ℤ))), ← v_add, show (j:ℤ)+(1-(i+j))=1-i by ring,
    show -(i:ℤ)+(1-(i+j))=(-2*i)+(1-j) by ring, v_add, inc, inc]
  ring
theorem inc_coeff (i : ℕ) :
    p.inc (i+1) * p.coeff (i+1) = p.D * p.coeff i := by
  rw [inc, Nat.cast_add_one, coeff_succ, show (1:ℤ)-(i+1)= -i by ring, v_neg]
  have hn := p.num_ne (t := i+1) (by omega)
  have hv := p.v_ne i
  field_simp
end Gen
end Hang
end
end

section
-- Hang.Box
noncomputable section
namespace Hang
open Stack Finset
namespace Stack
variable {X Y Z W : Op} {n m i j : ℕ}
theorem Local.pow (h : Local n n X) (j : ℕ) : Local n n (X^j) := by
  induction j with
  | zero => rw [pow_zero]; exact one _
  | succ j ih => rw [pow_succ]; exact ih.mul h
theorem Local.sh (h : Local n m X) (i : ℕ) :
    Local (n+i) (m+i) (up i X) := by rw [Nat.add_comm n, Nat.add_comm m]; exact h.left i
theorem Local.unpair (hX : Local n 0 X) (hY : Local m 0 Y) :
    Local (n+m) 0 (X*Y) := hX.right m |>.mul (by simpa using hY)
theorem Local.prod_in (hx : Local 0 n X) (hY : Local n m Y) : Local 0 m (X*Y) := hx.mul hY
def scalar (X : Op) := X (fun _ => 1) fun _ => false
theorem Local.scalar_eq (h : Local 0 0 X) : X = scalar X • (1:Op) := by
  ext f s
  let Y : Op := {
    toFun := fun g => g (fun _ => false) • f
    map_add' := fun g h => by simp [add_smul]
    map_smul' := fun c g => by simp [smul_smul] }
  have he := congrArg (fun Z : Op => Z (fun _ => 1) s) (h Y)
  simpa [Y, scalar] using he.symm
def tensorBox (n : ℕ) (X Y : Op) := X * up n Y
theorem Local.tensorBox (hx : Local n n X) (hy : Local m m Y) :
    Local (n+m) (n+m) (Stack.tensorBox n X Y) := (hx.right m).mul (hy.left n)
theorem box_mul (hZ : Local n n Z) (X Y W : Op) :
    tensorBox n X Y * tensorBox n Z W = tensorBox n (X*Z) (Y*W) := by
  rw [tensorBox, tensorBox, tensorBox, map_mul, mul_assoc, ← mul_assoc (up n Y), hZ]
  simp only [mul_assoc]
theorem box_pair (hx : Local 0 n X) (hZ : Local n n Z) (Y W : Op) :
    Y * X * tensorBox n Z W = Y * W * (X * Z) := by
  rw [tensorBox, mul_assoc, mul_assoc, ← hZ, ← mul_assoc X, hx.push]
  simp only [mul_assoc]
theorem box_pow (hx : Local n n X) (Y : Op) (i : ℕ) :
    (tensorBox n X Y)^i = tensorBox n (X^i) (Y^i) := by
  induction i with
  | zero => simp [tensorBox]
  | succ i ih => rw [pow_succ, ih, box_mul hx, pow_succ, pow_succ]
theorem box_assoc (n m : ℕ) (X Y Z : Op) :
    tensorBox (n+m) (tensorBox n X Y) Z = tensorBox n X (tensorBox m Y Z) := by
  simp only [tensorBox, mul_assoc, map_mul, up_add]
@[simp] theorem box_one (n : ℕ) (X : Op) : tensorBox n X 1 = X := by simp [tensorBox]
@[simp] theorem one_box (n : ℕ) (X : Op) : tensorBox n 1 X = up n X := by simp [tensorBox]
theorem box_add (n : ℕ) (X Y Z : Op) : tensorBox n X (Y+Z) = tensorBox n X Y + tensorBox n X Z := by
  rw [tensorBox, tensorBox, tensorBox, map_add, mul_add]
theorem add_box (n : ℕ) (X Y Z : Op) : tensorBox n (X+Y) Z = tensorBox n X Z + tensorBox n Y Z := by
  rw [tensorBox, tensorBox, tensorBox, add_mul]
theorem smul_box (n : ℕ) (X Y : Op) (c : ℂ) : tensorBox n (c • X) Y = c • tensorBox n X Y :=
  smul_mul_assoc _ _ _
theorem box_smul (n : ℕ) (X Y : Op) (c : ℂ) : tensorBox n X (c • Y) = c • tensorBox n X Y := by
  rw [tensorBox, tensorBox, map_smul, mul_smul_comm]
theorem detached (h : Local n n X) {i : ℕ} (hi : n ≤ i) (Y : Op) :
    up i Y * X = X * up i Y := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [up_add, h]
theorem up_commute (h : Local n n X) {i j : ℕ} (hi : i+n ≤ j) (Y : Op) :
    up j Y * up i X = up i X * up j Y := detached (h.left i) hi Y
end Stack
end Hang
end
end

section
-- Hang.TL
noncomputable section
namespace Hang
open Stack
structure TL where
  e : Op
  μ : Bool → ℂ
  δ : ℂ
  loc : Local 2 2 e
  square : e * e = δ • e
  sandwich : e * lift e * e = e
  loop : μ false + μ true = δ
  partialTrace : tr μ e = 1
set_option maxHeartbeats 1000000 in
def TL.ofPair (cap cup : Op) (μ : Bool → ℂ) (δ : ℂ)
    (h₁ : Local 2 0 cap) (h₂ : Local 0 2 cup) (h₃ : cup * cap = δ • (1:Op))
    (h₄ : cup * lift cap = 1) (h₅ : lift cup * cap = 1)
    (h₆ : μ false + μ true = δ) (h₇ : tr μ (cap * cup) = 1) : TL where
  e := cap * cup
  μ := μ
  δ := δ
  loc := h₁.mul h₂
  square := by
    rw [mul_assoc, ← mul_assoc cup, h₃, smul_mul_assoc, one_mul, mul_smul_comm]
  sandwich := by
    rw [map_mul, ← mul_assoc, mul_assoc cap cup, ← mul_assoc cup, h₄, one_mul, mul_assoc cap,
        h₅, mul_one]
  loop := h₆
  partialTrace := h₇
theorem pair_cap (i j : Bool) : Local 2 0 (pop i * pop j) :=
  ((Local.pop i).right 1).mul (Local.pop j)
theorem pair_cup (i j : Bool) : Local 0 2 (put i * put j) :=
  (Local.put i).pair (Local.put j)
def capC := pop false * pop false + pop true * pop true
def cupC := put false * put false + put true * put true
def countTL : TL := TL.ofPair capC cupC (fun _ => 1) 2
  ((pair_cap _ _).add (pair_cap _ _)) ((pair_cup _ _).add (pair_cup _ _))
  (by simp [capC, cupC, add_mul, mul_add, mul_assoc, pp_same, pp_ft, pp_tf, two_smul])
  (by simp [capC, cupC, add_mul, mul_add, mul_assoc, put_lift_mul,
    pp_same, pp_ft, pp_tf, complete])
  (by simp [capC, cupC, add_mul, mul_add, mul_assoc, lift_pop_mul, complete])
  (by norm_num)
  (by simp [capC, cupC, tr_eq, add_mul, mul_add, mul_assoc, pp_same, pp_ft, pp_tf, complete])
def capQ (v : ℂ) := (-v) • (pop false * pop true) + pop true * pop false
def cupQ (v : ℂ) := put true * put false + (-v⁻¹) • (put false * put true)
def μQ (v : ℂ) (b : Bool) : ℂ := if b then -v else -v⁻¹
set_option maxHeartbeats 1000000 in
def spinTL (v : ℂ) (hv : v ≠ 0) : TL := TL.ofPair (capQ v) (cupQ v) (μQ v) (-v-v⁻¹)
  (((pair_cap _ _).smul _).add (pair_cap _ _)) ((pair_cup _ _).add ((pair_cup _ _).smul _))
  (by simp [capQ, cupQ, add_mul, mul_add, mul_assoc, pp_same, pp_ft, pp_tf,
    sub_eq_add_neg, add_smul])
  (by simp [capQ, cupQ, add_mul, mul_add, mul_assoc, put_lift_mul,
    pp_same, pp_ft, pp_tf, hv]; rw [add_comm, complete])
  (by simp [capQ, cupQ, add_mul, mul_add, mul_assoc, lift_pop_mul, complete, hv])
  (by simp [μQ, sub_eq_add_neg, add_comm])
  (by
    rw [tr_eq]
    simp only [capQ, cupQ, add_mul, mul_add, mul_assoc, smul_mul_assoc, mul_smul_comm,
      pp_same, pp_ft, pp_tf, put_pop_same, put_pop_ft, put_pop_tf, mul_zero,
      mul_one, add_zero, zero_add, smul_zero, smul_smul]
    simp [μQ, hv]; rw [add_comm, complete])
end Hang
end
end

section
-- Hang.Normal
noncomputable section
namespace Hang.TL
open Stack
def Fits (n : ℕ) (w : List ℕ) := ∀ i ∈ w, i+2 ≤ n
variable {n : ℕ} {w a b : List ℕ}
theorem Fits.append (ha : Fits n a) (hb : Fits n b) : Fits n (a++b) := by
  intro i hi
  exact (List.mem_append.mp hi).elim (ha i) (hb i)
theorem Fits.succ (ha : Fits n a) : Fits (n+1) (a.map Nat.succ) := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  have := ha j hj
  omega
theorem Fits.nil (n : ℕ) : Fits n [] := by simp [Fits]
theorem Fits.eq_nil (hw : Fits 0 w) : w = [] := by
  cases w with
  | nil => rfl
  | cons i l => have := hw i (by simp); omega
def eval (t : TL) (w : List ℕ) := (w.map fun i => up i t.e).prod
@[simp] theorem eval_nil (t : TL) : eval t [] = 1 := rfl
theorem eval_cons (t : TL) (i : ℕ) (w : List ℕ) :
    eval t (i::w) = up i t.e * eval t w := by simp [eval]
theorem eval_append (t : TL) (a b : List ℕ) :
    eval t (a++b) = eval t a * eval t b := by simp [eval]
theorem eval_shift (t : TL) (a : List ℕ) : eval t (a.map Nat.succ) = lift (eval t a) := by
  induction a with
  | nil => simp
  | cons i a ih => rw [List.map_cons, eval_cons, ih, eval_cons, map_mul]; rfl
def Collapse (n : ℕ) := ∀ w : List ℕ, Fits n w →
  ∃ (k : ℕ) (a : List ℕ), Fits n a ∧ ∀ t : TL,
    t.e * lift (eval t w) * t.e = t.δ^k • (t.e * lift (eval t a))
def Normal (n : ℕ) := ∀ w : List ℕ, Fits (n+1) w →
  ∃ (k : ℕ) (a b : List ℕ) (s : Bool), Fits n a ∧ Fits n b ∧ ∀ t : TL,
    eval t w = t.δ^k • (lift (eval t a) * (if s then t.e else 1) * lift (eval t b))
set_option maxHeartbeats 1000000 in
theorem normal_of_collapse (h : Collapse n) : Normal n := by
  intro w hw
  induction w with
  | nil => exact ⟨0, [], [], false, Fits.nil _, Fits.nil _, by simp⟩
  | cons i w ih =>
    obtain ⟨k,a,b,s,ha,hb,hs⟩ := ih (fun _ hx => hw _ (List.mem_cons_of_mem i hx))
    have hi := hw i (by simp)
    cases i with
    | succ j =>
      refine ⟨k, j::a, b, s, ?_, hb, fun t => ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · omega
        · exact ha x hx
      · rw [eval_cons, hs, eval_cons, map_mul, up_succ, mul_smul_comm]
        simp only [mul_assoc]
    | zero =>
      cases s with
      | false =>
        refine ⟨k, [], a++b, true, Fits.nil _, ha.append hb, fun t => ?_⟩
        rw [eval_cons, hs, eval_append, map_mul]
        simp only [up_zero, eval_nil, Bool.false_eq_true, ↓reduceIte, map_one, one_mul,
          mul_one, mul_smul_comm]
      | true =>
        obtain ⟨r,d,hd,hr⟩ := h a ha
        refine ⟨k+r, [], d++b, true, Fits.nil _, hd.append hb, fun t => ?_⟩
        rw [eval_cons, hs, eval_append, map_mul, up_zero, eval_nil, map_one,
          if_pos rfl, one_mul, mul_smul_comm, ← mul_assoc, ← mul_assoc, hr,
          smul_mul_assoc, smul_smul, pow_add, mul_assoc]
theorem sandwich_swap (t : TL) (X Y Z : Op) :
    t.e * (lift (lift X) * Y * lift (lift Z)) * t.e =
    lift (lift X) * (t.e * Y * t.e) * lift (lift Z) := by
  have h (R : Op) : lift (lift R) * t.e = t.e * lift (lift R) := t.loc R
  rw [← mul_assoc, ← mul_assoc, ← h X, mul_assoc _ (lift (lift Z)), h Z]
  simp only [mul_assoc]
theorem collapse_succ (h : Normal n) : Collapse (n+1) := by
  intro w hw
  obtain ⟨k,a,b,s,ha,hb,hs⟩ := h w hw
  refine ⟨k + (if s then 0 else 1), (a++b).map Nat.succ, (ha.append hb).succ, fun t => ?_⟩
  have hm : t.e * lift (if s then t.e else 1) * t.e =
      t.δ^(if s then 0 else 1 : ℕ) • t.e := by
    cases s <;> simp [t.sandwich, t.square]
  have hx : lift (lift (eval t a)) * t.e = t.e * lift (lift (eval t a)) := t.loc _
  rw [hs, map_smul, map_mul, map_mul, mul_smul_comm, smul_mul_assoc, sandwich_swap,
    hm, mul_smul_comm, smul_mul_assoc, smul_smul, hx, eval_shift, eval_append,
    map_mul, map_mul, pow_add, mul_assoc]
theorem normal (n : ℕ) : Normal n := by
  induction n with
  | zero =>
    apply normal_of_collapse
    intro w hw
    rw [hw.eq_nil]
    exact ⟨1, [], Fits.nil _, fun t => by simp [t.square]⟩
  | succ n ih => exact normal_of_collapse (collapse_succ ih)
set_option maxHeartbeats 1000000 in
theorem universal (hw : Fits n w) :
    ∃ k : ℕ, ∀ t : TL, close t.μ n (eval t w) = t.δ^k • (1:Op) := by
  induction n generalizing w with
  | zero => exact ⟨0, by simp [hw.eq_nil]⟩
  | succ n ih =>
    obtain ⟨k,a,b,s,ha,hb,hs⟩ := normal n w hw
    obtain ⟨r,hr⟩ := ih (ha.append hb)
    refine ⟨k + ((if s then 0 else 1) + r), fun t => ?_⟩
    have he : tr t.μ (if s then t.e else 1) =
        t.δ^(if s then 0 else 1 : ℕ) • (1:Op) := by
      cases s
      · simpa [t.loop] using tr_lift t.μ 1
      · simp [t.partialTrace]
    rw [hs, close_succ, map_smul, tr_lift_right, tr_lift_left, he, mul_smul_comm, mul_one,
      smul_mul_assoc, ← eval_append, map_smul, map_smul, hr, smul_smul, smul_smul, pow_add, pow_add, mul_assoc]
end Hang.TL
end
end

section
-- Hang.Paint
noncomputable section
namespace Hang.Paint
open Finset Volume Stack
variable {s : List ℕ} {t : List Bool} {i j n : ℕ}
def paint (s : List ℕ) (χ : ↥s.toFinset → Bool) : List Bool :=
  s.map fun k => if h : k ∈ s.toFinset then χ ⟨k,h⟩ else false
def colors (s : List ℕ) := Finset.univ.image (paint s)
theorem mem : t ∈ colors s ↔ ∃ χ : ℕ → Bool, s.map χ = t := by
  rw [colors, mem_image]
  constructor
  · rintro ⟨χ,_,rfl⟩
    exact ⟨_,rfl⟩
  rintro ⟨χ,rfl⟩
  refine ⟨fun k => χ k, mem_univ _, List.map_congr_left ?_⟩
  intro k hk
  simp [hk]
theorem length (ht : t ∈ colors s) : t.length = s.length := by
  obtain ⟨_,rfl⟩ := mem.mp ht; simp
theorem distinct_aux (s acc : List ℕ) (ha : acc.Nodup) :
    (List.eraseDupsBy.loop (· == ·) s acc).Nodup := by
  induction s generalizing acc with
  | nil => simpa [List.eraseDupsBy.loop] using ha
  | cons a s ih =>
    rw [List.eraseDupsBy.loop]
    split
    · exact ih _ ha
    next h =>
      apply ih
      simp [List.any_eq_false] at h
      exact List.nodup_cons.mpr ⟨fun hx => h _ hx rfl, ha⟩
theorem count (s : List ℕ) : #(colors s) = 2^s.eraseDups.length := by
  have h : s.eraseDups.toFinset = s.toFinset := by ext; simp
  have hc := List.toFinset_card_of_nodup (show s.eraseDups.Nodup from distinct_aux s [] (by simp))
  rw [h] at hc
  rw [colors, card_image_of_injOn, card_univ, Fintype.card_fun, Fintype.card_coe,
    Fintype.card_bool, hc]
  intro f _ g _ he
  funext x
  have ha := List.map_inj_left.mp he x.val (List.mem_toFinset.mp x.property)
  simp [x.property] at ha
  exact ha
theorem at_map {α β : Type} [Inhabited α] [Inhabited β]
    (l : List α) (f : α → β) (hi : i < l.length) : (l.map f)[i]! = f l[i]! := by
  rw [getElem!_pos _ _ (by simpa using hi), getElem!_pos l i hi, List.getElem_map]
@[simp] theorem len_merge (s : List ℕ) (i j : ℕ) : (merge s i j).length = s.length := by
  simp [merge]
set_option maxHeartbeats 1000000 in
theorem colors_merge (hi : i < s.length) (hj : j < s.length) :
    colors (merge s i j) = {t ∈ colors s | t[i]! = t[j]!} := by
  ext t
  rw [mem_filter, mem, mem]
  constructor
  · rintro ⟨χ,rfl⟩
    rw [merge, List.map_map]
    refine ⟨⟨_,rfl⟩, ?_⟩
    rw [at_map _ _ hi, at_map _ _ hj]
    simp
  rintro ⟨⟨χ,rfl⟩,he⟩
  rw [at_map _ _ hi, at_map _ _ hj] at he
  refine ⟨χ,?_⟩
  rw [merge, List.map_map]
  apply List.map_congr_left
  intro k _
  dsimp
  split
  next hk => rw [hk, he]
  next => rfl
structure Good (n : ℕ) (s : List ℕ) : Prop where
  size : n ≤ s.length
  bound : ∀ k ∈ s, k < s.length
theorem Good.start (n : ℕ) : Good n (List.range n ++ List.range n) := by
  constructor <;> simp; omega
theorem Good.merge (hs : Good n s) (i : ℕ) (hj : j < s.length) : Good n (Volume.merge s i j) := by
  constructor
  · simpa using hs.size
  intro k hk
  rw [len_merge]
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hk
  split
  · rw [getElem!_pos s j hj]; exact hs.bound _ (List.getElem_mem hj)
  · exact hs.bound _ ha
def top (n : ℕ) (t : List Bool) := t.take n
def bot (n : ℕ) (t : List Bool) := t.drop (t.length-n)
theorem prefixes (h : n ≤ t.length) : (top n t).length = n ∧ (bot n t).length = n := by
  simp [top,bot,h]; omega
theorem bot_at (h : n ≤ t.length) (hi : i < n) :
    (bot n t)[i]! = t[t.length-n+i]! := by
  rw [getElem!_pos _ _ (by rw [(prefixes h).2]; exact hi),
    getElem!_pos t _ (by omega)]
  simp [bot]
theorem top_at (h : n ≤ t.length) (hi : i < n) : (top n t)[i]! = t[i]! := by
  rw [getElem!_pos _ _ (by rw [(prefixes h).1]; exact hi),
    getElem!_pos t _ (by omega)]
  simp [top]
def sealLabels (n : ℕ) (s : List ℕ) (r : ℕ) :=
  (List.range r).foldl (fun v i => merge v i (v.length-n+i)) s
set_option maxHeartbeats 1000000 in
theorem seal_spec (hs : n ≤ s.length) (r : ℕ) (hr : r ≤ n) :
    (sealLabels n s r).length = s.length ∧
    ∀ t : List Bool, t ∈ colors (sealLabels n s r) ↔
      t ∈ colors s ∧ ∀ i < r, (top n t)[i]! = (bot n t)[i]! := by
  induction r with
  | zero => simp [sealLabels]
  | succ r ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    have hx : sealLabels n s (r+1) = merge (sealLabels n s r) r (s.length-n+r) := by
      conv_rhs => arg 3; rw [← h₁]
      simp [sealLabels, List.range_succ]
    rw [hx, len_merge, h₁, colors_merge (by omega) (by omega)]
    refine ⟨rfl, fun t => ?_⟩
    rw [mem_filter, h₂, and_assoc]
    refine and_congr_right fun ht => ?_
    have hl := length ht
    have hnt : n ≤ t.length := by omega
    rw [← hl, ← bot_at hnt hr, ← top_at hnt hr]
    exact (Nat.forall_lt_succ_right).symm
theorem sealed (hs : n ≤ s.length) :
    colors (sealLabels n s n) = {t ∈ colors s | bot n t = top n t} := by
  ext t
  rw [(seal_spec hs n le_rfl).2, mem_filter]
  refine and_congr_right fun ht => ?_
  obtain ⟨ha,hb⟩ := prefixes (show n ≤ t.length by rw [length ht]; exact hs)
  constructor
  · intro h
    apply List.ext_getElem (hb.trans ha.symm)
    intro i hi hi'
    simpa only [getElem!_pos (bot n t) i hi, getElem!_pos (top n t) i hi'] using (h i (by omega)).symm
  intro h i _
  rw [h]
end Hang.Paint
end
end

section
-- Hang.Refresh
noncomputable section
namespace Hang.Paint
open Finset Volume
variable {s : List ℕ} {t : List Bool} {i j n : ℕ}
variable {α : Type} [Inhabited α]
def newRow (n i : ℕ) (s : List α) (b : α) :=
  (List.range n).map fun j => if j = i || j = i+1 then b else s[s.length-n+j]!
def extend (n i : ℕ) (s : List α) (b : α) := s ++ newRow n i s b
@[simp] theorem row_length (n i : ℕ) (s : List α) (b : α) :
    (newRow n i s b).length = n := by simp [newRow]
@[simp] theorem extend_length (n i : ℕ) (s : List α) (b : α) :
    (extend n i s b).length = s.length+n := by simp [extend]
theorem row_get (s : List α) (b : α) (i : ℕ) (hj : j < n) :
    (newRow n i s b)[j]! = if j = i ∨ j = i+1 then b else s[s.length-n+j]! := by
  rw [newRow, at_map _ _ (by simpa using hj : j < (List.range n).length),
    getElem!_pos (List.range n) j (by simpa using hj), List.getElem_range]
  simp
theorem extend_map {β : Type} [Inhabited β] {l : List α} (h : n ≤ l.length)
    (i : ℕ) (b : α) (χ : α → β) :
    (extend n i l b).map χ = extend n i (l.map χ) (χ b) := by
  rw [extend, extend, List.map_append, newRow, newRow, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k hk
  have := List.mem_range.mp hk
  simp only [Function.comp_apply, List.length_map, at_map l χ (show l.length-n+k < l.length by omega)]
  split <;> rfl
set_option maxHeartbeats 1000000 in
theorem extend_inj {t u : List Bool} {a b : Bool} (hi : i < n)
    (h : extend n i t a = extend n i u b) : t = u ∧ a = b := by
  have hl := congrArg List.length h
  rw [extend_length, extend_length] at hl
  have htu : t.length = u.length := by omega
  have h₁ := congrArg (List.take t.length) h
  have h₂ := congrArg (List.drop t.length) h
  rw [extend, extend, List.take_append_of_le_length le_rfl, List.take_length,
    htu, List.take_append_of_le_length le_rfl, List.take_length] at h₁
  subst u
  simp only [extend, List.drop_left] at h₂
  have he := congrArg (fun l : List Bool => l[i]!) h₂
  simp [row_get _ _ _ hi] at he
  exact ⟨rfl,he⟩
set_option maxHeartbeats 1000000 in
theorem colors_extend (hs : Good n s) (i : ℕ) :
    colors (extend n i s s.length) =
      (colors s ×ˢ (univ : Finset Bool)).image (fun p => extend n i p.1 p.2) := by
  ext u
  rw [mem, mem_image]
  constructor
  · rintro ⟨χ,rfl⟩
    exact ⟨(s.map χ, χ s.length), mem_product.mpr ⟨mem.mpr ⟨χ,rfl⟩, mem_univ _⟩,
      (extend_map hs.size _ _ _).symm⟩
  rintro ⟨⟨v,b⟩,h,rfl⟩
  obtain ⟨χ,rfl⟩ := mem.mp (mem_product.mp h).1
  let f : ℕ → Bool := fun k => if k = s.length then b else χ k
  refine ⟨f,?_⟩
  rw [extend_map hs.size]
  have hχ : s.map f = s.map χ := by
    exact List.map_congr_left fun k hk => if_neg (hs.bound k hk).ne
  simp [hχ, show f s.length = b by simp [f]]
set_option maxHeartbeats 1000000 in
theorem Good.extend (hs : Good n s) (hi : i < n) :
    Good n (Paint.extend n i s s.length) := by
  have h := hs.size
  constructor
  · rw [extend_length]; omega
  intro k hk
  rw [extend_length]
  rcases List.mem_append.mp hk with h₁|h₁
  · have := hs.bound k h₁; omega
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h₁
  have := List.mem_range.mp hj
  split
  · omega
  next =>
    have hb : s.length-n+j < s.length := by omega
    rw [getElem!_pos s _ hb]
    exact (hs.bound _ (List.getElem_mem hb)).trans_le (by omega)
theorem top_extend (ht : n ≤ t.length) (i : ℕ) (b : Bool) :
    top n (extend n i t b) = top n t := List.take_append_of_le_length ht
theorem bot_extend (n i : ℕ) (t : List Bool) (b : Bool) :
    bot n (extend n i t b) = newRow n i t b := by
  rw [bot, extend_length, Nat.add_sub_cancel, extend, List.drop_left]
def patch (i : ℕ) (b : Bool) : List Bool → List Bool
  | [] => []
  | a::l => match i with
    | 0 => b :: (l.set 0 b)
    | j+1 => a :: patch j b l
theorem patch_length (t : List Bool) (i : ℕ) (b : Bool) :
    (patch i b t).length = t.length := by
  induction t generalizing i with
  | nil => simp [patch]
  | cons a l ih => cases i <;> simp [patch, ih]
set_option maxHeartbeats 1000000 in
theorem patch_get (hj : j < t.length) (i : ℕ) (b : Bool) :
    (patch i b t)[j]! = if j = i ∨ j = i+1 then b else t[j]! := by
  induction t generalizing i j with
  | nil => simp at hj
  | cons a t ih =>
    cases i with
    | zero =>
      cases j with
      | zero => simp [patch]
      | succ j =>
        cases t with
        | nil => simp at hj
        | cons c l => cases j <;> simp [patch, List.getElem!_eq_getElem?_getD]
    | succ i =>
      cases j with
      | zero => simp [patch]
      | succ j =>
        have h : j < t.length := by simpa using hj
        simpa [patch, List.getElem!_eq_getElem?_getD] using ih h i
theorem row_patch (ht : n ≤ t.length) (i : ℕ) (b : Bool) :
    newRow n i t b = patch i b (bot n t) := by
  have h := (prefixes ht).2
  refine List.ext_getElem (by rw [row_length, patch_length,h]) ?_
  intro j hi hj
  have hn : j < n := by simpa using hi
  rw [← getElem!_pos (newRow n i t b) j hi, ← getElem!_pos (patch i b (bot n t)) j hj, row_get _ _ _ hn,
    patch_get (by omega), bot_at ht hn]
end Hang.Paint
end
end

section
-- Hang.Sample
noncomputable section
namespace Hang.Paint
open Finset Volume Stack
variable {s : List ℕ} {t u : List Bool} {i j n : ℕ}
def build : List Bool → Op
  | [] => 1
  | i::l => build l * put i
def peel : List Bool → Op
  | [] => 1
  | i::l => pop i * peel l
theorem dual (h : t.length = u.length) : build t * peel u = if t = u then 1 else 0 := by
  induction t generalizing u with
  | nil => cases u <;> simp_all [build, peel]
  | cons i l ih =>
    cases u with
    | nil => simp at h
    | cons j u =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      rw [build, peel, mul_assoc, ← mul_assoc (put i), put_pop]
      by_cases he : i = j
      · simp [he, ih h]
      · simp [he]
def sample (n : ℕ) (s : List ℕ) (X : Op) :=
  ∑ t ∈ colors s, build (bot n t) * X * peel (top n t)
theorem sample_end (hs : n ≤ s.length) :
    sample n s 1 = (2:ℂ)^(sealLabels n s n).eraseDups.length • (1:Op) := by
  have h : sample n s 1 = ∑ _t ∈ colors (sealLabels n s n), (1:Op) := by
    rw [sealed hs, sum_filter, sample]
    apply sum_congr rfl
    intro t ht
    obtain ⟨ha,hb⟩ := prefixes (show n ≤ t.length by rw [length ht]; exact hs)
    rw [mul_one, dual (hb.trans ha.symm)]
  rw [h, sum_const, count, ← Nat.cast_smul_eq_nsmul ℂ]
  push_cast
  rfl
def words : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n+1 => ((univ : Finset Bool) ×ˢ words n).image (fun p => p.1 :: p.2)
@[simp] theorem mem_words : t ∈ words n ↔ t.length = n := by
  induction n generalizing t with
  | zero => simp [words]
  | succ n ih =>
    cases t with
    | nil => simp [words]
    | cons i l => simp [words, ih]
set_option maxHeartbeats 1000000 in
theorem sample_init_set (n : ℕ) :
    colors (List.range n ++ List.range n) = (words n).image fun t => t ++ t := by
  ext u
  rw [mem,mem_image]
  constructor
  · rintro ⟨χ,rfl⟩
    exact ⟨_, mem_words.mpr (by simp : ((List.range n).map χ).length = n), List.map_append.symm⟩
  rintro ⟨l,hl,rfl⟩
  have he : (List.range n).map (fun i => l[i]!) = l := by
    have h := mem_words.mp hl
    apply List.ext_getElem (by simp [h])
    intro i hi hi'
    rw [List.getElem_map, List.getElem_range, getElem!_pos l _ hi']
  exact ⟨fun i => l[i]!, by rw [List.map_append, he]⟩
theorem trace_count (n : ℕ) (X : Op) :
    close countTL.μ n X = ∑ t ∈ words n, build t * X * peel t := by
  induction n generalizing X with
  | zero => simp [build,peel,words]
  | succ n ih =>
    have hinj : Function.Injective (fun p : Bool × List Bool => p.1 :: p.2) := by
      rintro ⟨x,y⟩ ⟨a,b⟩ h
      simpa using h
    rw [words, sum_image hinj.injOn, sum_product, close_succ]
    have hc : countTL.μ = fun _ => 1 := rfl
    simp only [hc] at ih
    rw [tr_eq, hc, one_smul, one_smul, map_add, ih, ih]
    simp [build, peel, mul_assoc, add_comm]
theorem sample_init (n : ℕ) (X : Op) :
    sample n (List.range n ++ List.range n) X = close countTL.μ n X := by
  have hinj : Set.InjOn (fun t : List Bool => t ++ t) ↑(words n) := by
    intro t ht u hu he
    have hl := mem_words.mp ht
    have hr := mem_words.mp hu
    have h := congrArg (List.take n) he
    simpa [List.take_append_of_le_length, hl, hr] using h
  rw [sample, sample_init_set, sum_image hinj, trace_count]
  apply sum_congr rfl
  intro t ht
  have hl := mem_words.mp ht
  simp only [bot, top, List.length_append, ← hl, Nat.add_sub_cancel, List.drop_left, List.take_left]
set_option maxHeartbeats 1000000 in
theorem build_step (hi : i+1 < t.length) :
    build t * up i countTL.e = if t[i]! = t[i+1]! then
      build (patch i false t) + build (patch i true t) else 0 := by
  induction i generalizing t with
  | zero =>
    match t with
    | [] | [_] => simp at hi
    | a::b::u =>
      have he : countTL.e = capC * cupC := rfl
      cases a <;> cases b <;>
        simp [build, patch, he, capC, cupC, mul_add, add_mul, mul_assoc, pp_same, pp_ft, pp_tf]
  | succ i ih =>
    cases t with
    | nil => simp at hi
    | cons a l =>
      have h : i+1 < l.length := by simpa using hi
      rw [build, up_succ, mul_assoc, put_lift, ← mul_assoc, ih h]
      simp only [patch, build, List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ]
      split <;> simp [add_mul]
def connect (n i : ℕ) (s : List ℕ) :=
  extend n i (merge s (s.length-n+i) (s.length-n+i+1)) s.length
theorem Good.connect (hs : Good n s) (hi : i+1 < n) : Good n (Paint.connect n i s) := by
  have := hs.size
  have h := (hs.merge (s.length-n+i) (show s.length-n+i+1 < s.length by omega)).extend
    (show i < n by omega)
  rw [len_merge] at h
  exact h
set_option maxHeartbeats 1000000 in
theorem sample_step (hs : Good n s) (hi : i+1 < n) (X : Op) :
    sample n s (up i countTL.e * X) = sample n (connect n i s) X := by
  let cap := merge s (s.length-n+i) (s.length-n+i+1)
  have hn := hs.size
  have hg : Good n cap := hs.merge _ (by omega)
  have hc : colors (connect n i s) =
      (colors cap ×ˢ (univ : Finset Bool)).image (fun p => extend n i p.1 p.2) := by
    have h := colors_extend hg i
    rw [show cap.length = s.length by simp [cap]] at h
    exact h
  have hinj : Function.Injective (fun p : List Bool × Bool => extend n i p.1 p.2) := by
    rintro ⟨t,a⟩ ⟨u,b⟩ h
    obtain ⟨rfl,rfl⟩ := extend_inj (show i < n by omega) h
    rfl
  have he : colors cap = {t ∈ colors s | (bot n t)[i]! = (bot n t)[i+1]!} := by
    unfold cap
    rw [colors_merge (by omega) (by omega)]
    ext t
    simp only [mem_filter]
    refine and_congr_right fun ht => ?_
    have ht' := length ht
    have hu : n ≤ t.length := by omega
    rw [bot_at hu (by omega : i < n), bot_at hu hi, ht', Nat.add_assoc]
  rw [sample, sample, hc, sum_image hinj.injOn, sum_product, he, sum_filter]
  apply sum_congr rfl
  intro t ht
  have h : n ≤ t.length := by rw [length ht]; exact hn
  have hh : i+1 < (bot n t).length := by rw [(prefixes h).2]; exact hi
  rw [← mul_assoc (build _), build_step hh]
  split
  · simp only [Fintype.sum_bool, bot_extend, row_patch h, top_extend h, add_mul, add_comm]
  · simp
end Hang.Paint
end
end

section
-- Hang.Basis
noncomputable section
namespace Hang
open Stack Finset
namespace Paint
variable {X Y : Op} {n m : ℕ} {s t : List Bool}
theorem build_loc (t : List Bool) : Local 0 t.length (build t) := by
  induction t with
  | nil => exact Local.one _
  | cons i t ih => simpa [Nat.add_comm] using! ih.pair (Local.put i)
theorem peel_loc (t : List Bool) : Local t.length 0 (peel t) := by
  induction t with
  | nil => exact Local.one _
  | cons i t ih => simpa [Nat.add_comm] using! (Local.pop i).unpair ih
theorem resolution (n : ℕ) : (∑ t ∈ words n, peel t * build t) = 1 := by
  induction n with
  | zero => simp [words, build, peel]
  | succ n ih =>
    have hinj : Function.Injective (fun p : Bool × List Bool => p.1 :: p.2) := by
      rintro ⟨x,y⟩ ⟨a,b⟩ h; simpa using h
    rw [words, sum_image hinj.injOn, sum_product]
    simp only [build, peel, ← mul_assoc _ (build _), ← Finset.sum_mul, mul_assoc (pop _) (peel _) (build _),
      ← Finset.mul_sum, ih, mul_one]
    simp [complete, add_comm]
theorem ext_in (n : ℕ) (h : ∀ t : List Bool, t.length = n → build t * X = build t * Y) :
    X = Y := by
  conv_lhs => rw [← one_mul X, ← resolution n, sum_mul]
  conv_rhs => rw [← one_mul Y, ← resolution n, sum_mul]
  exact sum_congr rfl fun t ht => by rw [mul_assoc, h t (mem_words.mp ht), mul_assoc]
theorem ext_out (n : ℕ) (h : ∀ t : List Bool, t.length = n → X * peel t = Y * peel t) :
    X = Y := by
  conv_lhs => rw [← mul_one X, ← resolution n, mul_sum]
  conv_rhs => rw [← mul_one Y, ← resolution n, mul_sum]
  exact sum_congr rfl fun t ht => by rw [← mul_assoc, h t (mem_words.mp ht), mul_assoc]
theorem build_append (s t : List Bool) : build (s++t) = build t * build s := by
  induction s with
  | nil => simp [build]
  | cons i s ih => simp [build, ih, mul_assoc]
theorem peel_append (s t : List Bool) : peel (s++t) = peel s * peel t := by
  induction s with
  | nil => simp [peel]
  | cons i s ih => simp [peel, ih, mul_assoc]
theorem ext_pair (n m : ℕ) (h : ∀ s t : List Bool, s.length = n → t.length = m →
    build t * build s * X = build t * build s * Y) : X = Y := by
  apply ext_in n
  intro s hs
  apply ext_in m
  intro t ht
  rw [← mul_assoc, ← mul_assoc, h s t hs ht]
theorem coeff_scalar (hx : Local 0 n X) (ht : t.length = n) :
    X * peel t = scalar (X * peel t) • (1:Op) := by
  subst n
  exact (hx.mul (peel_loc t)).scalar_eq
theorem expand (hx : Local 0 n X) :
    X = ∑ t ∈ words n, scalar (X * peel t) • build t := by
  conv_lhs => rw [← mul_one X, ← resolution n, mul_sum]
  apply sum_congr rfl
  intro t ht
  conv_lhs => rw [← mul_assoc, coeff_scalar hx (mem_words.mp ht), smul_mul_assoc, one_mul]
end Paint
end Hang
end
end

section
-- Hang.Action
noncomputable section
namespace Hang
open Stack Finset
namespace Gen
variable (p : Gen)
def stepWt (i : Bool) : ℤ := if i then -1 else 1
def diag (f : Bool → ℂ) :=
  f false • (pop false * put false) + f true • (pop true * put true)
def incBit := pop true * put false
def decBit := pop false * put true
theorem diag_loc (f : Bool → ℂ) : Local 1 1 (diag f) :=
  (((Local.pop _).mul (.put _)).smul _).add (((Local.pop _).mul (.put _)).smul _)
theorem inc_loc : Local 1 1 incBit := (Local.pop _).mul (.put _)
theorem dec_loc : Local 1 1 decBit := (Local.pop _).mul (.put _)
theorem put_diag (f : Bool → ℂ) (i : Bool) : put i * diag f = f i • put i := by
  cases i <;> simp [diag, mul_add, pp_same, pp_ft, pp_tf]
theorem diag_pop (f : Bool → ℂ) (i : Bool) : diag f * pop i = f i • pop i := by
  cases i <;> simp [diag, add_mul, mul_assoc]
def signK (p : Gen) (t : ℤ) : ℕ → Op
  | 0 => 1
  | n+1 => tensorBox 1 (diag fun i => p.v (t*stepWt i)) (signK p t n)
def K (n : ℕ) := p.signK 1 n
def L (n : ℕ) := p.signK (-1) n
def E : ℕ → Op
  | 0 => 0
  | n+1 => tensorBox 1 incBit (p.K n) + lift (E n)
def F : ℕ → Op
  | 0 => 0
  | n+1 => decBit + tensorBox 1 (p.L 1) (F n)
@[simp] theorem K_zero : p.K 0 = 1 := rfl
@[simp] theorem L_zero : p.L 0 = 1 := rfl
@[simp] theorem E_zero : p.E 0 = 0 := rfl
@[simp] theorem F_zero : p.F 0 = 0 := rfl
theorem K_one : p.K 1 = diag (fun i => p.v (stepWt i)) := by simp [K,signK]
theorem L_one : p.L 1 = diag (fun i => p.v (-stepWt i)) := by simp [L,signK]
theorem E_one : p.E 1 = incBit := by rw [E]; simp
theorem F_one : p.F 1 = decBit := by rw [F]; simp [tensorBox]
theorem signK_add (t : ℤ) (n m : ℕ) :
    p.signK t (n+m) = tensorBox n (p.signK t n) (p.signK t m) := by
  induction n with
  | zero => rw [zero_add, signK.eq_1, one_box, up_zero]
  | succ n ih =>
    rw [Nat.succ_add, signK, ih, signK.eq_2, ← box_assoc, Nat.add_comm 1 n]
theorem K_add (n m : ℕ) : p.K (n+m) = tensorBox n (p.K n) (p.K m) := p.signK_add _ _ _
theorem L_add (n m : ℕ) : p.L (n+m) = tensorBox n (p.L n) (p.L m) := p.signK_add _ _ _
theorem E_add (n m : ℕ) :
    p.E (n+m) = tensorBox n (p.E n) (p.K m) + up n (p.E m) := by
  induction n with
  | zero => simp [tensorBox]
  | succ n ih =>
    rw [Nat.succ_add, E, K_add, ih, map_add, E.eq_2, add_box, up_succ, ← box_assoc,
      Nat.add_comm 1 n, add_assoc]
    simp only [tensorBox, up_succ, map_mul]
theorem F_add (n m : ℕ) :
    p.F (n+m) = p.F n + tensorBox n (p.L n) (p.F m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add, F, ih, box_add, F.eq_2, ← box_assoc, ← L_add,
      Nat.add_comm 1 n, add_assoc]
theorem signK_loc (t : ℤ) (n : ℕ) : Local n n (p.signK t n) := by
  induction n with
  | zero => exact .one _
  | succ n ih =>
    rw [signK, Nat.add_comm n 1]
    exact (diag_loc _).tensorBox ih
theorem K_loc (n : ℕ) : Local n n (p.K n) := p.signK_loc _ _
theorem L_loc (n : ℕ) : Local n n (p.L n) := p.signK_loc _ _
theorem E_loc (n : ℕ) : Local n n (p.E n) := by
  induction n with
  | zero => exact .zero _ _
  | succ n ih =>
    rw [E, Nat.add_comm n 1]
    exact (inc_loc.tensorBox (p.K_loc n)).add (ih.left 1)
theorem F_loc (n : ℕ) : Local n n (p.F n) := by
  induction n with
  | zero => exact .zero _ _
  | succ n ih =>
    rw [F, Nat.add_comm n 1]
    exact (dec_loc.right n).add ((p.L_loc 1).tensorBox ih)
end Gen
end Hang
end
end

section
-- Hang.Relations
noncomputable section
namespace Hang
open Stack Finset
namespace Gen
variable (p : Gen)
theorem signK_mul (i j : ℤ) (n : ℕ) :
    p.signK i n * p.signK j n = p.signK (i+j) n := by
  induction n with
  | zero => simp [signK]
  | succ n ih =>
    rw [signK, signK.eq_2 p j, box_mul (diag_loc _), ih, signK.eq_2 p (i+j)]
    congr 1
    apply in_ext <;> rw [← mul_assoc, put_diag, smul_mul_assoc, put_diag,
      put_diag, add_mul, v_add, smul_smul]
theorem signK_zero (n : ℕ) : p.signK 0 n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [signK, ih, diag, complete]
theorem KL (n : ℕ) : p.K n * p.L n = 1 := by rw [K,L, signK_mul, add_neg_cancel, signK_zero]
theorem LK (n : ℕ) : p.L n * p.K n = 1 := by rw [K,L, signK_mul, neg_add_cancel, signK_zero]
theorem EK_one : p.E 1 * p.K 1 = p.v 2 • (p.K 1 * p.E 1) := by
  rw [K_one, E_one, incBit, mul_assoc, put_diag, mul_smul_comm,
    ← mul_assoc, diag_pop, smul_mul_assoc, smul_smul, ← v_add]
  rfl
theorem FK_one : p.F 1 * p.K 1 = p.v (-2) • (p.K 1 * p.F 1) := by
  rw [K_one, F_one, decBit, mul_assoc, put_diag, mul_smul_comm,
    ← mul_assoc, diag_pop, smul_mul_assoc, smul_smul, ← v_add]
  rfl
theorem EK (n : ℕ) : p.E n * p.K n = p.v 2 • (p.K n * p.E n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [E_add, K_add, ← one_box n (p.E 1), add_mul, mul_add,
      box_mul (p.K_loc _), box_mul (p.K_loc _), box_mul (p.E_loc _),
      box_mul (Local.one _), ih, EK_one, smul_box, box_smul, smul_add, mul_one, one_mul]
theorem FK (n : ℕ) : p.F n * p.K n = p.v (-2) • (p.K n * p.F n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [F_add, K_add]
    conv_lhs => lhs; lhs; rw [← box_one n (p.F n)]
    conv_rhs => rhs; rhs; lhs; rw [← box_one n (p.F n)]
    rw [add_mul, mul_add, box_mul (p.K_loc _), box_mul (p.K_loc _),
      box_mul (p.F_loc _), box_mul (p.L_loc _), ih, FK_one, LK, KL,
      smul_box, box_smul, smul_add, mul_one, one_mul]
theorem LE (n : ℕ) : p.L n * p.E n = p.v 2 • (p.E n * p.L n) := by
  calc
    _ = p.L n * (p.E n * p.K n) * p.L n := by rw [mul_assoc, mul_assoc, KL, mul_one]
    _ = _ := by rw [EK, mul_smul_comm, ← mul_assoc, LK, one_mul, smul_mul_assoc]
theorem LF (n : ℕ) : p.L n * p.F n = p.v (-2) • (p.F n * p.L n) := by
  calc
    _ = p.L n * (p.F n * p.K n) * p.L n := by rw [mul_assoc, mul_assoc, KL, mul_one]
    _ = _ := by rw [FK, mul_smul_comm, ← mul_assoc, LK, one_mul, smul_mul_assoc]
theorem FE_one :
    p.D • (p.F 1 * p.E 1 - p.E 1 * p.F 1) = p.K 1 - p.L 1 := by
  rw [K_one, L_one, E_one, F_one]
  apply in_ext <;>
    simp only [mul_smul_comm, mul_sub, put_diag, decBit, incBit, stepWt, mul_assoc,
      pp_same, pp_ft, pp_tf, sub_zero, zero_sub, D] <;>
    norm_num
  · exact sub_smul (p.A^2) (p.v (-1)) (put false)
  · exact (congrArg Neg.neg (sub_smul (p.A^2) (p.v (-1)) (put true))).trans (neg_sub _ _)
set_option maxHeartbeats 1000000 in
theorem FE (n : ℕ) :
    p.D • (p.F n * p.E n - p.E n * p.F n) = p.K n - p.L n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he :
        p.F (n+1) * p.E (n+1) - p.E (n+1) * p.F (n+1) =
        tensorBox n (p.F n * p.E n - p.E n * p.F n) (p.K 1) +
        tensorBox n (p.L n) (p.F 1 * p.E 1 - p.E 1 * p.F 1) := by
      rw [F_add, E_add, ← one_box n (p.E 1)]
      conv_lhs => rw [← box_one n (p.F n)]
      simp only [add_mul, mul_add, box_mul (p.E_loc _), box_mul (p.L_loc _),
        box_mul (p.F_loc _), box_mul (Local.one _), one_mul, mul_one]
      rw [p.LE, p.FK, smul_box, box_smul, smul_smul, ← v_add, add_neg_cancel, v_zero, one_smul]
      simp only [tensorBox, map_sub, mul_sub, sub_mul]
      abel
    rw [he, smul_add, ← smul_box, ← box_smul, ih, FE_one, K_add, L_add]
    simp only [tensorBox, map_sub, mul_sub, sub_mul]
    abel
end Gen
end Hang
end
end

section
-- Hang.Weight
noncomputable section
namespace Hang
open Stack Finset
namespace Gen
open Paint
def wt : List Bool → ℤ
  | [] => 0
  | i::s => stepWt i + wt s
variable {p : Gen} {X Y : Op} {n m : ℕ} {a b : ℤ}
theorem wt_bounds (t : List Bool) : -(t.length:ℤ) ≤ wt t ∧ wt t ≤ t.length := by
  induction t with
  | nil => simp [wt]
  | cons i s ih => cases i <;> simp [wt,stepWt] <;> omega
theorem wt_append (s t : List Bool) : wt (s++t) = wt s + wt t := by
  induction s with
  | nil => simp [wt]
  | cons i s ih => simp [wt,ih,add_assoc]
structure Wt (p : Gen) (n : ℕ) (a : ℤ) (X : Op) : Prop where
  loc : Local 0 n X
  eig : X * p.K n = p.v a • X
namespace Wt
theorem low (h : Wt p n a X) : X * p.L n = p.v (-a) • X := by
  rw [← one_smul ℂ (X * _), ← v_mul_neg p a, mul_comm, mul_smul, ← smul_mul_assoc,
    ← h.eig, mul_assoc, KL, mul_one]
theorem powerK (h : Wt p n a X) (r : ℕ) : X * (p.K n)^r = p.v (a*r) • X := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, h.eig, smul_smul,
      ← v_add, Nat.cast_succ, mul_add, mul_one]
theorem powerL (h : Wt p n a X) (r : ℕ) : X * (p.L n)^r = p.v (-a*r) • X := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, h.low, smul_smul,
      ← v_add, Nat.cast_succ, mul_add, mul_one]
theorem raise (h : Wt p n a X) : Wt p n (a+2) (X * p.E n) := by
  refine ⟨h.loc.mul (p.E_loc n),?_⟩
  rw [mul_assoc, EK, mul_smul_comm, ← mul_assoc, h.eig, smul_mul_assoc, smul_smul,
    mul_comm, v_add]
theorem lower (h : Wt p n a X) : Wt p n (a-2) (X * p.F n) := by
  refine ⟨h.loc.mul (p.F_loc n),?_⟩
  rw [mul_assoc, FK, mul_smul_comm, ← mul_assoc, h.eig, smul_mul_assoc, smul_smul,
    mul_comm, ← v_add, sub_eq_add_neg]
theorem raised (h : Wt p n a X) (r : ℕ) : Wt p n (a+2*r) (X * (p.E n)^r) := by
  induction r with
  | zero => simpa using h
  | succ r ih => rw [pow_succ, ← mul_assoc, Nat.cast_succ, mul_add, mul_one,
      ← add_assoc]; exact ih.raise
theorem lowered (h : Wt p n a X) (r : ℕ) : Wt p n (a-2*r) (X * (p.F n)^r) := by
  induction r with
  | zero => simpa using h
  | succ r ih => rw [pow_succ, ← mul_assoc, Nat.cast_succ, mul_add, mul_one,
      ← sub_sub]; exact ih.lower
theorem join (hx : Wt p n a X) (hy : Wt p m b Y) : Wt p (n+m) (a+b) (Y*X) := by
  refine ⟨hy.loc.pair hx.loc,?_⟩
  rw [K_add, box_pair hx.loc (p.K_loc _), hx.eig, hy.eig,
    mul_smul_comm, smul_mul_assoc, smul_smul, v_add]
theorem scale (hx : Wt p n a X) (c : ℂ) : Wt p n a (c • X) :=
  ⟨hx.loc.smul _, by rw [smul_mul_assoc, hx.eig, smul_comm]⟩
theorem sum {ι : Type*} {s : Finset ι} {f : ι → Op}
    (h : ∀ i ∈ s, Wt p n a (f i)) : Wt p n a (∑ i ∈ s, f i) :=
  ⟨Local.sum _ _ fun i hi => (h i hi).loc, by
    rw [sum_mul, Finset.smul_sum]; exact sum_congr rfl fun i hi => (h i hi).eig⟩
theorem bit (p : Gen) (i : Bool) : Wt p 1 (stepWt i) (put i) :=
  ⟨Local.put _, by rw [K_one, put_diag]⟩
theorem word (p : Gen) (t : List Bool) : Wt p t.length (wt t) (build t) := by
  induction t with
  | nil => exact ⟨.one _, by simp [wt]⟩
  | cons i t ih => rw [List.length_cons, Nat.add_comm, wt, build]; exact (bit p i).join ih
set_option maxHeartbeats 1000000 in
theorem orthogonal {t : List Bool} (hx : Wt p n a X) (ht : t.length = n) (hne : wt t ≠ a) :
    X * peel t = 0 := by
  have hp : p.K n * peel t = p.v (wt t) • peel t := by
    apply ext_in n
    intro u hu
    have he := (word p u).eig
    rw [hu] at he
    rw [← mul_assoc, he, smul_mul_assoc, mul_smul_comm, dual (hu.trans ht.symm)]
    split
    next h => rw [h]
    next => simp
  have h : (p.v (wt t) - p.v a) • (X * peel t) = 0 := by
    rw [sub_smul (p.v (wt t)) (p.v a) (X * peel t), ← mul_smul_comm, ← hp, ← mul_assoc, hx.eig, smul_mul_assoc, sub_self]
  exact (smul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (p.v_inj.ne hne))
theorem vanish (hx : Wt p n a X) (h : a < -(n:ℤ) ∨ (n:ℤ) < a) : X = 0 := by
  apply ext_out n
  intro t ht
  rw [hx.orthogonal ht (by have := wt_bounds t; omega), zero_mul]
theorem nonzero (hx : Wt p n a X) (h : X ≠ 0) : -(n:ℤ) ≤ a ∧ a ≤ n := by
  by_contra hn
  exact h (hx.vanish (by omega))
theorem high_zero (hx : Wt p n a X) {r : ℕ} (h : n < r) : X * (p.E n)^r = 0 := by
  by_cases he : X = 0
  · rw [he, zero_mul]
  exact (hx.raised r).vanish (by have := hx.nonzero he; omega)
theorem low_zero (hx : Wt p n a X) {r : ℕ} (h : n < r) : X * (p.F n)^r = 0 := by
  by_cases he : X = 0
  · rw [he, zero_mul]
  exact (hx.lowered r).vanish (by have := hx.nonzero he; omega)
end Wt
end Gen
end Hang
end
end

section
-- Hang.Binomial
noncomputable section
namespace Hang
open Stack Finset
namespace Gen
variable (p : Gen) {X Y : Op}
theorem q_move (h : Y*X = p.v (-2) • (X*Y)) (i : ℕ) :
    Y * X^i = p.v (-2*i) • (X^i * Y) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h,
        mul_smul_comm, ← mul_assoc, smul_smul, ← v_add, Nat.cast_add_one,
        show (-2:ℤ)*(i+1) = -2*i + -2 by ring]
def conv (X Y : Op) (n : ℕ) :=
  ∑ ij ∈ antidiagonal n, (p.coeff ij.1 * p.coeff ij.2) • (X^ij.1 * Y^ij.2)
set_option maxHeartbeats 1000000 in
theorem conv_step (h : Y*X = p.v (-2) • (X*Y)) (n : ℕ) :
    p.inc (n+1) • p.conv X Y (n+1) = p.D • ((X+Y) * p.conv X Y n) := by
  let f := fun ij : ℕ × ℕ => (p.coeff ij.1 * p.coeff ij.2) • (X^ij.1 * Y^ij.2)
  have hsplit : p.inc (n+1) • p.conv X Y (n+1) =
      (∑ ij ∈ antidiagonal (n+1), p.inc ij.1 • f ij) +
      (∑ ij ∈ antidiagonal (n+1), (p.v (-2*ij.1) * p.inc ij.2) • f ij) := by
    rw [conv, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun ij hij => ?_
    rw [← add_smul, ← p.inc_add, mem_antidiagonal.mp hij]
  rw [hsplit, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ'
    (f := fun ij => (p.v (-2*ij.1) * p.inc ij.2) • f ij)]
  simp only [inc_zero, mul_zero, zero_smul, zero_add]
  rw [conv, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun ⟨i,j⟩ _ => ?_
  dsimp only [f]
  rw [add_mul, smul_add, mul_smul_comm, mul_smul_comm, ← mul_assoc Y, q_move p h,
    smul_mul_assoc, mul_assoc (X^i), ← pow_succ' Y, ← mul_assoc X, ← pow_succ' X]
  simp only [smul_smul]
  congr 2
  · rw [← mul_assoc, inc_coeff, mul_assoc]
  · rw [mul_mul_mul_comm, inc_coeff]
    ring
theorem divided_pow (h : Y*X = p.v (-2) • (X*Y)) (n : ℕ) :
    p.coeff n • (X+Y)^n =
      ∑ ij ∈ antidiagonal n, (p.coeff ij.1 * p.coeff ij.2) • (X^ij.1 * Y^ij.2) := by
  change _ = p.conv X Y n
  induction n with
  | zero => simp [conv]
  | succ n ih =>
    apply (smul_right_injective Op (p.inc_ne n))
    dsimp only
    rw [smul_smul, inc_coeff, conv_step p h, ← ih, mul_smul_comm, smul_smul, pow_succ']
end Gen
set_option maxHeartbeats 1000000 in
theorem sum_triangle {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) (n : ℕ) :
    (∑ r ∈ range (n+1), ∑ ij ∈ antidiagonal r, f ij.1 ij.2) =
      ∑ i ∈ range (n+1), ∑ j ∈ range (n-i+1), f i j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Finset.Nat.sum_antidiagonal_eq_sum_range_succ,
      sum_range_succ (fun i => f i (n+1-i)), sum_range_succ (fun i =>
        ∑ j ∈ range (n+1-i+1), f i j), ← add_assoc, ← sum_add_distrib]
    simp only [Nat.sub_self, zero_add, sum_range_one]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [show n+1-i = n-i+1 by omega, sum_range_succ (fun j => f i j) (n-i+1)]
set_option maxHeartbeats 1000000 in
theorem sum_rectangle {M : Type*} [AddCommMonoid M] {a b n : ℕ}
    (f : ℕ → ℕ → M) (hn : a+b ≤ n) (hf : ∀ i j, a < i ∨ b < j → f i j = 0) :
    (∑ r ∈ range (n+1), ∑ ij ∈ antidiagonal r, f ij.1 ij.2) =
      ∑ i ∈ range (a+1), ∑ j ∈ range (b+1), f i j := by
  rw [sum_triangle]
  symm
  apply sum_congr_of_eq_on_inter
  · intro i hi hi'
    have := mem_range.mp hi
    have := mem_range.not.mp hi'
    omega
  · intro i _ hi
    exact sum_eq_zero fun j _ => hf i j (Or.inl (by have := mem_range.not.mp hi; omega))
  · intro i hi hi'
    apply sum_subset
    · exact range_mono (by have := mem_range.mp hi; omega)
    intro j _ hj
    exact hf i j (Or.inr (by have := mem_range.not.mp hj; omega))
end Hang
end
end

section
-- Hang.Rule
noncomputable section
namespace Hang
open Stack Finset
namespace Gen
open Paint
def transfer (p : Gen) (n m : ℕ) (a b : ℤ) (X Y : Op) (r : ℕ) : Op :=
  (p.a ((a+2*r)*(b-2*r)) * p.coeff r) • ((X * p.E n^r) * (Y * p.F m^r))
structure Rule (p : Gen) (n m : ℕ) (B : Op) : Prop where
  loc : Local (n+m) (n+m) B
  act : ∀ {a b : ℤ} {X Y : Op}, p.Wt n a X → p.Wt m b Y →
    Y * X * B = ∑ r ∈ range (n+m+1), p.transfer n m a b X Y r
variable {p : Gen} {X Y B : Op} {n m s : ℕ} {a b : ℤ}
theorem Rule.cut (h : p.Rule n m B) (hx : p.Wt n a X) (hy : p.Wt m b Y)
    (c : ℕ) (hc : c ≤ n+m) (hc' : n ≤ c ∨ m ≤ c) :
    Y * X * B = ∑ r ∈ range (c+1), p.transfer n m a b X Y r := by
  rw [h.act hx hy]
  symm
  apply sum_subset (range_mono (by omega))
  intro r _ hr
  have hr' := mem_range.not.mp hr
  rw [transfer]
  rcases hc' with hn|hm
  · rw [hx.high_zero (by omega : n < r), zero_mul, smul_zero]
  · rw [hy.low_zero (by omega : m < r), mul_zero, smul_zero]
theorem Rule.left (h : p.Rule n m B) (hx : p.Wt n a X) (hy : p.Wt m b Y) :
    Y * X * B = ∑ r ∈ range (n+1), p.transfer n m a b X Y r :=
  h.cut hx hy n (by omega) (.inl le_rfl)
theorem Rule.right (h : p.Rule n m B) (hx : p.Wt n a X) (hy : p.Wt m b Y) :
    Y * X * B = ∑ r ∈ range (m+1), p.transfer n m a b X Y r :=
  h.cut hx hy m (by omega) (.inr le_rfl)
set_option maxHeartbeats 1000000 in
theorem Wt.test (hx : p.Wt n a X) (P : Op → Prop)
    (h : ∀ t : List Bool, t.length = n → wt t = a → P (build t))
    (hs : ∀ Y (c : ℂ), P Y → P (c • Y))
    (ha : ∀ (s : Finset (List Bool)) (f : List Bool → Op),
      (∀ t ∈ s, P (f t)) → P (∑ t ∈ s, f t)) : P X := by
  have he : X = ∑ t ∈ (words n).filter (fun t => wt t = a), scalar (X * peel t) • build t := by
    conv_lhs => rw [expand hx.loc]
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro t ht ht'
    have hne : wt t ≠ a := fun he => ht' (mem_filter.mpr ⟨ht,he⟩)
    rw [hx.orthogonal (mem_words.mp ht) hne]
    simp [scalar]
  rw [he]
  refine ha _ _ fun t ht => ?_
  exact hs _ _ (h t (mem_words.mp (mem_filter.mp ht).1) (mem_filter.mp ht).2)
set_option maxHeartbeats 1000000 in
theorem linear_left (hx : p.Wt n a X) (B : Op) (m : ℕ) (b : ℤ) (Y : Op)
    (h : ∀ t : List Bool, t.length = n → wt t = a →
      Y * build t * B = ∑ r ∈ range (n+m+1), p.transfer n m a b (build t) Y r) :
    Y * X * B = ∑ r ∈ range (n+m+1), p.transfer n m a b X Y r := by
  refine hx.test (fun X => Y*X*B = ∑ r ∈ range (n+m+1), p.transfer n m a b X Y r) h ?_ ?_
  · intro Z c hz
    rw [mul_smul_comm, smul_mul_assoc, hz, Finset.smul_sum]
    apply sum_congr rfl
    intro r _
    rw [transfer, transfer, smul_mul_assoc, smul_mul_assoc, smul_comm]
  · intro s f hs
    rw [mul_sum, sum_mul]
    simp_rw [sum_congr rfl hs]
    rw [sum_comm]
    apply sum_congr rfl
    intro r _
    simp only [transfer, sum_mul, Finset.smul_sum]
set_option maxHeartbeats 1000000 in
theorem linear_right (hy : p.Wt m b Y) (B : Op) (n : ℕ) (a : ℤ) (X : Op)
    (h : ∀ t : List Bool, t.length = m → wt t = b →
      build t * X * B = ∑ r ∈ range (n+m+1), p.transfer n m a b X (build t) r) :
    Y * X * B = ∑ r ∈ range (n+m+1), p.transfer n m a b X Y r := by
  refine hy.test (fun Y => Y*X*B = ∑ r ∈ range (n+m+1), p.transfer n m a b X Y r) h ?_ ?_
  · intro Z c hz
    rw [smul_mul_assoc, smul_mul_assoc, hz, Finset.smul_sum]
    apply sum_congr rfl
    intro r _
    rw [transfer, transfer, smul_mul_assoc, mul_smul_comm, smul_comm]
  · intro s f hs
    rw [sum_mul, sum_mul, sum_congr rfl hs, sum_comm]
    apply sum_congr rfl
    intro r _
    simp only [transfer, sum_mul, mul_sum, Finset.smul_sum]
end Gen
end Hang
end
end

section
-- Hang.Split
noncomputable section
namespace Hang
open Stack Finset
namespace Gen
open Paint
variable {p : Gen} {X Y Z : Op} {n m s : ℕ} {a b c : ℤ}
theorem q_E (p : Gen) (n m : ℕ) :
    tensorBox n (p.E n) (p.K m) * up n (p.E m) =
      p.v (-2) • (up n (p.E m) * tensorBox n (p.E n) (p.K m)) := by
  rw [← one_box n (p.E m), box_mul (.one _), box_mul (p.E_loc _), mul_one, one_mul,
    EK, box_smul, smul_smul, ← v_add, neg_add_cancel, v_zero, one_smul]
theorem q_F (p : Gen) (n m : ℕ) :
    tensorBox n (p.L n) (p.F m) * p.F n =
      p.v (-2) • (p.F n * tensorBox n (p.L n) (p.F m)) := by
  rw [← box_one n (p.F n), box_mul (p.F_loc _), box_mul (p.L_loc _), mul_one, one_mul,
    LF, smul_box]
theorem split_E (hx : p.Wt n a X) (hy : p.Wt m b Y) (r : ℕ) :
    p.coeff r • ((Y * X) * p.E (n+m)^r) =
      ∑ ij ∈ antidiagonal r,
       (p.coeff ij.1 * p.coeff ij.2 * p.v ((b+2*ij.1)*ij.2)) •
       ((Y * p.E m^ij.1) * (X * p.E n^ij.2)) := by
  rw [← mul_smul_comm, E_add, add_comm (tensorBox _ _ _), p.divided_pow (p.q_E n m), mul_sum]
  refine sum_congr rfl fun ⟨i,j⟩ _ => ?_
  dsimp only
  rw [mul_smul_comm, ← map_pow, box_pow (p.E_loc _), ← mul_assoc (Y * X), mul_assoc Y X,
      hx.loc.push, ← mul_assoc, box_pair hx.loc ((p.E_loc n).pow j),
      (hy.raised i).powerK, smul_mul_assoc, smul_smul]
theorem split_F (hx : p.Wt n a X) (_hy : p.Wt m b Y) (r : ℕ) :
    p.coeff r • ((Y * X) * p.F (n+m)^r) =
      ∑ ji ∈ antidiagonal r,
       (p.coeff ji.1 * p.coeff ji.2 * p.v (-(a-2*ji.1)*ji.2)) •
       ((Y * p.F m^ji.2) * (X * p.F n^ji.1)) := by
  rw [← mul_smul_comm, F_add, p.divided_pow (p.q_F n m), mul_sum]
  refine sum_congr rfl fun ⟨i,j⟩ _ => ?_
  dsimp only
  rw [mul_smul_comm, box_pow (p.L_loc _), ← mul_assoc (Y * X), mul_assoc Y X,
    box_pair (hx.lowered i).loc ((p.L_loc n).pow j), (hx.lowered i).powerL,
    mul_smul_comm, smul_smul]
theorem exponent_left (p : Gen) (a b c : ℤ) (i j : ℕ) :
    p.a ((a+b+2*((i:ℤ)+j))*(c-2*((i:ℤ)+j))) *
        (p.coeff i * p.coeff j * p.v ((b+2*i)*j)) =
    p.a ((b+2*i)*(c-2*i)) * p.coeff i *
      (p.a ((a+2*j)*(c-2*i-2*j)) * p.coeff j) := by
  rw [v, mul_comm (p.coeff i * _), ← mul_assoc, ← a_add,
    show (a+b+2*((i:ℤ)+j))*(c-2*((i:ℤ)+j))+2*((b+2*i)*j) =
       (b+2*i)*(c-2*i)+(a+2*j)*(c-2*i-2*j) by ring, a_add]
  ring
theorem exponent_right (p : Gen) (a b c : ℤ) (i j : ℕ) :
    p.a ((a+2*((i:ℤ)+j))*(b+c-2*((i:ℤ)+j))) *
        (p.coeff i * p.coeff j * p.v (-(b-2*i)*j)) =
    p.a ((a+2*i)*(b-2*i)) * p.coeff i *
      (p.a ((a+2*i+2*j)*(c-2*j)) * p.coeff j) := by
  rw [v, mul_comm (p.coeff i * _), ← mul_assoc, ← a_add,
    show (a+2*((i:ℤ)+j))*(b+c-2*((i:ℤ)+j))+2*(-(b-2*i)*j) =
       (a+2*i)*(b-2*i)+(a+2*i+2*j)*(c-2*j) by ring, a_add]
  ring
end Gen
end Hang
end
end

section
-- Hang.Hexagon
noncomputable section
namespace Hang
open Stack Finset
namespace Gen
open Paint
variable {p : Gen} {X Y Z B C : Op} {n m s : ℕ} {a b c : ℤ}
theorem transfer_left (hx : p.Wt n a X) (hy : p.Wt m b Y) (s : ℕ) (c : ℤ)
    (Z : Op) (r : ℕ) :
    p.transfer (n+m) s (a+b) c (Y*X) Z r =
    ∑ ij ∈ antidiagonal r, (p.a ((b+2*ij.1)*(c-2*ij.1)) * p.coeff ij.1) •
      ((Y * p.E m^ij.1) * p.transfer n s a (c-2*ij.1) X (Z * p.F s^ij.1) ij.2) := by
  rw [transfer, mul_smul, ← smul_mul_assoc, split_E hx hy, sum_mul, Finset.smul_sum]
  refine sum_congr rfl fun ⟨i,j⟩ hij => ?_
  have hr : i+j = r := mem_antidiagonal.mp hij
  subst r
  dsimp only
  rw [Nat.cast_add, smul_mul_assoc, smul_smul, exponent_left, transfer,
    mul_smul_comm, smul_smul, pow_add]
  simp only [mul_assoc]
theorem transfer_right (hy : p.Wt m b Y) (hz : p.Wt s c Z) (n : ℕ) (a : ℤ)
    (X : Op) (r : ℕ) :
    p.transfer n (m+s) a (b+c) X (Z*Y) r =
    ∑ ij ∈ antidiagonal r, (p.a ((a+2*ij.1)*(b-2*ij.1)) * p.coeff ij.1) •
      (p.transfer n s (a+2*ij.1) c (X * p.E n^ij.1) Z ij.2 * (Y * p.F m^ij.1)) := by
  rw [transfer, mul_smul, ← mul_smul_comm, split_F hy hz, mul_sum, Finset.smul_sum]
  refine sum_congr rfl fun ⟨i,j⟩ hij => ?_
  have hr : i+j = r := mem_antidiagonal.mp hij
  subst r
  dsimp only
  rw [Nat.cast_add, mul_smul_comm, smul_smul, exponent_right, transfer,
    smul_mul_assoc, smul_smul, pow_add]
  simp only [mul_assoc]
set_option maxHeartbeats 1000000 in
theorem hex_left (hx : p.Wt n a X) (hy : p.Wt m b Y) (hz : p.Wt s c Z)
    (hB : p.Rule m s B) (hC : p.Rule n s C) :
    Z * (Y*X) * (up n B * C) =
      ∑ r ∈ range (n+m+s+1), p.transfer (n+m) s (a+b) c (Y*X) Z r := by
  let f := fun i j : ℕ => (p.a ((b+2*i)*(c-2*i)) * p.coeff i) •
    ((Y * p.E m^i) * p.transfer n s a (c-2*i) X (Z * p.F s^i) j)
  have hf : ∀ i j, m < i ∨ n < j → f i j = 0 := by
    intro i j h
    dsimp [f,transfer]
    rcases h with h|h
    · rw [hy.high_zero h, zero_mul, smul_zero]
    · simp [hx.high_zero h]
  simp_rw [transfer_left hx hy]
  rw [sum_rectangle f (by omega) hf]
  rw [← mul_assoc, ← mul_assoc Z, mul_assoc _ X, hx.loc.push, ← mul_assoc,
    hB.left hy hz, sum_mul, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [transfer, smul_mul_assoc, smul_mul_assoc, mul_assoc _ X C, mul_assoc (Y*_),
    ← mul_assoc (Z*_)]
  rw [hC.left hx (hz.lowered i), mul_sum, Finset.smul_sum]
set_option maxHeartbeats 1000000 in
theorem hex_right (hx : p.Wt n a X) (hy : p.Wt m b Y) (hz : p.Wt s c Z)
    (hB : p.Rule n m B) (hC : p.Rule n s C) :
    Z * Y * X * (B * up m C) =
      ∑ r ∈ range (n+(m+s)+1), p.transfer n (m+s) a (b+c) X (Z*Y) r := by
  let f := fun i j : ℕ => (p.a ((a+2*i)*(b-2*i)) * p.coeff i) •
    (p.transfer n s (a+2*i) c (X * p.E n^i) Z j * (Y * p.F m^i))
  have hf : ∀ i j, m < i ∨ s < j → f i j = 0 := by
    intro i j h
    dsimp [f,transfer]
    rcases h with h|h
    · simp [hy.low_zero h]
    · simp [hz.low_zero h]
  simp_rw [transfer_right hy hz]
  rw [sum_rectangle f (by omega) hf]
  rw [← mul_assoc, mul_assoc Z Y, mul_assoc Z, hB.right hx hy, mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [transfer, mul_smul_comm, smul_mul_assoc, ← mul_assoc Z, mul_assoc _ (Y*_),
    (hy.lowered i).loc.push, ← mul_assoc, hC.right (hx.raised i) hz, sum_mul, Finset.smul_sum]
set_option maxHeartbeats 1000000 in
theorem Rule.bundleLeft (hB : p.Rule m s B) (hC : p.Rule n s C) :
    p.Rule (n+m) s (up n B * C) := by
  constructor
  · have h₁ := hB.loc.left n
    have h₂ := hC.loc.right m
    rw [← Nat.add_assoc] at h₁
    rw [Nat.add_right_comm n s] at h₂
    exact h₁.mul h₂
  intro a c X Z hx hz
  apply linear_left hx
  intro t ht ha
  have hl : (t.take n).length = n := by simp [ht]
  have hr : (t.drop n).length = m := by simp [ht]
  have hwt : wt (t.take n) + wt (t.drop n) = a := by
    rw [← wt_append, List.take_append_drop, ha]
  rw [← hwt, ← show build (t.drop n) * build (t.take n) = build t by
    rw [← build_append, List.take_append_drop]]
  have hl' := Wt.word p (t.take n)
  have hr' := Wt.word p (t.drop n)
  rw [hl] at hl'
  rw [hr] at hr'
  exact hex_left hl' hr' hz hB hC
set_option maxHeartbeats 1000000 in
theorem Rule.bundleRight (hB : p.Rule n m B) (hC : p.Rule n s C) :
    p.Rule n (m+s) (B * up m C) := by
  constructor
  · have h₁ := hB.loc.right s
    have h₂ := hC.loc.left m
    rw [Nat.add_assoc] at h₁
    rw [Nat.add_left_comm m n] at h₂
    exact h₁.mul h₂
  intro a b X Y hx hy
  apply linear_right hy
  intro t ht hb
  have hl : (t.take m).length = m := by simp [ht]
  have hr : (t.drop m).length = s := by simp [ht]
  have hwt : wt (t.take m) + wt (t.drop m) = b := by
    rw [← wt_append, List.take_append_drop, hb]
  have he : build (t.drop m) * build (t.take m) = build t := by
    rw [← build_append, List.take_append_drop]
  rw [← hwt, ← he]
  have hl' := Wt.word p (t.take m)
  have hr' := Wt.word p (t.drop m)
  rw [hl] at hl'
  rw [hr] at hr'
  exact hex_right hx hl' hr' hB hC
end Gen
end Hang
end
end

section
-- Hang.Bracket
noncomputable section
namespace Hang
open Stack Paint Volume
def sign (b : Bool) : ℤ := if b then 1 else -1
def spinE (A : ℂ) := capQ (A^2) * cupQ (A^2)
def gate (A : ℂ) (b : Bool) : Op := A ^ sign b • (1:Op) + A ^ (-sign b) • spinE A
def braid (A : ℂ) (w : List Crossing) : Op :=
  (w.map fun c => up c.index (gate A c.positive)).prod
def Valid (n : ℕ) (w : List Crossing) := ∀ c ∈ w, c.index+1 < n
theorem braid_append (A : ℂ) (w v : List Crossing) :
    braid A (w++v) = braid A w * braid A v := by simp [braid]
theorem braid_cons (A : ℂ) (c : Crossing) (w : List Crossing) :
    braid A (c::w) = up c.index (gate A c.positive) * braid A w := by simp [braid]
def loops (A : ℂ) := -A^2 - (A⁻¹)^2
def stateWeight (A : ℂ) (e : ℤ) (n : ℕ) := A^e * loops A^n
theorem end_trace {s w : List ℕ} {n : ℕ} (hg : Good n s) (hw : TL.Fits n w)
    (hs : ∀ X, close countTL.μ n (countTL.eval w * X) = sample n s X)
    (t : TL) : close t.μ n (t.eval w) = t.δ ^ (sealLabels n s n).eraseDups.length • (1:Op) := by
  obtain ⟨k,hk⟩ := TL.universal hw
  have h := hs 1
  rw [mul_one, hk, sample_end hg.size] at h
  have hh : (2:ℂ)^k = 2^(sealLabels n s n).eraseDups.length := scalar_inj h
  have he : k = (sealLabels n s n).eraseDups.length := by
    have hp : (2:ℝ)^k = 2^(sealLabels n s n).eraseDups.length := by exact_mod_cast hh
    exact (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective hp
  rw [hk,he]
theorem spin_loop {A : ℂ} (ha : A ≠ 0) :
    (spinTL (A^2) (pow_ne_zero _ ha)).δ = loops A := by
  change -A^2-(A^2)⁻¹ = _
  rw [loops, inv_pow]
set_option maxHeartbeats 1000000 in
theorem trace_states {A : ℂ} (ha : A ≠ 0) {n : ℕ} {cs : List Crossing} (hc : Valid n cs)
    {s w : List ℕ} (hg : Good n s) (hw : TL.Fits n w)
    (hs : ∀ X, close countTL.μ n (countTL.eval w * X) = sample n s X) (e : ℤ) :
    A^e • close (μQ (A^2)) n ((spinTL (A^2) (pow_ne_zero _ ha)).eval w * braid A cs) =
      states (stateWeight A) n cs s e • (1:Op) := by
  let t := spinTL (A^2) (pow_ne_zero _ ha)
  induction cs generalizing s w e with
  | nil =>
    change A^e • close t.μ n (t.eval w * 1) =
      stateWeight A e (sealLabels n s n).eraseDups.length • (1:Op)
    rw [mul_one, end_trace hg hw hs, smul_smul, stateWeight, show t.δ = loops A from spin_loop ha]
  | cons c cs ih =>
    have hi := hc c (by simp)
    have hc' : Valid n cs := fun _ hx => hc _ (List.mem_cons_of_mem _ hx)
    have hw' : TL.Fits n (w++[c.index]) := hw.append (by simpa [TL.Fits] using (show c.index+2 ≤ n from hi))
    have hs' : ∀ X, close countTL.μ n (countTL.eval (w++[c.index]) * X) =
        sample n (connect n c.index s) X := by
      intro X
      rw [TL.eval_append, TL.eval_cons, TL.eval_nil, mul_one, mul_assoc, hs, sample_step hg hi]
    have h₁ := ih hc' hg hw hs (e + sign c.positive)
    have h₂ := ih hc' (hg.connect hi) hw' hs' (e - sign c.positive)
    rw [TL.eval_append, TL.eval_cons, TL.eval_nil, mul_one, mul_assoc, sub_eq_add_neg] at h₂
    simp only [sign, connect, extend, newRow, len_merge] at h₁ h₂
    rw [states, sub_eq_add_neg]
    rw [add_smul, ← h₁, ← h₂, braid_cons, gate, map_add, map_smul, map_one, map_smul,
      add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, mul_add, mul_smul_comm,
      mul_smul_comm, map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul,
      zpow_add₀ ha, zpow_add₀ ha]
    rfl
theorem bracket_trace (b : Braid) (hb : Valid b.width b.word) {A : ℂ} (ha : A ≠ 0) :
    close (μQ (A^2)) b.width (braid A b.word) = bracket b A • (1:Op) := by
  have h := trace_states ha hb (Good.start _) (TL.Fits.nil _)
    (fun X => by rw [TL.eval_nil, one_mul, sample_init]) 0
  rw [TL.eval_nil, one_mul, zpow_zero, one_smul] at h
  exact h
theorem Valid.cable {b : Braid} (hb : Valid b.width b.word) (k : ℕ) :
    Valid (Volume.cable b k).width (Volume.cable b k).word := by
  intro c hc
  obtain ⟨g,hg,h⟩ := List.mem_flatMap.mp hc
  obtain ⟨i,hi,h'⟩ := List.mem_flatMap.mp h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h'
  have hx := Nat.mul_le_mul_right k (show g.index+2 ≤ b.width from hb g hg)
  rw [Nat.add_mul, two_mul] at hx
  have := List.mem_range.mp hi
  dsimp [Volume.cable]
  omega
end Hang
end
end

section
-- Hang.Fundamental
noncomputable section
namespace Hang
open Stack Finset
namespace Gen
open Paint
variable (p : Gen)
theorem spin_loc (A : ℂ) : Local 2 2 (spinE A) :=
  ((((pair_cap _ _).smul _).add (pair_cap _ _))).mul
    ((pair_cup _ _).add ((pair_cup _ _).smul _))
theorem gate_loc (A : ℂ) (b : Bool) : Local 2 2 (gate A b) :=
  ((Local.one 2).smul _).add ((spin_loc A).smul _)
theorem gate_pos (A : ℂ) : gate A true = A • (1:Op) + A⁻¹ • spinE A := by
  simp [gate, sign]
theorem gate_neg (A : ℂ) : gate A false = A⁻¹ • (1:Op) + A • spinE A := by
  simp [gate, sign]
theorem gate_inverse (b : Bool) : gate p.A b * gate p.A (!b) = 1 := by
  have h := (spinTL (p.A^2) (pow_ne_zero _ p.ne)).square
  change spinE p.A * spinE p.A = (-p.A^2 - (p.A^2)⁻¹) • spinE p.A at h
  have h₁ : p.A * p.A + p.A⁻¹ * p.A⁻¹ + (-p.A^2 - (p.A^2)⁻¹) = 0 := by rw [← inv_pow]; ring
  cases b
  · rw [Bool.not_false, gate_neg, gate_pos]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add, smul_smul,
      mul_inv_cancel₀ p.ne, one_smul, h, add_assoc]
    rw [← add_smul, ← add_smul, ← mul_assoc p.A⁻¹ p.A, inv_mul_cancel₀ p.ne, one_mul, ← add_assoc, h₁, zero_smul, add_zero]
  · rw [Bool.not_true, gate_pos, gate_neg]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add, smul_smul,
      inv_mul_cancel₀ p.ne, one_smul, h, add_assoc]
    rw [← add_smul, ← add_smul, ← mul_assoc p.A p.A⁻¹, mul_inv_cancel₀ p.ne, one_mul, ← add_assoc, add_comm (p.A⁻¹*p.A⁻¹), h₁, zero_smul, add_zero]
set_option maxHeartbeats 1000000 in
theorem rule_bit (i j : Bool) :
    put j * put i * gate p.A true =
    ∑ r ∈ range (1+1+1),
      p.transfer 1 1 (stepWt i) (stepWt j) (put i) (put j) r := by
  have he : p.E 1 ^ 2 = 0 := by rw [E_one, incBit, sq]; simp [mul_assoc, pp_ft]
  have hl : p.A⁻¹ * (p.A^2 - (p.A^2)⁻¹) = p.A + p.A⁻¹ * (-(p.A^2)⁻¹) := by
    have := p.ne
    field_simp; ring
  have hv : p.A⁻¹ * (-p.A^2) = -p.A := by have := p.ne; field_simp
  rw [gate_pos, sum_range_succ, sum_range_succ, sum_range_one]
  have ht : p.transfer 1 1 (stepWt i) (stepWt j) (put i) (put j) 2 = 0 := by
    rw [transfer, he, mul_zero, zero_mul, smul_zero]
  rw [ht, add_zero]
  simp only [transfer, Nat.cast_zero, Nat.cast_one, mul_zero, add_zero, sub_zero, pow_zero,
    coeff_zero, mul_one, pow_one, coeff_one, E_one, F_one]
  cases i <;> cases j <;>
    simp only [spinE, capQ, cupQ, incBit, decBit, mul_add, add_mul, mul_assoc,
      pp_same, pp_ft, pp_tf, mul_smul_comm, smul_mul_assoc, smul_zero, add_zero,
      zero_add, zero_mul, mul_zero, mul_one, smul_smul] <;>
    norm_num [stepWt, D, v_neg, a_neg, hl, add_smul]
  · rw [inv_mul_cancel₀ (pow_ne_zero _ p.ne), one_smul, smul_smul, hv, neg_smul, ← add_assoc, add_neg_cancel, zero_add]
  · rw [smul_smul, mul_neg, neg_smul, add_left_comm]
theorem single (t : List Bool) (h : t.length = 1) : ∃ i : Bool, t = [i] :=
  List.length_eq_one_iff.mp h
theorem rule_gate : p.Rule 1 1 (gate p.A true) := by
  refine ⟨gate_loc _ _,?_⟩
  intro a b X Y hx hy
  apply linear_left hx
  intro t ht ha
  apply linear_right hy
  intro u hu hb
  obtain ⟨i,rfl⟩ := single t ht
  obtain ⟨j,rfl⟩ := single u hu
  subst a b
  simpa [wt,build] using p.rule_bit i j
end Gen
end Hang
end
end

section
-- Hang.Grid
noncomputable section
namespace Hang
open Stack Finset
namespace Gen
variable (p : Gen)
def row (b : Bool) : ℕ → Op
  | 0 => 1
  | k+1 => up k (gate p.A b) * row b k
def cross (b : Bool) (k : ℕ) : ℕ → Op
  | 0 => 1
  | m+1 => p.row b k * lift (cross b k m)
@[simp] theorem row_zero (b : Bool) : p.row b 0 = 1 := rfl
theorem row_succ (b : Bool) (k : ℕ) :
    p.row b (k+1) = up k (gate p.A b) * p.row b k := rfl
@[simp] theorem cross_zero (b : Bool) (k : ℕ) : p.cross b k 0 = 1 := rfl
theorem cross_succ (b : Bool) (k m : ℕ) :
    p.cross b k (m+1) = p.row b k * lift (p.cross b k m) := rfl
@[simp] theorem row_one (b : Bool) : p.row b 1 = gate p.A b := by simp [row_succ]
@[simp] theorem cross_one (b : Bool) (k : ℕ) :
    p.cross b k 1 = p.row b k := by simp [cross_succ]
@[simp] theorem zero_cross (b : Bool) (k : ℕ) : p.cross b 0 k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [cross_succ, ih]
theorem row_loc (b : Bool) (k : ℕ) : Local (k+1) (k+1) (p.row b k) := by
  induction k with
  | zero => exact Local.one _
  | succ k ih => exact ((gate_loc p.A b).left k).mul (ih.right 1)
theorem cross_loc (b : Bool) (k m : ℕ) : Local (k+m) (k+m) (p.cross b k m) := by
  induction m with
  | zero => exact Local.one _
  | succ m ih =>
    have h := (p.row_loc b k).right m
    rw [Nat.add_right_comm k 1] at h
    exact h.mul (ih.sh 1)
theorem cross_right (b : Bool) (k m s : ℕ) :
    p.cross b k (m+s) = p.cross b k m * up m (p.cross b k s) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, cross_succ, ih, map_mul, cross_succ, up_succ, mul_assoc]
theorem cross_left_succ (b : Bool) (k s : ℕ) :
    p.cross b (k+1) s = up k (p.cross b 1 s) * p.cross b k s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [cross_succ, ih, map_mul, row_succ, cross_succ _ _ 1, row_one, map_mul,
        cross_succ p b k s]
    have h : lift (up k (p.cross b 1 s)) = up k (lift (p.cross b 1 s)) := by
      rw [← up_succ, up_add]; rfl
    rw [← h, ← up_succ, mul_assoc, ← mul_assoc (p.row b k), ← (row_loc p b k) _]
    simp only [mul_assoc]
theorem cross_left (b : Bool) (k m s : ℕ) :
    p.cross b (k+m) s = up k (p.cross b m s) * p.cross b k s := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, cross_left_succ, ih, cross_left_succ p b m, map_mul,
      up_add, mul_assoc]
theorem row_inverse (b : Bool) (k : ℕ) : p.row b k * p.cross (!b) 1 k = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [row_succ, cross_right, cross_one, row_one, mul_assoc, ← mul_assoc (p.row b k), ih,
      one_mul, ← map_mul, gate_inverse, map_one]
theorem cross_inverse (b : Bool) (k m : ℕ) :
    p.cross b k m * p.cross (!b) m k = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [cross_succ, Nat.add_comm m 1, cross_left, up_one,
      mul_assoc, ← mul_assoc (lift _), ← map_mul, ih, map_one, one_mul, row_inverse]
set_option maxHeartbeats 1000000 in
theorem rule_empty (k m : ℕ) (h : k = 0 ∨ m = 0) : p.Rule k m 1 := by
  refine ⟨Local.one _,?_⟩
  intro a b X Y hx hy
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · by_cases hx' : X = 0
    · simp [transfer,hx']
    by_cases hy' : Y = 0
    · simp [transfer,hy']
    rcases h with h|h
    · have h₀ : a = 0 := by have := hx.nonzero hx'; omega
      simp [transfer, h₀, (hx.loc.push Y).symm, show X*Y=Y*X from by subst k; exact hx.loc.push Y]
    · have h₀ : b = 0 := by have := hy.nonzero hy'; omega
      subst m
      have he : Y*X=X*Y := hy.loc.push X
      simp [transfer, h₀, he]
  intro i _ hi
  rcases h with h|h
  · simp [transfer,hx.high_zero (by omega : k < i)]
  · simp [transfer,hy.low_zero (by omega : m < i)]
theorem rule_row (k : ℕ) : p.Rule k 1 (p.row true k) := by
  induction k with
  | zero => exact p.rule_empty 0 1 (.inl rfl)
  | succ k ih => exact p.rule_gate.bundleLeft ih
theorem rule_cross (k m : ℕ) : p.Rule k m (p.cross true k m) := by
  induction m with
  | zero => exact p.rule_empty k 0 (.inr rfl)
  | succ m ih =>
    rw [Nat.add_comm m 1, cross_right, cross_one]
    exact (p.rule_row k).bundleRight ih
end Gen
end Hang
end
end

section
-- Hang.Wiring
noncomputable section
namespace Hang
open Stack Finset
namespace Gen
open Volume
variable (p : Gen)
def wire (k : ℕ) (w : List Crossing) :=
  (w.map fun c => up (c.index*k) (p.cross c.positive k k)).prod
@[simp] theorem wire_nil (k : ℕ) : p.wire k [] = 1 := rfl
theorem wire_cons (k : ℕ) (c : Crossing) (w : List Crossing) :
    p.wire k (c::w) = up (c.index*k) (p.cross c.positive k k) * p.wire k w := by
  simp [wire]
theorem wire_append (k : ℕ) (w v : List Crossing) :
    p.wire k (w++v) = p.wire k w * p.wire k v := by simp [wire]
theorem expand_row (b : Bool) (off r k : ℕ) :
    braid p.A ((List.range k).map fun i => ⟨off+k-1-i+r, b⟩) =
    up (off+r) (p.row b k) := by
  induction k with
  | zero => simp [braid]
  | succ k ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, braid_cons, row_succ,
        map_mul, ← up_add, ← ih]
    have he : ∀ i, off+(k+1)-1-(i+1)+r = off+k-1-i+r := by intro; omega
    simp only [Function.comp_def, he, show off+(k+1)-1-0+r = off+r+k by omega]
theorem expand_grid (b : Bool) (off k m : ℕ) :
    braid p.A ((List.range m).flatMap fun r =>
      (List.range k).map fun i => ⟨off+k-1-i+r, b⟩) =
    up off (p.cross b k m) := by
  induction m with
  | zero => simp [braid]
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, braid_append, ih, expand_row, cross_right, cross_one, map_mul, up_add]
theorem expand_cable (k : ℕ) (b : Braid) :
    braid p.A (cable b k).word = p.wire k b.word := by
  cases b with
  | mk n w =>
    induction w with
    | nil => rfl
    | cons c cs ih =>
      simp only [cable, List.flatMap_cons, braid_append, expand_grid, wire_cons] at ih ⊢
      rw [ih]
set_option maxHeartbeats 1000000 in
theorem double (k : ℕ) (b : Braid) :
    p.wire k (cable b 2).word = p.wire (2*k) b.word := by
  cases b with
  | mk n w =>
    induction w with
    | nil => rfl
    | cons c cs ih =>
      simp only [cable, List.flatMap_cons, wire_append, List.range_succ, List.range_zero,
        List.append_nil, List.nil_append, List.map_append, List.map_cons, List.map_nil,
        List.flatMap_append, List.flatMap_nil, wire_cons, wire_nil, mul_one] at ih ⊢
      rw [ih]
      simp only [show c.index*2+2-1-0+0 = c.index*2+1 by omega,
        show c.index*2+2-1-1+0 = c.index*2 by omega,
        show c.index*2+2-1-0+1 = c.index*2+1+1 by omega,
        show c.index*2+2-1-1+1 = c.index*2+1 by omega]
      have he : 2*k = k+k := two_mul k
      rw [← Nat.mul_assoc c.index 2 k, he, cross_right, cross_left, map_mul, map_mul, map_mul]
      simp only [Nat.add_mul, one_mul, up_add, map_mul, mul_assoc]
theorem cable_trace (k : ℕ) {b : Braid} (h : Valid b.width b.word) :
    close (μQ (p.A^2)) (b.width*k) (p.wire k b.word) =
      bracket (cable b k) p.A • (1:Op) := by
  rw [← expand_cable p k b]
  exact bracket_trace _ (Valid.cable h k) p.ne
end Gen
end Hang
end
end

section
-- Hang.Equivariant
noncomputable section
namespace Hang
open Stack Finset
namespace Gen
structure Inter (p : Gen) (n : ℕ) (X : Op) : Prop where
  loc : Local n n X
  k : p.K n * X = X * p.K n
  e : p.E n * X = X * p.E n
  f : p.F n * X = X * p.F n
variable {p : Gen} {n m : ℕ} {X Y : Op}
namespace Inter
theorem l (h : p.Inter n X) : p.L n * X = X * p.L n := by
  calc
    _ = p.L n * (X * p.K n) * p.L n := by rw [mul_assoc, mul_assoc, KL, mul_one]
    _ = _ := by rw [← h.k, ← mul_assoc, LK, one_mul]
theorem one (p : Gen) (n : ℕ) : p.Inter n 1 :=
  ⟨Local.one _, by simp, by simp, by simp⟩
theorem mul (h : p.Inter n X) (g : p.Inter n Y) : p.Inter n (X * Y) :=
  ⟨h.loc.mul g.loc, by rw [← mul_assoc,h.k,mul_assoc,g.k,mul_assoc],
    by rw [← mul_assoc,h.e,mul_assoc,g.e,mul_assoc],
    by rw [← mul_assoc,h.f,mul_assoc,g.f,mul_assoc]⟩
theorem add (h : p.Inter n X) (g : p.Inter n Y) : p.Inter n (X + Y) :=
  ⟨h.loc.add g.loc, by rw [mul_add,h.k,g.k,add_mul], by rw [mul_add,h.e,g.e,add_mul],
    by rw [mul_add,h.f,g.f,add_mul]⟩
theorem scale (h : p.Inter n X) (c : ℂ) : p.Inter n (c • X) :=
  ⟨h.loc.smul _, by rw [mul_smul_comm,h.k,smul_mul_assoc],
    by rw [mul_smul_comm,h.e,smul_mul_assoc], by rw [mul_smul_comm,h.f,smul_mul_assoc]⟩
theorem right (h : p.Inter n X) (m : ℕ) : p.Inter (n+m) X := by
  refine ⟨h.loc.right _, ?_, ?_, ?_⟩
  · rw [K_add, tensorBox, mul_assoc, h.loc, ← mul_assoc, h.k, mul_assoc]
  · rw [E_add, add_mul, mul_add, tensorBox, mul_assoc, h.loc, ← mul_assoc, h.e, h.loc, mul_assoc]
  · rw [F_add, add_mul, mul_add, tensorBox, h.f, mul_assoc, h.loc, ← mul_assoc, h.l, mul_assoc]
theorem left (h : p.Inter m X) (n : ℕ) : p.Inter (n+m) (up n X) := by
  refine ⟨h.loc.left _, ?_, ?_, ?_⟩
  · rw [K_add, tensorBox, mul_assoc, ← map_mul, h.k, map_mul, ← mul_assoc, ← p.K_loc n, mul_assoc]
  · rw [E_add, add_mul, mul_add, tensorBox, mul_assoc, ← map_mul, h.k, map_mul,
      ← mul_assoc, ← p.E_loc n, ← map_mul, h.e, map_mul, mul_assoc]
  · rw [F_add, add_mul, mul_add, tensorBox, p.F_loc n, mul_assoc, ← map_mul,
      h.f, map_mul, ← mul_assoc, ← p.L_loc n, mul_assoc]
theorem onMore (h : p.Inter n X) (hn : n ≤ m) : p.Inter m X := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact h.right _
end Inter
variable (p)
theorem E_two : p.E 2 = incBit * lift (diag fun i => p.v (stepWt i)) + lift incBit := by
  rw [show 2 = 1+1 from rfl, E_add, E_one, K_one]; rfl
theorem F_two : p.F 2 = decBit + diag (fun i => p.v (-stepWt i)) * lift decBit := by
  rw [show 2 = 1+1 from rfl, F_add, F_one, L_one]; rfl
theorem K_two : p.K 2 = diag (fun i => p.v (stepWt i)) * lift (diag fun i => p.v (stepWt i)) := by
  rw [show 2 = 1+1 from rfl, K_add, K_one]; rfl
theorem put_diag_mul (f : Bool → ℂ) (i : Bool) (X : Op) :
    put i * (diag f * X) = f i • (put i * X) := by
  rw [← mul_assoc, put_diag, smul_mul_assoc]
theorem cap_diag_mul (f : Bool → ℂ) (i : Bool) (X : Op) :
    diag f * (pop i * X) = f i • (pop i * X) := by
  rw [← mul_assoc, diag_pop, smul_mul_assoc]
theorem cup_E : cupQ (p.A^2) * p.E 2 = 0 := by
  rw [E_two, cupQ, add_mul, smul_mul_assoc, mul_add, mul_add]
  simp only [incBit, mul_assoc, put_lift, pp_same, pp_ft, mul_zero, add_zero, zero_add,
    put_diag_mul, smul_smul]
  simp [stepWt, p.ne]
theorem cup_F : cupQ (p.A^2) * p.F 2 = 0 := by
  rw [F_two, cupQ, add_mul, smul_mul_assoc, mul_add, mul_add]
  simp only [decBit, mul_assoc, put_lift, pp_same, pp_tf, mul_zero, zero_add,
    put_diag_mul, mul_smul_comm, smul_smul]
  simp [stepWt, p.ne]
theorem cup_K : cupQ (p.A^2) * p.K 2 = cupQ (p.A^2) := by
  rw [K_two, cupQ, add_mul, smul_mul_assoc]
  simp only [mul_assoc, put_lift, put_diag_mul, mul_smul_comm, smul_smul]
  simp [stepWt, v_neg, p.ne]
  exact (neg_smul ((p.A^2)⁻¹) (put false * put true)).symm
theorem E_cap : p.E 2 * capQ (p.A^2) = 0 := by
  rw [E_two, capQ, add_mul, mul_add, mul_add]
  simp only [incBit, mul_assoc, lift_pop_mul, pp_same, pp_ft, mul_zero,
    diag_pop, mul_smul_comm, smul_smul]
  simp [stepWt, v_neg, p.ne]
theorem F_cap : p.F 2 * capQ (p.A^2) = 0 := by
  rw [F_two, capQ, add_mul, mul_add, mul_add]
  simp only [decBit, mul_assoc, lift_pop_mul, pp_same, pp_tf, mul_zero,
    cap_diag_mul, mul_smul_comm, smul_smul]
  simp [stepWt, v_neg, p.ne]
theorem K_cap : p.K 2 * capQ (p.A^2) = capQ (p.A^2) := by
  rw [K_two, capQ, mul_add, mul_smul_comm]
  simp only [mul_assoc, lift_pop_mul, diag_pop, mul_smul_comm, cap_diag_mul, smul_smul]
  simp [stepWt, v_neg, p.ne]
  exact (neg_smul (p.A^2) (pop false * pop true)).symm
theorem inter_spin : p.Inter 2 (spinE p.A) := by
  rw [spinE]
  refine ⟨spin_loc _, ?_, ?_, ?_⟩
  · rw [← mul_assoc, K_cap, mul_assoc, cup_K]
  · rw [← mul_assoc, E_cap, mul_assoc, cup_E, zero_mul, mul_zero]
  · rw [← mul_assoc, F_cap, mul_assoc, cup_F, zero_mul, mul_zero]
theorem inter_gate (b : Bool) : p.Inter 2 (gate p.A b) :=
  ((Inter.one p 2).scale _).add (p.inter_spin.scale _)
theorem inter_row (b : Bool) (k : ℕ) : p.Inter (k+1) (p.row b k) := by
  induction k with
  | zero => exact .one _ _
  | succ k ih => exact ((p.inter_gate b).left k).mul (ih.right 1)
theorem inter_cross (b : Bool) (n m : ℕ) : p.Inter (n+m) (p.cross b n m) := by
  induction m with
  | zero => exact .one _ _
  | succ m ih =>
    have h := (p.inter_row b n).right m
    rw [Nat.add_right_comm n 1] at h
    have h' := ih.left 1
    rw [Nat.add_comm 1] at h'
    exact h.mul h'
theorem inter_wire (k : ℕ) {w : List Volume.Crossing} {n : ℕ} (hw : Valid n w) :
    p.Inter (n*k) (p.wire k w) := by
  induction w with
  | nil => exact .one _ _
  | cons c w ih =>
    rw [wire_cons]
    refine ((p.inter_cross c.positive k k).left (c.index*k) |>.onMore ?_).mul
      (ih (fun _ h => hw _ (List.mem_cons_of_mem _ h)))
    rw [← two_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right k (hw c (by simp))
end Gen
end Hang
end
end

section
-- Hang.Highest
noncomputable section
namespace Hang
open Stack Finset
namespace Gen
variable {p : Gen} {k n r : ℕ} {a : ℤ} {X : Op}
theorem Wt.exchange (hx : p.Wt k a X) :
    X * p.F k * p.E k = X * p.E k * p.F k + p.num a • X := by
  apply sub_eq_iff_eq_add'.mp
  apply smul_right_injective Op p.D_ne
  dsimp only
  rw [mul_assoc, mul_assoc, ← mul_sub, ← mul_smul_comm, FE, mul_sub, hx.eig, hx.low,
    smul_smul, mul_comm, num_D]
  exact (sub_smul _ _ X).symm
theorem Wt.retract (hx : p.Wt k a X) (h : X * p.E k = 0) (i : ℕ) :
    X * p.F k^(i+1) * p.E k =
      (p.num (i+1) * p.num (a-i)) • (X * p.F k^i) := by
  induction i with
  | zero => rw [pow_one, hx.exchange, h]; simp
  | succ i ih =>
    rw [pow_succ _ (i+1), ← mul_assoc X, (hx.lowered (i+1)).exchange, ih,
      smul_mul_assoc, mul_assoc, ← pow_succ, ← add_smul, Nat.cast_succ, p.num_stride ((i:ℤ)+1) a,
      show a-((i:ℤ)+1)+1 = a-i by ring]
theorem Wt.no_negative (hx : p.Wt k a X) (h : X * p.E k = 0) (ha : a < 0) : X = 0 := by
  suffices ∀ i : ℕ, X * p.F k^i = 0 → X = 0 from
    this (k+1) (hx.low_zero (by omega))
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hz
    have h' := hx.retract h i
    rw [hz, zero_mul, eq_comm] at h'
    exact ih ((smul_eq_zero.mp h').resolve_left (mul_ne_zero
      (p.num_ne (by omega)) (p.num_ne (by omega))))
def ladder (p : Gen) (k n : ℕ) (X : Op) : ℕ → Op
  | 0 => X
  | i+1 => (p.num (n-(i:ℤ)))⁻¹ • (ladder p k n X i * p.F k)
@[simp] theorem ladder_zero : p.ladder k n X 0 = X := rfl
theorem ladder_succ (i : ℕ) : p.ladder k n X (i+1) =
    (p.num (n-(i:ℤ)))⁻¹ • (p.ladder k n X i * p.F k) := rfl
theorem Wt.ladder_wt (hx : p.Wt k n X) (i : ℕ) :
    p.Wt k (n-2*(i:ℤ)) (p.ladder k n X i) := by
  induction i with
  | zero => simpa using hx
  | succ i ih => rw [ladder_succ, Nat.cast_succ, mul_add, mul_one, ← sub_sub]; exact ih.lower.scale _
theorem ladder_down (p : Gen) (X : Op) (k : ℕ) (hi : r < n) :
    p.ladder k n X r * p.F k = p.num (n-(r:ℤ)) • p.ladder k n X (r+1) := by
  rw [ladder_succ, smul_smul, mul_inv_cancel₀ (p.num_ne (by omega)), one_smul]
set_option maxHeartbeats 1000000 in
theorem Wt.ladder_up (hx : p.Wt k n X) (h : X * p.E k = 0) (hr : r ≤ n) :
    p.ladder k n X r * p.E k = p.num r • p.ladder k n X (r-1) := by
  induction r with
  | zero => simp [h]
  | succ i ih =>
    have h₁ : p.ladder k n X i * p.E k * p.F k =
        (p.num i * p.num (n-(i:ℤ)+1)) • p.ladder k n X i := by
      cases i with
      | zero => simp [h]
      | succ j =>
        rw [ih (by omega), Nat.add_sub_cancel, smul_mul_assoc, ladder_down p X k (by omega : j < n),
          smul_smul, Nat.cast_succ, show (n:ℤ)-(j+1)+1 = n-j by ring]
    rw [ladder_succ, smul_mul_assoc, (hx.ladder_wt i).exchange, h₁, ← add_smul, ← num_stride,
      smul_smul, mul_left_comm, inv_mul_cancel₀ (p.num_ne (by omega)), mul_one, Nat.cast_succ,
      Nat.add_sub_cancel]
theorem Wt.ladder_end (hx : p.Wt k n X) (h : X * p.E k = 0) :
    p.ladder k n X n * p.F k = 0 := by
  apply (hx.ladder_wt n).lower.no_negative _ (by omega)
  rw [(hx.ladder_wt n).exchange, hx.ladder_up h le_rfl]
  cases n with
  | zero => simp
  | succ i =>
    rw [Nat.add_sub_cancel, smul_mul_assoc, ladder_down p X k (by omega : i < i+1),
      smul_smul, Nat.cast_succ, show (i:ℤ)+1-i = 1 by ring, num_one, mul_one,
      show (i:ℤ)+1-2*(i+1) = -(i+1) by ring, num_neg, ← add_smul, add_neg_cancel, zero_smul]
structure Spin (p : Gen) (k n : ℕ) where
  V : ℕ → Op
  weight : ∀ i ≤ n, p.Wt k (n-2*(i:ℤ)) (V i)
  raise : ∀ i ≤ n, V i * p.E k = p.num i • V (i-1)
  lower : ∀ i ≤ n, V i * p.F k = p.num (n-(i:ℤ)) • V (i+1)
def Wt.spin (hx : p.Wt k n X) (h : X * p.E k = 0) : Spin p k n where
  V := p.ladder k n X
  weight i _ := hx.ladder_wt i
  raise _ hi := hx.ladder_up h hi
  lower i hi := by
    rcases hi.eq_or_lt with he|hl
    · subst i; rw [hx.ladder_end h, sub_self, num_zero, zero_smul]
    · exact ladder_down p X k hl
end Gen
end Hang
end
end

section
-- Hang.Reframe
noncomputable section
namespace Hang
open Stack Finset
namespace Stack
variable {ι τ : Type} {k : ℕ} {s : Finset ι} {t : Finset τ}
def Indep (s : Finset ι) (V : ι → Op) :=
  ∀ c : ι → ℂ, (∑ i ∈ s, c i • V i) = 0 → ∀ i ∈ s, c i = 0
theorem Indep.linear {V : ι → Op} (h : Indep s V) :
    LinearIndependent ℂ (fun i : ↥s => V i.val) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let f := fun j => if h : j ∈ s then c ⟨j,h⟩ else 0
  have he : ∑ i ∈ s, f i • V i = 0 := by
    rw [← sum_attach s, attach_eq_univ]
    simpa [f] using hc
  simpa [f] using h f he _ i.property
theorem Indep.coefficients {V : ι → Op} (h : Indep s V) (f g : ι → ℂ)
    (he : ∑ i ∈ s, f i • V i = ∑ i ∈ s, g i • V i) :
    ∀ i ∈ s, f i = g i := by
  have hz : ∑ i ∈ s, (f i - g i) • V i = 0 := by
    simp_rw [show ∀ i, (f i - g i) • V i = _ from fun i => sub_smul (f i) (g i) (V i)]
    rw [sum_sub_distrib,he,sub_self]
  exact fun i hi => sub_eq_zero.mp (h _ hz i hi)
set_option maxHeartbeats 1000000 in
theorem reframe {V : ι → Op} {U D : τ → Op} {P : Op}
    (hs : Indep s V) (hcard : #s = #t)
    (hV : ∀ i ∈ s, Local 0 k (V i)) (hP : ∀ i ∈ s, V i * P = V i)
    (hd : ∀ j ∈ t, Local k 0 (D j))
    (hold : ∑ j ∈ t, D j * U j = P) :
    ∃ W : ι → Op, (∀ i, Local k 0 (W i)) ∧
      (∑ i ∈ s, W i * V i) = P := by
  classical
  let us := fun j : ↥t => U j.val
  let vs := fun i : ↥s => V i.val
  have hsub : Submodule.span ℂ (Set.range vs) ≤ Submodule.span ℂ (Set.range us) := by
    rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
    refine ⟨fun j => scalar (V i * D j),?_⟩
    have e : ∑ j ∈ t, scalar (V i * D j) • U j = V i := by
      conv_rhs => rw [← hP _ i.property, ← hold, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      conv_rhs => rw [← mul_assoc, ((hV _ i.property).mul (hd j hj)).scalar_eq,
        smul_mul_assoc, one_mul]
    rw [← sum_attach t, attach_eq_univ] at e
    exact e
  let := FiniteDimensional.span_of_finite ℂ (Set.finite_range us)
  have heq := Submodule.eq_of_le_of_finrank_le hsub (by
    rw [finrank_span_eq_card hs.linear, Fintype.card_coe, hcard, ← Fintype.card_coe t]
    exact finrank_range_le_card us)
  have hex : ∀ j ∈ t, ∃ f : ι → ℂ, (∑ i ∈ s, f i • V i) = U j := by
    intro j hj
    have hu : U j ∈ Submodule.span ℂ (Set.range vs) := by
      rw [heq]
      exact Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hu
    refine ⟨fun i => if hi : i ∈ s then c ⟨i,hi⟩ else 0,?_⟩
    rw [← sum_attach s, attach_eq_univ]
    simpa [vs] using hc
  choose! f hf using hex
  refine ⟨fun i => ∑ j ∈ t, f j i • D j, fun i =>
    Local.sum _ _ fun j hj => (hd j hj).smul _, ?_⟩
  simp_rw [sum_mul]
  rw [sum_comm, ← hold]
  refine sum_congr rfl fun j hj => ?_
  conv_rhs => rw [← hf j hj, mul_sum]
  simp only [smul_mul_assoc, mul_smul_comm]
theorem reframe_dual [DecidableEq ι] {V W : ι → Op} {P : Op}
    (hs : Indep s V) (hV : ∀ i ∈ s, Local 0 k (V i)) (hP : ∀ i ∈ s, V i * P = V i)
    (hW : ∀ i, Local k 0 (W i)) (h : ∑ i ∈ s, W i * V i = P) (i : ι) (hi : i ∈ s) :
    ∀ j ∈ s, V i * W j = if i = j then 1 else 0 := by
  have e : (∑ j ∈ s, scalar (V i * W j) • V j) = V i := by
    conv_rhs => rw [← hP i hi, ← h, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    conv_rhs => rw [← mul_assoc, ((hV i hi).mul (hW j)).scalar_eq, smul_mul_assoc, one_mul]
  have e' : ∑ j ∈ s, (if i = j then (1:ℂ) else 0) • V j = V i := by simp [ite_smul,hi]
  intro j hj
  have he := hs.coefficients _ _ (e.trans e'.symm) j hj
  rw [((hV i hi).mul (hW j)).scalar_eq, he]
  split <;> simp
end Stack
end Hang
end
end

section
-- Hang.Piece
noncomputable section
namespace Hang
open Stack Finset
namespace Gen
def project (n : ℕ) (V W : ℕ → Op) := ∑ i ∈ range (n+1), W i * V i
structure Piece (p : Gen) (k n : ℕ) extends Spin p k n where
  W : ℕ → Op
  out : ∀ i ≤ n, Local k 0 (W i)
  dual : ∀ i ≤ n, ∀ j ≤ n, V i * W j = if i = j then 1 else 0
  inter : p.Inter k (project n V W)
variable {p : Gen} {k n a b r i j : ℕ}
namespace Piece
variable (S : Piece p k n)
def P := project n S.V S.W
theorem interP : p.Inter k S.P := S.inter
theorem loc (hi : i ≤ n) : Local 0 k (S.V i) := (S.weight _ hi).loc
theorem apply_same (hi : i ≤ n) : S.V i * S.W i = 1 := by rw [S.dual i hi i hi]; simp
theorem apply_ne (hi : i ≤ n) (hj : j ≤ n) (h : i ≠ j) : S.V i * S.W j = 0 := by
  rw [S.dual _ hi _ hj, if_neg h]
theorem V_proj (hi : i ≤ n) : S.V i * S.P = S.V i := by
  rw [P, project, mul_sum, sum_eq_single_of_mem i (mem_range.mpr (Nat.lt_succ_of_le hi)), ← mul_assoc,
    S.apply_same hi, one_mul]
  intro j hj hn
  rw [← mul_assoc, S.apply_ne hi (Nat.le_of_lt_succ (mem_range.mp hj)) hn.symm, zero_mul]
theorem proj_W (hi : i ≤ n) : S.P * S.W i = S.W i := by
  rw [P, project, sum_mul, sum_eq_single_of_mem i (mem_range.mpr (Nat.lt_succ_of_le hi)), mul_assoc,
    S.apply_same hi, mul_one]
  intro j hj hn
  rw [mul_assoc, S.apply_ne (Nat.le_of_lt_succ (mem_range.mp hj)) hi hn, mul_zero]
theorem idem : S.P * S.P = S.P := by
  conv_lhs => lhs; rw [P,project]
  rw [sum_mul]
  exact sum_congr rfl fun i hi => by rw [mul_assoc, S.V_proj (Nat.le_of_lt_succ (mem_range.mp hi))]
theorem project_act {B C : Op} (h : ∀ i ≤ n, S.V i * B = S.V i * C) :
    S.P * B = S.P * C := by
  rw [P,project,sum_mul,sum_mul]
  exact sum_congr rfl fun i hi => by rw [mul_assoc, h _ (Nat.le_of_lt_succ (mem_range.mp hi)),mul_assoc]
theorem project_scale {B : Op} {z : ℂ} (h : ∀ i ≤ n, S.V i * B = z • S.V i) :
    S.P * B = z • S.P := by
  rw [P,project,sum_mul,Finset.smul_sum]
  exact sum_congr rfl fun i hi => by rw [mul_assoc,h _ (Nat.le_of_lt_succ (mem_range.mp hi)),mul_smul_comm]
theorem V_ne (hi : i ≤ n) : S.V i ≠ 0 := by
  intro h
  have hh := S.apply_same hi
  rw [h,zero_mul] at hh
  exact zero_ne_one hh
theorem W_ne (hi : i ≤ n) : S.W i ≠ 0 := by
  intro h
  have hh := S.apply_same hi
  rw [h,mul_zero] at hh
  exact zero_ne_one hh
include S in
theorem size : n ≤ k := by
  have hh := (S.weight 0 (Nat.zero_le _)).nonzero (S.V_ne (Nat.zero_le _))
  omega
def empty (p : Gen) : Piece p 0 0 where
  V _ := 1
  W _ := 1
  weight i hi := by
    have : i = 0 := by omega
    exact ⟨Local.one _,by simp [this]⟩
  raise i hi := by simp [show i=0 by omega]
  lower i hi := by simp [show i=0 by omega]
  out _ _ := Local.one _
  dual i hi j hj := by simp [show i=j by omega]
  inter := by simpa [project] using Inter.one p 0
set_option maxHeartbeats 1000000 in
def bit (p : Gen) : Piece p 1 1 where
  V i := put (i == 1)
  W i := pop (i == 1)
  weight i hi := by
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact Wt.bit p false
    · exact Wt.bit p true
  raise i hi := by
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
      simp [E_one,incBit,pp_same,pp_ft]
  lower i hi := by
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
      simp [F_one,decBit,pp_same,pp_tf]
  out _ _ := Local.pop _
  dual i hi j hj := by
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
      rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> simp
  inter := by simpa [project, sum_range_succ, complete] using Inter.one p 1
@[simp] theorem P_bit (p : Gen) : (bit p).P = 1 := by
  simp [P, project, bit, sum_range_succ, complete]
@[simp] theorem P_empty (p : Gen) : (empty p).P = 1 := by simp [P,project,empty]
end Piece
end Gen
end Hang
end
end

section
-- Hang.Couple
noncomputable section
namespace Hang
open Stack Finset
namespace Gen
def fac (p : Gen) (n : ℕ) := ∏ i ∈ range n, p.num (i+1)
@[simp] theorem fac_zero (p : Gen) : p.fac 0 = 1 := by simp [fac]
theorem fac_succ (p : Gen) (i : ℕ) : p.fac (i+1) = p.fac i * p.num (i+1) := prod_range_succ _ _
theorem fac_ne (p : Gen) (n : ℕ) : p.fac n ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => p.num_ne (by omega)
def mix (p : Gen) (b l i : ℕ) :=
  (-1:ℂ)^i * p.v (-(i:ℤ)*b + i*(2*l-i-1)) * (p.fac l / (p.fac i * p.fac (l-i)))
set_option maxHeartbeats 1000000 in
theorem mix_step (p : Gen) (b : ℕ) {l i : ℕ} (hi : i < l) :
    p.mix b l (i+1) * (p.num (i+1) * p.v (b-2*((l-(i+1):ℕ):ℤ))) =
    -(p.mix b l i * p.num (l-i:ℕ)) := by
  have hn : p.fac (l-i) = p.fac (l-(i+1)) * p.num (l-i:ℕ) := by
    have e := p.fac_succ (l-(i+1))
    rw [← Nat.cast_succ, show l-(i+1)+1 = l-i by omega] at e
    rw [show (l-(i+1)).succ = l-i by omega] at e
    exact e
  have he : p.v (-((i:ℤ)+1)*b + (i+1)*(2*l-(i+1)-1)) *
      p.v (b-2*((l-(i+1):ℕ):ℤ)) = p.v (-(i:ℤ)*b + i*(2*l-i-1)) := by
    rw [← v_add, Int.natCast_sub hi, Nat.cast_add_one]
    congr 1
    ring
  rw [mix, mix, Nat.cast_add_one, hn, fac_succ p i, ← he, pow_succ]
  have ha := p.fac_ne i
  have hb := p.fac_ne (l-(i+1))
  have hc := p.num_ne (t := (i:ℤ)+1) (by omega)
  have hd := p.num_ne (t := ((l-i:ℕ):ℤ)) (by omega)
  field_simp
@[simp] theorem mix_zero (p : Gen) (b l : ℕ) : p.mix b l 0 = 1 := by
  simp [mix, p.fac_ne]
theorem mix_end (p : Gen) (b l : ℕ) :
    p.mix b l l = (-1:ℂ)^l * p.v (-(l:ℤ)*b + l*(l-1)) := by
  simp [mix, p.fac_ne, show 2*(l:ℤ)-l = l by ring]
namespace Piece
variable {p : Gen} {k m a b l i j : ℕ} (S : Piece p k a) (R : Piece p m b)
def joint (i j : ℕ) := R.V j * S.V i
def extract (i j : ℕ) := S.W i * R.W j
theorem joint_weight (hi : i ≤ a) (hj : j ≤ b) :
    p.Wt (k+m) ((a:ℤ)-2*i+(b-2*j)) (S.joint R i j) :=
  (S.weight _ hi).join (R.weight _ hj)
theorem joint_E (hi : i ≤ a) (hj : j ≤ b) :
    S.joint R i j * p.E (k+m) =
      (p.num i * p.v (b-2*(j:ℤ))) • S.joint R (i-1) j +
      p.num j • S.joint R i (j-1) := by
  rw [E_add, mul_add, joint, box_pair (S.loc hi) (p.E_loc _), mul_assoc (R.V j) (S.V i),
    (S.loc hi).push, ← mul_assoc (R.V j) (p.E m), S.raise _ hi, R.raise _ hj, (R.weight _ hj).eig,
    mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_smul]
  rfl
theorem joint_dual {r s : ℕ} (hi : i ≤ a) (hj : j ≤ b) (hr : r ≤ a) (hs : s ≤ b) :
    S.joint R i j * S.extract R r s =
      if i = r ∧ j = s then 1 else 0 := by
  rw [joint, extract, mul_assoc, ← mul_assoc (S.V _), S.dual _ hi _ hr]
  split
  next h => rw [one_mul,R.dual _ hj _ hs]; simp [h]
  next h => simp [h]
def high (l : ℕ) := ∑ i ∈ range (l+1), p.mix b l i • S.joint R i (l-i)
theorem high_wt (ha : l ≤ a) (hb : l ≤ b) :
    p.Wt (k+m) (↑(a+b-2*l:ℕ)) (S.high R l) := by
  apply Wt.sum
  intro i hi
  have hl := mem_range.mp hi
  have he := S.joint_weight R (show i ≤ a by omega) (show l-i ≤ b by omega)
  rw [show (a:ℤ)-2*i+(b-2*((l-i:ℕ):ℤ)) = ↑(a+b-2*l:ℕ) by omega] at he
  exact he.scale _
set_option maxHeartbeats 1000000 in
theorem high_E (ha : l ≤ a) (hb : l ≤ b) :
    S.high R l * p.E (k+m) = 0 := by
  let f := fun i : ℕ =>
    p.mix b l i • ((p.num i * p.v (b-2*((l-i:ℕ):ℤ))) • S.joint R (i-1) (l-i))
  let g := fun i : ℕ =>
    p.mix b l i • (p.num (l-i:ℕ) • S.joint R i (l-i-1))
  have he : S.high R l * p.E (k+m) = ∑ i ∈ range (l+1), (f i + g i) := by
    rw [high, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have h := mem_range.mp hi
    rw [smul_mul_assoc, S.joint_E R (by omega) (by omega), smul_add]
  rw [he, sum_add_distrib, sum_range_succ' f, sum_range_succ g]
  have h₁ : f 0 = 0 := by simp [f]
  have h₂ : g l = 0 := by simp [g]
  rw [h₁,h₂,add_zero,add_zero, ← sum_add_distrib]
  apply sum_eq_zero
  intro i hi
  dsimp only [f,g]
  rw [smul_smul, smul_smul, Nat.cast_add_one, mix_step p b (mem_range.mp hi),
    Nat.add_sub_cancel, show l-(i+1)=l-i-1 by omega,
    ← add_smul, neg_add_cancel, zero_smul]
def fused (ha : l ≤ a) (hb : l ≤ b) : Spin p (k+m) (a+b-2*l) :=
  (S.high_wt R ha hb).spin (S.high_E R ha hb)
theorem fused_zero (ha : l ≤ a) (hb : l ≤ b) : (S.fused R ha hb).V 0 = S.high R l := rfl
end Piece
end Gen
end Hang
end
end

section
-- Hang.Strings
noncomputable section
namespace Hang
open Stack Finset
namespace Gen
variable {p : Gen} {k n i r : ℕ}
theorem fac_prev (p : Gen) (hi : 0 < i) :
    p.fac i = p.fac (i-1) * p.num i := by
  cases i
  · omega
  · rw [Nat.add_sub_cancel,fac_succ,Nat.cast_succ]
namespace Spin
variable (S : Spin p k n)
theorem up_power (hi : i ≤ n) (hr : r ≤ i) :
    S.V i * p.E k ^ r = (p.fac i / p.fac (i-r)) • S.V (i-r) := by
  induction r with
  | zero => simp [p.fac_ne]
  | succ r ih =>
    rw [pow_succ, ← mul_assoc, ih (by omega), smul_mul_assoc, S.raise _ (by omega), smul_smul,
      show i-(r+1)=i-r-1 by omega]
    congr 1
    rw [p.fac_prev (show 0 < i-r by omega)]
    have h := p.num_ne (t:=((i-r:ℕ):ℤ)) (by omega)
    field_simp
theorem down_power (hi : i+r ≤ n) :
    S.V i * p.F k ^ r = (p.fac (n-i) / p.fac (n-i-r)) • S.V (i+r) := by
  induction r with
  | zero => simp [p.fac_ne]
  | succ r ih =>
    rw [pow_succ, ← mul_assoc, ih (by omega), smul_mul_assoc, S.lower _ (by omega), smul_smul,
      show n-i-(r+1)=n-i-r-1 by omega, ← Nat.add_assoc]
    congr 1
    rw [p.fac_prev (show 0 < n-i-r by omega), Nat.cast_add, show (n:ℤ)-(i+r) = ↑(n-i-r:ℕ) by omega]
    have h := p.num_ne (t:=((n-i-r:ℕ):ℤ)) (by omega)
    field_simp
theorem up_top (hi : i ≤ n) : S.V i * p.E k ^ i = p.fac i • S.V 0 := by
  rw [S.up_power hi le_rfl, Nat.sub_self, fac_zero,div_one]
theorem up_vanish (hi : i ≤ n) (hr : i < r) : S.V i * p.E k ^ r = 0 := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hr
  rw [hj, pow_add, pow_succ, ← mul_assoc, ← mul_assoc, S.up_top hi,
    smul_mul_assoc, S.raise 0 (by omega)]
  simp
theorem down_vanish (hi : i ≤ n) (hr : n < i+r) : S.V i * p.F k ^ r = 0 := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show n-i+1 ≤ r by omega)
  rw [hj, pow_add, pow_succ, ← mul_assoc, ← mul_assoc, S.down_power (by omega),
    Nat.add_sub_of_le hi, smul_mul_assoc, S.lower _ le_rfl]
  simp
end Spin
abbrev Index := Σ _ : ℕ, ℕ
def labels (a b : ℕ) : Finset Index :=
  (range (min a b + 1)).sigma fun l => range (a+b-2*l+1)
theorem labels_mem {a b l i : ℕ} :
    (⟨l,i⟩ : Index) ∈ labels a b ↔ l ≤ a ∧ l ≤ b ∧ i ≤ a+b-2*l := by
  simp [labels, and_assoc]
set_option maxHeartbeats 1000000 in
theorem labels_card (a b : ℕ) :
    #(labels a b) = #(range (a+1) ×ˢ range (b+1)) := by
  have h : ∑ i ∈ range (min a b+1), ((a+b-2*i+1) + i*2) =
      (min a b+1)*(a+b+1) := by
    conv_rhs => rw [← Nat.nsmul_eq_mul, ← card_range (min a b+1), ← sum_const]
    exact sum_congr rfl fun i hi => by have := mem_range.mp hi; omega
  rw [sum_add_distrib, ← sum_mul, sum_range_id_mul_two, Nat.add_sub_cancel] at h
  rw [labels,card_sigma,card_product,card_range,card_range]
  simp only [card_range]
  apply Nat.add_right_cancel (m := (min a b+1)*min a b)
  rw [h]
  rcases le_total a b with hab|hab
  · rw [min_eq_left hab]; ring
  · rw [min_eq_right hab]; ring
end Gen
end Hang
end
end

section
-- Hang.Decompose
noncomputable section
namespace Hang
open Stack Finset
namespace Gen.Piece
variable {p : Gen} {k m a b l t i j : ℕ} (S : Piece p k a) (R : Piece p m b)
theorem high_extract (ha : l ≤ a) (hb : l ≤ b) (ht : t ≤ b) :
    S.high R l * S.extract R 0 t = if l=t then 1 else 0 := by
  rw [high, sum_mul, sum_eq_single_of_mem 0 (mem_range.mpr (by omega)), smul_mul_assoc,
    mix_zero,one_smul,Nat.sub_zero,S.joint_dual R (by omega) hb (by omega) ht]
  · simp
  intro i hi ne
  have := mem_range.mp hi
  rw [smul_mul_assoc,S.joint_dual R (by omega) (by omega) (by omega) ht]
  simp [ne]
def vec (l : ℕ) := p.ladder (k+m) (a+b-2*l) (S.high R l)
def vecs (s : Index) := S.vec R s.1 s.2
theorem vec_eq (ha : l ≤ a) (hb : l ≤ b) : S.vec R l = (S.fused R ha hb).V := rfl
set_option maxHeartbeats 1000000 in
theorem vecs_indep : Indep (labels a b) (S.vecs R) := by
  classical
  intro c hc
  by_contra! hex
  let s := (labels a b).filter (fun x => c x ≠ 0)
  obtain ⟨x,hx,hn⟩ := hex
  have hne : s.Nonempty := ⟨x, mem_filter.mpr ⟨hx,hn⟩⟩
  obtain ⟨⟨t,r⟩,ht,hmax⟩ := exists_max_image s (fun x : Index => x.2) hne
  obtain ⟨ht',htn⟩ := mem_filter.mp ht
  obtain ⟨hta,htb,hr⟩ := labels_mem.mp ht'
  have hzero : ∑ x ∈ labels a b,
      c x • (S.vecs R x * p.E (k+m)^r * S.extract R 0 t) = 0 := by
    simp only [← smul_mul_assoc, ← sum_mul,hc,zero_mul]
  rw [sum_eq_single_of_mem _ ht'] at hzero
  · change c ⟨t,r⟩ • (S.vec R t r * _ * _) = 0 at hzero
    rw [S.vec_eq R hta htb, (S.fused R hta htb).up_top hr, fused_zero,
      smul_mul_assoc, high_extract _ _ hta htb htb, if_pos rfl] at hzero
    exact one_ne_zero ((smul_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left htn)).resolve_left
      (p.fac_ne _))
  rintro ⟨l,i⟩ hi hn
  by_cases hz : c ⟨l,i⟩ = 0
  · rw [hz,zero_smul]
  have hir : i ≤ r := hmax _ (mem_filter.mpr ⟨hi,hz⟩)
  obtain ⟨ha,hb,hi'⟩ := labels_mem.mp hi
  change _ • (S.vec R l i * _ * _) = 0
  rw [S.vec_eq R ha hb]
  rcases hir.eq_or_lt with he|hl
  · subst i
    have hlt : l ≠ t := fun h => hn (by rw [h])
    rw [(S.fused R ha hb).up_top hi', fused_zero, smul_mul_assoc, high_extract _ _ ha hb htb,
      if_neg hlt, smul_zero,smul_zero]
  · rw [(S.fused R ha hb).up_vanish hi' hl,zero_mul,smul_zero]
def parent := tensorBox k S.P R.P
theorem parent_inter : p.Inter (k+m) (S.parent R) :=
  (S.interP.right m).mul (R.interP.left k)
theorem parent_joint (hi : i ≤ a) (hj : j ≤ b) :
    S.joint R i j * S.parent R = S.joint R i j := by
  rw [joint, parent, box_pair (S.loc hi) S.interP.loc, S.V_proj hi, R.V_proj hj]
theorem parent_vec (ha : l ≤ a) (hb : l ≤ b) (i : ℕ) :
    S.vec R l i * S.parent R = S.vec R l i := by
  induction i with
  | zero =>
    rw [vec,ladder_zero,high,sum_mul]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [smul_mul_assoc,parent_joint _ _ (by omega) (by omega)]
  | succ i ih =>
    unfold vec at *
    rw [ladder_succ, smul_mul_assoc, mul_assoc,(S.parent_inter R).f, ← mul_assoc, ih]
theorem parent_sum :
    (∑ x ∈ range (a+1) ×ˢ range (b+1), S.extract R x.1 x.2 * S.joint R x.1 x.2) =
      S.parent R := by
  rw [sum_product, parent,tensorBox,P,project,sum_mul]
  apply sum_congr rfl
  intro i hi
  have h := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [mul_assoc,(S.loc h).push,P,project,sum_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by simp only [extract,joint,mul_assoc]
theorem vecs_loc (x : Index) (hx : x ∈ labels a b) : Local 0 (k+m) (S.vecs R x) := by
  obtain ⟨l,i⟩ := x
  obtain ⟨ha,hb,hi⟩ := labels_mem.mp hx
  exact ((S.fused R ha hb).weight _ hi).loc
theorem vecs_sup (x : Index) (hx : x ∈ labels a b) :
    S.vecs R x * S.parent R = S.vecs R x := by
  obtain ⟨l,i⟩ := x
  obtain ⟨ha,hb,-⟩ := labels_mem.mp hx
  exact S.parent_vec R ha hb _
theorem has_dual : ∃ W : Index → Op, (∀ i, Local (k+m) 0 (W i)) ∧
    (∑ i ∈ labels a b, W i * S.vecs R i) = S.parent R := by
  refine reframe (S.vecs_indep R) (labels_card a b) (S.vecs_loc R) (S.vecs_sup R)
    ?_ (S.parent_sum R)
  intro x hx
  obtain ⟨hi,hj⟩ := mem_product.mp hx
  exact (S.out _ (Nat.le_of_lt_succ (mem_range.mp hi))).unpair
    (R.out _ (Nat.le_of_lt_succ (mem_range.mp hj)))
def duals := (S.has_dual R).choose
def covec (l i : ℕ) := S.duals R ⟨l,i⟩
def part (l : ℕ) := project (a+b-2*l) (S.vec R l) (S.covec R l)
theorem covec_loc (l i : ℕ) : Local (k+m) 0 (S.covec R l i) :=
  (S.has_dual R).choose_spec.1 _
theorem vec_covec (ha : l ≤ a) (hb : l ≤ b) (hi : i ≤ a+b-2*l)
    (hta : t ≤ a) (htb : t ≤ b) (hj : j ≤ a+b-2*t) :
    S.vec R l i * S.covec R t j = if l=t ∧ i=j then 1 else 0 := by
  have h := (S.has_dual R).choose_spec
  have he := reframe_dual (S.vecs_indep R) (S.vecs_loc R) (S.vecs_sup R) h.1 h.2
    _ (labels_mem.mpr ⟨ha,hb,hi⟩) _ (labels_mem.mpr ⟨hta,htb,hj⟩)
  simpa only [Sigma.mk.injEq, heq_eq_eq] using! he
theorem parent_parts : ∑ l ∈ range (min a b+1), S.part R l = S.parent R := by
  have h : (∑ i ∈ labels a b, S.duals R i * S.vecs R i) = S.parent R :=
    (S.has_dual R).choose_spec.2
  rw [labels,sum_sigma] at h
  exact h
end Gen.Piece
end Hang
end
end

section
-- Hang.Fusion
noncomputable section
namespace Hang
open Stack Finset
namespace Gen.Piece
variable {p : Gen} {k m a b l t i : ℕ} (S : Piece p k a) (R : Piece p m b)
set_option maxHeartbeats 1000000 in
theorem vec_part (ha : l ≤ a) (hb : l ≤ b) (hi : i ≤ a+b-2*l) (hta : t ≤ a) (htb : t ≤ b) :
    S.vec R l i * S.part R t = if l=t then S.vec R l i else 0 := by
  rw [part,project,mul_sum]
  by_cases h : l=t
  · subst t
    rw [sum_eq_single_of_mem i (mem_range.mpr (Nat.lt_succ_of_le hi)), ← mul_assoc,
      S.vec_covec R ha hb hi ha hb hi]
    · simp
    intro j hj hn
    rw [← mul_assoc, S.vec_covec R ha hb hi ha hb (Nat.le_of_lt_succ (mem_range.mp hj))]
    simp [Ne.symm hn]
  rw [if_neg h]
  refine sum_eq_zero fun j hj => ?_
  rw [← mul_assoc, S.vec_covec R ha hb hi hta htb (Nat.le_of_lt_succ (mem_range.mp hj))]
  simp [h]
set_option maxHeartbeats 1000000 in
theorem part_mul (ha : l ≤ a) (hb : l ≤ b) (hta : t ≤ a) (htb : t ≤ b) :
    S.part R l * S.part R t = if l=t then S.part R l else 0 := by
  conv_lhs => lhs; rw [part,project]
  rw [sum_mul]
  by_cases h : l=t
  · rw [if_pos h]
    conv_rhs => rw [part,project]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_assoc, S.vec_part R ha hb (Nat.le_of_lt_succ (mem_range.mp hi)) hta htb,
      if_pos h]
  rw [if_neg h]
  refine sum_eq_zero fun i hi => ?_
  rw [mul_assoc, S.vec_part R ha hb (Nat.le_of_lt_succ (mem_range.mp hi)) hta htb,
    if_neg h,mul_zero]
theorem part_left (ha : l ≤ a) (hb : l ≤ b) :
    S.parent R * S.part R l = S.part R l := by
  rw [← S.parent_parts R, sum_mul,
    sum_eq_single_of_mem l (mem_range.mpr (Nat.lt_succ_of_le (le_min ha hb))),
    S.part_mul R ha hb ha hb,if_pos rfl]
  intro t ht hn
  have := mem_range.mp ht
  rw [S.part_mul R (by omega) (by omega) ha hb, if_neg hn]
theorem part_right (ha : l ≤ a) (hb : l ≤ b) :
    S.part R l * S.parent R = S.part R l := by
  rw [part,project,sum_mul]
  exact sum_congr rfl fun _ _ => by rw [mul_assoc, S.parent_vec R ha hb]
set_option maxHeartbeats 1000000 in
theorem part_commute (hta : t ≤ a) (htb : t ≤ b) (Z : Op)
    (hc : Z * S.parent R = S.parent R * Z)
    (hs : ∀ l ≤ a, l ≤ b → ∀ i ≤ a+b-2*l,
      S.vec R l i * Z * S.part R t = if l=t then S.vec R l i * Z else 0) :
    Z * S.part R t = S.part R t * Z := by
  conv_lhs => rhs; rw [← S.part_left R hta htb]
  rw [← mul_assoc,hc,← S.parent_parts R,sum_mul,sum_mul,
    sum_eq_single_of_mem t (mem_range.mpr (Nat.lt_succ_of_le (le_min hta htb)))]
  · conv_lhs => lhs; lhs; rw [part,project]
    conv_rhs => lhs; rw [part,project]
    rw [sum_mul,sum_mul]
    exact sum_congr rfl fun i hi => by
      rw [mul_assoc _ _ Z, mul_assoc, hs _ hta htb _ (Nat.le_of_lt_succ (mem_range.mp hi)),
        if_pos rfl]
  intro l hl hn
  have := mem_range.mp hl
  conv_lhs => lhs; lhs; rw [part,project]
  rw [sum_mul,sum_mul]
  exact sum_eq_zero fun i hi => by
    rw [mul_assoc _ _ Z, mul_assoc, hs l (by omega) (by omega) _ (Nat.le_of_lt_succ (mem_range.mp hi)),
      if_neg hn,mul_zero]
set_option maxHeartbeats 1000000 in
theorem part_inter (hta : t ≤ a) (htb : t ≤ b) : p.Inter (k+m) (S.part R t) := by
  refine ⟨Local.sum _ _ (fun i hi => (S.covec_loc R t i).mul
    (((S.fused R hta htb).weight i (Nat.le_of_lt_succ (mem_range.mp hi))).loc)),?_,?_,?_⟩
  · apply S.part_commute R hta htb _ (S.parent_inter R).k
    intro l ha hb i hi
    have he : S.vec R l i * p.K (k+m) =
        p.v (↑(a+b-2*l:ℕ)-2*(i:ℤ)) • S.vec R l i := ((S.fused R ha hb).weight _ hi).eig
    rw [he, smul_mul_assoc, S.vec_part R ha hb hi hta htb]
    split <;> simp
  · apply S.part_commute R hta htb _ (S.parent_inter R).e
    intro l ha hb i hi
    have he : S.vec R l i * p.E (k+m) =
        p.num i • S.vec R l (i-1) := (S.fused R ha hb).raise _ hi
    rw [he, smul_mul_assoc, S.vec_part R ha hb (by omega) hta htb]
    split <;> simp
  · apply S.part_commute R hta htb _ (S.parent_inter R).f
    intro l ha hb i hi
    have he : S.vec R l i * p.F (k+m) =
        p.num (↑(a+b-2*l:ℕ)-(i:ℤ)) • S.vec R l (i+1) := (S.fused R ha hb).lower _ hi
    rw [he]
    rcases hi.eq_or_lt with h|h
    · rw [h, sub_self, num_zero,zero_smul,zero_mul,ite_self]
    rw [smul_mul_assoc, S.vec_part R ha hb h hta htb]
    split <;> simp
def fuse (ha : l ≤ a) (hb : l ≤ b) : Piece p (k+m) (a+b-2*l) where
  toSpin := S.fused R ha hb
  W := S.covec R l
  out _ _ := S.covec_loc R _ _
  dual i hi j hj := by simpa using! S.vec_covec R ha hb hi ha hb hj
  inter := S.part_inter R ha hb
theorem fuse_P (ha : l ≤ a) (hb : l ≤ b) : (S.fuse R ha hb).P = S.part R l := rfl
theorem fuse_top (ha : l ≤ a) (hb : l ≤ b) : (S.fuse R ha hb).V 0 = S.high R l := rfl
end Gen.Piece
end Hang
end
end

section
-- Hang.Natural
noncomputable section
namespace Hang
open Stack Finset
namespace Gen
variable {p : Gen} {n m k i a : ℕ} {w : ℤ} {X Y Z : Op}
theorem Wt.map (hx : Wt p n w X) (hy : Inter p n Y) : Wt p n w (X*Y) :=
  ⟨hx.loc.mul hy.loc, by rw [mul_assoc,← hy.k,← mul_assoc,hx.eig,smul_mul_assoc]⟩
theorem Inter.tensorBox (hx : Inter p n X) (hy : Inter p m Y) :
    Inter p (n+m) (Stack.tensorBox n X Y) := (hx.right m).mul (hy.left n)
set_option maxHeartbeats 1000000 in
theorem Inter.swap_pos (hx : Inter p n X) (hy : Inter p m Y) :
    Stack.tensorBox n X Y * p.cross true n m = p.cross true n m * Stack.tensorBox m Y X := by
  apply Paint.ext_pair n m
  intro s t hs ht
  have hs' := Wt.word p s
  have ht' := Wt.word p t
  rw [hs] at hs'
  rw [ht] at ht'
  rw [← mul_assoc, box_pair hs'.loc hx.loc, (p.rule_cross n m).act (hs'.map hx) (ht'.map hy),
    ← mul_assoc, (p.rule_cross n m).act hs' ht', sum_mul]
  apply sum_congr rfl
  intro r _
  have he := (show Commute (p.E n) X from hx.e).pow_left r
  have hf := (show Commute (p.F m) Y from hy.f).pow_left r
  rw [transfer,transfer,smul_mul_assoc,box_pair (ht'.lowered r).loc hy.loc,
    mul_assoc _ X, ← he.eq, mul_assoc _ Y, ← hf.eq]
  simp only [mul_assoc]
theorem Inter.swap (hx : Inter p n X) (hy : Inter p m Y) (b : Bool) :
    Stack.tensorBox n X Y * p.cross b n m = p.cross b n m * Stack.tensorBox m Y X := by
  cases b
  · have h := congrArg (fun Z => p.cross false n m * Z * p.cross false n m) (hy.swap_pos hx)
    have ht : p.cross false n m * p.cross true m n = 1 := p.cross_inverse false n m
    have hf : p.cross true m n * p.cross false n m = 1 := p.cross_inverse true m n
    rw [mul_assoc, mul_assoc, hf, mul_one, ← mul_assoc (p.cross false n m) (p.cross true m n),
      ht, one_mul] at h
    exact h.symm
  · exact hx.swap_pos hy
theorem Inter.swap_left (hx : Inter p n X) (b : Bool) (m : ℕ) :
    X * p.cross b n m = p.cross b n m * up m X := by simpa using hx.swap (Inter.one p m) b
theorem Inter.swap_right (hx : Inter p m X) (b : Bool) (n : ℕ) :
    up n X * p.cross b n m = p.cross b n m * X := by simpa using (Inter.one p n).swap hx b
namespace Piece
variable (S : Piece p k n)
theorem on_piece (hx : S.P * X = X) (hy : S.P * Y = Y)
    (h : ∀ i ≤ n, S.V i * X = S.V i * Y) : X = Y :=
  hx.symm.trans ((S.project_act h).trans hy)
theorem K_W (hi : i ≤ n) : p.K k * S.W i = p.v (n-2*(i:ℤ)) • S.W i := by
  apply S.on_piece
  · rw [← mul_assoc,← S.interP.k,mul_assoc,S.proj_W hi]
  · rw [mul_smul_comm, S.proj_W hi]
  intro j hj
  rw [← mul_assoc, (S.weight _ hj).eig, smul_mul_assoc,mul_smul_comm,S.dual _ hj _ hi]
  split
  · next h => rw [h]
  · simp
theorem E_W (hi : i < n) : p.E k * S.W i = p.num (i+1) • S.W (i+1) := by
  apply S.on_piece
  · rw [← mul_assoc,← S.interP.e,mul_assoc,S.proj_W (by omega)]
  · rw [mul_smul_comm,S.proj_W hi]
  intro j hj
  rw [← mul_assoc, S.raise _ hj,smul_mul_assoc,mul_smul_comm,S.dual _ hj _ hi]
  by_cases hj0 : j=0
  · subst j; simp
  rw [S.dual _ (by omega) _ (by omega)]
  by_cases h : j=i+1
  · subst j; simp
  simp [h,show j-1 ≠ i by omega]
theorem W_vanish (hi : i ≤ n) (hx : p.Wt k w X) (h : w ≠ n-2*(i:ℤ)) : X * S.W i = 0 := by
  have e := mul_assoc X (p.K k) (S.W i)
  rw [hx.eig,S.K_W hi,smul_mul_assoc,mul_smul_comm] at e
  by_contra hn
  exact h (p.v_inj (smul_left_injective ℂ hn e))
theorem W_lower (hi : i ≤ n) (hx : X * p.E k = 0) (h : 0 < i) : X * S.W i = 0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  have he := mul_assoc X (p.E k) (S.W j)
  rw [hx, zero_mul,S.E_W hi,mul_smul_comm] at he
  exact (smul_eq_zero.mp he.symm).resolve_left (p.num_ne (by omega))
theorem highest_proj (hx : X * p.E k = 0) : X * S.P = X * S.W 0 * S.V 0 := by
  rw [P,project,mul_sum,sum_eq_single_of_mem 0 (mem_range.mpr (by omega)),mul_assoc]
  intro j hj hn
  rw [← mul_assoc, S.W_lower (Nat.le_of_lt_succ (mem_range.mp hj)) hx (by omega),zero_mul]
theorem highest_scale (hx : X * p.E k = 0) (hl : Local 0 k X) :
    X * S.P = scalar (X * S.W 0) • S.V 0 := by
  conv_lhs => rw [S.highest_proj hx,(hl.mul (S.out _ (Nat.zero_le _))).scalar_eq,smul_mul_assoc,one_mul]
theorem scale_all {B : Op} {z : ℂ} (hf : p.F k * B = B * p.F k)
    (ht : S.V 0 * B = z • S.V 0) : ∀ i ≤ n, S.V i * B = z • S.V i := by
  intro i
  induction i with
  | zero => exact fun _ => ht
  | succ i ih =>
    intro hi
    have h : S.V i * p.F k * B = z • (S.V i * p.F k) := by
      rw [mul_assoc,hf,← mul_assoc,ih (by omega),smul_mul_assoc]
    rw [S.lower _ (by omega),smul_mul_assoc,smul_comm z] at h
    exact smul_right_injective Op (p.num_ne (by omega)) h
end Piece
end Gen
end Hang
end
end

section
-- Hang.Entries
noncomputable section
namespace Hang
open Stack Finset
namespace Gen
def amp (p : Gen) (n i j r : ℕ) :=
  p.a (((n:ℤ)-2*i+2*r)*(n-2*j-2*r)) * p.coeff r *
    (p.fac i / p.fac (i-r) * (p.fac (n-j) / p.fac (n-j-r)))
def edge (p : Gen) (n i : ℕ) := p.a (((n:ℤ)-2*i)*n)
theorem edge_ne (p : Gen) (n i : ℕ) : p.edge n i ≠ 0 := p.a_ne _
theorem amp_zero (p : Gen) (n i j : ℕ) : p.amp n i j 0 = p.a (((n:ℤ)-2*i)*(n-2*j)) := by
  simp [amp,p.fac_ne]
namespace Piece
variable {p : Gen} {k n i j l : ℕ} (S : Piece p k n)
set_option maxHeartbeats 1000000 in
theorem positive (hi : i ≤ n) (hj : j ≤ n) :
    S.joint S i j * p.cross true k k =
      ∑ r ∈ range (min i (n-j)+1), p.amp n i j r • S.joint S (j+r) (i-r) := by
  rw [joint, (p.rule_cross k k).left (S.weight i hi) (S.weight j hj)]
  let f := p.transfer k k ((n:ℤ)-2*i) ((n:ℤ)-2*j) (S.V i) (S.V j)
  have hk := S.size
  have hz : ∑ r ∈ range (min i (n-j)+1), f r = ∑ r ∈ range (k+1), f r := by
    apply sum_subset (range_mono (by omega))
    intro r _ hr
    have := mem_range.not.mp hr
    unfold f transfer
    rcases (show i < r ∨ n < j+r by omega) with h|h
    · rw [S.up_vanish hi h, zero_mul,smul_zero]
    rw [S.down_vanish hj h, mul_zero,smul_zero]
  rw [← hz]
  refine sum_congr rfl fun r hr => ?_
  have := mem_range.mp hr
  unfold f transfer
  rw [S.up_power hi (by omega), S.down_power (by omega), smul_mul_assoc,mul_smul_comm,
    smul_smul,smul_smul,mul_assoc]
  rfl
theorem positive_zero (hi : i ≤ n) :
    S.joint S 0 i * p.cross true k k = p.edge n i • S.joint S i 0 := by
  rw [S.positive (Nat.zero_le _) hi]
  simp [amp_zero,edge,mul_comm]
theorem negative_zero (hi : i ≤ n) :
    S.joint S i 0 * p.cross false k k = (p.edge n i)⁻¹ • S.joint S 0 i := by
  apply smul_right_injective Op (p.edge_ne n i)
  dsimp only
  have h : p.cross true k k * p.cross false k k = 1 := p.cross_inverse true k k
  rw [smul_smul,mul_inv_cancel₀ (p.edge_ne _ _),one_smul,← smul_mul_assoc,← S.positive_zero hi,
    mul_assoc,h,mul_one]
theorem positive_extract (hi : i ≤ n) (hj : j ≤ n) (hl : l ≤ n) :
    S.joint S i j * p.cross true k k * S.extract S 0 l =
      if i=l ∧ j=0 then p.edge n l • (1:Op) else 0 := by
  rw [S.positive hi hj, sum_mul, sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · rw [smul_mul_assoc,Nat.add_zero,Nat.sub_zero, S.joint_dual S hj hi (by omega) hl,amp_zero]
    by_cases h : i=l ∧ j=0
    · simp [h,edge]
    · simp [h,mt And.symm h]
  intro r hr hn
  have := mem_range.mp hr
  rw [smul_mul_assoc,S.joint_dual S (by omega) (by omega) (by omega) hl]
  simp [hn]
theorem parent_expand : S.parent S =
    ∑ x ∈ range (n+1) ×ˢ range (n+1), S.extract S x.1 x.2 * S.joint S x.1 x.2 :=
  (S.parent_sum S).symm
theorem positive_column (hl : l ≤ n) (X : Op) :
    X * S.parent S * p.cross true k k * S.extract S 0 l =
      p.edge n l • (X * S.parent S * S.extract S l 0) := by
  rw [S.parent_expand,mul_sum,sum_mul,sum_mul,sum_mul,Finset.smul_sum]
  apply sum_congr rfl
  rintro ⟨i,j⟩ hx
  obtain ⟨hi,hj⟩ := mem_product.mp hx
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  simp only [← mul_assoc X]
  rw [mul_assoc _ _ (p.cross true k k),mul_assoc,S.positive_extract hi' hj' hl,
    mul_assoc _ _ (S.extract S l 0),S.joint_dual S hi' hj' hl (Nat.zero_le _)]
  split <;> simp
theorem negative_extract (hi : i ≤ n) (hj : j ≤ n) (hl : l ≤ n) :
    S.joint S i j * p.cross false k k * S.extract S l 0 =
      if i=0 ∧ j=l then (p.edge n l)⁻¹ • (1:Op) else 0 := by
  have h := S.positive_column hl (S.joint S i j * p.cross false k k)
  have hs : S.parent S * p.cross false k k = p.cross false k k * S.parent S :=
    S.interP.swap S.interP false
  have hf : p.cross false k k * p.cross true k k = 1 := p.cross_inverse false k k
  rw [mul_assoc _ _ (S.parent S),← hs,← mul_assoc, S.parent_joint S hi hj,
    mul_assoc _ _ (p.cross true k k),hf, mul_one, S.joint_dual S hi hj (by omega) hl] at h
  rw [← inv_smul_smul₀ (p.edge_ne n l) (S.joint S i j * _ * _), ← h]
  split <;> simp
end Piece
end Gen
end Hang
end
end

section
-- Hang.Eigen
noncomputable section
namespace Hang
open Stack Finset
namespace Gen
def twist (p : Gen) (n l : ℕ) :=
  (-1:ℂ)^l * p.a (1 - ((n:ℤ)+1)^2 + 2*(n-l)*(n-l+1))
theorem twist_eq (p : Gen) (n l : ℕ) : p.mix n l l * p.edge n l = p.twist n l := by
  rw [mix_end,edge,twist,v,mul_assoc, ← a_add]
  congr 2
  ring
namespace Piece
variable {p : Gen} {k n l : ℕ} {X : Op} (S : Piece p k n)
theorem highest_line (hl : l ≤ n) (hx : p.Wt (k+k) (↑(n+n-2*l:ℕ)) X)
    (he : X * p.E (k+k) = 0) (hs : X * S.parent S = X) :
    ∃ z : ℂ, X = z • S.high S l := by
  have hz : X = X * S.part S l := by
    conv_lhs => rw [← hs, ← S.parent_parts S, mul_sum]
    rw [sum_eq_single_of_mem l (mem_range.mpr (by omega))]
    intro t ht hn
    have ht' : t ≤ n := by have := mem_range.mp ht; omega
    rw [← S.fuse_P S ht' ht', (S.fuse S ht' ht').highest_proj he,
      (S.fuse S ht' ht').W_vanish (Nat.zero_le _) hx (by omega), zero_mul]
  rw [← S.fuse_P S hl hl, (S.fuse S hl hl).highest_scale he hx.loc,S.fuse_top S hl hl] at hz
  exact ⟨_,hz⟩
theorem high_entry (hl : l ≤ n) :
    S.high S l * p.cross true k k * S.extract S 0 l = p.twist n l • (1:Op) := by
  rw [high,sum_mul,sum_mul, sum_eq_single_of_mem l (mem_range.mpr (by omega))]
  · rw [smul_mul_assoc,smul_mul_assoc,Nat.sub_self,S.positive_extract hl (by omega) hl,
      if_pos ⟨rfl,rfl⟩, smul_smul,twist_eq]
  intro i hi hn
  have := mem_range.mp hi
  rw [smul_mul_assoc,smul_mul_assoc,S.positive_extract (by omega) (by omega) hl]
  simp [hn]
set_option maxHeartbeats 1000000 in
theorem high_eigen (hl : l ≤ n) :
    S.high S l * p.cross true k k = p.twist n l • S.high S l := by
  have hc := p.inter_cross true k k
  have he : S.high S l * p.cross true k k * p.E (k+k) = 0 := by
    rw [mul_assoc, ← hc.e, ← mul_assoc, S.high_E S hl hl,zero_mul]
  have hs : S.high S l * p.cross true k k * S.parent S = S.high S l * p.cross true k k := by
    have hp : S.high S l * S.parent S = S.high S l := S.parent_vec S hl hl 0
    have h : S.parent S * p.cross true k k = p.cross true k k * S.parent S :=
      S.interP.swap S.interP true
    rw [mul_assoc, ← h, ← mul_assoc,hp]
  obtain ⟨z,hz⟩ := S.highest_line hl ((S.high_wt S hl hl).map hc) he hs
  have h := S.high_entry hl
  rw [hz, smul_mul_assoc, S.high_extract S hl hl hl, if_pos rfl] at h
  rw [hz,scalar_inj h]
theorem part_eigen (hl : l ≤ n) :
    S.part S l * p.cross true k k = p.twist n l • S.part S l := by
  rw [← S.fuse_P S hl hl]
  apply (S.fuse S hl hl).project_scale
  exact (S.fuse S hl hl).scale_all (p.inter_cross true k k).f (S.high_eigen hl)
end Piece
end Gen
end Hang
end
end

section
-- Hang.Trace
noncomputable section
namespace Hang
open Stack Finset
namespace Stack
open Paint
variable {n m : ℕ} {X Y : Op}
theorem close_left (μ : Bool → ℂ) (n : ℕ) (X Y : Op) :
    close μ n (up n X * Y) = X * close μ n Y := by
  induction n generalizing Y with
  | zero => rfl
  | succ n ih => rw [close_succ, up_succ,tr_lift_left,ih,close_succ]
theorem close_right (μ : Bool → ℂ) (n : ℕ) (X Y : Op) :
    close μ n (X * up n Y) = close μ n X * Y := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih => rw [close_succ,up_succ,tr_lift_right,ih,close_succ]
abbrev ordinary (n : ℕ) := close countTL.μ n
theorem ordinary_out (hx : Local n 0 X) (Y : Op) :
    ordinary n (X*Y) = Y*X := by
  rw [ordinary,trace_count]
  conv_rhs => rw [← one_mul X,← resolution n,sum_mul,mul_sum]
  apply sum_congr rfl
  intro t ht
  have h : Local 0 n (build t) := by rw [← mem_words.mp ht]; exact build_loc t
  rw [← mul_assoc (build t), mul_assoc (peel t),(h.mul hx).scalar_eq]
  simp
theorem ordinary_in (hy : Local 0 n Y) (X : Op) :
    ordinary n (X*Y) = Y*X := by
  rw [ordinary,trace_count]
  conv_rhs => rw [← mul_one Y,← resolution n,mul_sum,sum_mul]
  apply sum_congr rfl
  intro t ht
  have h : Local n 0 (peel t) := by rw [← mem_words.mp ht]; exact peel_loc t
  rw [← mul_assoc Y, mul_assoc (build t), mul_assoc X, (hy.mul h).scalar_eq]
  simp
theorem ordinary_cycle (hx : Local n n X) (Y : Op) :
    ordinary n (X*Y) = ordinary n (Y*X) := by
  have he : X = ∑ t ∈ words n, peel t * (build t * X) := by
    simp_rw [← mul_assoc, ← sum_mul,resolution,one_mul]
  rw [he,sum_mul,mul_sum,map_sum,map_sum]
  apply sum_congr rfl
  intro t ht
  have h : Local 0 n (build t) := by rw [← mem_words.mp ht]; exact build_loc t
  have g : Local n 0 (peel t) := by rw [← mem_words.mp ht]; exact peel_loc t
  rw [mul_assoc,ordinary_out g,← mul_assoc Y,ordinary_in (h.mul hx),mul_assoc]
theorem close_local (μ : Bool → ℂ) (hx : Local (n+m) (n+m) X) :
    Local m m (close μ n X) := by
  intro Y
  rw [← close_left,← close_right,← up_add,hx]
end Stack
namespace Gen
variable {p : Gen} {k m n : ℕ} {X Y : Op}
abbrev qt (p : Gen) (n : ℕ) := close (μQ (p.A^2)) n
theorem tr_sign (p : Gen) (X : Op) :
    tr (μQ (p.A^2)) X = (-1:ℂ) • tr countTL.μ (p.L 1 * X) := by
  rw [tr_eq,tr_eq,L_one,← mul_assoc (put false),← mul_assoc (put true), put_diag,put_diag]
  have hc : countTL.μ = fun _ => 1 := rfl
  simp [hc,μQ,stepWt,smul_add,neg_smul,p.v_neg 1]
  exact congrArg₂ (· + ·) (neg_smul _ (_ : Op)) (neg_smul _ (_ : Op))
theorem qt_eq (p : Gen) (n : ℕ) (X : Op) :
    p.qt n X = (-1:ℂ)^n • ordinary n (p.L n * X) := by
  induction n generalizing X with
  | zero => simp [qt,ordinary]
  | succ n ih =>
    change p.qt n (tr _ X) = _
    rw [ih, p.tr_sign,mul_smul_comm,map_smul,smul_smul, ← pow_succ]
    congr 1
    rw [ordinary,ordinary,close_succ, Nat.add_comm n 1, L_add,tensorBox,← p.L_loc 1,up_one,
      mul_assoc,tr_lift_left]
theorem Inter.cycle (hx : p.Inter n X) (Y : Op) :
    p.qt n (X*Y) = p.qt n (Y*X) := by
  rw [qt_eq,qt_eq,← mul_assoc,hx.l,mul_assoc,ordinary_cycle hx.loc,mul_assoc]
theorem qt_left (p : Gen) (n : ℕ) (X Y : Op) : p.qt n (up n X * Y) = X * p.qt n Y :=
  close_left _ _ _ _
theorem qt_right (p : Gen) (n : ℕ) (X Y : Op) : p.qt n (X * up n Y) = p.qt n X * Y :=
  close_right _ _ _ _
theorem qt_add (p : Gen) (n m : ℕ) (X : Op) : p.qt (n+m) X = p.qt m (p.qt n X) :=
  close_add _ _ _ _
theorem qt_local (hx : Local (n+m) (n+m) X) :
    Local m m (p.qt n X) := close_local _ hx
theorem Piece.trace (S : Piece p k n) (X : Op) :
    p.qt k (S.P * X) = ∑ i ∈ range (n+1),
        ((-1:ℂ)^k * p.v (2*(i:ℤ)-n)) • (S.V i * X * S.W i) := by
  rw [qt_eq, ← mul_assoc,S.interP.l,mul_assoc, P, project, sum_mul,map_sum,Finset.smul_sum]
  apply sum_congr rfl
  intro i hi
  have h := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [mul_assoc, ordinary_out (S.out _ h), ← mul_assoc (S.V _), (S.weight _ h).low,
    neg_sub, smul_mul_assoc,smul_mul_assoc,smul_smul]
end Gen
end Hang
end
end

section
-- Hang.Dimension
noncomputable section
namespace Hang
open Stack Finset
namespace Gen
variable {p : Gen} {k n : ℕ}
theorem wt_parity (s : List Bool) : wt s % 2 = (s.length:ℤ) % 2 := by
  induction s with
  | nil => rfl
  | cons b s ih => cases b <;> simp [wt,stepWt] <;> omega
theorem Piece.parity (S : Piece p k n) : n % 2 = k % 2 := by
  by_contra h
  apply S.V_ne (Nat.zero_le n)
  apply (S.weight _ (Nat.zero_le n)).test (· = 0)
  · intro t ht hw
    have := wt_parity t
    omega
  · intro X c hx; rw [hx,smul_zero]
  · exact fun _ _ => sum_eq_zero
theorem Piece.sign_eq (S : Piece p k n) : (-1:ℂ)^k = (-1:ℂ)^n := by
  have h := S.parity
  have hs := S.size
  have he : k = n+2*((k-n)/2) := by omega
  conv_lhs => rw [he,pow_add,pow_mul,neg_sq,one_pow,one_pow,mul_one]
theorem num_sum (p : Gen) (n : ℕ) : (∑ i ∈ range (n+1), p.v (2*(i:ℤ)-n)) = p.num (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ', Nat.cast_succ, p.num_add (n+1) 1, num_one,mul_one,← ih,sum_mul]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      rw [← v_add, Nat.cast_succ, show 2*((i:ℤ)+1)-(n+1) = 2*i-n+1 by ring]
def dim (p : Gen) (n : ℕ) := (-1:ℂ)^n * p.num (n+1)
theorem dim_ne (p : Gen) (n : ℕ) : p.dim n ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by simp)) (p.num_ne (by omega))
theorem Piece.dimension (S : Piece p k n) : p.qt k S.P = p.dim n • (1:Op) := by
  conv_lhs => rw [← mul_one S.P,S.trace]
  conv_rhs => rw [dim, ← num_sum,mul_sum,Finset.sum_smul]
  apply sum_congr rfl
  intro i hi
  rw [mul_one, S.apply_same (Nat.le_of_lt_succ (mem_range.mp hi)), S.sign_eq]
end Gen
end Hang
end
end

section
-- Hang.Schur
noncomputable section
namespace Hang
open Stack Finset
namespace Gen
variable {p : Gen} {k n m : ℕ} {X : Op}
theorem Inter.close_K (hx : p.Inter (n+m) X) :
    p.K m * p.qt n X = p.qt n X * p.K m := by
  have h : up n (p.K m) * X = p.L n * X * p.K (n+m) := by
    rw [mul_assoc,← hx.k,← mul_assoc,K_add,Stack.tensorBox,← mul_assoc,LK,one_mul]
  rw [qt_eq,mul_smul_comm,smul_mul_assoc]
  congr 1
  rw [ordinary, ← close_left, ← mul_assoc,p.L_loc, mul_assoc,h,
    K_add,Stack.tensorBox,← mul_assoc _ _ (up n _),← mul_assoc,close_right]
  change ordinary n (p.L n * (p.L n * X * p.K n)) * _ = _
  rw [ordinary_cycle (p.L_loc _),mul_assoc _ (p.K n),KL,mul_one]
theorem Inter.close_F (hx : p.Inter (n+m) X) :
    p.F m * p.qt n X = p.qt n X * p.F m := by
  have h := congrArg (ordinary n) hx.f
  rw [F_add,add_mul,mul_add,map_add,map_add,ordinary_cycle (p.F_loc _)] at h
  have he := add_left_cancel h
  rw [Stack.tensorBox, ← p.L_loc, mul_assoc (up n _),← mul_assoc X,← ordinary_cycle (p.L_loc n) (X * _)] at he
  rw [qt_eq,mul_smul_comm,smul_mul_assoc]
  congr 1
  rw [ordinary, ← close_left, ← close_right,mul_assoc (p.L n)]
  exact he
set_option maxHeartbeats 1000000 in
theorem Piece.schur (S : Piece p k n) (hX : Local k k X)
    (hk : p.K k * X = X * p.K k) (hf : p.F k * X = X * p.F k)
    (hl : S.P * X = X) (hr : X * S.P = X) {z : ℂ}
    (he : S.V 0 * X * S.W 0 = z • (1:Op)) :
    X = z • S.P := by
  have h0 := S.weight 0 (Nat.zero_le _)
  have hw : p.Wt k ((n:ℤ)-2*0) (S.V 0 * X) :=
    ⟨h0.loc.mul hX, by rw [mul_assoc,← hk,← mul_assoc,h0.eig,smul_mul_assoc]; rfl⟩
  have ht : S.V 0 * X = z • S.V 0 := by
    conv_lhs => rw [← hr,← mul_assoc,P,project,mul_sum,
      sum_eq_single_of_mem 0 (mem_range.mpr (by omega)) (by
        intro i hi hn
        rw [← mul_assoc, S.W_vanish (Nat.le_of_lt_succ (mem_range.mp hi)) hw (by omega),zero_mul]),
      ← mul_assoc,he,smul_mul_assoc,one_mul]
  exact hl.symm.trans (S.project_scale (S.scale_all hf ht))
end Gen
end Hang
end
end

section
-- Hang.Strands
noncomputable section
namespace Hang
open Stack Finset
namespace Gen
open Volume
def line (k i : ℕ) (X : Op) := up (i*k) X
def bundle (k : ℕ) (X : Op) : ℕ → Op
  | 0 => 1
  | i+1 => bundle k X i * line k i X
variable {p : Gen} {k n : ℕ} {X Y : Op}
@[simp] theorem line_zero (k : ℕ) (X : Op) : line k 0 X = X := by simp [line]
@[simp] theorem bundle_one (k : ℕ) (X : Op) : bundle k X 1 = X := by simp [bundle]
theorem bundle_two (k : ℕ) (X : Op) : bundle k X 2 = tensorBox k X X := by
  simp [bundle, line,tensorBox]
theorem bundle_add (k : ℕ) (X : Op) (n m : ℕ) :
    bundle k X (n+m) = bundle k X n * up (n*k) (bundle k X m) := by
  induction m with
  | zero => simp [bundle]
  | succ m ih =>
    rw [← Nat.add_assoc,bundle,ih,bundle,map_mul,mul_assoc,line,Nat.add_mul,up_add]
    rfl
theorem line_commute (hx : Local k k X) (i j : ℕ) :
    line k i X * line k j X = line k j X * line k i X := by
  rcases lt_trichotomy i j with h|h|h
  · apply Eq.symm
    apply up_commute hx
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ h
  · rw [h]
  apply up_commute hx
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ h
theorem bundle_line (hx : Local k k X) (n j : ℕ) :
    bundle k X n * line k j X = line k j X * bundle k X n := by
  induction n with
  | zero => simp [bundle]
  | succ n ih =>
    rw [bundle,mul_assoc,line_commute hx n j,← mul_assoc,ih,mul_assoc]
theorem bundle_first (hx : Local k k X) (hp : X*X=X) (n : ℕ) :
    bundle k X (n+1) * X = bundle k X (n+1) := by
  induction n with
  | zero => rw [bundle_one,hp]
  | succ n ih =>
    have h := line_commute hx (n+1) 0
    rw [line_zero] at h
    rw [bundle,mul_assoc,h,← mul_assoc,ih]
theorem Inter.line_on (hx : p.Inter k X) {i : ℕ} (hi : i < n) :
    p.Inter (n*k) (line k i X) := by
  apply (hx.left (i*k)).onMore
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ hi
set_option maxHeartbeats 1000000 in
theorem Inter.slide (hx : p.Inter k X) (b : Bool) (i j : ℕ) :
    line k i X * line k j (p.cross b k k) =
      line k j (p.cross b k k) * line k (swapAt j i) X := by
  unfold swapAt
  by_cases hi : i=j
  · subst i
    rw [if_pos rfl,line,line,line,Nat.succ_mul,up_add,← map_mul,← map_mul,hx.swap_left]
  rw [if_neg hi]
  by_cases h : i=j+1
  · subst i
    rw [if_pos rfl,line,line,line,Nat.succ_mul,up_add,← map_mul,← map_mul,hx.swap_right]
  rw [if_neg h]
  rcases (show i<j ∨ j+2 ≤ i by omega) with h'|h'
  · apply Eq.symm
    apply up_commute hx.loc
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ h'
  apply up_commute (p.inter_cross b k k).loc
  rw [← two_mul,← Nat.add_mul]
  exact Nat.mul_le_mul_right _ h'
theorem Inter.move (hx : p.Inter k X) (w : List Crossing) (i : ℕ) :
    line k i X * p.wire k w =
      p.wire k w * line k (w.foldl (fun j c => swapAt c.index j) i) X := by
  induction w generalizing i with
  | nil => simp
  | cons c w ih =>
    rw [wire_cons,← mul_assoc]
    change line k i X * line k c.index _ * _ = _
    rw [hx.slide,mul_assoc,ih,← mul_assoc]
    rfl
theorem Inter.endpoint (hx : p.Inter k X) (b : Braid) (i : ℕ) :
    line k i X * p.wire k b.word = p.wire k b.word * line k (Volume.endpoint b i) X :=
  hx.move _ _
set_option maxHeartbeats 1000000 in
theorem endpoint_lt {b : Braid} (h : Valid b.width b.word) {i : ℕ} (hi : i < b.width) :
    endpoint b i < b.width := by
  obtain ⟨m,w⟩ := b
  change Valid m w at h
  change i < m at hi
  change w.foldl (fun j c => swapAt c.index j) i < m
  induction w generalizing i with
  | nil => exact hi
  | cons c w ih =>
    have hc := h c (by simp)
    apply ih (fun _ h' => h _ (List.mem_cons_of_mem _ h'))
    change swapAt c.index i < m
    unfold swapAt
    split_ifs <;> omega
end Gen
end Hang
end
end

section
-- Hang.Monochrome
noncomputable section
namespace Hang
open Stack Finset
namespace Gen
open Volume
variable {p : Gen} {k n : ℕ} {X Y : Op} {b : Braid}
set_option maxHeartbeats 1000000 in
theorem Inter.same_trace (hx : p.Inter k X) (hb : IsKnot b) {i : ℕ} (hi : i < b.width)
    (hc : ∀ j, line k j X * Y = Y * line k j X) :
    p.qt (b.width*k) (Y * line k i X * p.wire k b.word) =
    p.qt (b.width*k) (Y * X * p.wire k b.word) := by
  have h := List.all_eq_true.mp hb.2.2 i (List.mem_range.mpr hi)
  obtain ⟨r,_,hr⟩ := List.any_eq_true.mp h
  have he : (Volume.endpoint b)^[r] 0 = i := by simpa using hr
  suffices ∀ t, (Volume.endpoint b)^[t] 0 < b.width ∧
      p.qt (b.width*k) (Y * line k ((Volume.endpoint b)^[t] 0) X * p.wire k b.word) =
      p.qt (b.width*k) (Y * X * p.wire k b.word) by
    rw [← he]
    exact (this r).2
  intro t
  induction t with
  | zero => rw [Function.iterate_zero_apply,line_zero]; exact ⟨hb.1,rfl⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have hn := endpoint_lt hb.2.1 ih.1
    refine ⟨hn,?_⟩
    rw [← hc, mul_assoc,(hx.line_on hn).cycle,mul_assoc, ← hx.endpoint,← mul_assoc,ih.2]
theorem Inter.fill (hx : p.Inter k X) (hp : X*X=X) (hb : IsKnot b) (hn : n+1 ≤ b.width) :
    p.qt (b.width*k) (bundle k X (n+1) * p.wire k b.word) =
    p.qt (b.width*k) (X * p.wire k b.word) := by
  induction n with
  | zero => rw [bundle_one]
  | succ n ih =>
    rw [bundle, hx.same_trace hb hn (fun j => (bundle_line hx.loc (n+1) j).symm),
      bundle_first hx.loc hp, ih (by omega)]
theorem Piece.full (S : Piece p k n) (hb : IsKnot b) :
    p.qt (b.width*k) (S.P * p.wire k b.word) =
    p.qt (b.width*k) (bundle k S.P b.width * p.wire k b.word) := by
  have hw := hb.1
  have h := S.interP.fill S.idem hb (show b.width-1+1 ≤ b.width by omega)
  rw [Nat.sub_add_cancel hw] at h
  exact h.symm
theorem Piece.two (S : Piece p k n) (hb : IsKnot b) (hw : 2 ≤ b.width) :
    p.qt (b.width*k) (S.P * p.wire k b.word) =
    p.qt (b.width*k) (S.parent S * p.wire k b.word) := by
  have h := S.interP.fill S.idem hb hw
  rw [bundle_two] at h
  exact h.symm
end Gen
end Hang
end
end

section
-- Hang.Color
noncomputable section
namespace Hang
open Stack Finset
namespace Gen
open Volume
variable {p : Gen} {k n : ℕ}
def nextColor (f : ℕ → ℂ) : ℕ → ℂ
  | 0 => f 1
  | n+1 => f (n+2) + f n
def Evaluates (p : Gen) (k : ℕ) (φ : Op → Op) (f : ℕ → ℂ) :=
  ∀ n (S : Piece p k n), φ S.P = f n • (1:Op)
variable {φ : Op → Op} {f : ℕ → ℂ}
set_option maxHeartbeats 1000000 in
theorem Evaluates.reduce (h : p.Evaluates (k+1) φ f) (ha : ∀ X Y, φ (X+Y) = φ X + φ Y) :
    p.Evaluates k φ (nextColor f) := by
  intro n S
  let R := Piece.bit p
  have he : S.P = ∑ i ∈ range (min n 1+1), S.part R i := by
    rw [S.parent_parts R,Piece.parent,show R.P=1 from Piece.P_bit p,box_one]
  rw [he]
  cases n with
  | zero =>
    rw [min_eq_left (show 0 ≤ 1 by decide), sum_range_one, ← S.fuse_P R le_rfl (by omega)]
    exact h 1 _
  | succ n =>
    rw [min_eq_right (show 1≤n+1 by omega),sum_range_succ,sum_range_one,ha,
      ← S.fuse_P R (Nat.zero_le _) (Nat.zero_le _),← S.fuse_P R (by omega) le_rfl,
      h,h,nextColor,add_smul]
    simp
theorem Evaluates.eval (h : p.Evaluates k φ f) (ha : ∀ X Y, φ (X+Y) = φ X + φ Y) :
    φ 1 = (nextColor^[k] f) 0 • (1:Op) := by
  induction k generalizing f with
  | zero =>
    conv_lhs => rw [← Piece.P_empty p]
    exact h 0 (Piece.empty p)
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (h.reduce ha)
def ColorRule (p : Gen) (b : Braid) (f : ℕ → ℂ) :=
  ∀ k, p.Evaluates k (fun X => p.qt (b.width*k) (X * p.wire k b.word)) f
variable {b : Braid}
theorem ColorRule.parallel (h : p.ColorRule b f) (hb : Valid b.width b.word) (k : ℕ) :
    bracket (cable b k) p.A = (nextColor^[k] f) 0 := by
  have he := (h k).eval (by intro X Y; rw [add_mul,map_add])
  rw [one_mul,qt, p.cable_trace k hb] at he
  exact scalar_inj he
theorem ColorRule.offset (h : p.ColorRule b f) (hb : Valid b.width b.word) (n k : ℕ) :
    colored b p.A n k = (nextColor^[k] f) n := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero => rw [colored,h.parallel hb]
  | one => rw [colored,h.parallel hb,Function.iterate_succ_apply',nextColor]
  | more n ih ih' =>
    rw [colored,ih',ih,Function.iterate_succ_apply',nextColor,add_sub_cancel_right]
theorem ColorRule.colored (h : p.ColorRule b f) (hb : Valid b.width b.word) (n : ℕ) :
    Volume.colored b p.A n 0 = f n := h.offset hb n 0
theorem unknot_rule (p : Gen) : p.ColorRule unknot p.dim := by
  intro k n S
  simp only [unknot,one_mul,wire_nil,mul_one]
  exact S.dimension
theorem colored_unknot (p : Gen) (n : ℕ) : colored unknot p.A n 0 = p.dim n :=
  p.unknot_rule.colored (by intro c hc; simp [unknot] at hc) _
end Gen
end Hang
end
end

section
-- Hang.Figure
noncomputable section
namespace Hang
open Stack Finset
namespace Gen
open Volume
variable {p : Gen} {k n i j : ℕ}
def fig (p : Gen) (k : ℕ) := p.wire k figureEight.word
theorem fig_eq (p : Gen) (k : ℕ) :
    p.fig k = (p.cross true k k * up k (p.cross false k k))^2 := by
  simp [fig, wire, figureEight,sq,mul_assoc]
theorem fig_inter (p : Gen) (k : ℕ) : p.Inter (k+k+k) (p.fig k) := by
  have h := p.inter_wire k (n:=figureEight.width) (w:=figureEight.word)
    (by simp [Valid,figureEight])
  simpa [figureEight,show 3*k=k+k+k by omega] using! h
theorem three_right (k : ℕ) (X : Op) :
    bundle k X 3 = tensorBox k X X * up (k+k) X := by
  rw [show 3=2+1 by decide,bundle_add,bundle_two,bundle_one,two_mul]
theorem three_left (k : ℕ) (X : Op) :
    bundle k X 3 = X * up k (tensorBox k X X) := by
  rw [show 3=1+2 by decide,bundle_add,bundle_one,bundle_two,one_mul]
namespace Piece
variable (S : Piece p k n)
theorem fig_commute : bundle k S.P 3 * p.fig k = p.fig k * bundle k S.P 3 := by
  have h₁ : Commute (bundle k S.P 3) (p.cross true k k) := by
    rw [Commute,SemiconjBy, three_right,mul_assoc,(p.inter_cross true k k).loc,
      ← mul_assoc,S.interP.swap S.interP true,mul_assoc]
  have h₂ : Commute (bundle k S.P 3) (up k (p.cross false k k)) := by
    rw [Commute,SemiconjBy,three_left,mul_assoc, ← map_mul,S.interP.swap S.interP false,
      map_mul,← mul_assoc,← S.interP.loc,mul_assoc]
  rw [fig_eq]
  exact (h₁.mul_right h₂).pow_right 2
def diagram := bundle k S.P 3 * p.fig k
def partialFig := p.qt (k+k) S.diagram
theorem diagram_inter : p.Inter (k+k+k) S.diagram := by
  rw [diagram,three_right]
  exact ((S.parent_inter S).tensorBox S.interP).mul (p.fig_inter k)
theorem partial_left : S.P * S.partialFig = S.partialFig := by
  rw [partialFig,← qt_left,diagram,← mul_assoc,three_right,← mul_assoc,
    (S.interP.loc.tensorBox S.interP.loc),mul_assoc (tensorBox k S.P S.P) (up (k+k) S.P), ← map_mul, S.idem]
theorem partial_right : S.partialFig * S.P = S.partialFig := by
  rw [partialFig,← qt_right,diagram,S.fig_commute,mul_assoc,three_right,
    mul_assoc _ (up (k+k) S.P),← map_mul,S.idem]
theorem partial_value {z : ℂ} (he : S.V 0 * S.partialFig * S.W 0 = z • (1:Op)) :
    S.partialFig = z • S.P :=
  S.schur (qt_local S.diagram_inter.loc) S.diagram_inter.close_K S.diagram_inter.close_F
    S.partial_left S.partial_right he
def triple (i j l : ℕ) := S.V l * S.joint S i j
def untriple (i j l : ℕ) := S.extract S i j * S.W l
def diagonal (i j : ℕ) := S.triple i j 0 * p.fig k * S.untriple i j 0
theorem parent_trace (X : Op) : p.qt k (S.parent S * X) =
    ∑ j ∈ range (n+1), ((-1:ℂ)^k * p.v (2*(j:ℤ)-n)) •
      (S.P * (S.V j * X * S.W j)) := by
  rw [parent,tensorBox,mul_assoc,S.trace]
  refine sum_congr rfl fun j hj => ?_
  rw [← mul_assoc (S.V _), (S.loc (Nat.le_of_lt_succ (mem_range.mp hj))).push]
  simp only [mul_assoc]
set_option maxHeartbeats 1000000 in
theorem partial_entry :
    S.V 0 * S.partialFig * S.W 0 =
      ∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
        p.v (2*(i:ℤ)+2*j-2*n) • S.diagonal i j := by
  rw [partialFig,qt_add,diagram,three_left,mul_assoc S.P,S.trace,map_sum,mul_sum,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [← mul_assoc (S.V _), (S.loc (Nat.le_of_lt_succ (mem_range.mp hi))).push,
    mul_assoc (tensorBox _ _ _), mul_assoc (tensorBox _ _ _),map_smul]
  change S.V 0 * (_ • p.qt k (S.parent S * _)) * S.W 0 = _
  rw [S.parent_trace,Finset.smul_sum,mul_sum,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_smul, mul_smul_comm,smul_mul_assoc, ← mul_assoc (S.V 0),
    S.V_proj (Nat.zero_le _), mul_mul_mul_comm, ← pow_add, ← v_add, ← two_mul,
    pow_mul,neg_sq,one_pow,one_pow,one_mul,
    show 2*(i:ℤ)-n+(2*j-n)=2*i+2*j-2*n by ring]
  simp only [diagonal,triple,untriple,extract,joint,mul_assoc]
end Piece
end Gen
end Hang
end
end

section
-- Hang.Paths
noncomputable section
namespace Hang
open Stack Finset
namespace Gen
def halfFig (p : Gen) (k : ℕ) := p.cross true k k * up k (p.cross false k k)
def entry (p : Gen) (n i j : ℕ) :=
  p.amp n i j (i-j) * ((p.edge n j)⁻¹ * (p.amp n i 0 i * (p.edge n j)⁻¹))
def triangle (p : Gen) (n : ℕ) :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (i+1), p.v (2*(i:ℤ)+2*j-2*n) * p.entry n i j
namespace Piece
variable {p : Gen} {k n i j r a b c : ℕ} (S : Piece p k n)
theorem triple_pos (ha : a ≤ n) (hb : b ≤ n) (c : ℕ) :
    S.triple a b c * p.cross true k k =
      ∑ r ∈ range (min a (n-b)+1), p.amp n a b r • S.triple (b+r) (a-r) c := by
  rw [triple,mul_assoc,S.positive ha hb,mul_sum]
  exact sum_congr rfl fun _ _ => by rw [mul_smul_comm]; rfl
theorem triple_neg (ha : a ≤ n) (hb : b ≤ n) :
    S.triple a b 0 * up k (p.cross false k k) =
      (p.edge n b)⁻¹ • S.triple a 0 b := by
  rw [triple,joint,← mul_assoc,mul_assoc, (S.loc ha).push,← mul_assoc]
  change S.joint S b 0 * p.cross false k k * _ = _
  rw [S.negative_zero hb,smul_mul_assoc,triple,joint,joint,mul_assoc]
theorem triple_end (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n) (hi : i ≤ n) (hj : j ≤ n) :
    S.triple a b c * up k (p.cross false k k) * S.untriple i j 0 =
      if a=i ∧ b=0 ∧ c=j then (p.edge n j)⁻¹ • (1:Op) else 0 := by
  rw [triple,joint,← mul_assoc,mul_assoc _ (S.V a), (S.loc ha).push,← mul_assoc,
    untriple,extract,mul_assoc (S.W i),mul_assoc _ (S.V a),
    ← mul_assoc (S.V a),S.dual _ ha _ hi]
  by_cases h : a=i
  · rw [if_pos h,one_mul]
    simpa only [h,true_and] using! S.negative_extract hb hc hj
  simp [h]
set_option maxHeartbeats 1000000 in
theorem last_half (ha : a ≤ n) (hb : b ≤ n) (hi : i ≤ n) (hj : j ≤ n) :
    S.triple a 0 b * p.halfFig k * S.untriple i j 0 =
      if a=i ∧ b=j then (p.amp n i 0 i * (p.edge n j)⁻¹) • (1:Op) else 0 := by
  rw [halfFig,← mul_assoc _ (p.cross true k k), S.triple_pos ha (by omega), Nat.sub_zero,
    min_eq_left ha, sum_mul,sum_mul,sum_eq_single_of_mem a (mem_range.mpr (by omega))]
  · rw [smul_mul_assoc,smul_mul_assoc, Nat.zero_add, Nat.sub_self,
      S.triple_end ha (by omega) hb hi hj]
    by_cases h : a=i ∧ b=j
    · simp [h,smul_smul]
    simp [h]
  intro s hs hn
  have := mem_range.mp hs
  rw [smul_mul_assoc,smul_mul_assoc,S.triple_end (by omega) (by omega) hb hi hj,
    if_neg (by omega),smul_zero]
theorem path (hi : i ≤ n) (hj : j ≤ n) (hr : r ≤ min i (n-j)) :
    S.triple (j+r) (i-r) 0 * up k (p.cross false k k) * p.halfFig k * S.untriple i j 0 =
      if j+r=i then ((p.edge n j)⁻¹ * (p.amp n i 0 i * (p.edge n j)⁻¹)) • (1:Op) else 0 := by
  rw [S.triple_neg (by omega) (by omega),smul_mul_assoc,smul_mul_assoc,
    S.last_half (by omega) (by omega) hi hj]
  by_cases h : j+r=i
  · rw [if_pos ⟨h,by omega⟩,if_pos h,show i-r=j by omega,smul_smul]
  simp [h]
set_option maxHeartbeats 1000000 in
theorem diagonal_eq (hi : i ≤ n) (hj : j ≤ n) :
    S.diagonal i j = if j ≤ i then p.entry n i j • (1:Op) else 0 := by
  have he : p.fig k = p.halfFig k * p.halfFig k := by rw [fig_eq,sq]; rfl
  rw [diagonal,he,← mul_assoc (S.triple _ _ _)]
  conv_lhs => lhs; lhs; rw [halfFig,← mul_assoc,S.triple_pos hi hj,sum_mul]
  rw [sum_mul,sum_mul]
  by_cases h : j ≤ i
  · rw [if_pos h,sum_eq_single_of_mem (i-j) (mem_range.mpr (by omega))]
    · rw [smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,S.path hi hj (by omega),
        if_pos (by omega),smul_smul,entry]
    intro r hr hn
    have := mem_range.mp hr
    rw [smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,S.path hi hj (by omega),
      if_neg (by omega),smul_zero]
  rw [if_neg h]
  refine sum_eq_zero fun r hr => ?_
  have := mem_range.mp hr
  rw [smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,S.path hi hj (by omega),
    if_neg (by omega),smul_zero]
set_option maxHeartbeats 1000000 in
theorem triangle_value : S.partialFig = p.triangle n • S.P := by
  apply S.partial_value
  rw [S.partial_entry,triangle,Finset.sum_smul]
  refine sum_congr rfl fun i hi => ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Finset.sum_smul]
  refine Eq.trans (sum_subset (range_mono (show i+1 ≤ n+1 by omega)) (f :=
    fun j : ℕ => p.v (2*(i:ℤ)+2*j-2*n) • S.diagonal i j) (by
      intro j hj hn
      have := mem_range.not.mp hn
      rw [S.diagonal_eq h (Nat.le_of_lt_succ (mem_range.mp hj)),
        if_neg (by omega),smul_zero])).symm ?_
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  rw [S.diagonal_eq h (by omega),if_pos (by omega),smul_smul]
end Piece
end Gen
end Hang
end
end

section
-- Hang.Companion
noncomputable section
namespace Hang
open Stack Finset
namespace Gen
open Volume
variable {p : Gen} {k n : ℕ}
theorem fig_knot : IsKnot figureEight := by
  refine ⟨by decide, ?_, by decide⟩
  simp [figureEight]
theorem companion_knot : IsKnot companion := by
  refine ⟨by decide, ?_, by decide⟩
  simp [companion,figureEight]
theorem wire_companion (p : Gen) (k : ℕ) :
    p.wire k companion.word = p.fig k * up (k+k) (p.fig k) := by
  rw [companion,wire_append]
  congr 1
  simp [fig,wire,figureEight,map_mul,← up_add,show 3*k=k+k+k by omega,two_mul]
namespace Piece
variable (S : Piece p k n)
theorem trace_diagram :
    p.qt (k+k+k) S.diagram = (p.dim n * p.triangle n) • (1:Op) := by
  rw [qt_add]
  change p.qt k S.partialFig = _
  rw [S.triangle_value,map_smul,S.dimension,smul_smul,mul_comm]
theorem diagram_end : S.diagram * up (k+k) S.P = S.diagram := by
  rw [diagram,S.fig_commute,mul_assoc,three_right,
    mul_assoc _ (up (k+k) S.P),← map_mul,S.idem]
theorem connected :
    bundle k S.P 5 * p.wire k companion.word = S.diagram * up (k+k) S.diagram := by
  rw [wire_companion,show 5 = 3+2 by decide,bundle_add,show 3*k=k+k+k by omega,
    ← mul_assoc,mul_assoc _ _ (p.fig k),(p.fig_inter k).loc,← mul_assoc]
  change S.diagram * _ * _ = S.diagram * up (k+k) (bundle k S.P 3 * p.fig k)
  rw [map_mul,← mul_assoc,three_left,map_mul,← up_add,← mul_assoc,S.diagram_end,bundle_two]
theorem trace_connected :
    p.qt (k+k+(k+k+k)) (S.diagram * up (k+k) S.diagram) =
      (p.dim n * (p.triangle n)^2) • (1:Op) := by
  rw [qt_add,qt_right]
  change p.qt (k+k+k) (S.partialFig * S.diagram) = _
  have h : S.P * S.diagram = S.diagram := by
    rw [diagram,three_left,← mul_assoc,← mul_assoc,S.idem]
  rw [S.triangle_value,smul_mul_assoc,h,map_smul,S.trace_diagram,smul_smul,sq,mul_left_comm]
end Piece
theorem fig_rule (p : Gen) : p.ColorRule figureEight (fun n => p.dim n * p.triangle n) := by
  intro k n S
  dsimp only
  rw [S.full fig_knot,show figureEight.width=3 by rfl,show 3*k=k+k+k by omega]
  exact S.trace_diagram
theorem companion_rule (p : Gen) :
    p.ColorRule companion (fun n => p.dim n * (p.triangle n)^2) := by
  intro k n S
  dsimp only
  rw [S.full companion_knot,show companion.width=5 by rfl,S.connected,
    show 5*k=k+k+(k+k+k) by omega]
  exact S.trace_connected
end Gen
end Hang
end
end

section
-- Hang.Morton
noncomputable section
namespace Hang
open Stack Finset
namespace Gen
open Volume
def pattern (b : Braid) : Braid := ⟨b.width*2, (cable b 2).word ++ [⟨0,true⟩]⟩
def cableSum (p : Gen) (f : ℕ → ℂ) (n : ℕ) :=
  ∑ l ∈ range (n+1), p.twist n l * f (n+n-2*l)
theorem pattern_word (p : Gen) (k : ℕ) (b : Braid) :
    p.wire k (pattern b).word = p.wire (k+k) b.word * p.cross true k k := by
  rw [pattern,wire_append,double,two_mul,wire_cons,wire_nil,mul_one]
  simp
variable {p : Gen} {b : Braid} {f : ℕ → ℂ}
set_option maxHeartbeats 1000000 in
theorem ColorRule.cabling (h : p.ColorRule b f) (hb : 0 < b.width) (hp : IsKnot (pattern b)) :
    p.ColorRule (pattern b) (p.cableSum f) := by
  intro k n S
  dsimp only
  have hw : 2 ≤ (pattern b).width := by change 2 ≤ b.width*2; omega
  have hc : p.Inter ((pattern b).width*k) (p.cross true k k) := by
    apply (p.inter_cross true k k).onMore
    rw [← two_mul]
    exact Nat.mul_le_mul_right _ hw
  have hs : S.parent S * p.cross true k k = p.cross true k k * S.parent S :=
    S.interP.swap S.interP true
  rw [S.two hp hw,pattern_word,← mul_assoc,← hc.cycle,← mul_assoc,← hs,
    show (pattern b).width*k = b.width*(k+k) by
      change b.width*2*k = _; rw [Nat.mul_assoc,two_mul],
    ← S.parent_parts S, min_self,sum_mul,sum_mul,map_sum,cableSum,Finset.sum_smul]
  refine sum_congr rfl fun l hl => ?_
  have hl' := Nat.le_of_lt_succ (mem_range.mp hl)
  have he : p.qt (b.width*(k+k)) (S.part S l * p.wire (k+k) b.word) =
      f (n+n-2*l) • (1:Op) := h _ _ (S.fuse S hl' hl')
  rw [S.part_eigen hl', smul_mul_assoc,map_smul,he,smul_smul]
theorem witness_rule (p : Gen) :
    p.ColorRule witness (p.cableSum fun n => p.dim n * (p.triangle n)^2) :=
  p.companion_rule.cabling companion_knot.1 witness_isKnot
theorem colored_witness (p : Gen) (n : ℕ) :
    colored witness p.A n 0 = p.cableSum (fun i => p.dim i * (p.triangle i)^2) n :=
  p.witness_rule.colored witness_isKnot.2.1 _
end Gen
end Hang
end
end

section
-- Hang.Pochhammer
noncomputable section
namespace Hang
open Stack Finset
namespace Gen
variable (p : Gen)
def Q := p.v 2
def z (n : ℕ) := p.v (-2*(n:ℤ))
theorem Q_ne : p.Q ≠ 0 := p.v_ne 2
theorem z_ne (n : ℕ) : p.z n ≠ 0 := p.v_ne _
theorem Q_pow (i : ℕ) : p.Q^i = p.v (2*i) := p.v_pow _ _
theorem z_Q (n i : ℕ) : p.z n * p.Q^i = p.v (-2*((n:ℤ)-i)) := by
  rw [z,Q_pow,← v_add]; congr 1; ring
theorem z_shift {n j : ℕ} (h : j ≤ n) :
    p.z (n-j) = p.z n * p.Q^j := by rw [z_Q,z,Nat.cast_sub h]
def poch (n : ℕ) (i : ℕ) := ∏ j ∈ range i, (1 - p.z n * p.Q^j)
@[simp] theorem poch_zero (n : ℕ) : p.poch n 0 = 1 := by simp [poch]
theorem poch_succ (n i : ℕ) : p.poch n (i+1) = p.poch n i * (1-p.z n*p.Q^i) :=
  prod_range_succ _ _
theorem poch_stop (n : ℕ) : p.poch n (n+1) = 0 := by
  rw [poch_succ,z_Q]; simp
theorem poch_add {n i : ℕ} (h : i ≤ n) (j : ℕ) :
    p.poch n (i+j) = p.poch n i * p.poch (n-i) j := by
  induction j with
  | zero => simp
  | succ j ih => rw [← Nat.add_assoc,poch_succ,ih,poch_succ _ _ j,p.z_shift h,pow_add,mul_assoc,
      mul_assoc (p.z n)]
theorem poch_first {n : ℕ} (h : 0 < n) (j : ℕ) :
    p.poch n (j+1) = (1-p.z n) * p.poch (n-1) j := by
  rw [Nat.add_comm j 1,p.poch_add h,poch_succ]; simp
theorem factor (n i : ℕ) :
    1-p.z n*p.Q^i = p.v (-(n-i:ℤ)) * (p.num (n-i:ℤ) * p.D) := by
  rw [num_D,mul_sub,← v_add,neg_add_cancel,v_zero,← v_add,z_Q]
  congr 2
  ring
set_option maxHeartbeats 1000000 in
theorem coeff_product {n r : ℕ} (hr : r ≤ n) :
    p.coeff r * p.fac r * (p.fac n / p.fac (n-r)) =
      p.v ((r:ℤ)*n) * p.poch n r := by
  induction r with
  | zero => simp [p.fac_ne]
  | succ r ih =>
    rw [coeff_succ,fac_succ _ r,poch_succ,p.factor,Nat.cast_succ,
      show ((r:ℤ)+1)*n = r*n+n by ring,v_add]
    have he : p.v n * p.v (-(n-(r:ℤ))) = p.v r := by rw [← v_add]; congr 1; ring
    rw [show n-(r+1)=n-r-1 by omega]
    have hc := p.num_ne (t:=(r:ℤ)+1) (by omega)
    have hd := p.fac_ne (n-r-1)
    have hf := p.num_ne (t:=(n:ℤ)-r) (by omega)
    specialize ih (by omega)
    rw [p.fac_prev (show 0 < n-r by omega),Nat.cast_sub (by omega : r ≤ n)] at ih
    calc
      _ = (p.v ((r:ℤ)*n) * p.poch n r) * p.v r * (p.num (n-r:ℤ) * p.D) := by
        rw [← ih]; field_simp
      _ = _ := by rw [← he]; ring
def gauss (i j : ℕ) :=
  p.v ((j:ℤ)*(i-j)) * (p.fac i / (p.fac j * p.fac (i-j)))
@[simp] theorem gauss_zero (i : ℕ) : p.gauss i 0 = 1 := by simp [gauss,p.fac_ne]
@[simp] theorem gauss_self (i : ℕ) : p.gauss i i = 1 := by simp [gauss,p.fac_ne]
set_option maxHeartbeats 1000000 in
theorem amp_diagonal {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ i) :
    p.amp n i j (i-j) =
      p.a (((n:ℤ)-2*j)^2) * (p.gauss i j * p.poch (n-j) (i-j)) := by
  have hc := p.coeff_product (show i-j ≤ n-j by omega)
  have hf := p.fac_ne (i-j)
  have hg := p.fac_ne j
  have he : p.a (((n:ℤ)-2*i+2*((i-j:ℕ):ℤ)) * (n-2*j-2*((i-j:ℕ):ℤ))) *
      p.v (((i-j:ℕ):ℤ)*((n-j:ℕ):ℤ)) =
      p.a (((n:ℤ)-2*j)^2) * p.v ((j:ℤ)*(i-j)) := by
    rw [v,v,← a_add,← a_add,Nat.cast_sub hj,Nat.cast_sub (hj.trans hi)]
    congr 1
    ring
  let C := p.a (((n:ℤ)-2*i+2*((i-j:ℕ):ℤ)) * (n-2*j-2*((i-j:ℕ):ℤ)))
  rw [amp,show i-(i-j)=j by omega,gauss]
  calc
    _ = C * (p.coeff (i-j) * p.fac (i-j) * (p.fac (n-j) / p.fac (n-j-(i-j)))) *
        (p.fac i / (p.fac j * p.fac (i-j))) := by unfold C; field_simp
    _ = _ := by rw [hc,← mul_assoc, show C * _ = _ from he]; ring
end Gen
end Hang
end
end

section
-- Hang.Kernel
noncomputable section
namespace Hang
open Stack Finset
namespace Gen
variable (p : Gen)
def kernel (n i j : ℕ) := p.gauss i j * p.poch (n-j) (i-j)
def phase (y : ℂ) (j : ℕ) := p.Q^(j*(j-1)) * y^j
def B (n i : ℕ) (y : ℂ) :=
  ∑ j ∈ range (i+1), p.kernel n i j * p.phase y j
@[simp] theorem kernel_zero (n i : ℕ) : p.kernel n i 0 = p.poch n i := by simp [kernel]
@[simp] theorem kernel_self (n i : ℕ) : p.kernel n i i = 1 := by simp [kernel]
@[simp] theorem phase_zero (y : ℂ) : p.phase y 0 = 1 := by simp [phase]
@[simp] theorem B_zero (n : ℕ) (y : ℂ) : p.B n 0 y = 1 := by simp [B]
theorem phase_shift (y : ℂ) (j : ℕ) :
    p.phase (y*p.Q) j = p.phase y j * p.Q^j := by
  rw [phase,phase,mul_pow,mul_assoc]
theorem phase_step (y : ℂ) (j : ℕ) :
    p.phase y (j+1) = p.phase (y*p.Q) j * p.Q^j * y := by
  rw [phase_shift,phase,phase, Nat.add_sub_cancel, pow_succ y]
  have h : (j+1)*j = j*(j-1)+j+j := by
    cases j with
    | zero => rfl
    | succ j => rw [Nat.add_sub_cancel]; ring
  rw [h,pow_add,pow_add]
  ring
theorem phase_sq (j : ℕ) : p.phase (p.Q^2) j = p.Q^(j*j) * p.Q^j := by
  rw [phase,← pow_mul,← pow_add, ← pow_add]
  cases j with
  | zero => rfl
  | succ j => rw [Nat.add_sub_cancel]; congr 1; ring
theorem edge_identity (n j : ℕ) :
    p.a (((n:ℤ)-2*j)^2) * (p.edge n j)⁻¹ * p.a ((n:ℤ)^2) * (p.edge n j)⁻¹ =
    p.Q^(j*j) := by
  rw [edge,← a_neg,← a_add,← a_add,← a_add,Q_pow,v,Nat.cast_mul]
  congr 1
  ring
theorem entry_eq {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ i) :
    p.entry n i j = p.Q^(j*j) * p.kernel n i j * p.poch n i := by
  have h := p.amp_diagonal hi (Nat.zero_le i)
  simp only [Nat.sub_zero, Nat.cast_zero,mul_zero,sub_zero,gauss_zero,one_mul] at h
  rw [entry,p.amp_diagonal hi hj,h,kernel,← p.edge_identity n j]
  ring
theorem kernel_entry {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ i) :
    p.v (2*(i:ℤ)+2*j-2*n) * p.entry n i j =
      p.z n * p.Q^i * p.poch n i * (p.kernel n i j * p.phase (p.Q^2) j) := by
  have h : p.v (2*(i:ℤ)+2*j-2*n) = p.z n * p.Q^i * p.Q^j := by
    rw [z,Q_pow,Q_pow,← v_add,← v_add]; congr 1; ring
  rw [h,p.entry_eq hi hj,phase_sq]
  ring
theorem triangle_eq (n : ℕ) :
    p.triangle n = ∑ i ∈ range (n+1),
      p.z n * p.Q^i * p.poch n i * p.B n i (p.Q^2) := by
  refine sum_congr rfl fun i hi => ?_
  rw [B,mul_sum]
  exact sum_congr rfl fun j hj =>
    p.kernel_entry (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hj))
end Gen
end Hang
end
end

section
-- Hang.Pascal
noncomputable section
namespace Hang
open Stack Finset
namespace Gen
variable (p : Gen)
set_option maxHeartbeats 1000000 in
theorem pascal {i j : ℕ} (h : j < i) :
    p.gauss (i+1) (j+1) = p.gauss i (j+1) + p.Q^(i-j) * p.gauss i j ∧
    p.gauss (i+1) (j+1) = p.Q^(j+1) * p.gauss i (j+1) + p.gauss i j := by
  let c := p.v (((j:ℤ)+1)*(i-j)) * (p.fac i / (p.fac (j+1) * p.fac (i-j)))
  have h₀ : p.gauss (i+1) (j+1) = c * p.num (i+1) := by
    unfold gauss c
    rw [fac_succ p i,Nat.cast_succ,Nat.cast_succ,Nat.add_sub_add_right,add_sub_add_right_eq_sub]
    ring
  have h₁ : p.gauss i (j+1) = c * p.v (-((j:ℤ)+1)) * p.num (i-j:ℤ) := by
    unfold gauss c
    have e : p.v (((j:ℤ)+1)*(i-(j+1))) = p.v (((j:ℤ)+1)*(i-j)) * p.v (-((j:ℤ)+1)) := by
      rw [← v_add]; congr 1; ring
    rw [Nat.cast_succ,e,p.fac_prev (show 0 < i-j by omega),Nat.cast_sub (by omega : j ≤ i),
      show i-(j+1)=i-j-1 by omega]
    have hd := p.num_ne (t:=(i:ℤ)-j) (by omega)
    have he := p.fac_ne (j+1)
    have hf := p.fac_ne (i-j-1)
    field_simp
  have h₂ : p.gauss i j = c * p.v (-(i-j:ℤ)) * p.num (j+1) := by
    unfold gauss c
    have e : p.v ((j:ℤ)*(i-j)) = p.v (((j:ℤ)+1)*(i-j)) * p.v (-(i-j:ℤ)) := by
      rw [← v_add]; congr 1; ring
    rw [e,fac_succ p j]
    have hd := p.num_ne (t:=(j:ℤ)+1) (by omega)
    have he := p.fac_ne j
    have hf := p.fac_ne (i-j)
    field_simp
  have hm : ∀ a : ℤ, p.v (2*a) * p.v (-a) = p.v a := by
    intro a; rw [← v_add]; congr 1; ring
  rw [h₀, h₁,h₂,Q_pow,Q_pow,Nat.cast_sub h.le,Nat.cast_succ]
  constructor
  · have e := p.num_add ((j:ℤ)+1) ((i:ℤ)-j)
    rw [show (j:ℤ)+1+(i-j)=i+1 by ring] at e
    rw [e,← hm (i-j)]
    ring
  · have e := p.num_add ((i:ℤ)-j) ((j:ℤ)+1)
    rw [show (i:ℤ)-j+(j+1)=i+1 by ring] at e
    rw [e,← hm (j+1)]
    ring
set_option maxHeartbeats 1000000 in
theorem kernel_step {n i j : ℕ} (hi : i ≤ n) (hj : j < i) :
    p.kernel n (i+1) (j+1) =
      (1-p.z n*p.Q^i*p.Q^(j+1)) * p.kernel n i (j+1) + p.Q^(i-j)*p.kernel n i j := by
  have h₁ : p.poch (n-(j+1)) (i+1-(j+1)) =
      p.poch (n-(j+1)) (i-(j+1)) * (1-p.z n*p.Q^i) := by
    rw [show i+1-(j+1)=i-(j+1)+1 by omega,poch_succ,p.z_shift (by omega),
      mul_assoc (p.z n),← pow_add,Nat.add_sub_of_le hj]
  have h₂ : p.poch (n-j) (i-j) = (1-p.z n*p.Q^j) * p.poch (n-(j+1)) (i-(j+1)) := by
    rw [show i-j=i-(j+1)+1 by omega,p.poch_first (by omega),p.z_shift (by omega),
      show n-j-1=n-(j+1) by omega]
  have h₃ : p.Q^i = p.Q^(i-j)*p.Q^j := by rw [← pow_add,Nat.sub_add_cancel hj.le]
  obtain ⟨ha,hb⟩ := p.pascal hj
  rw [kernel,kernel,kernel,h₁,h₂]
  have e : p.gauss (i+1) (j+1) * (1-p.z n*p.Q^i) =
      (1-p.z n*p.Q^i*p.Q^(j+1))*p.gauss i (j+1) +
      p.Q^(i-j)*(1-p.z n*p.Q^j)*p.gauss i j := by
    rw [mul_sub,mul_one]
    conv_lhs => lhs; rw [ha]
    rw [hb,h₃]
    ring
  rw [mul_left_comm _ (p.poch _ _), e]
  ring
end Gen
end Hang
end
end

section
-- Hang.Shift
noncomputable section
namespace Hang
open Stack Finset
namespace Gen
variable (p : Gen)
set_option maxHeartbeats 1000000 in
theorem B_difference {n i : ℕ} (hi : i ≤ n) (y : ℂ) :
    p.B n (i+1) y - p.B n i y = p.Q^i * (y - p.z n) * p.B n i (y * p.Q) := by
  let U := fun j => p.kernel n (i+1) j * p.phase y j
  let V := fun j => p.kernel n i j * p.phase y j
  let W := fun j => p.kernel n i j * p.phase (y*p.Q) j
  let X := fun j => V j - p.Q^i*p.z n * W j
  let Y := fun j => p.Q^i*y*W j
  have h₀ : U 0 = X 0 := by
    simp [U,X,V,W,poch_succ]
    ring
  have h₁ : U (i+1) = Y i := by
    simp [U,Y,W,phase_step]; ring
  have h : ∀ j ∈ range i, U (j+1) = X (j+1) + Y j := by
    intro j hj
    have hj' := mem_range.mp hj
    dsimp only [U,X,V,Y,W]
    rw [p.kernel_step hi hj',p.phase_shift _ (j+1),p.phase_step y j]
    have e : p.Q^i = p.Q^(i-j) * p.Q^j := by rw [← pow_add, Nat.sub_add_cancel hj'.le]
    rw [e]
    ring
  have hs : (∑ j ∈ range (i+1+1), U j) =
      (∑ j ∈ range (i+1), X j) + ∑ j ∈ range (i+1), Y j := by
    rw [sum_range_succ U, sum_range_succ' U, sum_range_succ' X, sum_range_succ Y, h₀,h₁,
      sum_congr rfl h,sum_add_distrib]
    ring
  dsimp only [X,Y] at hs
  rw [sum_sub_distrib,← mul_sum,← mul_sum] at hs
  change (∑ j ∈ range (i+1+1), U j) - (∑ j ∈ range (i+1), V j) =
    p.Q^i * (y-p.z n) * ∑ j ∈ range (i+1), W j
  rw [hs]
  ring
end Gen
end Hang
end
end

section
-- Hang.Telescope
noncomputable section
namespace Hang
open Stack Finset
namespace Gen
variable (p : Gen)
def rowTerm (n t i : ℕ) :=
  p.z n * p.Q^(t+i) * p.poch n (t+i) * p.B n i (p.Q^(t+2))
def rows (n t : ℕ) := ∑ i ∈ range (n+1), p.rowTerm n t i
def ratio (n t : ℕ) := (p.Q^(t+2)-p.z n) / (p.z n * p.Q^(t+1))
def boundary (n t i : ℕ) := p.poch n (t+i) * p.B n i (p.Q^(t+2))
theorem poch_ends {n i : ℕ} (h : n < i) : p.poch n i = 0 := by
  apply prod_eq_zero (mem_range.mpr h)
  rw [z_Q]; simp
theorem row_shift (n t i : ℕ) :
    p.ratio n t * p.rowTerm n (t+1) i =
      p.poch n (t+i+1) * (p.Q^i * (p.Q^(t+2) - p.z n) * p.B n i (p.Q^(t+2) * p.Q)) := by
  rw [ratio,rowTerm,show t+1+2=t+2+1 by omega,pow_succ _ (t+2),
    pow_add _ (t+1) i,show t+1+i=t+i+1 by omega]
  have hz := p.z_ne n
  have hq := p.Q_ne
  field_simp
theorem cell {n i : ℕ} (hi : i ≤ n) (t : ℕ) :
    p.rowTerm n t i - p.ratio n t * p.rowTerm n (t+1) i =
      p.boundary n t i - p.boundary n t (i+1) := by
  rw [p.row_shift,← p.B_difference hi,rowTerm,boundary,boundary,← Nat.add_assoc,poch_succ]
  ring
theorem row_difference (n t : ℕ) :
    p.rows n t - p.ratio n t * p.rows n (t+1) = p.poch n t := by
  rw [rows,rows,mul_sum,← sum_sub_distrib]
  have e : (∑ i ∈ range (n+1),
      (p.rowTerm n t i - p.ratio n t * p.rowTerm n (t+1) i)) =
      ∑ i ∈ range (n+1), (p.boundary n t i - p.boundary n t (i+1)) :=
    sum_congr rfl fun _ hi => p.cell (Nat.le_of_lt_succ (mem_range.mp hi)) t
  rw [e,sum_range_sub',boundary,boundary,p.poch_ends (show n<t+(n+1) by omega)]
  simp
theorem row_first (n : ℕ) : p.rows n 0 = p.triangle n := by
  rw [triangle_eq]
  simp [rows,rowTerm]
theorem row_last (n : ℕ) : p.rows n (n+1) = 0 := by
  refine sum_eq_zero fun i _ => ?_
  rw [rowTerm,p.poch_ends (by omega),mul_zero,zero_mul]
theorem Q_eq : p.Q = p.A^4 := by
  rw [Q,v,a,show 2*(2:ℤ)=↑(4:ℕ) by norm_num,zpow_natCast]
theorem x_Q (n : ℕ) : x n p.A = p.Q^n + (p.Q^n)⁻¹ := by rw [x,Q_eq,pow_mul]
theorem x_z (n : ℕ) : x (n+1) p.A = p.Q/p.z n + p.z n/p.Q := by
  have h : p.z n = (p.Q^n)⁻¹ := by rw [Q_pow,z,neg_mul,v_neg]
  rw [x_Q,h,pow_succ, mul_inv_rev, div_inv_eq_mul,div_eq_mul_inv,mul_comm p.Q,mul_comm (p.Q⁻¹)]
theorem ratio_factor (n t : ℕ) :
    p.ratio n t * (1-p.z n*p.Q^t) = x (n+1) p.A - x (t+1) p.A := by
  rw [p.x_z n,p.x_Q (t+1),ratio,pow_succ _ (t+1),pow_succ]
  have hz := p.z_ne n
  have hq := p.Q_ne
  field_simp
  ring
def telescope (n t : ℕ) := (∏ j ∈ range t, p.ratio n j) * p.rows n t
theorem telescope_step (n t : ℕ) :
    p.telescope n t - p.telescope n (t+1) = term (n+1) t p.A := by
  rw [telescope,telescope,prod_range_succ,mul_assoc,← mul_sub,p.row_difference,poch,
    ← prod_mul_distrib,term]
  exact prod_congr rfl fun j _ => p.ratio_factor n j
theorem habiro (n : ℕ) : p.triangle n = J (n+1) p.A := by
  rw [J]
  simp_rw [← p.telescope_step n]
  rw [sum_range_sub',telescope,telescope,row_last,row_first]
  simp
end Gen
end Hang
end
end

section
-- Hang.Generic
noncomputable section
namespace Hang
open Stack Finset
namespace Gen
open Volume
variable (p : Gen)
theorem brace_eq (m : ℕ) : brace m p.A = p.num m * p.D := by
  rw [num_D,v_neg,v,a,← Nat.cast_ofNat (n:=2), ← Nat.cast_mul, zpow_natCast]
  rfl
theorem brace_one : brace 1 p.A = p.D := by rw [brace_eq,Nat.cast_one,num_one,one_mul]
theorem dim_eq (n : ℕ) : p.dim n * p.D = (-1:ℂ)^n * brace (n+1) p.A := by
  rw [dim,mul_assoc,brace_eq,Nat.cast_succ]
theorem generic_unknot (n : ℕ) :
    colored unknot p.A n 0 * brace 1 p.A = (-1:ℂ)^n * brace (n+1) p.A := by
  rw [p.colored_unknot,brace_one,p.dim_eq]
theorem generic_figure (n : ℕ) :
    colored figureEight p.A n 0 = colored unknot p.A n 0 * J (n+1) p.A := by
  rw [p.fig_rule.colored fig_knot.2.1, p.colored_unknot,p.habiro]
theorem twist_weight {l n i : ℕ} (h : l+i=n) :
    p.twist n l = (-1:ℂ)^n * (p.A/p.A^((n+1)^2)) * weight i p.A := by
  have h₁ : (n:ℤ)-l = i := by omega
  have h₂ : (-1:ℂ)^n * (-1)^i = (-1)^l := by
    rw [← h,pow_add,mul_assoc,← mul_pow]; simp
  have h₃ : p.a (1-((n:ℤ)+1)^2 + 2*(i:ℤ)*(i+1)) =
      p.A / p.A^((n+1)^2) * p.A^(2*i*(i+1)) := by
    have h₄ : ((n:ℤ)+1)^2 = ↑((n+1)^2:ℕ) := by push_cast; rfl
    have h₅ : 2*(i:ℤ)*(i+1) = ↑(2*i*(i+1):ℕ) := by push_cast; rfl
    rw [a_add,h₄,h₅,sub_eq_add_neg,a_add,a_neg,a_one,a,a,zpow_natCast,zpow_natCast,
      div_eq_mul_inv]
  rw [twist,h₁,h₃,weight,mul_mul_mul_comm,h₂]
theorem channel_eq {l n i : ℕ} (h : l+i=n) :
    p.twist n l * (p.dim (n+n-2*l) * p.triangle (n+n-2*l)^2) * p.D =
      ((-1:ℂ)^n * (p.A/p.A^((n+1)^2))) * channel i p.A := by
  rw [p.twist_weight h,show n+n-2*l=2*i by omega,p.habiro,channel]
  have hd := p.dim_eq (2*i)
  rw [pow_mul,neg_sq,one_pow,one_pow,one_mul] at hd
  rw [← hd]
  ring
theorem generic_witness (n : ℕ) :
    colored witness p.A n 0 * brace 1 p.A =
      ((-1:ℂ)^n * (p.A/p.A^((n+1)^2))) * numerator (n+1) p.A := by
  rw [p.colored_witness,brace_one,cableSum,sum_mul,numerator,mul_sum]
  conv_lhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  exact p.channel_eq (by omega)
end Gen
end Hang
end
end

section
-- Hang.Continuity
noncomputable section
namespace Hang
open Stack Finset
open Filter Topology Volume
variable {A : ℂ}
set_option maxHeartbeats 1000000 in
theorem extend_generic {f g : ℂ → ℂ} (ha : A ≠ 0)
    (hf : ContinuousAt f A) (hg : ContinuousAt g A) (he : ∀ p : Gen, f p.A = g p.A) :
    f A = g A := by
  by_cases h : ‖A‖ = 1
  · have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
    have hx : Tendsto (fun t : ℝ => t • A) (𝓝[>] 1) (𝓝 A) := by
      simpa using ht.smul (tendsto_const_nhds (x := A))
    apply tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.comp hx) (hg.tendsto.comp hx)
    filter_upwards [self_mem_nhdsWithin] with t ht'
    change 1 < t at ht'
    have ht₀ : 0 < t := by linarith
    exact he ⟨t • A, smul_ne_zero ht₀.ne' ha, by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht₀,h,mul_one]; exact ht'.ne'⟩
  exact he ⟨A,ha,h⟩
theorem states_continuous (ha : A ≠ 0) (n : ℕ) (w : List Crossing) (s : List ℕ) (e : ℤ) :
    ContinuousAt (fun z : ℂ =>
      states (fun k l => z^k * (-z^2 - (z⁻¹)^2)^l) n w s e) A := by
  induction w generalizing s e with
  | nil =>
    simp only [states]
    refine (continuousAt_id.zpow₀ _ (Or.inl ha)).fun_mul ?_
    exact (((continuousAt_id.fun_pow 2).neg).sub
      ((continuousAt_id.fun_inv₀ ha).fun_pow 2)).fun_pow _
  | cons c w ih =>
    simp only [states]
    exact (ih _ _).add (ih _ _)
theorem bracket_continuous (ha : A ≠ 0) (b : Braid) :
    ContinuousAt (bracket b) A := states_continuous ha _ _ _ _
theorem colored_continuous (ha : A ≠ 0) (b : Braid) (n k : ℕ) :
    ContinuousAt (fun z => colored b z n k) A := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero => exact bracket_continuous ha (cable b k)
  | one => exact bracket_continuous ha (cable b (k+1))
  | more n ih ih' =>
    simp only [colored]
    exact (ih' (k+1)).sub (ih k)
theorem brace_continuous (ha : A ≠ 0) (N : ℕ) : ContinuousAt (brace N) A :=
  (continuousAt_id.fun_pow _).sub ((continuousAt_id.fun_pow _).fun_inv₀ (pow_ne_zero _ ha))
theorem x_continuous (ha : A ≠ 0) (N : ℕ) : ContinuousAt (x N) A :=
  (continuousAt_id.fun_pow _).add ((continuousAt_id.fun_pow _).fun_inv₀ (pow_ne_zero _ ha))
theorem J_continuous (ha : A ≠ 0) (N : ℕ) : ContinuousAt (J N) A := by
  unfold ContinuousAt J term
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetProd
  intro j _
  exact ((x_continuous ha N).sub (x_continuous ha (j+1))).tendsto
theorem numerator_continuous (ha : A ≠ 0) (N : ℕ) : ContinuousAt (numerator N) A := by
  unfold ContinuousAt numerator
  apply tendsto_finsetSum
  intro l _
  have hw : ContinuousAt (weight l) A := continuousAt_const.fun_mul (continuousAt_id.fun_pow _)
  exact ((hw.fun_mul (brace_continuous ha (2*l+1))).fun_mul
    ((J_continuous ha (2*l+1)).fun_pow 2)).tendsto
end Hang
end
end

section
-- Hang.Roots
open Filter Topology Finset Real
namespace Hang
noncomputable section
variable {N m j : ℕ}
def q (N : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
def angle (N j : ℕ) : ℝ := π * j / N
def c (N j : ℕ) : ℝ := 2 * cos (2 * angle N j)
def d (N j : ℕ) : ℝ := ‖1 - q N ^ j‖
def S (N j : ℕ) := ∏ s ∈ range j, d N (s+1)
def T (N : ℕ) := ∑ j ∈ range N, S N j ^ 2
theorem primitive (hN : 0 < N) : IsPrimitiveRoot (q N) N :=
  Complex.isPrimitiveRoot_exp _ hN.ne'
@[simp] theorem q_ne (N : ℕ) : q N ≠ 0 := Complex.exp_ne_zero _
@[simp] theorem root_ne (N : ℕ) : root N ≠ 0 := Complex.exp_ne_zero _
@[simp] theorem norm_q (N : ℕ) : ‖q N‖ = 1 := by
  unfold q
  rw [show 2 * (π : ℂ) * Complex.I / N = ((2 * π / N : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]
@[simp] theorem norm_root (N : ℕ) : ‖root N‖ = 1 := by
  unfold root
  rw [show -(π : ℂ) * Complex.I / (2*N) = ((-π / (2*N) : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]
theorem root_sqN (hN : 0 < N) : root N ^ (2*N) = -1 := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold root
  rw [← Complex.exp_nat_mul, show ((2*N : ℕ) : ℂ) * (-(π : ℂ) * Complex.I / (2*N)) =
    -((π : ℂ) * Complex.I) by push_cast; field_simp, Complex.exp_neg, Complex.exp_pi_mul_I]
  simp
theorem root_four (N : ℕ) : root N ^ 4 = (q N)⁻¹ := by
  unfold root q
  rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
  congr 1
  push_cast
  ring
theorem x_eq (N m : ℕ) : x m (root N) = q N ^ m + (q N ^ m)⁻¹ := by
  rw [x, pow_mul, root_four, inv_pow, inv_inv, add_comm]
theorem q_pow (N m : ℕ) :
    q N ^ m = Complex.exp (((2 * angle N m : ℝ) : ℂ) * Complex.I) := by
  rw [q, ← Complex.exp_nat_mul, angle]
  congr 1
  push_cast
  ring
theorem x_real (N m : ℕ) : x m (root N) = c N m := by
  rw [x_eq, q_pow, ← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, c]
  push_cast
  ring
theorem d_sq (N j : ℕ) : d N j ^ 2 = 2 - c N j := by
  have hu : q N ^ j * (starRingEnd ℂ) (q N ^ j) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, norm_q]
    simp
  have hv := (eq_inv_of_mul_eq_one_right hu)
  apply Complex.ofReal_injective
  rw [d, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub, map_one, hv,
    Complex.ofReal_sub, ← x_real, x_eq, Complex.ofReal_ofNat]
  linear_combination mul_inv_cancel₀ (pow_ne_zero j (q_ne N))
theorem angle_nonneg (N j : ℕ) : 0 ≤ angle N j := by unfold angle; positivity
theorem angle_le (hN : 0 < N) (hj : j ≤ N) : angle N j ≤ π := by
  rw [angle, div_le_iff₀ (by positivity : (0:ℝ) < N)]
  gcongr
theorem d_sin (hN : 0 < N) (hj : j ≤ N) : d N j = 2 * sin (angle N j) := by
  have h := d_sq N j
  unfold c at h
  have s := sin_nonneg_of_nonneg_of_le_pi (angle_nonneg N j) (angle_le hN hj)
  have e : d N j ^ 2 = (2 * sin (angle N j))^2 := by
    nlinarith [sin_sq_eq_half_sub (angle N j)]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp e
theorem d_nonneg (N j : ℕ) : 0 ≤ d N j := norm_nonneg _
theorem d_le (N j : ℕ) : d N j ≤ 2 := by
  unfold d
  refine (norm_sub_le _ _).trans ?_
  simp [norm_pow]; norm_num
theorem d_mod (hN : 0 < N) (j : ℕ) : d N (j%N) = d N j := by
  have hp : q N ^ (j % N) = q N ^ j := by
    conv_lhs => arg 2; rw [(primitive hN).eq_orderOf]
    exact pow_mod_orderOf _ _
  unfold d
  rw [hp]
theorem d_reflect (hN : 0 < N) (hj : j ≤ N) : d N (N-j) = d N j := by
  rw [d_sin hN (by omega), d_sin hN hj]
  have h : angle N (N-j) = π - angle N j := by
    unfold angle
    rw [Nat.cast_sub hj]
    field_simp
  rw [h, Real.sin_pi_sub]
theorem angle_half (hN : 0 < N) (hj : 2*j ≤ N) : angle N j ≤ π/2 := by
  rw [angle, div_le_iff₀ (by positivity : (0:ℝ) < N)]
  have h : 2*(j:ℝ) ≤ N := by exact_mod_cast hj
  nlinarith [pi_pos]
theorem d_lb_half (hN : 0 < N) (h : 0 < j) (hj : 2*j ≤ N) :
    1 / (N:ℝ) ≤ d N j := by
  rw [d_sin hN (by omega)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_sin (angle_nonneg N j)
    (angle_half hN hj)) (by norm_num : (0 : ℝ) ≤ 2))
  unfold angle
  field_simp
  have : (1:ℝ) ≤ j := by exact_mod_cast h
  linarith
theorem d_lb (hN : 0 < N) (h : 0 < j) (hj : j < N) :
    1 / (N:ℝ) ≤ d N j := by
  by_cases h' : 2*j ≤ N
  · exact d_lb_half hN h h'
  rw [← d_reflect hN hj.le]
  apply d_lb_half hN <;> omega
theorem d_one (hN : 0 < N) : d N 1 ≤ 8/(N:ℝ) := by
  rw [d_sin hN hN]
  refine (mul_le_mul_of_nonneg_left (Real.sin_le (angle_nonneg N 1))
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [angle, Nat.cast_one, mul_one, ← mul_div_assoc]
  gcongr
  linarith [Real.pi_lt_four]
theorem S_nonneg (N j : ℕ) : 0 ≤ S N j :=
  prod_nonneg fun _ _ => d_nonneg _ _
@[simp] theorem S_zero (N : ℕ) : S N 0 = 1 := by simp [S]
theorem S_succ (N j : ℕ) : S N (j+1) = S N j * d N (j+1) := prod_range_succ _ _
theorem S_full (hN : 0 < N) : S N (N-1) = N := by
  cases N with
  | zero => omega
  | succ n =>
    have h := congrArg norm (primitive hN).prod_one_sub_pow_eq_order
    rw [norm_prod, ← Nat.cast_succ, Complex.norm_natCast] at h
    exact h
theorem S_reflect (hN : 0 < N) (hj : j < N) :
    S N j * S N (N-1-j) = N := by
  induction j with
  | zero => simpa using S_full hN
  | succ j ih =>
    rw [S_succ, ← ih (by omega)]
    have he := S_succ N (N-1-(j+1))
    rw [show N-1-(j+1)+1 = N-1-j by omega] at he
    rw [he, show d N (N-1-j) = d N (j+1) by
      rw [← d_reflect hN hj.le, show N-(j+1) = N-1-j by omega]]
    ring
theorem S_le_T (hj : j < N) : S N j ^ 2 ≤ T N :=
  single_le_sum (f := fun i => S N i ^ 2) (fun _ _ => sq_nonneg _) (mem_range.mpr hj)
theorem one_le_T (hN : 0 < N) : 1 ≤ T N := by simpa using S_le_T hN
theorem T_pos (hN : 0 < N) : 0 < T N := lt_of_lt_of_le zero_lt_one (one_le_T hN)
theorem S_mul_le_T {i : ℕ} (hi : i < N) (hj : j < N) : S N i * S N j ≤ T N := by
  nlinarith [S_le_T hi, S_le_T hj, sq_nonneg (S N i - S N j)]
theorem x_sub_norm (h : j ≤ m) (N : ℕ) :
    ‖x m (root N) - x j (root N)‖ = d N (m+j) * d N (m-j) := by
  have hq := q_ne N
  have hid : x m (root N) - x j (root N) =
      (1 - q N ^ (m+j)) * (1 - q N ^ (m-j)) / (q N ^ m) := by
    rw [x_eq, x_eq, pow_sub₀ _ hq h, pow_add]
    field_simp
    ring
  rw [hid, norm_div, norm_mul, norm_pow, norm_q, one_pow, div_one]
  rfl
end
end Hang
end

section
-- Hang.Envelope
open Filter Topology Finset Real
namespace Hang
noncomputable section
variable {N m j : ℕ}
def reg (N j : ℕ) := if j%N = 0 then 1/(N:ℝ) else d N j
def U (N j : ℕ) := S N (j%N)
def envelope (N m j : ℕ) :=
  ∏ i ∈ range j, reg N (m+(i+1)) * reg N (m-(i+1))
theorem reg_lb (hN : 0 < N) (j : ℕ) : 1/(N:ℝ) ≤ reg N j := by
  rw [reg]
  split
  · exact le_rfl
  · rw [← d_mod hN]
    exact d_lb hN (by omega) (Nat.mod_lt _ hN)
theorem reg_pos (hN : 0 < N) (j : ℕ) : 0 < reg N j :=
  lt_of_lt_of_le (by positivity) (reg_lb hN j)
theorem d_le_reg (hN : 0 < N) (j : ℕ) : d N j ≤ reg N j := by
  rw [reg]
  split
  next h => rw [← d_mod hN, h]; simp [d]
  next => exact le_rfl
theorem U_succ (hN : 0 < N) (j : ℕ) : U N (j+1) = U N j * reg N (j+1) := by
  have hj := Nat.mod_lt j hN
  have hm : (j+1)%N = (j%N+1)%N := by simp
  rw [U, U, reg, ← d_mod hN (j+1), hm]
  by_cases h : j%N+1 < N
  · rw [Nat.mod_eq_of_lt h, if_neg (Nat.succ_ne_zero _), S_succ]
  · have he : j%N+1 = N := by omega
    rw [he, Nat.mod_self, if_pos rfl, S_zero, show j%N = N-1 by omega, S_full hN]
    field_simp
theorem envelope_interval (hN : 0 < N) (hj : j < m) :
    envelope N m j * reg N m * U N (m-1-j) = U N (m+j) := by
  induction j with
  | zero =>
    simpa [envelope, mul_comm, Nat.sub_add_cancel (show 1 ≤ m from hj)] using
      (U_succ hN (m-1)).symm
  | succ j ih =>
    have e₁ := U_succ hN (m-1-(j+1))
    rw [show m-1-(j+1)+1 = m-1-j by omega] at e₁
    rw [← Nat.add_assoc m j 1, U_succ hN, ← ih (by omega), e₁, envelope, prod_range_succ, envelope,
      show m-(j+1) = m-1-j by omega, Nat.add_assoc]
    ring
theorem envelope_nonneg (hN : 0 < N) (m j : ℕ) : 0 ≤ envelope N m j :=
  prod_nonneg fun _ _ => mul_nonneg (reg_pos hN _).le (reg_pos hN _).le
set_option maxHeartbeats 1000000 in
theorem envelope_le (hN : 0 < N) (hj : j < m) : envelope N m j ≤ T N := by
  let b := (m-1-j)%N
  have hb : b < N := Nat.mod_lt _ hN
  have he := congrArg (· * S N (N-1-b)) (envelope_interval hN hj)
  change envelope _ _ _ * _ * S N b * _ = _ at he
  rw [mul_assoc, S_reflect hN hb] at he
  calc
    _ = envelope N m j * (1/(N:ℝ)) * N := by field_simp
    _ ≤ envelope N m j * reg N m * N := by
      gcongr
      · exact envelope_nonneg hN _ _
      · exact reg_lb hN _
    _ ≤ T N := by
      rw [he]
      exact S_mul_le_T (Nat.mod_lt _ hN) (by omega)
theorem factor_le (hN : 0 < N) (hj : j ≤ m) :
    ‖x m (root N) - x j (root N)‖ ≤ reg N (m+j) * reg N (m-j) := by
  rw [x_sub_norm hj]
  exact mul_le_mul (d_le_reg hN _) (d_le_reg hN _) (d_nonneg _ _) (reg_pos hN _).le
theorem term_le (hN : 0 < N) (hj : j < m) :
    ‖term m j (root N)‖ ≤ envelope N m j := by
  rw [term, norm_prod]
  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) ?_
  intro i hi
  exact factor_le hN (by have := mem_range.mp hi; omega)
theorem term_le_T (hN : 0 < N) (hj : j < m) : ‖term m j (root N)‖ ≤ T N :=
  (term_le hN hj).trans (envelope_le hN hj)
theorem term_eq_zero (hm : 0 < m) (A : ℂ) : term m m A = 0 := by
  refine prod_eq_zero (mem_range.mpr (show m-1 < m by omega)) ?_
  rw [Nat.sub_add_cancel hm, sub_self]
theorem term_succ (m j : ℕ) (A : ℂ) :
    term m (j+1) A = term m j A * (x m A - x (j+1) A) := prod_range_succ _ _
theorem J_central (hN : 0 < N) : J N (root N) = (T N : ℂ) := by
  have hx : x N (root N) = 2 := by
    rw [x_eq, (primitive hN).pow_eq_one, inv_one]; norm_num
  rw [J, T, Complex.ofReal_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [S, ← prod_pow, Complex.ofReal_prod]
  apply prod_congr rfl
  intro i _
  rw [hx, d_sq, Complex.ofReal_sub, ← x_real, Complex.ofReal_ofNat]
end
end Hang
end

section
-- Hang.Comparison
open Filter Topology Finset Real
namespace Hang
noncomputable section
variable {N m j : ℕ}
set_option maxHeartbeats 1000000 in
theorem c_half (hN : 64 ≤ N) : c N (N/2) ≤ -(7/4 : ℝ) := by
  have hn : 0 < N := by omega
  have h₁ : (N:ℝ) - 1 ≤ 2*((N/2:ℕ):ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast show N ≤ 2*(N/2)+1 by omega
  have h₂ : π - 2 * angle N (N/2) ≤ 1/8 := by
    unfold angle
    field_simp
    have : (64:ℝ) ≤ N := by exact_mod_cast hN
    nlinarith [Real.pi_lt_four, pi_pos]
  have h₃ := angle_half hn (show 2*(N/2) ≤ N by omega)
  have h₄ := abs_cos_sub_cos_le (2*angle N (N/2)) π
  rw [cos_pi, abs_of_nonpos (show 2*angle N (N/2) - π ≤ 0 by linarith)] at h₄
  unfold c
  linarith [(le_abs_self _).trans h₄]
theorem d_middle (hN : 0 < N) (h₁ : N ≤ 2*j) (h₂ : 8*j ≤ 5*N) :
    2 ≤ d N j ^ 2 := by
  have he := d_reflect hN (show j ≤ N by omega)
  rw [← he, d_sin hN (by omega)]
  have ha := angle_half hN (show 2*(N-j) ≤ N by omega)
  have h := Real.mul_le_sin (angle_nonneg N (N-j)) ha
  have hl : 3/4 ≤ 2/π * angle N (N-j) := by
    rw [angle]
    field_simp
    exact_mod_cast show 3*N ≤ 4*2*(N-j) by omega
  nlinarith
set_option maxHeartbeats 1000000 in
theorem S_mid (hN : 0 < N) : 1 ≤ S N (N/2)^2 := by
  have h := S_reflect hN (show N/2 < N by omega)
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  by_cases he : N-1-N/2 = N/2
  · rw [he, ← sq] at h
    exact hn.trans h.ge
  · have h' : N-1-N/2+1 = N/2 := by omega
    have e := S_succ N (N-1-N/2)
    rw [h'] at e
    have hd : 1 ≤ d N (N/2) := by
      nlinarith [d_middle hN (show N ≤ 2*(N/2) by omega) (by omega), d_nonneg N (N/2)]
    have he' : S N (N-1-N/2) ≤ S N (N/2) := e.symm ▸
      le_mul_of_one_le_right (S_nonneg _ _) hd
    nlinarith [mul_le_mul_of_nonneg_left he' (S_nonneg N (N/2))]
theorem S_grow (hN : 0 < N) (hj : 8*j ≤ N) :
    (2:ℝ)^j ≤ S N (N/2+j)^2 := by
  induction j with
  | zero => simpa using S_mid hN
  | succ j ih =>
    rw [pow_succ, ← Nat.add_assoc, S_succ, mul_pow]
    exact mul_le_mul (ih (by omega)) (d_middle hN (by omega) (by omega))
      (by norm_num) (sq_nonneg _)
theorem T_lower {k : ℕ} (hN : 0 < N) (hk : 100*k ≤ N) : (8:ℝ)^k ≤ T N := by
  rw [show (8:ℝ) = 2^3 by norm_num, ← pow_mul]
  exact (S_grow hN (by omega)).trans (S_le_T (by omega))
theorem d_first (hN : 0 < N) (hj : 2*j ≤ N) : d (N+1) j ≤ d N j := by
  rw [d_sin (by omega) (by omega), d_sin hN (by omega)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sin_le_sin_of_le_of_le_pi_div_two
    ((neg_nonpos.mpr (by positivity)).trans (angle_nonneg _ _)) (angle_half hN hj)
  unfold angle
  gcongr
  omega
theorem d_last (hN : 0 < N) (hj : N ≤ 2*j) (hj' : j ≤ N) : d (N+1) (j+1) ≤ d N j := by
  rw [← d_reflect (N := N+1) (by omega) (by omega), ← d_reflect hN hj', Nat.add_sub_add_right]
  exact d_first hN (by omega)
theorem S_first (hN : 0 < N) (hj : 2*j ≤ N) : S (N+1) j ≤ S N j := by
  apply Finset.prod_le_prod (fun _ _ => d_nonneg _ _)
  intro i hi
  exact d_first hN (by have := mem_range.mp hi; omega)
theorem S_last (hN : 0 < N) (hj : N/2 ≤ j) (hj' : j < N) :
    S (N+1) (j+1) ≤ 2 * S N j := by
  induction j, hj using Nat.le_induction with
  | base =>
    rw [S_succ, mul_comm]
    exact mul_le_mul (d_le _ _) (S_first hN (by omega)) (S_nonneg _ _) (by norm_num)
  | succ i hi ih =>
    rw [S_succ, S_succ N, ← mul_assoc]
    exact mul_le_mul (ih (by omega)) (d_last hN (by omega) (by omega))
      (d_nonneg _ _) (mul_nonneg (by norm_num) (S_nonneg _ _))
set_option maxHeartbeats 1000000 in
theorem T_next (hN : 0 < N) : T (N+1) ≤ (N+1:ℝ) * (4 * T N) := by
  conv_rhs => rw [← Nat.cast_add_one, ← card_range (N+1), ← nsmul_eq_mul]
  rw [T]
  apply sum_le_card_nsmul
  intro j hj
  have hh := mem_range.mp hj
  by_cases he : 2*j ≤ N
  · have hle := S_first hN he
    nlinarith [S_nonneg (N+1) j, S_le_T (show j < N by omega), T_pos hN]
  cases j with
  | zero => omega
  | succ j =>
    have hle := S_last hN (show N/2 ≤ j by omega) (by omega)
    nlinarith [S_nonneg (N+1) (j+1), S_le_T (show j < N by omega)]
end
end Hang
end

section
-- Hang.Frequency
open Filter Topology Finset Real
namespace Hang
noncomputable section
variable {N m j : ℕ}
def H (N m : ℕ) (z : ℂ) := ∑ l ∈ range m, term m l (root N) * z^l
theorem H_one (N m : ℕ) : H N m 1 = J m (root N) := by simp [H, J]
set_option maxHeartbeats 1000000 in
theorem H_eq (N : ℕ) (hm : 0 < m) (z : ℂ) :
    (1 - z * x m (root N)) * H N m z =
    1 - z * q N * H N m (z * q N) - z * (q N)⁻¹ * H N m (z * (q N)⁻¹) := by
  have hs : H N m z =
      (∑ l ∈ range m, term m (l+1) (root N) * z^(l+1)) + 1 := by
    have e := sum_range_succ' (fun l => term m l (root N) * z^l) m
    rw [sum_range_succ, term_eq_zero hm, zero_mul, add_zero] at e
    simpa [H, show term m 0 (root N) = 1 by simp [term]] using e
  have hv : H N m z = z * x m (root N) * H N m z -
      z * q N * H N m (z * q N) - z * (q N)⁻¹ * H N m (z * (q N)⁻¹) + 1 := by
    conv_lhs => rw [hs]
    simp only [H, mul_sum, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [term_succ, x_eq N (i+1), pow_succ, pow_succ, mul_pow, mul_pow, inv_pow,
      mul_inv_rev]
    ring
  linear_combination hv
theorem H_bound (hN : 0 < N) {z : ℂ} (hz : ‖z‖ = 1) (m : ℕ) :
    ‖H N m z‖ ≤ m * T N := by
  rw [H]
  refine (norm_sum_le _ _).trans ?_
  suffices (∑ l ∈ range m, ‖term m l (root N) * z^l‖) ≤ #(range m) • T N by
    simpa only [card_range, nsmul_eq_mul] using this
  apply sum_le_card_nsmul
  intro l hl
  rw [norm_mul, norm_pow, hz, one_pow, mul_one]
  exact term_le_T hN (mem_range.mp hl)
theorem c_norm (N m : ℕ) : ‖x m (root N)‖ ≤ 2 := by
  rw [x_eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_inv, norm_pow, norm_q, one_pow, inv_one]
  norm_num
theorem coercive (hc : c N m ≤ -(3/2:ℝ)) {z : ℂ} (hz : ‖1-z‖ ≤ 1/10) :
    9/4 ≤ ‖1 - z * x m (root N)‖ := by
  have h₀ : ‖1 - x m (root N)‖ = 1 - c N m := by
    rw [x_real, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_of_nonneg (by linarith)]
  have h₁ : ‖(1-z) * x m (root N)‖ ≤ 1/10 * 2 := by
    rw [norm_mul]
    exact mul_le_mul hz (c_norm N m) (norm_nonneg _) (by norm_num)
  have h₂ := norm_sub_le (1-z*x m (root N)) ((1-z)*x m (root N))
  rw [show 1-z*x m (root N) - (1-z)*x m (root N) = 1-x m (root N) by ring, h₀] at h₂
  linarith
theorem shift_bound (N : ℕ) {z u : ℂ} (hz : ‖z‖ = 1)
    (hu : ‖1-u‖ ≤ 8/(N:ℝ)) {k : ℕ}
    (hk : ‖1-z‖ + (k+1:ℝ) * (8/N) ≤ 1/10) :
    ‖1-z*u‖ + (k:ℝ) * (8/N) ≤ 1/10 := by
  have h := norm_add_le (1-z) (z * (1-u))
  rw [show 1-z+z*(1-u) = 1-z*u by ring, norm_mul, hz, one_mul] at h
  linarith
set_option maxHeartbeats 1000000 in
theorem H_decay (hN : 0 < N) (hm : 0 < m) (hc : c N m ≤ -(3/2:ℝ))
    (k : ℕ) {z : ℂ} (hz : ‖z‖ = 1) (hk : ‖1-z‖ + (k:ℝ) * (8/N) ≤ 1/10) :
    ‖H N m z‖ ≤ 4 + (15/16:ℝ)^k * (m * T N) := by
  induction k generalizing z with
  | zero => rw [pow_zero, one_mul]; linarith [H_bound hN hz m]
  | succ k ih =>
    rw [Nat.cast_succ] at hk
    have hq : ‖1-q N‖ ≤ 8/(N:ℝ) := by simpa [d] using d_one hN
    have hi : ‖1-(q N)⁻¹‖ ≤ 8/(N:ℝ) := by
      rw [show 1-(q N)⁻¹ = -(1-q N) / q N by field_simp; ring, norm_div, norm_neg, norm_q,
        div_one]
      exact hq
    have hp := ih (z := z*q N) (by rw [norm_mul, hz, norm_q, one_mul]) (shift_bound N hz hq hk)
    have hn := ih (z := z*(q N)⁻¹) (by rw [norm_mul, norm_inv, hz, norm_q, one_mul, inv_one])
      (shift_bound N hz hi hk)
    have ha := coercive hc (z := z) (by
      have : 0 ≤ (k+1:ℝ) * (8/N) := by positivity
      linarith)
    have hb : 9/4 * ‖H N m z‖ ≤
        1 + ‖H N m (z*q N)‖ + ‖H N m (z*(q N)⁻¹)‖ := by
      refine (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans ?_
      rw [← norm_mul, H_eq N hm]
      refine (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl |>.trans ?_)
      simp only [norm_mul, norm_inv, hz, norm_q, norm_one, one_mul, inv_one, le_refl]
    have ht := T_pos hN
    have hpos : 0 ≤ (15/16:ℝ)^k * (m * T N) := by positivity
    rw [pow_succ]
    linarith
end
end Hang
end

section
-- Hang.Values
open Filter Topology Finset Real
namespace Hang
noncomputable section
variable {N m j : ℕ}
theorem J_congr_le {r : ℕ} {A : ℂ} (hr : 0 < r) (hm : r ≤ m)
    (h : x m A = x r A) : J m A = J r A := by
  simp only [J, term, h]
  symm
  refine sum_subset (range_mono hm) ?_
  intro i hi hn
  have := mem_range.not.mp hn
  refine prod_eq_zero (mem_range.mpr (show r-1 < i by omega)) ?_
  rw [Nat.sub_add_cancel hr, sub_self]
theorem J_congr {r : ℕ} {A : ℂ} (hr : 0 < r) (hm : 0 < m) (h : x m A = x r A) :
    J m A = J r A := by
  rcases le_total r m with h'|h'
  · exact J_congr_le hr h' h
  · exact (J_congr_le hm h' h.symm).symm
theorem J_reflect {b : ℕ} (hb : q N ^ b = 1) (hm : 0 < m) (h : m < b) :
    J (b-m) (root N) = J m (root N) := by
  apply J_congr hm (by omega)
  rw [x_eq, x_eq, pow_sub₀ _ (q_ne N) h.le, hb, one_mul, inv_inv, add_comm]
theorem c_anti (hN : 0 < N) (hj : j ≤ m) (hm : 2*m ≤ N) : c N m ≤ c N j := by
  unfold c
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply cos_le_cos_of_nonneg_of_le_pi
  · exact mul_nonneg (by norm_num) (angle_nonneg _ _)
  · linarith [angle_half hN hm]
  · unfold angle
    gcongr
theorem x_norm_ordered (hN : 0 < N) (hj : j ≤ m) (hm : 2*m ≤ N) :
    ‖x m (root N) - x j (root N)‖ = c N j - c N m := by
  rw [norm_sub_rev, x_real, x_real, ← Complex.ofReal_sub,
    Complex.norm_of_nonneg (sub_nonneg.mpr (c_anti hN hj hm))]
theorem factor_gap (hN : 64 ≤ N) (hj : j ≤ m) (hm : 2*m ≤ N)
    (hc : -(3/2:ℝ) ≤ c N m) :
    ‖x m (root N) - x j (root N)‖ ≤
      15/16 * ‖x (N/2) (root N) - x j (root N)‖ := by
  rw [x_norm_ordered (by omega) hj hm, x_norm_ordered (by omega) (by omega) (by omega)]
  have h₁ := c_half hN
  have h₂ : c N j ≤ 2 := by linarith [d_sq N j, sq_nonneg (d N j)]
  linarith
theorem term_gap (hN : 64 ≤ N) (hj : j < m) (hm : 2*m ≤ N)
    (hc : -(3/2:ℝ) ≤ c N m) :
    ‖term m j (root N)‖ ≤ (15/16:ℝ)^j * T N := by
  have ht := term_le_T (N := N) (by omega) (show j < N/2 by omega)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (15/16:ℝ)^j))
  rw [term, term, norm_prod, norm_prod]
  rw [show (15/16:ℝ)^j = ∏ _i ∈ range j, (15/16:ℝ) by simp only [prod_const, card_range], ← prod_mul_distrib]
  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) ?_
  intro i hi
  exact factor_gap hN (by have := mem_range.mp hi; omega) hm hc
theorem term_crude (N m j : ℕ) : ‖term m j (root N)‖ ≤ (4:ℝ)^j := by
  rw [term, norm_prod, show (4:ℝ)^j = ∏ _i ∈ range j, (4:ℝ) by simp]
  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) ?_
  intro i _
  exact (norm_sub_le _ _).trans (by linarith [c_norm N m, c_norm N (i+1)])
theorem short_le {k : ℕ} (hN : 0 < N) (hk : 100*k ≤ N) :
    (4:ℝ)^k ≤ (15/16:ℝ)^k * T N := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (T_lower hN hk)
    (by positivity : 0 ≤ (15/16:ℝ)^k))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
set_option maxHeartbeats 1000000 in
theorem J_half {k : ℕ} (hN : 64 ≤ N) (hk : 100*k ≤ N) (hm : 0 < m) (hm' : 2*m ≤ N) :
    ‖J m (root N)‖ ≤ (N+4:ℝ) * ((15/16:ℝ)^k * T N) := by
  have hn : 0 < N := by omega
  have ht := T_pos hn
  have hmR : (m:ℝ) ≤ N := by exact_mod_cast (show m ≤ N by omega)
  have hs := short_le hn hk
  rcases le_total (c N m) (-(3/2:ℝ)) with hc|hc
  · have hk' : ‖(1:ℂ)-1‖ + (k:ℝ) * (8/N) ≤ 1/10 := by
      rw [sub_self, norm_zero, zero_add]
      field_simp
      exact_mod_cast (show k*8*10 ≤ N by omega)
    rw [← H_one]
    refine (H_decay hn hm hc k (norm_one) hk').trans ?_
    have h₁ := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := k)).trans hs
    have h₂ := mul_le_mul_of_nonneg_right hmR (by positivity : 0 ≤ (15/16:ℝ)^k * T N)
    linarith
  rw [J]
  refine (norm_sum_le _ _).trans ?_
  have h : (∑ l ∈ range m, ‖term m l (root N)‖) ≤
      #(range m) • ((15/16:ℝ)^k * T N) := by
    apply sum_le_card_nsmul
    intro l hl
    rcases le_total l k with hlk|hlk
    · exact (term_crude _ _ _).trans ((pow_le_pow_right₀ (by norm_num) hlk).trans hs)
    exact (term_gap hN (mem_range.mp hl) hm' hc).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hlk) ht.le)
  rw [card_range, nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
theorem J_small {k : ℕ} (hN : 64 ≤ N) (hk : 100*k ≤ N) (hm : 0 < m) (hm' : m < N) :
    ‖J m (root N)‖ ≤ (N+4:ℝ) * ((15/16:ℝ)^k * T N) := by
  by_cases hh : 2*m ≤ N
  · exact J_half hN hk hm hh
  rw [← J_reflect (primitive (by omega : 0 < N)).pow_eq_one hm hm']
  exact J_half hN hk (by omega) (by omega)
theorem J_gap {k : ℕ} (hN : 64 ≤ N) (hk : 100*k ≤ N) (hm : 0 < m) (hm' : m < 2*N)
    (hne : m ≠ N) : ‖J m (root N)‖ ≤ (N+4:ℝ) * ((15/16:ℝ)^k * T N) := by
  by_cases hh : m < N
  · exact J_small hN hk hm hh
  have hb : q N ^ (2*N) = 1 := by
    rw [Nat.mul_comm, pow_mul, (primitive (by omega : 0 < N)).pow_eq_one, one_pow]
  rw [← J_reflect hb hm hm']
  exact J_small hN hk (by omega) (by omega)
end
end Hang
end

section
-- Hang.Derivative
open Filter Topology Finset Real
namespace Hang
noncomputable section
variable {N m j : ℕ}
theorem x_deriv (m N : ℕ) : HasDerivAt (x m)
    (((4*m:ℕ):ℂ) * root N^(4*m-1) +
      -(((4*m:ℕ):ℂ) * root N^(4*m-1)) / (root N^(4*m))^2) (root N) :=
  (hasDerivAt_pow _ _).add ((hasDerivAt_pow _ _).inv (pow_ne_zero _ (root_ne N)))
theorem brace_deriv (m N : ℕ) : HasDerivAt (brace m)
    (((2*m:ℕ):ℂ) * root N^(2*m-1) -
      -(((2*m:ℕ):ℂ) * root N^(2*m-1)) / (root N^(2*m))^2) (root N) :=
  (hasDerivAt_pow _ _).sub ((hasDerivAt_pow _ _).inv (pow_ne_zero _ (root_ne N)))
theorem x_deriv_le (m N : ℕ) : ‖deriv (x m) (root N)‖ ≤ 8*(m:ℝ) := by
  rw [(x_deriv m N).deriv]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, norm_pow, norm_div, norm_neg, norm_root, one_pow, mul_one, div_one,
    Complex.norm_natCast, Nat.cast_mul, Nat.cast_ofNat, Complex.norm_ofNat]
  linarith
theorem brace_deriv_norm (hN : 0 < N) : ‖deriv (brace N) (root N)‖ = 4*(N:ℝ) := by
  rw [(brace_deriv N N).deriv, root_sqN hN, neg_sq, one_pow, div_one, sub_neg_eq_add,
    ← two_mul, norm_mul, norm_mul, norm_pow, norm_root, one_pow, Complex.norm_ofNat,
    Complex.norm_natCast, Nat.cast_mul, Nat.cast_ofNat]
  ring
theorem brace_deriv_le (m N : ℕ) : ‖deriv (brace m) (root N)‖ ≤ 4*(m:ℝ) := by
  rw [(brace_deriv m N).deriv]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_mul, norm_pow, norm_div, norm_neg, norm_root, one_pow, mul_one, div_one,
    Complex.norm_natCast, Nat.cast_mul, Nat.cast_ofNat, Complex.norm_ofNat]
  linarith
theorem term_diff (m j N : ℕ) : DifferentiableAt ℂ (term m j) (root N) := by
  induction j with
  | zero =>
    simp only [show term m 0 = fun _ => (1:ℂ) from funext (by simp [term])]
    exact differentiableAt_const _
  | succ j ih =>
    rw [show term m (j+1) = term m j * (x m - x (j+1)) from funext (term_succ _ _)]
    exact ih.mul ((x_deriv m N).sub (x_deriv (j+1) N)).differentiableAt
set_option maxHeartbeats 1000000 in
theorem factor_deriv_le (hN : 0 < N) (hj : j ≤ m) :
    ‖deriv (x m - x j) (root N)‖ ≤
      (16 * m * (N:ℝ)^2) * (reg N (m+j) * reg N (m-j)) := by
  have hr : 1 ≤ (N:ℝ)^2 * (reg N (m+j) * reg N (m-j)) := by
    calc
      1 = (N:ℝ)^2 * (1/N * (1/N)) := by field_simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact mul_le_mul (reg_lb hN _) (reg_lb hN _) (by positivity) (reg_pos hN _).le
  rw [deriv_sub (x_deriv m N).differentiableAt (x_deriv j N).differentiableAt,
    mul_assoc (16*(m:ℝ))]
  refine (norm_sub_le _ _).trans ?_
  have hh : (j:ℝ) ≤ m := by exact_mod_cast hj
  linarith [x_deriv_le m N, x_deriv_le j N,
    le_mul_of_one_le_right (by positivity : 0 ≤ 16*(m:ℝ)) hr]
set_option maxHeartbeats 1000000 in
theorem term_deriv_le (hN : 0 < N) (hj : j < m) :
    ‖deriv (term m j) (root N)‖ ≤ (j:ℝ) * (16 * m * (N:ℝ)^2) * envelope N m j := by
  induction j with
  | zero =>
    rw [show term m 0 = fun _ => (1:ℂ) from funext (by simp [term])]
    simp
  | succ j ih =>
    have hj' : j < m := by omega
    have hd := ((x_deriv m N).sub (x_deriv (j+1) N)).differentiableAt
    rw [show term m (j+1) = term m j * (x m - x (j+1)) from funext (term_succ _ _),
      deriv_mul (term_diff m j N) hd, Pi.sub_apply]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    refine (add_le_add
      (mul_le_mul (ih hj') (factor_le hN (show j+1 ≤ m from hj')) (norm_nonneg _)
        (mul_nonneg (by positivity) (envelope_nonneg hN _ _)))
      (mul_le_mul (term_le hN hj') (factor_deriv_le hN (show j+1 ≤ m from hj')) (norm_nonneg _)
        (envelope_nonneg hN _ _))).trans ?_
    rw [envelope, envelope, prod_range_succ, Nat.cast_add_one]
    exact le_of_eq (by ring)
theorem J_deriv (m N : ℕ) : HasDerivAt (J m)
    (∑ j ∈ range m, deriv (term m j) (root N)) (root N) :=
  HasDerivAt.fun_sum fun i _ => (term_diff m i N).hasDerivAt
set_option maxHeartbeats 1000000 in
theorem J_deriv_le (hN : 0 < N) (hm : m < 2*N) :
    ‖deriv (J m) (root N)‖ ≤ 128 * (N:ℝ)^5 * T N := by
  rw [(J_deriv m N).deriv]
  refine (norm_sum_le _ _).trans ?_
  have ht := T_pos hN
  have hm' : (m:ℝ) ≤ 2*N := by exact_mod_cast hm.le
  have h : (∑ j ∈ range m, ‖deriv (term m j) (root N)‖) ≤
      #(range m) • ((2*N:ℝ) * (16 * (2*N) * (N:ℝ)^2) * T N) := by
    apply sum_le_card_nsmul
    intro j hj
    have h' := mem_range.mp hj
    have hj' : (j:ℝ) ≤ 2*N := by exact_mod_cast (show j ≤ 2*N by omega)
    apply (term_deriv_le hN h').trans
    gcongr
    exact envelope_nonneg hN _ _
    exact envelope_le hN h'
  rw [card_range, nsmul_eq_mul] at h
  exact h.trans ((mul_le_mul_of_nonneg_right hm' (by positivity)).trans (le_of_eq (by ring)))
end
end Hang
end

section
-- Hang.Specialize
open Filter Topology Finset Real
namespace Hang
noncomputable section
variable {N m j : ℕ}
variable {l r : ℕ}
theorem weight_reflect (h : l+r+1 = N) : weight r (root N) = weight l (root N) := by
  have hN : 0 < N := by omega
  have he : 2*l*(l+1)+2*N*r = 2*r*(r+1)+2*N*l := by rw [← h]; ring
  have e := congrArg (fun j => root N ^ j) he
  rw [pow_add, pow_add, pow_mul _ (2*N), pow_mul _ (2*N), root_sqN hN] at e
  have hs (k : ℕ) : (-1:ℂ)^k * (-1)^k = 1 := by rw [← mul_pow]; simp
  unfold weight
  calc
    _ = ((root N)^(2*r*(r+1)) * (-1)^l) * ((-1)^r * (-1)^l) := by
      rw [mul_mul_mul_comm, hs]; ring
    _ = _ := by rw [← e, mul_assoc, ← mul_assoc ((-1:ℂ)^r), hs]; ring
theorem brace_reflect (h : l+r+1 = N) :
    brace (2*r+1) (root N) = -brace (2*l+1) (root N) := by
  have e : (root N)^(2*(2*l+1)) * (root N)^(2*(2*r+1)) = 1 := by
    rw [← pow_add, show 2*(2*l+1)+2*(2*r+1) = 2*N*2 by omega, pow_mul, root_sqN (by omega)]
    norm_num
  rw [brace, brace, eq_inv_of_mul_eq_one_right e, inv_inv, neg_sub]
theorem channel_reflect (h : l+r+1 = N) :
    channel r (root N) = -channel l (root N) := by
  have hq : q N ^ (2*N) = 1 := by
    rw [Nat.mul_comm, pow_mul, (primitive (by omega : 0 < N)).pow_eq_one, one_pow]
  have he := J_reflect hq (show 0 < 2*l+1 by omega) (by omega)
  rw [show 2*N-(2*l+1) = 2*r+1 by omega] at he
  rw [channel, channel, weight_reflect h, brace_reflect h, he]
  ring
theorem numerator_zero (N : ℕ) : numerator N (root N) = 0 := by
  have h : numerator N (root N) = -numerator N (root N) := by
    unfold numerator
    conv_lhs => rw [← sum_range_reflect]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    exact channel_reflect (by have := mem_range.mp hi; omega)
  exact (self_eq_neg.mp h)
theorem brace_zero (hN : 0 < N) : brace N (root N) = 0 := by
  rw [brace, root_sqN hN]; simp
theorem weight_norm (l N : ℕ) : ‖weight l (root N)‖ = 1 := by
  simp [weight, norm_pow]
theorem weight_deriv (l N : ℕ) : HasDerivAt (weight l)
    ((-1:ℂ)^l * (((2*l*(l+1):ℕ):ℂ) * (root N)^(2*l*(l+1)-1))) (root N) :=
  (hasDerivAt_pow _ _).const_mul _
theorem channel_deriv (l N : ℕ) :
    HasDerivAt (channel l)
      ((deriv (weight l) (root N) * brace (2*l+1) (root N) +
        weight l (root N) * deriv (brace (2*l+1)) (root N)) * J (2*l+1) (root N)^2 +
        (weight l (root N) * brace (2*l+1) (root N)) *
          (2 * J (2*l+1) (root N) * deriv (J (2*l+1)) (root N))) (root N) := by
  have hw := (weight_deriv l N).differentiableAt.hasDerivAt
  have hb := (brace_deriv (2*l+1) N).differentiableAt.hasDerivAt
  have hj := (J_deriv (2*l+1) N).differentiableAt.hasDerivAt
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using!
    (hw.fun_mul hb).fun_mul (hj.fun_pow 2)
def slopeSum (N : ℕ) := ∑ l ∈ range N, deriv (channel l) (root N)
theorem numerator_deriv (N : ℕ) : HasDerivAt (numerator N) (slopeSum N) (root N) :=
  HasDerivAt.fun_sum fun l _ => (channel_deriv l N).differentiableAt.hasDerivAt
theorem quotient_limit {f g : ℂ → ℂ} {a u v : ℂ}
    (hf : HasDerivAt f u a) (hg : HasDerivAt g v a) (hf₀ : f a = 0) (hg₀ : g a = 0)
    (hv : v ≠ 0) : Tendsto (fun z => f z / g z) (𝓝[≠] a) (𝓝 (u/v)) := by
  apply (hf.tendsto_slope.div hg.tendsto_slope hv).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  change z ≠ a at hz
  rw [Pi.div_apply, slope_def_field, slope_def_field, hf₀, hg₀, sub_zero, sub_zero,
    div_div_div_cancel_right₀ (sub_ne_zero.mpr hz)]
theorem specialize (hN : 0 < N) :
    Tendsto (cableJones N) (𝓝[≠] (root N))
      (𝓝 (root N / (root N)^(N^2) * (slopeSum N / deriv (brace N) (root N)))) := by
  have hb : deriv (brace N) (root N) ≠ 0 := by
    rw [← norm_pos_iff, brace_deriv_norm hN]
    positivity
  have h := quotient_limit (numerator_deriv N)
    (brace_deriv N N).differentiableAt.hasDerivAt (numerator_zero N) (brace_zero hN) hb
  have hi : Tendsto (fun z : ℂ => z) (𝓝[≠] (root N)) (𝓝 (root N)) := nhdsWithin_le_nhds
  exact (hi.div (hi.pow _) (pow_ne_zero _ (root_ne N))).mul h
theorem magnitude_eq (hN : 0 < N) : cableMagnitude N = ‖slopeSum N‖ / (4*(N:ℝ)) := by
  rw [cableMagnitude, (specialize hN).limUnder_eq, norm_mul, norm_div, norm_pow, norm_root,
    one_pow, div_one, one_mul, norm_div, brace_deriv_norm hN]
end
end Hang
end

section
-- Hang.Bridge
noncomputable section
namespace Hang
open Stack Finset
open Filter Topology Volume
variable {A : ℂ} {N : ℕ}
theorem unknot_identity (ha : A ≠ 0) (n : ℕ) :
    colored unknot A n 0 * brace 1 A = (-1:ℂ)^n * brace (n+1) A :=
  extend_generic ha
    ((colored_continuous ha unknot n 0).fun_mul (brace_continuous ha 1))
    (continuousAt_const.fun_mul (brace_continuous ha (n+1))) (fun p => p.generic_unknot n)
theorem figure_identity (ha : A ≠ 0) (n : ℕ) :
    colored figureEight A n 0 = colored unknot A n 0 * J (n+1) A :=
  extend_generic ha (colored_continuous ha figureEight n 0)
    ((colored_continuous ha unknot n 0).fun_mul (J_continuous ha (n+1))) (fun p => p.generic_figure n)
theorem witness_identity (ha : A ≠ 0) (n : ℕ) :
    colored witness A n 0 * brace 1 A =
      ((-1:ℂ)^n * (A/A^((n+1)^2))) * numerator (n+1) A :=
  extend_generic ha
    ((colored_continuous ha witness n 0).fun_mul (brace_continuous ha 1))
    ((continuousAt_const.fun_mul (continuousAt_id.div
      (continuousAt_id.fun_pow ((n+1)^2)) (pow_ne_zero _ ha))).fun_mul
      (numerator_continuous ha (n+1))) (fun p => p.generic_witness n)
theorem regular_unknot (hN : 0 < N) (ha : A ≠ 0) (hb : brace N A ≠ 0) :
    colored unknot A (N-1) 0 ≠ 0 ∧ brace 1 A ≠ 0 := by
  have h := unknot_identity ha (N-1)
  rw [Nat.sub_add_cancel hN] at h
  apply mul_ne_zero_iff.mp
  rw [h]
  exact mul_ne_zero (pow_ne_zero _ (by simp)) hb
theorem quotient_eq (hN : 0 < N) (ha : A ≠ 0) (hb : brace N A ≠ 0) :
    colored witness A (N-1) 0 / colored unknot A (N-1) 0 = cableJones N A := by
  have h := (regular_unknot hN ha hb).2
  rw [← mul_div_mul_right _ _ h,witness_identity ha,unknot_identity ha,Nat.sub_add_cancel hN,
    mul_assoc, mul_div_mul_left _ _ (pow_ne_zero _ (by simp)),cableJones,mul_div_assoc]
theorem punctured_regular (hN : 0 < N) :
    ∀ᶠ A in 𝓝[≠] (root N), A ≠ 0 ∧ brace N A ≠ 0 := by
  have hi : Tendsto (fun z : ℂ => z) (𝓝[≠] (root N)) (𝓝 (root N)) := nhdsWithin_le_nhds
  have hb : deriv (brace N) (root N) ≠ 0 := by
    rw [← norm_pos_iff, brace_deriv_norm hN]
    positivity
  exact (hi.eventually_ne (root_ne _)).and
    ((brace_deriv N N).differentiableAt.hasDerivAt.eventually_ne hb)
theorem witness_limit (hN : 0 < N) :
    Tendsto (fun A => colored witness A (N-1) 0 / colored unknot A (N-1) 0)
      (𝓝[≠] (root N))
      (𝓝 (root N / (root N)^(N^2) * (slopeSum N / deriv (brace N) (root N)))) := by
  apply (specialize hN).congr'
  filter_upwards [punctured_regular hN] with A ha
  exact (quotient_eq hN ha.1 ha.2).symm
theorem witness_magnitude (hN : 0 < N) :
    magnitude witness N = cableMagnitude N := by
  change ‖limUnder (𝓝[≠] (root N))
    (fun A => colored witness A (N-1) 0 / colored unknot A (N-1) 0)‖ = _
  rw [cableMagnitude, (witness_limit hN).limUnder_eq,(specialize hN).limUnder_eq]
theorem figure_limit (hN : 0 < N) :
    Tendsto (fun A => colored figureEight A (N-1) 0 / colored unknot A (N-1) 0)
      (𝓝[≠] (root N)) (𝓝 (J N (root N))) := by
  apply ((J_continuous (root_ne N) N).tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [punctured_regular hN] with A ha
  rw [figure_identity ha.1,Nat.sub_add_cancel hN,mul_div_cancel_left₀ _
    (regular_unknot hN ha.1 ha.2).1]
theorem figure_magnitude (hN : 0 < N) : magnitude figureEight N = ‖J N (root N)‖ := by
  change ‖limUnder (𝓝[≠] (root N))
    (fun A => colored figureEight A (N-1) 0 / colored unknot A (N-1) 0)‖ = _
  rw [(figure_limit hN).limUnder_eq]
end Hang
end
end

section
-- Hang.Channels
open Filter Topology Finset Real
namespace Hang
noncomputable section
variable {N m j : ℕ}
variable {l k : ℕ}
theorem central_norm (h : 2*l+1 = N) :
    ‖deriv (channel l) (root N)‖ = 4*(N:ℝ) * T N ^ 2 := by
  have hN : 0 < N := by omega
  rw [(channel_deriv l N).deriv, h, brace_zero hN, mul_zero, mul_zero, zero_mul,
    zero_add, add_zero, norm_mul, norm_mul, weight_norm, one_mul, brace_deriv_norm hN,
    J_central hN, norm_pow, Complex.norm_of_nonneg (T_pos hN).le]
theorem weight_deriv_le (hl : l < N) :
    ‖deriv (weight l) (root N)‖ ≤ 2 * (N:ℝ)^2 := by
  rw [(weight_deriv l N).deriv, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg,
    norm_one, norm_root, one_pow, one_pow, mul_one, one_mul, Complex.norm_natCast,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, sq, ← mul_assoc]
  gcongr
  exact hl
theorem brace_norm_le (m N : ℕ) : ‖brace m (root N)‖ ≤ 2 := by
  apply (norm_sub_le _ _).trans
  rw [norm_inv, norm_pow, norm_root, one_pow, inv_one]
  norm_num
theorem coeff_deriv_le (hl : l < N) :
    ‖deriv (weight l) (root N) * brace (2*l+1) (root N) +
      weight l (root N) * deriv (brace (2*l+1)) (root N)‖ ≤ 12 * (N:ℝ)^2 := by
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, weight_norm, one_mul]
  refine (add_le_add (mul_le_mul (weight_deriv_le hl) (brace_norm_le _ _) (norm_nonneg _)
    (by positivity)) (brace_deriv_le _ _)).trans ?_
  have h : (l:ℝ)+1 ≤ N := by exact_mod_cast hl
  push_cast
  nlinarith
theorem J_easy (hN : 0 < N) (hm : m < 2*N) : ‖J m (root N)‖ ≤ 2 * (N:ℝ) * T N := by
  rw [← H_one]
  exact (H_bound hN norm_one m).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm.le) (T_pos hN).le)
set_option maxHeartbeats 1000000 in
theorem channel_bound (hN : 64 ≤ N) (hk : 100*k ≤ N) (hl : l < N) (hne : 2*l+1 ≠ N) :
    ‖deriv (channel l) (root N)‖ ≤ 2048 * (N:ℝ)^6 * (15/16:ℝ)^k * T N ^ 2 := by
  have hn : 0 < N := by omega
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have ht := T_pos hn
  have hm : 2*l+1 < 2*N := by omega
  have hj : ‖J (2*l+1) (root N)‖ ≤ 2 * N * ((15/16:ℝ)^k * T N) := by
    refine (J_gap hN hk (by omega) hm hne).trans ?_
    have : (64:ℝ) ≤ N := by exact_mod_cast hN
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rw [(channel_deriv l N).deriv]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_pow, sq, norm_mul, norm_mul, norm_mul, norm_mul, weight_norm,
    Complex.norm_ofNat, one_mul]
  apply (add_le_add
    (mul_le_mul (coeff_deriv_le hl)
      (mul_le_mul hj (J_easy hn hm) (norm_nonneg _) (by positivity)) (by positivity)
      (by positivity))
    (mul_le_mul (brace_norm_le _ _)
      (mul_le_mul (mul_le_mul_of_nonneg_left hj (by norm_num : (0:ℝ) ≤ 2))
        (J_deriv_le hn hm) (norm_nonneg _) (by positivity)) (by positivity)
      (by norm_num))).trans
  have hpow := pow_le_pow_right₀ hn' (show 4 ≤ 6 by omega)
  have h : 48*(N:ℝ)^4 + 1024*N^6 ≤ 2048*N^6 := by linarith [pow_nonneg (by positivity : (0:ℝ) ≤ N) 6]
  linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (15/16:ℝ)^k * T N^2)]
def mainTerm (N l : ℕ) : ℂ :=
  if 2*l+1 = N then deriv (channel l) (root N) else 0
def mainSum (N : ℕ) := ∑ l ∈ range N, mainTerm N l
theorem main_even (j : ℕ) : mainSum (2*j) = 0 := by
  apply sum_eq_zero
  intro l _
  exact if_neg (by omega)
theorem main_odd (j : ℕ) : ‖mainSum (2*j+1)‖ = 4*((2*j+1:ℕ):ℝ) * T (2*j+1)^2 := by
  rw [mainSum, sum_eq_single_of_mem j (mem_range.mpr (by omega)), mainTerm,
    if_pos rfl, central_norm rfl]
  intro i _ hi
  exact if_neg (by omega)
theorem sum_error (hN : 64 ≤ N) (hk : 100*k ≤ N) :
    ‖slopeSum N - mainSum N‖ ≤ N * (2048 * (N:ℝ)^6 * (15/16:ℝ)^k * T N^2) := by
  rw [slopeSum, mainSum, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  simpa only [card_range, nsmul_eq_mul] using
    (sum_le_card_nsmul (range N)
      (fun l => ‖deriv (channel l) (root N) - mainTerm N l‖)
      (2048 * (N:ℝ)^6 * (15/16:ℝ)^k * T N^2) (by
        intro i hi
        rw [mainTerm]
        split
        · rw [sub_self, norm_zero]; positivity
        next h => rw [sub_zero]; exact channel_bound hN hk (mem_range.mp hi) h))
def err (N k : ℕ) : ℝ := 512 * (N:ℝ)^6 * (15/16:ℝ)^k
theorem estimate (hN : 64 ≤ N) (hk : 100*k ≤ N) :
    |cableMagnitude N - ‖mainSum N‖ / (4*(N:ℝ))| ≤ err N k * T N ^ 2 := by
  have hn : 0 < N := by omega
  rw [magnitude_eq hn, ← sub_div, abs_div, abs_of_pos (by positivity : 0 < 4*(N:ℝ)),
    div_le_iff₀ (by positivity : 0 < 4*(N:ℝ)), err]
  exact (abs_norm_sub_norm_le _ _).trans ((sum_error hN hk).trans (le_of_eq (by ring)))
theorem even_bound (hj : 64 ≤ 2*j) (hk : 100*k ≤ 2*j) :
    cableMagnitude (2*j) ≤ err (2*j) k * T (2*j)^2 := by
  have h := estimate hj hk
  rw [main_even, norm_zero, zero_div, sub_zero] at h
  exact (le_abs_self _).trans h
theorem odd_bound (hj : 64 ≤ 2*j+1) (hk : 100*k ≤ 2*j+1) :
    (1 - err (2*j+1) k) * T (2*j+1)^2 ≤ cableMagnitude (2*j+1) := by
  have h := estimate hj hk
  rw [main_odd, mul_div_cancel_left₀ _ (by positivity)] at h
  linarith [(neg_le_abs _).trans h]
end
end Hang
end

section
-- Hang.Separation
open Filter Topology Finset Real
namespace Hang
noncomputable section
variable {N m j : ℕ}
set_option maxHeartbeats 1000000 in
theorem errors_small : ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 1 ≤ N → N ≤ 102*k →
    err N k * (32 * (N:ℝ)^2) ≤ (31/32:ℝ)^k := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one 8
    (by norm_num : (0:ℝ) ≤ 30/31) (by norm_num)).const_mul (16384 * 102^8)
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const zero_lt_one] with k hk N _ hN
  have hn : (N:ℝ) ≤ 102*k := by exact_mod_cast hN
  calc
    _ = 16384 * (N:ℝ)^8 * (15/16:ℝ)^k := by rw [err]; ring
    _ ≤ 16384 * (102*(k:ℝ))^8 * (15/16:ℝ)^k := by gcongr
    _ = (16384 * 102^8 * ((k:ℝ)^8 * (30/31:ℝ)^k)) * (31/32:ℝ)^k := by
      rw [show (15/16:ℝ) = (30/31)*(31/32) by norm_num, mul_pow (30/31:ℝ)]
      ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hk.le
theorem err_nonneg (N k : ℕ) : 0 ≤ err N k := by unfold err; positivity
theorem odd_large : ∀ᶠ k : ℕ in atTop,
    T (100*k+1)^2 / 2 ≤ cableMagnitude (100*k+1) := by
  filter_upwards [errors_small, eventually_ge_atTop 1] with k hk hk'
  have h := (hk (100*k+1) (by omega) (by omega)).trans
    (pow_le_one₀ (by norm_num) (by norm_num))
  have hn : (1:ℝ) ≤ ((100*k+1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 100*k+1 by omega)
  have h' : err (100*k+1) k ≤ 1/2 := by
    have hm : (2:ℝ) ≤ 32 * ((100*k+1:ℕ):ℝ)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hm (err_nonneg (100*k+1) k)]
  have hl := odd_bound (k := k) (j := 50*k) (by omega) (by omega)
  rw [show 2*(50*k) = 100*k by omega] at hl
  linarith [mul_le_mul_of_nonneg_right h' (sq_nonneg (T (100*k+1)))]
set_option maxHeartbeats 1000000 in
theorem separation : ∀ᶠ k : ℕ in atTop,
    cableMagnitude (100*k+2) ≤ (31/32:ℝ)^k * cableMagnitude (100*k+1) := by
  filter_upwards [errors_small, odd_large, eventually_ge_atTop 1] with k hk hl hk'
  have h := even_bound (k := k) (j := 50*k+1) (by omega) (by omega)
  rw [show 2*(50*k+1) = 100*k+2 by omega] at h
  have ht := T_next (show 0 < 100*k+1 by omega)
  rw [← Nat.cast_add_one] at ht
  calc
    _ ≤ _ := h
    _ ≤ err (100*k+2) k * (((100*k+2:ℕ):ℝ) * (4*T (100*k+1)))^2 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (T_pos (by omega : 0 < 100*k+2)).le ht 2) (err_nonneg _ _)
    _ = err (100*k+2) k * (32*((100*k+2:ℕ):ℝ)^2) * (T (100*k+1)^2/2) := by ring
    _ ≤ _ := mul_le_mul (hk (100*k+2) (by omega) (by omega)) hl (by positivity) (by positivity)
set_option maxHeartbeats 1000000 in
theorem odd_floor : ∀ᶠ k : ℕ in atTop, 1 ≤ (31/32:ℝ)^k * cableMagnitude (100*k+1) := by
  filter_upwards [odd_large, eventually_ge_atTop 1] with k hl hk
  have ht := T_lower (show 0 < 100*k+1 by omega) (by omega : 100*k ≤ 100*k+1)
  calc
    1 ≤ (62:ℝ)^k/2 := by
      have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 62) hk
      norm_num at h
      linarith
    _ = (31/32:ℝ)^k * (((8:ℝ)^k)^2/2) := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, ← mul_div_assoc, ← mul_pow]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht 2)
        (by norm_num : (0:ℝ) ≤ 2)).trans hl) (by positivity)
set_option maxHeartbeats 1000000 in
theorem log_gap : ∀ᶠ k : ℕ in atTop,
    (log (cableMagnitude (100*k+2)) - log (cableMagnitude (100*k+1))) / k ≤ log (31/32) := by
  filter_upwards [separation, odd_floor, eventually_ge_atTop 1] with k hs hf hk
  have he : 0 ≤ cableMagnitude (100*k+2) := norm_nonneg _
  have ho : cableMagnitude (100*k+1) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hf
    linarith
  have hg : log (cableMagnitude (100*k+2)) ≤
      log ((31/32:ℝ)^k * cableMagnitude (100*k+1)) := by
    rcases he.eq_or_lt with h|h
    · rw [← h, Real.log_zero]; exact log_nonneg hf
    · exact log_le_log h hs
  rw [log_mul (by positivity) ho, log_pow] at hg
  rw [div_le_iff₀ (by positivity : 0 < (k:ℝ))]
  linarith
set_option maxHeartbeats 1000000 in
theorem subseq_log {a : ℕ → ℝ} {v : ℝ}
    (h : Tendsto (fun N : ℕ => 2 * π * log (a N) / N) atTop (𝓝 v))
    (r : ℕ) (hr : 0 < r) :
    Tendsto (fun k : ℕ => log (a (100*k+r)) / k) atTop (𝓝 (v * 100 / (2*π))) := by
  have hu : Tendsto (fun k : ℕ => 100*k+r) atTop atTop :=
    tendsto_atTop_mono (fun k => show id k ≤ 100*k+r from by dsimp; omega) tendsto_id
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (r:ℝ)
  have h' := ((h.comp hu).mul (ht.const_add 100)).div_const (2*π)
  rw [add_zero] at h'
  apply h'.congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  simp only [Function.comp_apply]
  have hp : (0:ℝ) < k := by positivity
  push_cast
  field_simp
theorem no_limit (v : ℝ) :
    ¬ Tendsto (fun N : ℕ => 2 * π * log (cableMagnitude N) / N) atTop (𝓝 v) := by
  intro h
  have h' := (subseq_log h 2 (by decide)).sub (subseq_log h 1 (by decide))
  rw [sub_self] at h'
  have ht : 0 ≤ log (31/32) := le_of_tendsto h' (by simpa only [sub_div] using log_gap)
  exact (Real.log_neg (by norm_num : (0:ℝ) < 31/32) (by norm_num)).not_ge ht
theorem no_growth (v : ℝ) : ¬ Volume.Growth cableMagnitude v := fun h => no_limit v h.2
end
end Hang
end

-- 用二值标记计算平滑后的连通分支数，进而比较两种括号定义。
namespace Knot
noncomputable section
open OMA.S_wp_volume_conjecture Hang.Paint
variable {n i : ℕ} {w : Word} {s : State w} {l t : List ℕ}

abbrev Row (n : ℕ) := Fin n → Bool
abbrev Rows (n : ℕ) (w : Word) := Fin (w.length + 1) → Row n

set_option maxHeartbeats 1000000 in
def Step (i : ℕ) (b : Bool) (r u : Row n) : Prop :=
  if b then (∀ j : Fin n, j.val ≠ i → j.val ≠ i+1 → r j = u j) ∧
    (∀ j k : Fin n, j.val = i → k.val = i+1 → r j = r k ∧ u j = u k)
  else r = u

def Fits (s : State w) (f : Rows n w) : Prop :=
  ∀ k : Fin w.length, Step (w.get k).1 (s k) (f k.castSucc) (f k.succ)

def readRow (n : ℕ) (t : List Bool) : Row n := fun j => t[j.val]!

abbrev Paths (n : ℕ) (l : List ℕ) (s : State w) :=
  {p : List Bool × Rows n w // p.1 ∈ colors l ∧ p.2 0 = readRow n (bot n p.1) ∧
    p.2 (Fin.last w.length) = readRow n (top n p.1) ∧ Fits s p.2}

set_option maxHeartbeats 1000000 in
theorem read_inj {a b : List Bool} (ha : a.length = n) (hb : b.length = n)
    (h : readRow n a = readRow n b) : a = b := by
  refine List.ext_getElem (ha.trans hb.symm) ?_
  intro j hj hj'
  have e := congrFun h (⟨j, by omega⟩ : Fin n)
  simpa only [readRow, getElem!_pos a j hj, getElem!_pos b j hj'] using e

theorem read_ofFn (r : Row n) : readRow n (List.ofFn r) = r := by
  funext j
  simp [readRow]

set_option maxHeartbeats 1000000 in
theorem adj_iff (s : State w) (f : Rows n w) :
    (∀ x y : StrandEnds n w, adjacentEnds s x y → f x.1 x.2 = f y.1 y.2) ↔
    f (Fin.last w.length) = f 0 ∧ Fits s f := by
  constructor
  · intro h
    refine ⟨funext fun j => h (_, j) (0, j) (.inl ⟨rfl,rfl,rfl⟩), ?_⟩
    intro k
    unfold Step
    cases e : s k
    · simp only [Bool.false_eq_true, if_false]
      funext j
      apply h (k.castSucc, j) (k.succ, j)
      exact .inr ⟨k, by simp [e]⟩
    · simp only [if_true]
      constructor
      · intro j a b
        apply h (k.castSucc,j) (k.succ,j)
        exact .inr ⟨k, by simp only [e, if_true]; exact .inl ⟨by simp,a,b⟩⟩
      intro j u a b
      constructor
      · apply h (k.castSucc,j) (k.castSucc,u)
        exact .inr ⟨k, by simp [e,a,b]⟩
      · apply h (k.succ,j) (k.succ,u)
        exact .inr ⟨k, by simp [e,a,b]⟩
  rintro ⟨hc,h⟩ ⟨a,j⟩ ⟨b,u⟩ he
  rcases he with ⟨rfl,hb,rfl⟩|⟨k,hk⟩
  · have : b = 0 := Fin.ext hb
    exact congrFun (hc.trans (congrArg f this.symm)) _
  have hr := h k
  cases e : s k <;> simp only [Step, e, Bool.false_eq_true, if_false, if_true] at hr hk
  · obtain ⟨rfl,rfl,rfl⟩ := hk
    exact congrFun hr _
  rcases hk with ⟨⟨rfl,rfl,rfl⟩,a,b⟩|⟨a,b,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact hr.1 _ a b
  · exact (hr.2 _ _ a b).1
  · exact (hr.2 _ _ a b).2

abbrev Closed (n : ℕ) (s : State w) :=
  {f : Rows n w // f (Fin.last w.length) = f 0 ∧ Fits s f}

set_option maxHeartbeats 1000000 in
theorem closed_card (n : ℕ) (s : State w) :
    Nat.card (Closed n s) = 2 ^ smoothingCircles n w s := by
  let R := adjacentEnds (strands := n) s
  let Q := Quotient (Relation.EqvGen.setoid R)
  let q : StrandEnds n w → Q := Quotient.mk _
  let F : (Q → Bool) → Closed n s := fun g =>
    ⟨fun k j => g (q (k,j)), (adj_iff s (fun k j => g (q (k,j)))).mp fun x y h =>
      congrArg g (Quotient.sound (Relation.EqvGen.rel x y h))⟩
  have bij : Function.Bijective F := by
    constructor
    · intro g h e
      funext z
      induction z using Quotient.inductionOn with
      | _ x => exact congrArg (fun p : Closed n s => p.val x.1 x.2) e
    · rintro ⟨f,hf⟩
      have H := (adj_iff s f).mpr hf
      have guard : ∀ x y : StrandEnds n w, Relation.EqvGen R x y →
          f x.1 x.2 = f y.1 y.2 := by
        intro x y h
        induction h with
        | rel x y h => exact H x y h
        | refl => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
      exact ⟨Quotient.lift (fun x => f x.1 x.2) guard, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective F bij), Nat.card_fun, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool]
  rfl

set_option maxHeartbeats 1000000 in
theorem start_card (n : ℕ) (s : State w) :
    Nat.card (Paths n (List.range n ++ List.range n) s) = 2 ^ smoothingCircles n w s := by
  let l := List.range n ++ List.range n
  have facts (u : List Bool) (h : u ∈ colors l) :
      bot n u = top n u ∧ top n u ++ top n u = u ∧ (top n u).length = n := by
    unfold l at h; rw [sample_init_set] at h
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
    have hl := mem_words.mp hv
    simp only [bot, top, List.length_append, ← hl, Nat.add_sub_cancel, List.drop_left, List.take_left,
      and_self]
  let F : Paths n l s → Closed n s := fun p =>
    ⟨p.val.2, by rw [p.property.2.2.1,p.property.2.1,(facts _ p.property.1).1],p.property.2.2.2⟩
  have bij : Function.Bijective F := by
    constructor
    · rintro ⟨⟨a,f⟩,ha,hf,_,_⟩ ⟨⟨b,g⟩,hb,hg,_,_⟩ h
      have : f = g := congrArg Subtype.val h
      subst g
      obtain ⟨e,u,i⟩ := facts a ha
      obtain ⟨d,v,j⟩ := facts b hb
      have h' : readRow n (bot n a) = readRow n (bot n b) := hf.symm.trans hg
      rw [e,d] at h'
      have he := read_inj i j h'
      rw [he] at u
      cases u.symm.trans v
      rfl
    · rintro ⟨f,hc,hf⟩
      let u := List.ofFn (f 0)
      have hu : u.length = n := by simp [u]
      have ht : u ++ u ∈ colors l := by
        unfold l
        rw [sample_init_set]
        exact Finset.mem_image.mpr ⟨u,mem_words.mpr hu,rfl⟩
      have htop : top n (u++u) = u := by rw [top,← hu,List.take_left]
      refine ⟨⟨(u++u,f),ht,?_,?_,hf⟩,rfl⟩
      · change f 0 = readRow n (bot n (u++u))
        rw [(facts _ ht).1,htop, read_ofFn]
      · change f _ = readRow n (top n (u++u))
        rw [htop,read_ofFn,hc]
  exact (Nat.card_congr (Equiv.ofBijective F bij)).trans (closed_card n s)

def prepend (c : ℕ × Bool) (b : Bool) (s : State w) : State (c::w) :=
  Fin.cons (α := fun _ => Bool) b s

set_option maxHeartbeats 1000000 in
theorem fits_cons (c : ℕ × Bool) (b : Bool) (s : State w) (r : Row n) (f : Rows n w) :
    Fits (prepend c b s) (Fin.cons (α := fun _ => Row n) r f) ↔
      Step c.1 b r (f 0) ∧ Fits s f := by
  unfold Fits
  change (∀ k : Fin (w.length+1), _) ↔ _
  rw [Fin.forall_fin_succ]
  simp [prepend, Fin.castSucc_succ]

set_option maxHeartbeats 1000000 in
theorem empty_card (hl : n ≤ l.length) (s : State []) :
    Nat.card (Paths n l s) = 2 ^ (sealLabels n l n).eraseDups.length := by
  let F : Paths n l s → ↥(colors (sealLabels n l n)) := fun p =>
    ⟨p.val.1, by
      rw [sealed hl, Finset.mem_filter]
      have hn : n ≤ p.val.1.length := by rw [Hang.Paint.length p.property.1]; exact hl
      obtain ⟨ha,hb⟩ := prefixes hn
      exact ⟨p.property.1,read_inj hb ha (p.property.2.1.symm.trans p.property.2.2.1)⟩⟩
  have bij : Function.Bijective F := by
    constructor
    · rintro ⟨⟨a,f⟩,_,hf,_⟩ ⟨⟨b,g⟩,_,hg,_⟩ h
      have : a = b := congrArg Subtype.val h
      subst b
      have hfg : f = g := by
        funext k
        rw [show k = 0 by exact Subsingleton.elim (α := Fin 1) k 0]
        exact hf.trans hg.symm
      subst g
      rfl
    · rintro ⟨u,hu⟩
      rw [sealed hl, Finset.mem_filter] at hu
      refine ⟨⟨(u,fun _ => readRow n (bot n u)),hu.1,rfl,?_,?_⟩,rfl⟩
      · exact congrArg (readRow n) hu.2
      · intro k; exact Fin.elim0 k
  rw [Nat.card_congr (Equiv.ofBijective F bij), Nat.card_eq_fintype_card, Fintype.card_coe, count]

abbrev Front (n : ℕ) (l : List ℕ) (i : ℕ) (b : Bool) :=
  {p : List Bool × Row n // p.1 ∈ colors l ∧ Step i b (readRow n (bot n p.1)) p.2}

set_option maxHeartbeats 1000000 in
theorem head_card (c : ℕ × Bool) (b : Bool) (s : State w)
    (e : ↥(colors t) ≃ Front n l c.1 b)
    (he : ∀ x, (e x).val.2 = readRow n (bot n x.val) ∧ top n (e x).val.1 = top n x.val) :
    Nat.card (Paths n l (prepend c b s)) = Nat.card (Paths n t s) := by
  let F : Paths n t s → Paths n l (prepend c b s) := fun p =>
    let x : ↥(colors t) := ⟨p.val.1,p.property.1⟩
    let y := e x
    let r := readRow n (bot n y.val.1)
    ⟨(y.val.1,Fin.cons (α := fun _ => Row n) r p.val.2),y.property.1,rfl,by
      change Fin.cons (α := fun _ => Row n) r p.val.2 (Fin.last w.length).succ = _
      rw [Fin.cons_succ, p.property.2.2.1]
      exact congrArg (readRow n) (he x).2.symm,
      (fits_cons ..).mpr ⟨by rw [p.property.2.1]; exact (he x).1 ▸ y.property.2, p.property.2.2.2⟩⟩
  have proj (p : Paths n t s) :
      (e ⟨p.val.1,p.property.1⟩).val = ((F p).val.1, (F p).val.2 (Fin.succ 0)) := by
    exact Prod.ext rfl ((he ⟨p.val.1,p.property.1⟩).1.trans p.property.2.1.symm)
  refine (Nat.card_congr (Equiv.ofBijective F ⟨?_,?_⟩)).symm
  · intro p q h
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · exact congrArg Subtype.val (e.injective (a₁ := ⟨p.val.1,p.property.1⟩) (a₂ := ⟨q.val.1,q.property.1⟩) (Subtype.ext (by rw [proj p,proj q,h])))
    · funext k
      have h' := congrArg (fun u : Paths n l (prepend c b s) => u.val.2 k.succ) h
      simpa only [F,Fin.cons_succ] using h'
  · rintro ⟨⟨a,f⟩,ha,hf,hl,hg⟩
    let g : Rows n w := fun k => f k.succ
    have H : f = Fin.cons (α := fun _ => Row n) (readRow n (bot n a)) g := by
      funext k
      refine Fin.cases ?_ (fun j => ?_) k
      · rw [Fin.cons_zero]; exact hf
      rw [Fin.cons_succ]
    change Fits _ f at hg
    rw [H,fits_cons] at hg
    let y : Front n l c.1 b := ⟨(a,g 0),ha,hg.1⟩
    obtain ⟨x,hx⟩ := e.surjective y
    have h := he x
    rw [hx] at h
    have hl' : g (Fin.last w.length) = readRow n (top n x.val) :=
      hl.trans (congrArg (readRow n) h.2)
    refine ⟨⟨(x.val,g), x.property,h.1,hl',hg.2⟩,Subtype.ext ?_⟩
    change ((e x).val.1,Fin.cons (α := fun _ => Row n) (readRow n (bot n (e x).val.1)) g) = (a,f)
    rw [hx]
    exact Prod.ext rfl H.symm

set_option maxHeartbeats 1000000 in
theorem pass_card (c : ℕ × Bool) (s : State w) (l : List ℕ) :
    Nat.card (Paths n l (prepend c false s)) = Nat.card (Paths n l s) := by
  let e : ↥(colors l) ≃ Front n l c.1 false :=
    { toFun := fun x => ⟨(x.val,readRow n (bot n x.val)), x.property, rfl⟩
      invFun := fun y => ⟨y.val.1,y.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun y => Subtype.ext (Prod.ext rfl y.property.2) }
  exact head_card _ _ _ e fun x => ⟨rfl,rfl⟩

set_option maxHeartbeats 1000000 in
theorem cap_card (c : ℕ × Bool) (s : State w) (hl : Good n l) (hi : c.1+1 < n) :
    Nat.card (Paths n l (prepend c true s)) = Nat.card (Paths n (connect n c.1 l) s) := by
  let i := c.1
  let u : Fin n := ⟨i, by omega⟩
  let v : Fin n := ⟨i+1, hi⟩
  let cap := Volume.merge l (l.length-n+i) (l.length-n+i+1)
  have hn := hl.size
  have hg : Good n cap := hl.merge _ (by omega)
  have hc : colors (connect n i l) =
      (colors cap ×ˢ (Finset.univ : Finset Bool)).image (fun p => extend n i p.1 p.2) := by
    have h := colors_extend hg i
    rw [show cap.length = l.length by simp [cap]] at h
    exact h
  have he (t : List Bool) : t ∈ colors cap ↔ t ∈ colors l ∧
      readRow n (bot n t) u = readRow n (bot n t) v := by
    unfold cap
    rw [colors_merge (by omega) (by omega), Finset.mem_filter]
    refine and_congr_right fun ht => ?_
    have ht' := Hang.Paint.length ht
    have hu : n ≤ t.length := by omega
    dsimp [readRow,u,v]
    rw [bot_at hu (by omega : i < n), bot_at hu hi, ht', Nat.add_assoc]
  let F : Front n l i true → List Bool := fun p => extend n i p.val.1 (p.val.2 u)
  have hm (p : Front n l i true) : F p ∈ colors (connect n i l) := by
    have h := p.property.2
    simp only [Step,if_true] at h
    rw [hc]
    exact Finset.mem_image.mpr ⟨(p.val.1,p.val.2 u),Finset.mem_product.mpr
      ⟨(he _).mpr ⟨p.property.1,(h.2 u v rfl rfl).1⟩,Finset.mem_univ _⟩,rfl⟩
  have hf (p : Front n l i true) : p.val.2 = readRow n (bot n (F p)) ∧
      top n p.val.1 = top n (F p) := by
    have h := p.property.2
    simp only [Step,if_true] at h
    have hp : n ≤ p.val.1.length := by rw [Hang.Paint.length p.property.1]; exact hn
    refine ⟨?_,(top_extend hp _ _).symm⟩
    funext j
    simp only [F,bot_extend,readRow,row_get _ _ _ j.isLt]
    split
    next e =>
      rcases e with h₁|h₂
      · rw [show j = u from Fin.ext h₁]
      · rw [show j = v from Fin.ext h₂]
        exact (h.2 u v rfl rfl).2.symm
    next e =>
      rw [← bot_at hp j.isLt]
      exact (h.1 j (fun h => e (.inl h)) (fun h => e (.inr h))).symm
  let G : Front n l i true → ↥(colors (connect n i l)) := fun p => ⟨F p,hm p⟩
  have bij : Function.Bijective G := by
    constructor
    · intro p q h
      have e : F p = F q := congrArg Subtype.val h
      exact Subtype.ext (Prod.ext (extend_inj u.isLt e).1
        (by rw [(hf p).1,(hf q).1,e]))
    · rintro ⟨t,ht⟩
      rw [hc] at ht
      obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨ha,eq⟩ := (he a).mp (Finset.mem_product.mp hab).1
      let r : Row n := fun j => if j.val = i ∨ j.val = i+1 then b else readRow n (bot n a) j
      have hr : Step i true (readRow n (bot n a)) r := by
        simp only [Step,if_true]
        constructor
        · intro j hj hk; simp [r,hj,hk]
        intro j k hj hk
        exact ⟨by rwa [show j = u from Fin.ext hj, show k = v from Fin.ext hk],by simp [r,hj,hk]⟩
      refine ⟨⟨(a,r),ha,hr⟩, Subtype.ext ?_⟩
      change extend n i a (r u) = extend n i a b
      simp [r,u]
  let e := (Equiv.ofBijective G bij).symm
  apply head_card c true s e
  intro x
  have h : F (e x) = x.val := congrArg Subtype.val (e.symm_apply_apply x)
  exact h ▸ hf (e x)

def bridgeWord (cs : List Volume.Crossing) : Word := cs.map fun c => (c.index,c.positive)

def value (x : ℂˣ) := LaurentPolynomial.eval₂ (RingHom.id ℂ) x

def factors (x : ℂˣ) (s : State w) := ∏ k, value x (smoothingWeight s k)

set_option maxHeartbeats 1000000 in
theorem factors_cons (x : ℂˣ) (c : ℕ × Bool) (b : Bool) (s : State w) :
    factors x (prepend c b s) = (x.val ^ (if b = c.2 then (-1:ℤ) else 1)) * factors x s := by
  unfold factors
  refine (Fin.prod_univ_succ (n := w.length) (fun k => value x (smoothingWeight (prepend c b s) k))).trans ?_
  by_cases hb : b = c.2 <;> simp [smoothingWeight,value,prepend,hb]

set_option maxHeartbeats 1000000 in
theorem state_split (c : ℕ × Bool) (F : State (c::w) → ℂ) :
    (∑ s, F s) = (∑ s : State w, F (prepend c false s)) +
      (∑ s : State w, F (prepend c true s)) := by
  let e : (Bool × State w) ≃ State (c::w) := Fin.consEquiv (fun _ => Bool)
  rw [← e.sum_comp F, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

def circles (n : ℕ) (l : List ℕ) (s : State w) := Nat.log 2 (Nat.card (Paths n l s))

set_option maxHeartbeats 1000000 in
theorem sum_eq (x : ℂˣ) (cs : List Volume.Crossing) (h : Hang.Valid n cs)
    (hl : Good n l) (e : ℤ) :
    (∑ s : State (bridgeWord cs), (x.val ^ e * factors x s) *
      (-x.val^2 - (x.val⁻¹)^2) ^ circles n l s) =
    Volume.states (fun k r => x.val ^ k * (-x.val^2 - (x.val⁻¹)^2)^r) n cs l e := by
  induction cs generalizing l e with
  | nil =>
    have hs : ∀ s : State (bridgeWord []), circles n l s = (sealLabels n l n).eraseDups.length := by
      intro s
      unfold circles
      change Nat.log 2 (Nat.card (Paths n l (w := []) s)) = _
      rw [empty_card hl.size s,Nat.log_pow (by decide : 1 < 2)]
    let _ : Unique (State (bridgeWord [])) := inferInstanceAs (Unique (Fin 0 → Bool))
    rw [Fintype.sum_unique, hs]
    have hf (s : State (bridgeWord [])) : factors x s = 1 := by
      let _ : IsEmpty (Fin (bridgeWord []).length) := inferInstanceAs (IsEmpty (Fin 0))
      unfold factors
      exact Fintype.prod_empty _
    rw [hf,mul_one]
    rfl
  | cons c cs ih =>
    let a : ℕ × Bool := (c.index,c.positive)
    have hi := h c (by simp)
    have hw : Hang.Valid n cs := fun _ hm => h _ (List.mem_cons_of_mem _ hm)
    let z : ℤ := if c.positive then 1 else -1
    have h0 : (if false = a.2 then (-1:ℤ) else 1) = z := by
      rcases Bool.eq_false_or_eq_true c.positive with hcp|hcp <;> simp [a,z,hcp]
    have h1 : (if true = a.2 then (-1:ℤ) else 1) = -z := by
      rcases Bool.eq_false_or_eq_true c.positive with hcp|hcp <;> simp [a,z,hcp]
    have p (s : State (bridgeWord cs)) : circles n l (prepend a false s) = circles n l s :=
      congrArg _ (pass_card a s l)
    have q (s : State (bridgeWord cs)) :
        circles n l (prepend a true s) = circles n (connect n c.index l) s :=
      congrArg _ (cap_card a s hl hi)
    rw [show bridgeWord (c::cs) = a :: bridgeWord cs from rfl, state_split, Volume.states]
    simp only [factors_cons,p,q,h0,h1,← mul_assoc,← zpow_add₀ x.ne_zero]
    rw [ih hw hl (e+z),ih hw (hl.connect hi) (e + -z)]
    simp only [connect,extend,newRow,len_merge,sub_eq_add_neg,z]

set_option maxHeartbeats 1000000 in
theorem bracket_eq (x : ℂˣ) (b : Volume.Braid) (h : Hang.Valid b.width b.word) :
    value x (bracket b.width (bridgeWord b.word)) = Volume.bracket b x.val := by
  have hc (s : State (bridgeWord b.word)) :
      circles b.width (List.range b.width ++ List.range b.width) s = smoothingCircles b.width _ s := by
    unfold circles
    rw [start_card,Nat.log_pow (by decide : 1 < 2)]
  have hv : value x loopValue = -x.val^2 - (x.val⁻¹)^2 := by
    simp [value,loopValue,inv_pow]
  have ht := sum_eq x b.word h (Good.start b.width) 0
  simp only [zpow_zero,one_mul,hc] at ht
  simp only [bracket, map_sum,map_mul,map_prod,map_pow,hv]
  exact ht

set_option maxHeartbeats 1000000 in
theorem cable_eq (b : Volume.Braid) (m : ℕ) :
    bridgeWord (Volume.cable b m).word = cableWord m (bridgeWord b.word) := by
  simp only [bridgeWord,Volume.cable,cableWord,List.map_flatMap,List.flatMap_map,
    Function.comp_def,List.map_map]
  apply List.flatMap_congr
  intro c _
  apply List.flatMap_congr
  intro j _
  apply List.ext_getElem (by simp)
  intro k hk hk'
  simp only [List.getElem_map, List.getElem_reverse,List.getElem_range,List.length_range]
  congr 1
  simp at hk
  omega

set_option maxHeartbeats 1000000 in
def lin (g : ℕ → ℂ) (k : ℕ) : Polynomial ℤ →+ ℂ where
  toFun p := p.sum fun m a => (a : ℂ) * g (k+m)
  map_zero' := by simp
  map_add' := fun p q => Polynomial.sum_add_index _ _ _ (by simp) (by simp [add_mul])

theorem lin_single (g : ℕ → ℂ) (k m : ℕ) (a : ℤ) :
    lin g k (Polynomial.monomial m a) = (a:ℂ) * g (k+m) :=
  Polynomial.sum_monomial_index (n := m) a (fun j b => (b:ℂ) * g (k+j)) (by simp)

set_option maxHeartbeats 1000000 in
theorem lin_X (g : ℕ → ℂ) (k : ℕ) (p : Polynomial ℤ) :
    lin g k (Polynomial.X * p) = lin g (k+1) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add,map_add,map_add,hp,hq]
  | monomial m a =>
    rw [← Polynomial.monomial_one_one_eq_X, Polynomial.monomial_mul_monomial, one_mul,
      lin_single,lin_single,add_assoc]

set_option maxHeartbeats 1000000 in
theorem lin_cheb (b : Volume.Braid) (A : ℂ) (n k : ℕ) :
    lin (fun m => Volume.bracket (Volume.cable b m) A) k (Polynomial.Chebyshev.S ℤ n) =
      Volume.colored b A n k := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero =>
    rw [Nat.cast_zero,Polynomial.Chebyshev.S_zero,← Polynomial.monomial_zero_one,
      lin_single,Int.cast_one,one_mul,add_zero,Volume.colored]
  | one =>
    rw [Nat.cast_one,Polynomial.Chebyshev.S_one,← Polynomial.monomial_one_one_eq_X,
      lin_single,Int.cast_one,one_mul,Volume.colored]
  | more n ih hh =>
    rw [Nat.cast_add,Nat.cast_ofNat,Polynomial.Chebyshev.S_add_two,map_sub,lin_X,
      ← Nat.cast_add_one,hh,ih,Volume.colored]

set_option maxHeartbeats 1000000 in
theorem decorated (x : ℂˣ) (b : Volume.Braid) (h : Hang.Valid b.width b.word) (k : ℕ) :
    value x (decoratedBracket b.width (bridgeWord b.word) (k+1)) = Volume.colored b x.val k 0 := by
  rw [← lin_cheb b x.val k 0, decoratedBracket, Nat.cast_add_one, add_sub_cancel_right]
  simp only [lin,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Polynomial.sum_def,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have e := bracket_eq x (Volume.cable b j) (h.cable j)
  rw [cable_eq,show (Volume.cable b j).width = b.width * j from rfl, Nat.mul_comm b.width] at e
  rw [map_mul,e,zero_add]
  simp [value]

open Filter Topology

def valAt (J : Laurent) (A : ℂ) : ℂ :=
  if h : A = 0 then 0 else value (Units.mk0 A h) J

set_option maxHeartbeats 1000000 in
theorem val_cont {A : ℂ} (ha : A ≠ 0) (J : Laurent) : ContinuousAt (valAt J) A := by
  have ht : ∀ᶠ z : ℂ in 𝓝 A, z ≠ 0 := eventually_ne_nhds ha
  induction J using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    apply (hp.add hq).congr
    filter_upwards [ht] with z hz
    simp [valAt,hz]
  | C_mul_T n a =>
    have h : ContinuousAt (fun z : ℂ => a * z^n) A :=
      continuousAt_const.mul (continuousAt_id.zpow₀ n (Or.inl ha))
    apply h.congr
    filter_upwards [ht] with z hz
    simp [valAt,hz,value,Units.val_zpow_eq_zpow_val]

abbrev W := bridgeWord Hang.witness.word
abbrev D := Hang.witness.width

set_option maxHeartbeats 1000000 in
theorem validW : ∀ c ∈ W, c.1+1 < D := by
  intro c h
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
  exact Hang.witness_isKnot.2.1 u hu

set_option maxHeartbeats 1000000 in
theorem value_mag {n : ℕ} {J : Laurent} (h : IsReducedJones D W (n+2) J) :
    ‖value (bracketRoot (n+2)) J‖ = Hang.cableMagnitude (n+2) := by
  have hn : 0 < n + 2 := by omega
  rw [← Hang.witness_magnitude hn]
  change _ = ‖limUnder (𝓝[≠] (Hang.root (n+2))) (fun A =>
    Volume.colored Hang.witness A (n+2-1) 0 / Volume.colored Volume.unknot A (n+2-1) 0)‖
  have ht : Tendsto (fun A => Volume.colored Hang.witness A (n+2-1) 0 /
      Volume.colored Volume.unknot A (n+2-1) 0)
      (𝓝[≠] (Hang.root (n+2))) (𝓝 (valAt J (Hang.root (n+2)))) := by
    apply ((val_cont (Hang.root_ne _) J).tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [Hang.punctured_regular hn] with A hA
    have hq := (Hang.regular_unknot hn hA.1 hA.2).1
    rw [eq_div_iff hq]
    let x := Units.mk0 A hA.1
    have e := congrArg (value x) h
    rw [map_mul,decorated x Hang.witness Hang.witness_isKnot.2.1 (n+1)] at e
    have eu := decorated x Volume.unknot (by intro c hc; cases hc) (n+1)
    change value x (decoratedBracket 1 [] (n+2)) = _ at eu
    rw [eu] at e
    rw [valAt,dif_neg hA.1]
    exact e.symm
  rw [ht.limUnder_eq,valAt,dif_neg (Hang.root_ne _)]
  rfl

set_option maxHeartbeats 1000000 in
theorem divergence (J : ℕ → Laurent) (hj : ∀ n, IsReducedJones D W (n+2) (J n)) (v : ℝ) :
    ¬ Tendsto (fun n => jonesGrowth (J n) (n+2)) atTop (𝓝 (Real.exp v)) := by
  intro h
  apply Hang.no_limit (2 * Real.pi * v)
  rw [← tendsto_add_atTop_iff_nat 2]
  have h' := (h.log (Real.exp_pos v).ne').const_mul (2 * Real.pi)
  rw [Real.log_exp] at h'
  apply h'.congr
  intro n
  change 2 * Real.pi * Real.log (‖value (bracketRoot (n+2)) (J n)‖ ^ (1/((n+2:ℕ):ℝ))) = _
  rw [value_mag (hj n)]
  rcases (norm_nonneg (limUnder (𝓝[≠] (Hang.root (n+2))) (Hang.cableJones (n+2)))).eq_or_lt with he|he
  · change 0 = Hang.cableMagnitude (n+2) at he
    rw [← he, Real.zero_rpow (by positivity : (1:ℝ) / ((n+2:ℕ):ℝ) ≠ 0), Real.log_zero]
    simp
  · change 0 < Hang.cableMagnitude (n+2) at he
    rw [Real.log_rpow he]
    ring

set_option maxHeartbeats 1000000 in
theorem contradicts
    (tube : TubeDomain → Sphere) (ht : Topology.IsOpenEmbedding tube)
    (hc : coreImage tube = braidClosure D W)
    (z : SingularChains ℤ (TopCat.of (Exterior tube)) 3)
    (hz : IsFundamental (exteriorBoundary tube) z) :
    ¬ (type_of% @OMA.S_wp_volume_conjecture.main) := by
  intro H
  obtain ⟨J,hj,hl⟩ := H D W Hang.witness_isKnot.1 validW tube ht hc z hz
  exact divergence J hj _ hl
end
end Knot
namespace Knot
noncomputable section
open OMA.S_wp_volume_conjecture Real Set Filter Topology
open scoped unitInterval
-- 将 10 股辫子的 34 个区间按闭包顺序参数化，再沿横截面加厚。
abbrev Turn := Fin 10
abbrev Slot := Fin 34
abbrev Panel := (Turn × Slot) × I
def phase (m : ℝ) (x : ℝ) := Circle.exp (2 * π * x / m)
def tick (a : Panel) := (a.1.1.val : ℝ)*34 + a.1.2.val + (a.2 : ℝ)
def param (a : Panel) := phase 340 (tick a)
def angle (a : Panel) := phase 34 (a.1.2.val + (a.2 : ℝ))
def advance (a : Panel) : Panel :=
  ((⟨(a.1.1.val + (a.1.2.val+1)/34)%10,by omega⟩,
    ⟨(a.1.2.val+1)%34,by omega⟩),0)

set_option maxHeartbeats 1000000 in
theorem phase_inj {m x y : ℝ} (hm : 0 < m) (hx : x ∈ Ico 0 m) (hy : y ∈ Ico 0 m)
    (h : phase m x = phase m y) : x = y := by
  obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp h
  have he : x = y + k*m := by
    field_simp at hk
    linarith
  rcases lt_trichotomy k 0 with h|h|h
  · have h' : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_right h' hm.le,hx.1,hy.2]
  · simpa [h] using he
  have h' : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  linarith [mul_le_mul_of_nonneg_right h' hm.le,hx.2,hy.1]

set_option maxHeartbeats 1000000 in
theorem param_surj (z : Circle) : ∃ a : Panel, param a = z ∧ (a.2 : ℝ) < 1 := by
  obtain ⟨x,hx,h⟩ := Circle.surjOn_exp_neg_pi_pi (mem_univ z)
  let y := if x < 0 then x+2*π else x
  have hy : y ∈ Ico 0 (2*π) ∧ Circle.exp y = z := by
    unfold y
    split
    · rw [Circle.exp_add_two_pi]; exact ⟨⟨by linarith [hx.1,pi_pos],by linarith⟩,h⟩
    exact ⟨⟨by linarith,by linarith [hx.2,pi_pos]⟩,h⟩
  let a := y*340/(2*π)
  have ha : 0 ≤ a := div_nonneg (mul_nonneg hy.1.1 (by norm_num)) (by positivity)
  have hb : a < 340 := by unfold a; rw [div_lt_iff₀ (by positivity)]; linarith [hy.1.2]
  let j := ⌊a⌋₊
  have hj : j < 340 := (Nat.floor_lt ha).mpr (by norm_cast)
  have hl : (j:ℝ) ≤ a := Nat.floor_le ha
  have hh : a - j < 1 := by linarith [show a < j+1 from Nat.lt_floor_add_one a]
  refine ⟨((⟨j/34,by omega⟩,⟨j%34,by omega⟩),⟨a-j,sub_nonneg.mpr hl,hh.le⟩),?_,hh⟩
  change phase 340 (((j/34:ℕ):ℝ)*34+((j%34:ℕ):ℝ)+(a-j)) = z
  have eq : ((j/34:ℕ):ℝ)*34+((j%34:ℕ):ℝ) = j := by exact_mod_cast (show j/34*34+j%34=j by omega)
  rw [eq,add_sub_cancel,phase,show 2*π*a/340 = y by unfold a; field_simp]
  exact hy.2

set_option maxHeartbeats 1000000 in
theorem param_cont : Continuous param := by
  rw [continuous_prod_of_discrete_left]
  intro p
  unfold param phase tick
  fun_prop

set_option maxHeartbeats 1000000 in
theorem tick_mem {a : Panel} (ha : (a.2 : ℝ) < 1) : tick a ∈ Ico 0 340 := by
  have hu : (a.1.1.val:ℝ) ≤ 9 := by exact_mod_cast (show a.1.1.val ≤ 9 by omega)
  have hv : (a.1.2.val:ℝ) ≤ 33 := by exact_mod_cast (show a.1.2.val ≤ 33 by omega)
  unfold tick
  have := a.2.property.1; exact ⟨by positivity, by linarith⟩

set_option maxHeartbeats 1000000 in
theorem param_inj {a b : Panel} (ha : (a.2 : ℝ) < 1) (hb : (b.2 : ℝ) < 1)
    (h : param a = param b) : a = b := by
  have e := phase_inj (by norm_num : (0:ℝ)<340) (tick_mem ha) (tick_mem hb) h
  unfold tick at e
  have hi : a.1.1.val*34+a.1.2.val = b.1.1.val*34+b.1.2.val := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with H|H
    · have : (a.1.1.val:ℝ)*34+a.1.2.val+1 ≤ b.1.1.val*34+b.1.2.val := by exact_mod_cast H
      linarith [b.2.property.1]
    have : (b.1.1.val:ℝ)*34+b.1.2.val+1 ≤ a.1.1.val*34+a.1.2.val := by exact_mod_cast H
    linarith [a.2.property.1]
  have h₁ : a.1.1 = b.1.1 := Fin.ext (by omega)
  have h₂ : a.1.2 = b.1.2 := Fin.ext (by omega)
  rw [h₁,h₂] at e
  exact Prod.ext (Prod.ext h₁ h₂) (Subtype.ext (by linarith))

set_option maxHeartbeats 1000000 in
theorem param_pow (a : Panel) : param a ^ 10 = angle a := by
  unfold param angle phase tick
  rw [← Circle.exp_nsmul, nsmul_eq_mul]
  apply Circle.exp_eq_exp.mpr
  refine ⟨a.1.1.val,?_⟩
  push_cast
  ring

set_option maxHeartbeats 1000000 in
theorem param_advance (a : Panel) (ha : (a.2 : ℝ) = 1) : param a = param (advance a) := by
  apply Circle.exp_eq_exp.mpr
  let e : ℕ := if a.1.1.val = 9 ∧ a.1.2.val = 33 then 1 else 0
  have he : a.1.1.val*34+a.1.2.val+1 = (advance a).1.1.val*34+(advance a).1.2.val+340*e := by
    dsimp [e,advance]
    split <;> omega
  have ht : tick a = tick (advance a) + 340*e := by
    unfold tick
    rw [ha, show ((advance a).2 : ℝ) = 0 from rfl, add_zero]
    exact_mod_cast he
  refine ⟨e,?_⟩
  rw [ht]
  push_cast
  ring

def seed (i : Turn) : Turn := ![0,2,6,8,4,1,3,7,9,5] i

def atWire (i : Turn) (k : ℕ) : ℕ :=
  (W.take k).foldl (fun j c => Volume.swapAt c.1 j) (seed i).val

def wire (a : Panel) := atWire a.1.1 a.1.2.val

def nextWire (k j : ℕ) : ℕ :=
  (W[k]?.map (fun c => Volume.swapAt c.1 j)).getD j

theorem valid10 : ∀ c ∈ W, c.1+1 < 10 := validW

set_option maxHeartbeats 1000000 in
theorem atWire_bound (i : Turn) (k : ℕ) : atWire i k < 10 := by
  have gen (w : Word) (hw : ∀ c ∈ w, c.1+1 < 10) (j : ℕ) (hj : j < 10) :
      w.foldl (fun j c => Volume.swapAt c.1 j) j < 10 := by
    induction w generalizing j with
    | nil => exact hj
    | cons c w ih =>
      have := hw c (by simp)
      apply ih (fun a h => hw _ (List.mem_cons_of_mem _ h))
      simp only [Volume.swapAt]
      split_ifs <;> omega
  exact gen _ (fun c h => valid10 _ (List.mem_of_mem_take h)) _ (seed i).isLt

set_option maxHeartbeats 1000000 in
theorem atWire_bij (k : ℕ) :
    Function.Bijective (fun i => (⟨atWire i k,atWire_bound i k⟩ : Turn)) := by
  have hinj (w : Word) (a b : ℕ)
      (h : w.foldl (fun j c => Volume.swapAt c.1 j) a =
           w.foldl (fun j c => Volume.swapAt c.1 j) b) : a = b := by
    induction w generalizing a b with
    | nil => exact h
    | cons c w ih =>
      simp only [List.foldl_cons] at h
      have e := ih _ _ h
      unfold Volume.swapAt at e
      split_ifs at e <;> omega
  have hs : ∀ i j, seed i = seed j → i = j := by decide +kernel
  apply Finite.injective_iff_bijective.mp
  intro i j e
  exact hs _ _ (Fin.ext (hinj (W.take k) _ _ (congrArg Fin.val e)))

set_option maxHeartbeats 1000000 in
theorem wire_advance (a : Panel) :
    nextWire a.1.2.val (wire a) = wire (advance a) := by
  have he : ∀ i : Turn, atWire i 33 = (seed ⟨(i.val+1)%10,by omega⟩).val := by decide +kernel
  rcases a with ⟨⟨i,k⟩,t⟩
  change nextWire k.val (atWire i k.val) = atWire _ _
  by_cases hk : k.val = 33
  · have hn : W[33]? = none := by decide +kernel
    simp [advance,hk,nextWire,hn,he]; rfl
  have hle : k.val < W.length := by rw [show W.length = 33 from rfl]; omega
  dsimp [advance]
  simp only [Nat.div_eq_of_lt (show k.val+1<34 by omega),Nat.mod_eq_of_lt (show k.val+1<34 by omega),
    Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
  rw [nextWire, atWire,atWire, List.take_succ_eq_append_getElem hle,
    List.getElem?_eq_getElem hle, List.foldl_append]
  rfl

def offset (m : Option (ℕ × Bool)) (j : ℕ) (t : ℝ) : ℂ :=
  (↑((strandStep m j t).1+1) : ℂ) + (strandStep m j t).2 * Complex.I

def point (a : Panel) := offset W[a.1.2.val]? (wire a) a.2

set_option maxHeartbeats 1000000 in
theorem point_cont : Continuous point := by
  rw [continuous_prod_of_discrete_left]
  intro p
  simp only [point,wire,offset]
  cases W[p.2.val]? with
  | none => simp [strandStep]; fun_prop
  | some c =>
    simp only [strandStep]
    split_ifs <;> fun_prop

set_option maxHeartbeats 1000000 in
theorem point_advance (a : Panel) (ha : (a.2 : ℝ) = 1) : point a = point (advance a) := by
  have h0 (m : Option (ℕ × Bool)) (j : ℕ) : offset m j 0 = j+1 := by
    cases m with
    | none => simp [offset,strandStep]
    | some c => unfold offset; simp only [strandStep]; split_ifs <;> simp
  unfold point
  rw [ha,show ((advance a).2 : ℝ) = 0 from rfl,h0,← wire_advance,nextWire]
  cases W[a.1.2.val]? with
  | none => simp [offset,strandStep]
  | some c =>
    simp only [offset,strandStep,Option.map_some,Option.getD_some,Volume.swapAt]
    split_ifs <;> simp_all

set_option maxHeartbeats 1000000 in
theorem point_param {a b : Panel} (h : param a = param b) : point a = point b := by
  have aux (p : Panel) : ∃ u : Panel, (u.2:ℝ)<1 ∧ param p = param u ∧ point p = point u := by
    rcases p.2.property.2.eq_or_lt with e|e
    · exact ⟨advance p, zero_lt_one, param_advance p e,point_advance p e⟩
    exact ⟨p,e,rfl,rfl⟩
  obtain ⟨u,hu,eu,pu⟩ := aux a
  obtain ⟨v,hv,ev,pv⟩ := aux b
  rw [pu,pv,param_inj hu hv (eu.symm.trans (h.trans ev))]

def curve (z : Circle) := point (param_surj z).choose
theorem curve_param (a : Panel) : curve (param a) = point a :=
  point_param (param_surj _).choose_spec.1

set_option maxHeartbeats 1000000 in
theorem curve_cont : Continuous curve := by
  rw [(IsQuotientMap.of_surjective_continuous
    (fun z => ⟨_,(param_surj z).choose_spec.1⟩ : Function.Surjective param) param_cont).continuous_iff]
  simpa only [Function.comp_def,curve_param] using point_cont

theorem offset_re (m : Option (ℕ × Bool)) (j : ℕ) (t : ℝ) :
    (offset m j t).re = (strandStep m j t).1+1 := by simp [offset]
theorem offset_im (m : Option (ℕ × Bool)) (j : ℕ) (t : ℝ) :
    (offset m j t).im = (strandStep m j t).2 := by simp [offset]

set_option maxHeartbeats 1000000 in
theorem offset_pos (m : Option (ℕ × Bool)) (j : ℕ) (t : I) :
    1 ≤ (offset m j t).re := by
  rw [offset_re]
  have h := t.property
  rcases h with ⟨hl,hu⟩
  cases m with
  | none => simp [strandStep]
  | some c =>
    simp only [strandStep]
    split_ifs <;> try subst j
    all_goals push_cast; first | linarith [Nat.cast_nonneg (α := ℝ) c.1] | simp

theorem curve_pos (z : Circle) : 1 ≤ (curve z).re := offset_pos _ _ _

set_option maxHeartbeats 1000000 in
theorem offset_inj (m : Option (ℕ × Bool)) (t : I) (ht : (t:ℝ)<1) :
    Function.Injective (fun j => offset m j t) := by
  intro i j h
  have he := congrArg Complex.re h
  have hf := congrArg Complex.im h
  rw [offset_re,offset_re] at he
  rw [offset_im,offset_im] at hf
  cases m with
  | none => simpa [offset,strandStep] using he
  | some c =>
    rcases t.property.1.eq_or_lt with e|e
    · simp only [← e,strandStep] at he
      split_ifs at he <;> simpa using he
    have hs := Real.sin_pos_of_pos_of_lt_pi (mul_pos pi_pos e)
      (mul_lt_of_lt_one_right pi_pos ht)
    have hn : (if c.2 then (1:ℝ) else -1)*Real.sin (π*(t:ℝ)) ≠ 0 :=
      mul_ne_zero (by split <;> norm_num) hs.ne'
    simp only [strandStep] at he hf
    split_ifs at he hf <;> simp only [one_mul,neg_one_mul,neg_neg] at he hf <;> first | omega | linarith only [hf,hs] | exact_mod_cast (add_right_cancel he)

set_option maxHeartbeats 1000000 in
theorem separate (z w : Circle) (h : z^10 = w^10) (he : curve z = curve w) : z = w := by
  obtain ⟨⟨⟨i,k⟩,s⟩,rfl,hs⟩ := param_surj z
  obtain ⟨⟨⟨j,l⟩,t⟩,rfl,ht⟩ := param_surj w
  change (s:ℝ) < 1 at hs
  change (t:ℝ) < 1 at ht
  rw [param_pow,param_pow] at h
  have mem (r : Slot) (u : I) (hu : (u:ℝ)<1) : (r.val:ℝ)+(u:ℝ) ∈ Ico 0 34 := by
    have hr : (r.val:ℝ) ≤ 33 := by exact_mod_cast (show r.val ≤ 33 by omega)
    exact ⟨add_nonneg (by positivity) u.property.1,by linarith⟩
  have e := phase_inj (by norm_num : (0:ℝ)<34) (mem k s hs) (mem l t ht) h
  have e1 : k = l := by
    apply Fin.ext
    rcases lt_trichotomy k.val l.val with hkl|hkl|hkl
    · have : (k.val:ℝ)+1 ≤ l.val := by exact_mod_cast hkl
      linarith [t.property.1]
    · exact hkl
    have : (l.val:ℝ)+1 ≤ k.val := by exact_mod_cast hkl
    linarith [s.property.1]
  subst l
  have e2 : s = t := Subtype.ext (add_left_cancel e)
  subst t
  rw [curve_param,curve_param] at he
  have hij : i = j := (atWire_bij k.val).1
    (Fin.ext (offset_inj W[k.val]? s hs (a₁ := atWire i k.val) (a₂ := atWire j k.val) he))
  rw [hij]

set_option maxHeartbeats 1000000 in
theorem separated : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ z w : Circle,
    z ^ 10 = w ^ 10 → z ≠ w → δ ≤ ‖curve z - curve w‖ := by
  let R (p : Circle × Circle) := ((p.1 / p.2 : Circle) : ℂ)
  let K := {p : Circle × Circle | p.1 ^ 10 = p.2 ^ 10 ∧ ∑ i ∈ Finset.range 10, R p ^ i = 0}
  have hr : Continuous R := (show Continuous (fun z : Circle => (z:ℂ)) from continuous_subtype_val).comp
    (continuous_fst.div' continuous_snd)
  have hk : IsCompact K := by
    apply IsClosed.isCompact
    exact (isClosed_eq (by fun_prop) (by fun_prop)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => hr.pow i) continuous_const)
  have mem (z w : Circle) (h : z^10=w^10) (hne : z ≠ w) : (z,w) ∈ K := by
    have hp : R (z,w)^10 = 1 := by
      have e : (z/w)^10 = 1 := by rw [div_pow,h,div_self']
      exact congrArg (fun a : Circle => (a:ℂ)) e
    have hq : R (z,w) ≠ 1 := by
      intro e
      exact hne (div_eq_one.mp (Subtype.ext e))
    exact ⟨h,(mul_eq_zero.mp ((geom_sum_mul (R (z,w)) 10).trans (sub_eq_zero.mpr hp))).resolve_right
      (sub_ne_zero.mpr hq)⟩
  by_cases h : K.Nonempty
  · obtain ⟨⟨a,b⟩,⟨he,hs⟩,hm⟩ := hk.exists_isMinOn h
      (show Continuous (fun p : Circle × Circle => ‖curve p.1 - curve p.2‖) from
        ((curve_cont.comp continuous_fst).sub (curve_cont.comp continuous_snd)).norm).continuousOn
    have hn : curve a ≠ curve b := by
      intro eq
      have e := separate a b he eq
      simp [R,e] at hs
    refine ⟨min ‖curve a - curve b‖ 1,lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) one_pos,
      min_le_right ..,?_⟩
    intro z w e ne
    have hzw : ‖curve a - curve b‖ ≤ ‖curve z - curve w‖ := hm (a := (z,w)) (mem z w e ne)
    exact (min_le_left _ _).trans hzw
  exact ⟨1,one_pos,le_rfl,fun z w e ne => (h ⟨_,mem z w e ne⟩).elim⟩

set_option maxHeartbeats 1000000 in
theorem power_open : IsOpenMap (fun z : Circle => z ^ 10) := by
  intro U hU
  have he : (fun z : Circle => z ^ 10) '' U =
      Circle.exp '' ((fun t : ℝ => (10:ℝ)*t) '' (Circle.exp ⁻¹' U)) := by
    ext z
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨t,rfl⟩ := Circle.exp_surjective a
      exact ⟨10*t,⟨t,ha,rfl⟩,by simpa using Circle.exp_natCast_mul t 10⟩
    rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨_,ht,by simpa using (Circle.exp_natCast_mul t 10).symm⟩
  rw [he]
  exact isLocalHomeomorph_circleExp.isOpenMap _
    (isOpenMap_smul₀ (by norm_num : (10:ℝ) ≠ 0) _ (hU.preimage Circle.exp.continuous))

set_option maxHeartbeats 1000000 in
def shift (r : ℂ) (hr : r ≠ 0) : (Circle × ℂ) ≃ₜ (Circle × ℂ) where
  toFun x := (x.1,curve x.1+r*x.2)
  invFun y := (y.1,(y.2-curve y.1)/r)
  left_inv := by intro x; simp [hr]
  right_inv := by intro x; refine Prod.ext rfl ?_; dsimp; field_simp; ring
  continuous_toFun := continuous_fst.prodMk ((curve_cont.comp continuous_fst).add (by fun_prop))
  continuous_invFun := continuous_fst.prodMk
    ((continuous_snd.sub (curve_cont.comp continuous_fst)).div_const _)

set_option maxHeartbeats 1000000 in
def xyz : (ℂ × ℝ) ≃ₜ Space where
  toFun q := WithLp.toLp 2 ![q.1.re,q.1.im,q.2]
  invFun p := (⟨p 0,p 1⟩,p 2)
  left_inv := by intro p; rfl
  right_inv := by intro p; ext i; fin_cases i <;> rfl
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (f := fun q : ℂ × ℝ => ![q.1.re,q.1.im,q.2]) ?_
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    exact (Complex.equivRealProdCLM.symm.continuous.comp
      (show Continuous (fun p : Space => (p 0,p 1)) by fun_prop)).prodMk (by fun_prop)

set_option maxHeartbeats 1000000 in
def arrange : (Circle × ℂ) ≃ₜ ((Circle × ℝ) × ℝ) where
  toFun p := ((p.1,p.2.re),p.2.im)
  invFun p := (p.1.1,⟨p.1.2,p.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    exact continuous_fst.fst.prodMk (Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_fst.snd.prodMk continuous_snd))

def chart (p : Circle × ℂ) : Sphere :=
  ↑(xyz (p.2.re • (p.1:ℂ),p.2.im))

set_option maxHeartbeats 1000000 in
theorem chart_open {f : TubeDomain → Circle × ℂ} (hf : IsOpenEmbedding f)
    (hp : ∀ t, 0 < (f t).2.re) : IsOpenEmbedding (chart ∘ f) := by
  let g : TubeDomain → (Circle × Ioi (0:ℝ)) × ℝ := fun t =>
    (((f t).1,⟨(f t).2.re,hp t⟩),(f t).2.im)
  have hg : IsOpenEmbedding g :=
    IsOpenEmbedding.of_comp g
      ((IsOpenEmbedding.id.prodMap isOpen_Ioi.isOpenEmbedding_subtypeVal).prodMap IsOpenEmbedding.id)
      (arrange.isOpenEmbedding.comp hf)
  have he : IsOpenEmbedding (fun p : Circle × Ioi (0:ℝ) => p.2.val • (p.1 : ℂ)) :=
    isClosed_singleton.isOpen_compl.isOpenEmbedding_subtypeVal.comp
      (homeomorphUnitSphereProd ℂ).symm.isOpenEmbedding
  exact OnePoint.isOpenEmbedding_coe.comp
    (xyz.isOpenEmbedding.comp ((he.prodMap IsOpenEmbedding.id).comp hg))

def thicken (r : ℂ) (x : TubeDomain) : Circle × ℂ :=
  (x.1 ^ 10,curve x.1 + r*x.2.val)

set_option maxHeartbeats 1000000 in
theorem thicken_open : ∃ r : ℂ, IsOpenEmbedding (chart ∘ thicken r) := by
  obtain ⟨δ,hδ,h1,hsep⟩ := separated
  let r : ℂ := ↑(δ/5)
  have hr : r ≠ 0 := by unfold r; exact_mod_cast (by positivity : δ/5 ≠ 0)
  have small (x : TubeDomain) : ‖r*x.2.val‖ < δ/2 := by
    rw [norm_mul, show ‖r‖ = δ/5 by unfold r; rw [Complex.norm_real,Real.norm_eq_abs, abs_of_pos (by positivity)]]
    have h : ‖x.2.val‖ < 2 := by simpa only [Metric.mem_ball,dist_zero_right] using x.2.property
    nlinarith
  refine ⟨r,chart_open (IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_) ?_⟩
  · exact (continuous_fst.pow 10).prodMk
      ((curve_cont.comp continuous_fst).add (continuous_const.mul continuous_snd.subtype_val))
  · rintro ⟨z,u⟩ ⟨w,v⟩ h
    obtain ⟨e,h⟩ := Prod.mk.inj h
    have he : z = w := by
      by_contra hn
      have eq : curve z - curve w = r*v.val - r*u.val := by
        rw [sub_eq_sub_iff_add_eq_add,add_comm (r*v.val)]; exact h
      have h' := hsep z w e hn
      rw [eq] at h'
      exact (not_lt.mpr h') (lt_of_le_of_lt (norm_sub_le _ _)
        (by linarith [show ‖r*v.val‖ < δ/2 from small (w,v),
          show ‖r*u.val‖ < δ/2 from small (z,u)]))
    subst w
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel₀ hr (add_left_cancel h)))
  · have h : IsOpenMap (fun x : TubeDomain => (x.1,x.2.val)) :=
      (IsOpenEmbedding.id.prodMap Metric.isOpen_ball.isOpenEmbedding_subtypeVal).isOpenMap
    have k : IsOpenMap (fun x : Circle × ℂ => (x.1^10,x.2)) :=
      power_open.prodMap IsOpenEmbedding.id.isOpenMap
    have hs := (shift r hr).isOpenMap.comp h
    have ht := k.comp hs
    have eq : thicken r = (fun x : Circle × ℂ => (x.1^10,x.2)) ∘
        ((shift r hr) ∘ (fun x : TubeDomain => (x.1,x.2.val))) := rfl
    rw [eq]; exact ht
  intro x
  change 0 < (curve x.1 + r*x.2.val).re
  rw [Complex.add_re]
  linarith [curve_pos x.1, (abs_le.mp (Complex.abs_re_le_norm (r*x.2.val))).1, small x]

set_option maxHeartbeats 1000000 in
def location (k : Slot) (j : ℕ) (t : ℝ) : Sphere :=
  let u := strandStep W[k.val]? j t
  let v := 2 * π * ((k.val:ℝ) + t) / 34
  ((WithLp.toLp 2 ![(u.1 + 1) * cos v, (u.1 + 1) * sin v, u.2] : Space) : Sphere)

set_option maxHeartbeats 1000000 in
theorem center (r : ℂ) (a : Panel) :
    (chart ∘ thicken r) (param a, ⟨0,by simp⟩) = location a.1.2 (wire a) a.2 := by
  have h (v s t : ℝ) : chart (Circle.exp v, (s : ℂ) + t * Complex.I) =
      ((WithLp.toLp 2 ![s*cos v,s*sin v,t] : Space) : Sphere) := by
    have e : (Circle.exp v : ℂ) = ↑(cos v) + ↑(sin v)*Complex.I := by
      rw [Circle.coe_exp,Complex.exp_mul_I,Complex.ofReal_sin,Complex.ofReal_cos]
    have ex (z : ℂ) (a : ℝ) : xyz (z,a) = WithLp.toLp 2 ![z.re,z.im,a] := rfl
    simp only [chart,ex,e,Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im]
    simp
  simp only [Function.comp_apply,thicken,param_pow,curve_param,mul_zero,add_zero,
    point,offset,angle,phase,location,h]

set_option maxHeartbeats 1000000 in
theorem tube_exists : ∃ tube : TubeDomain → Sphere, IsOpenEmbedding tube ∧
    coreImage tube = braidClosure D W := by
  obtain ⟨r,hr⟩ := thicken_open
  refine ⟨_,hr,Set.ext fun x => ⟨?_,?_⟩⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨a,rfl,_⟩ := param_surj z
    refine ⟨a.1.2,⟨wire a, atWire_bound _ _⟩,a.2,a.2.property,?_⟩
    convert center r a using 1
    norm_num [location,show W.length = 33 from rfl]
  · rintro ⟨k,j,t,ht,rfl⟩
    obtain ⟨i,hi⟩ := (atWire_bij k.val).2 j
    let a : Panel := ((i,k),⟨t,ht⟩)
    refine ⟨param a,?_⟩
    have hj : wire a = j.val := congrArg Fin.val hi
    refine (center r a).trans ?_
    rw [hj]
    norm_num [location,a,show W.length = 33 from rfl]
end
end Knot

-- 按题面的有限支集链定义构造边界、推前和支集运算。

namespace ExteriorH
noncomputable section
open OMA.S_wp_volume_conjecture CategoryTheory Set
open scoped unitInterval
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {n m : ℕ}

abbrev Cell (X : Type) [TopologicalSpace X] (n : ℕ) := Simplex n ⟶ TopCat.of X
abbrev Ch (X : Type) [TopologicalSpace X] (n : ℕ) := Cell X n →₀ ℤ
def unitC (s : Cell X n) : Ch X n := Finsupp.single s 1
def face (i : Fin (n+2)) : Simplex n ⟶ Simplex (n+1) :=
  SimplexCategory.toTop₀.map (SimplexCategory.δ i)
def d : Ch X (n+1) →ₗ[ℤ] Ch X n :=
  Finsupp.linearCombination ℤ fun s => ∑ i, (-1:ℤ)^i.val • unitC (face i ≫ s)
def aug : Ch X 0 →ₗ[ℤ] ℤ := Finsupp.linearCombination ℤ fun _ => 1

lemma vanish {M : Type} [AddCommGroup M]
    (F : Ch X n →ₗ[ℤ] M) (h : ∀ s, F (unitC s) = 0) (a : Ch X n) : F a = 0 := by
  induction a using Finsupp.induction_linear with
  | zero => exact map_zero F
  | add a b ha hb => rw [map_add, ha, hb, add_zero]
  | single s k =>
    have eq : Finsupp.single s k = k • unitC s := by simp [unitC, Finsupp.smul_single]
    rw [eq,map_smul,h,smul_zero]

@[simp] lemma d_unit (s : Cell X (n+1)) :
    d (unitC s) = ∑ i : Fin (n+2), (-1:ℤ)^i.val • unitC (face i ≫ s) := by
  simp only [d,unitC,Finsupp.linearCombination_single,one_smul]
@[simp] lemma aug_unit (s : Cell X 0) : aug (unitC s) = 1 := by
  simp [aug,unitC]
@[simp] lemma aug_d (a : Ch X 1) : aug (d a) = 0 := by
  apply vanish (aug.comp d) _ a
  intro s
  simp [Fin.sum_univ_two]

theorem d_eq (a : Ch X (n+1)) : d a = chainBoundary (X := TopCat.of X) (n := n) a := by
  unfold d chainBoundary
  rw [Finsupp.linearCombination_apply]
  apply Finsupp.sum_congr
  intro s k
  simp only [Finset.smul_sum, unitC, Finsupp.smul_single,smul_eq_mul,one_mul,mul_comm,face]

-- 沿用 Mathlib.AlgebraicTopology.AlternatingFaceMapComplex 的配对
theorem dd (a : Ch X (n+2)) : d (d a) = 0 := by
  apply vanish (d.comp d) _ a
  intro s
  simp only [LinearMap.comp_apply,d_unit,map_sum,map_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm, ← Finset.sum_product',Finset.univ_product_univ]
  let P := Fin (n+2) × Fin (n+3)
  let S : Finset P := {p : P | p.2.val ≤ p.1.val}
  rw [← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  let φ : ∀ p : P, p ∈ S → P := fun p h =>
    (p.2.castLT (lt_of_le_of_lt (Finset.mem_filter.mp h).2 p.1.isLt), p.1.succ)
  apply Finset.sum_bij φ
  · intro p h
    simp [φ,S] at h ⊢; exact h
  · rintro ⟨i,j⟩ h ⟨k,l⟩ h' e
    have h1 : i.succ = k.succ := congrArg Prod.snd e
    have h2 : j.val = l.val := congrArg (fun u : P => u.1.val) e
    exact Prod.ext (Fin.succ_injective _ h1) (Fin.ext h2)
  · rintro ⟨i,j⟩ h
    simp [S] at h
    refine ⟨(j.pred (by rintro rfl; simp at h),i.castSucc),by simp [S]; omega,?_⟩
    simp [φ]
  · rintro ⟨i,j⟩ h
    have e : j ≤ i.castSucc := (Finset.mem_filter.mp h).2
    simp only [φ, Fin.val_succ, Fin.val_castLT, pow_succ, mul_neg_one, neg_mul,
      neg_smul, neg_neg,face,← Category.assoc]
    have eq := congrArg (fun f => SimplexCategory.toTop₀.map f) (SimplexCategory.δ_comp_δ'' e)
    have he := ((SimplexCategory.toTop₀.map_comp _ _).symm.trans eq).trans (SimplexCategory.toTop₀.map_comp _ _)
    rw [mul_comm]
    exact congrArg (fun f => ((-1:ℤ)^i.val * (-1:ℤ)^j.val) • unitC (f ≫ s)) he.symm

def On (A : Set X) (c : Ch X n) := ∀ s, c s ≠ 0 → range s ⊆ A
variable {A B : Set X} {x y : Ch X n}
lemma On.mono (h : On A x) (e : A ⊆ B) : On B x := fun _ h' => (h _ h').trans e
lemma On.add (h : On A x) (k : On A y) : On A (x+y) := by
  intro s hs
  by_cases he : x s = 0
  · exact k s (by simpa [he] using hs)
  exact h s he
lemma On.sub (h : On A x) (k : On A y) : On A (x-y) := by
  intro s hs
  by_cases he : x s = 0
  · exact k s (by simpa [he] using hs)
  exact h s he
lemma On.smul (h : On A x) (k : ℤ) : On A (k • x) := by
  intro s hs
  exact h s (fun e => hs (by simp [e]))
lemma On.zero : On A (0 : Ch X n) := by intro s h; simp at h
lemma On.sum {ι : Type} {f : ι → Ch X n} {l : Finset ι} (h : ∀ i ∈ l, On A (f i)) :
    On A (∑ i ∈ l, f i) := by
  classical
  induction l using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | insert i l hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (by simp)).add (ih fun j hj => h j (by simp [hj]))
lemma On.one {s : Cell X n} (hs : range s ⊆ A) : On A (unitC s) := by
  classical
  intro t ht
  by_cases e : s = t
  · exact e ▸ hs
  simp [unitC,e] at ht

theorem expand (c : Ch X n) : c = ∑ s ∈ c.support, c s • unitC s := by
  simp only [unitC,Finsupp.smul_single,smul_eq_mul,mul_one]
  exact (Finsupp.sum_single c).symm

lemma On.boundary {c : Ch X (n+1)} (h : On A c) : On A (d c) := by
  rw [expand c,map_sum]
  apply On.sum
  intro s hs
  rw [map_smul,d_unit]
  apply On.smul
  apply On.sum
  intro i _
  apply On.smul
  apply On.one
  rintro _ ⟨x,rfl⟩
  exact h s (Finsupp.mem_support_iff.mp hs) ⟨face i x,rfl⟩

def push (f : C(X,Y)) : Ch X n →ₗ[ℤ] Ch Y n :=
  Finsupp.linearCombination ℤ fun s => unitC (s ≫ TopCat.ofHom f)

@[simp] theorem push_one (f : C(X,Y)) (s : Cell X n) :
    push f (unitC s) = unitC (s ≫ TopCat.ofHom f) := by
  simp [push,unitC]

theorem push_d (f : C(X,Y)) (c : Ch X (n+1)) : push f (d c) = d (push f c) := by
  rw [expand c]
  simp only [map_sum,map_smul,d_unit,push_one,Category.assoc]

lemma push_comp (g : C(Y,Z)) (f : C(X,Y)) (c : Ch X n) :
    push g (push f c) = push (g.comp f) c := by
  rw [expand c]
  simp only [map_sum,map_smul,push_one]
  rfl

theorem push_congr {f g : C(X,Y)} (e : EqOn f g A) (h : On A x) : push f x = push g x := by
  rw [expand x,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have he : s ≫ TopCat.ofHom f = s ≫ TopCat.ofHom g := by
    ext p
    exact e (h _ (Finsupp.mem_support_iff.mp hs) ⟨p,rfl⟩)
  rw [map_smul,map_smul,push_one,push_one,he]

theorem On.map {f : C(X,Y)} {V : Set Y} (h : On A x) (hf : MapsTo f A V) : On V (push f x) := by
  rw [expand x,map_sum]
  apply On.sum
  intro s hs
  rw [map_smul,push_one]
  apply On.smul
  apply On.one
  rintro _ ⟨u,rfl⟩
  exact hf (h s (Finsupp.mem_support_iff.mp hs) ⟨u,rfl⟩)

theorem push_id {f : C(X,X)} (e : EqOn f id A) (h : On A x) : push f x = x := by
  rw [push_congr (g := ContinuousMap.id X) e h,expand x,map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_smul,push_one]
  rfl

theorem push_inj {f : C(X,Y)} (h : Function.Injective f) :
    Function.Injective (push f (n := n)) := by
  classical
  let F : Cell X n → Cell Y n := fun s => s ≫ TopCat.ofHom f
  have hi : Function.Injective F := by
    intro s t e
    ext x
    exact h (congrArg (fun p : Cell Y n => p x) e)
  have eq (c : Ch X n) : push f c = c.mapDomain F := by
    rw [expand c,map_sum,Finsupp.mapDomain_finsetSum]
    simp only [map_smul,push_one]
    simp only [unitC,Finsupp.smul_single,Finsupp.mapDomain_single]
    rfl
  exact fun a b e => Finsupp.mapDomain_injective hi ((eq a).symm.trans (e.trans (eq b)))

def incl (A : Set X) : C(A,X) := ⟨Subtype.val,continuous_subtype_val⟩

theorem On.lift (h : On A x) : ∃ y : Ch A n, push (incl A) y = x := by
  let G : (s : Cell X n) → s ∈ x.support → Cell A n := fun s hs =>
    TopCat.ofHom ⟨fun u => ⟨s u,h _ (Finsupp.mem_support_iff.mp hs) ⟨u,rfl⟩⟩,
      s.hom.continuous.subtype_mk _⟩
  refine ⟨∑ s ∈ x.support.attach, x s.val • unitC (G s.val s.property),?_⟩
  rw [map_sum]
  conv_rhs => rw [expand x,← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_smul,push_one]
  rfl

abbrev Δ (n : ℕ) := stdSimplex ℝ (Fin (n+1))

def joinP (p : I × Δ n) : Δ (n+1) :=
  ⟨Fin.cons (α := fun _ => ℝ) (p.1:ℝ) (fun i => (1-(p.1:ℝ))*p.2.val i),by
    constructor
    · intro i
      refine Fin.cases p.1.property.1 (fun j => ?_) i
      rw [Fin.cons_succ]
      exact mul_nonneg (sub_nonneg.mpr p.1.property.2) (p.2.property.1 j)
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,← Finset.mul_sum,p.2.property.2]
    ring⟩

lemma join_cont : Continuous (@joinP n) := by
  unfold joinP
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]; fun_prop
  simp only [Fin.cons_succ]
  exact (continuous_const.sub continuous_fst.subtype_val).mul
    ((continuous_apply j).comp continuous_snd.subtype_val)

lemma join_surj : Function.Surjective (@joinP n) := by
  intro x
  have h0 := x.property.1 0
  have hu := x.property.2
  rw [Fin.sum_univ_succ] at hu
  have hr : 0 ≤ ∑ i : Fin (n+1), x.val i.succ := Finset.sum_nonneg fun _ _ => x.property.1 _
  let t : I := ⟨x.val 0,h0,by linarith⟩
  by_cases h : x.val 0 = 1
  · refine ⟨(t,stdSimplex.vertex (S := ℝ) (0 : Fin (n+1))),Subtype.ext ?_⟩
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    have hj := Finset.single_le_sum (f := fun i : Fin (n+1) => x.val i.succ)
      (fun _ _ => x.property.1 _) (Finset.mem_univ j)
    simp only [joinP,Fin.cons_succ,t,h]
    linarith [x.property.1 j.succ]
  have h' : 0 < 1-x.val 0 := sub_pos.mpr (lt_of_le_of_ne (by linarith) h)
  let y : Δ n := ⟨fun i => x.val i.succ / (1-x.val 0),by
    refine ⟨fun i => div_nonneg (x.property.1 _) h'.le,?_⟩
    rw [← Finset.sum_div,div_eq_iff h'.ne']
    linarith⟩
  refine ⟨(t,y),Subtype.ext ?_⟩
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [joinP, Fin.cons_succ, t,y]
  field_simp

theorem face_miss (i : Fin (n+2)) (x : Δ n) : (face i x : Δ (n+1)).val i = 0 := by
  change FunOnFinite.linearMap ℝ ℝ i.succAbove x.val i = _
  rw [FunOnFinite.linearMap_apply_apply]
  simp [Fin.succAbove_ne]
theorem face_hit (i : Fin (n+2)) (x : Δ n) (j : Fin (n+1)) :
    (face i x : Δ (n+1)).val (i.succAbove j) = x.val j := by
  change FunOnFinite.linearMap ℝ ℝ i.succAbove x.val (i.succAbove j) = _
  rw [FunOnFinite.linearMap_apply_apply]
  simp [Finset.sum_filter]

theorem join_zero (x : Δ n) : joinP ((0:I),x) = face 0 x := by
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact (face_miss 0 x).symm
  simpa [joinP] using (face_hit 0 x j).symm

theorem join_face (i : Fin (n+2)) (t : I) (x : Δ n) :
    joinP (t, (face i x : Δ (n+1))) = face i.succ (joinP (t,x)) := by
  apply Subtype.ext
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simpa [joinP, Fin.succ_succAbove_zero] using (face_hit i.succ (joinP (t,x)) 0).symm
  by_cases h : k = i
  · subst k
    simp only [joinP,Fin.cons_succ,face_miss,mul_zero]
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq h
  have e := face_hit i.succ (joinP (t,x)) l.succ
  rw [Fin.succ_succAbove_succ] at e
  rw [e]
  simp only [joinP,Fin.cons_succ,face_hit]

structure Shrink (X : Type) [TopologicalSpace X] where
  p : X
  H : C(I × X,X)
  start : ∀ x, H (0,x) = x
  stop : ∀ x, H (1,x) = p

namespace Shrink
variable (h : Shrink X)
def act (s : Cell X n) : C(I × Δ n,X) :=
  ⟨fun u => h.H (u.1,s u.2), h.H.continuous.comp (continuous_fst.prodMk
    ((show Continuous (fun x : Δ n => s x) from s.hom.continuous).comp continuous_snd))⟩

lemma factors (s : Cell X n) : Function.FactorsThrough (h.act s) joinP := by
  rintro ⟨t,x⟩ ⟨u,y⟩ e
  have he : t = u := Subtype.ext (congrArg (fun z : Δ (n+1) => z.val 0) e)
  subst u
  by_cases ht : t = 1
  · subst t
    exact (h.stop _).trans (h.stop _).symm
  have hn : 1 - (t:ℝ) ≠ 0 := sub_ne_zero.mpr (fun eq => ht (Subtype.ext eq.symm))
  have ex : x = y := by
    apply Subtype.ext
    funext i
    exact mul_left_cancel₀ hn (congrArg (fun z : Δ (n+1) => z.val i.succ) e)
  rw [ex]

def jp (n : ℕ) : C(I × Δ n,Δ (n+1)) := ⟨joinP, join_cont⟩
lemma jq (n : ℕ) : Topology.IsQuotientMap (jp n) :=
  .of_surjective_continuous join_surj join_cont

def apex (s : Cell X n) : Cell X (n+1) :=
  TopCat.ofHom ((jq n).lift (h.act s) (h.factors s))

theorem eval (s : Cell X n) (t : I) (x : Δ n) :
    h.apex s (joinP (t,x)) = h.H (t,s x) :=
  DFunLike.congr_fun ((jq n).lift_comp (h.act s) (h.factors s)) (t,x)

theorem bottom (s : Cell X n) : face 0 ≫ h.apex s = s := by
  ext x
  change h.apex s (face 0 x) = _
  exact (congrArg (fun z => h.apex s z) (join_zero (n := n) x).symm).trans ((h.eval s 0 x).trans (h.start _))

theorem side (s : Cell X (n+1)) (i : Fin (n+2)) :
    face i.succ ≫ h.apex s = h.apex (face i ≫ s) := by
  ext x
  obtain ⟨⟨t,y⟩,rfl⟩ := join_surj (n := n) x
  change h.apex s (face i.succ (joinP (t,y))) = h.apex (face i ≫ s) (joinP (t,y))
  exact (congrArg (fun z => h.apex s z) (join_face i t y).symm).trans
    ((h.eval s t (face i y)).trans (h.eval (face i ≫ s) t y).symm)

def cone : Ch X n →ₗ[ℤ] Ch X (n+1) :=
  Finsupp.linearCombination ℤ fun s => unitC (h.apex s)

@[simp] theorem cone_one (s : Cell X n) : h.cone (unitC s) = unitC (h.apex s) := by
  simp [cone,unitC]

theorem boundary (c : Ch X (n+1)) : d (h.cone c) = c - h.cone (d c) := by
  have hi (s : Cell X (n+1)) : d (h.cone (unitC s)) = unitC s - h.cone (d (unitC s)) := by
    rw [cone_one,d_unit,Fin.sum_univ_succ]
    simp only [bottom,side,Fin.val_zero,Fin.val_succ,pow_zero,one_smul,pow_succ,mul_neg_one,
      neg_smul,Finset.sum_neg_distrib,sub_eq_add_neg,d_unit,map_sum,map_smul,cone_one]
  rw [expand c]
  simp only [map_sum,map_smul, hi, smul_sub,Finset.sum_sub_distrib]

def pt (p : X) : Cell X 0 := TopCat.ofHom (ContinuousMap.const _ p)

theorem boundary_zero (c : Ch X 0) : d (h.cone c) = c - aug c • unitC (pt h.p) := by
  have hi (s : Cell X 0) : face 1 ≫ h.apex s = pt h.p := by
    ext x
    have e : (face (1 : Fin 2) x : Δ 1) = joinP (1, (x:Δ 0)) := by
      apply Subtype.ext
      funext i
      have hx : (x:Δ 0).val 0 = 1 := by simpa using (show x.val ∈ Δ 0 from x.property).2
      fin_cases i
      · simpa [joinP,hx] using face_hit (1 : Fin 2) x 0
      · simpa [joinP] using face_miss (1 : Fin 2) x
    change h.apex s (face 1 x) = h.p
    exact (congrArg (fun z => h.apex s z) e).trans ((h.eval s 1 x).trans (h.stop _))
  have he (s : Cell X 0) : d (h.cone (unitC s)) = unitC s - aug (unitC s) • unitC (pt h.p) := by
    rw [cone_one,d_unit]
    change (∑ i : Fin 2, (-1:ℤ)^i.val • unitC (face i ≫ h.apex s)) = _
    rw [Fin.sum_univ_two]
    simp [bottom,hi,sub_eq_add_neg]
  rw [expand c]
  simp only [map_sum,map_smul,he,smul_sub,Finset.sum_sub_distrib,Finset.sum_smul,smul_smul,smul_eq_mul]
end Shrink
def cm (s : Cell X n) : C(Δ n,X) := s.hom

-- 重心细分及其与恒等映射之间的链同伦。

def base (n : ℕ) : Cell (Δ n) n := 𝟙 (Simplex n)
def atom (n : ℕ) : Ch (Δ n) n := unitC (base n)
def op (b : Ch (Δ n) m) : Ch X n →ₗ[ℤ] Ch X m :=
  Finsupp.linearCombination ℤ fun s => push (cm s) b
@[simp] theorem op_one (b : Ch (Δ n) m) (s : Cell X n) :
    op b (unitC s) = push (cm s) b := by
  simp [op,unitC]
lemma On.op_map (b : Ch (Δ n) m) (h : On A x) : On A (op b x) := by
  rw [expand x,map_sum]
  apply On.sum
  intro s hs
  rw [map_smul,op_one]
  exact On.smul (On.map (A := Set.univ) (fun _ _ => subset_univ _) (fun u _ =>
    h _ (Finsupp.mem_support_iff.mp hs) ⟨u,rfl⟩)) _

lemma push_atom (s : Cell X n) : push (cm s) (atom n) = unitC s := by
  rw [atom,push_one]
  rfl

theorem op_push (b : Ch (Δ n) m) (f : C(X,Y)) (c : Ch X n) :
    op b (push f c) = push f (op b c) := by
  rw [expand c]
  simp only [map_sum,map_smul,op_one,push_one,push_comp]
  rfl

def mix (p : Δ n) : Shrink (Δ n) where
  p := p
  H := ⟨fun (t,x) => ⟨(t:ℝ) • p.val + (1-(t:ℝ)) • x.val, convex_stdSimplex ℝ _ p.property
    x.property t.property.1 (sub_nonneg.mpr t.property.2) (by ring)⟩,
    Continuous.subtype_mk ((continuous_fst.subtype_val.smul continuous_const).add
      ((continuous_const.sub continuous_fst.subtype_val).smul continuous_snd.subtype_val)) _⟩
  start x := by apply Subtype.ext; simp
  stop x := by apply Subtype.ext; simp

def center (n : ℕ) : Δ n := stdSimplex.barycenter

def bary : ∀ n, Ch (Δ n) n
  | 0 => atom 0
  | n+1 => (mix (center (n+1))).cone (op (bary n) (d (atom (n+1))))

def prism : ∀ n, Ch (Δ n) (n+1)
  | 0 => 0
  | n+1 => (mix (center (n+1))).cone (atom (n+1) - bary (n+1) - op (prism n) (d (atom (n+1))))

abbrev sd := op (X := X) (bary n)
abbrev hom := op (X := X) (prism n)

theorem sd_zero (x : Ch X 0) : sd x = x := by
  rw [expand x,map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_smul,sd,op_one,bary,push_atom]

theorem sd_lift (eq : d (bary (n+1)) = sd (d (atom (n+1)))) (c : Ch X (n+1)) :
    d (sd c) = sd (d c) := by
  rw [expand c]
  simp only [map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro s _
  conv_rhs => rw [← push_atom s]
  rw [sd,op_one,← push_d,eq,← push_d,sd,op_push]

theorem d_sd (c : Ch X (n+1)) : d (sd c) = sd (d c) := by
  apply sd_lift
  clear c
  induction n with
  | zero =>
    have h : aug (sd (d (atom 1))) = 0 := by rw [sd_zero,aug_d]
    rw [bary,Shrink.boundary_zero]
    change sd _ - aug (sd _) • _ = _
    rw [h,zero_smul,sub_zero]
  | succ n ih =>
    have h : d (sd (d (atom (n+2)))) = 0 := by rw [sd_lift ih,dd,map_zero]
    rw [bary,Shrink.boundary]
    change sd _ - (mix (center (n+2))).cone (d (sd (d (atom (n+2))))) = _
    rw [h,map_zero,sub_zero]

theorem hom_zero (x : Ch X 0) : hom x = 0 := by
  rw [expand x,map_sum]
  simp only [map_smul,hom,op_one,prism,map_zero,smul_zero,Finset.sum_const_zero]

theorem prism_lift (eq : d (prism (n+1)) = atom (n+1) - bary (n+1) - hom (d (atom (n+1))))
    (c : Ch X (n+1)) : d (hom c) = c - sd c - hom (d c) := by
  rw [expand c]
  simp only [map_sum,map_smul,← Finset.sum_sub_distrib,← smul_sub]
  apply Finset.sum_congr rfl
  intro s _
  rw [hom,op_one,← push_d,eq,map_sub,map_sub,push_atom]
  have hh : push (cm s) (hom (d (atom (n+1)))) = hom (d (unitC s)) := by
    rw [hom,← op_push,push_d,push_atom]
  rw [hh,sd,op_one]

theorem homotopy (c : Ch X (n+1)) : d (hom c) = c - sd c - hom (d c) := by
  apply prism_lift
  clear c
  have ba (m : ℕ) : sd (atom m) = bary m := by
    rw [sd,atom,op_one]
    exact push_id (A := univ) (fun _ _ => rfl) (fun _ _ => subset_univ _)
  induction n with
  | zero =>
    rw [prism,Shrink.boundary]
    have e : d (atom 1 - bary 1 - hom (d (atom 1))) = 0 := by
      rw [hom_zero,sub_zero,map_sub,← ba,d_sd,sd_zero,sub_self]
    rw [e,map_zero,sub_zero]
  | succ n ih =>
    rw [prism,Shrink.boundary]
    have e : d (atom (n+2) - bary (n+2) - hom (d (atom (n+2)))) = 0 := by
      rw [map_sub,map_sub,← ba,d_sd,prism_lift ih,dd,map_zero,sub_zero,sub_self]
    rw [e,map_zero,sub_zero]

-- 迭代细分使每个单形的像落在开覆盖的某个成员内。

def Lin (f : Δ n → ℝ) := ∃ c : Fin (n+1) → ℝ, ∀ x : Δ n, f x = ∑ i, x.val i * c i
def Width (f : Δ n → ℝ) (r : ℝ) := ∀ x y, f x - f y ≤ r
def ratio (n : ℕ) := (n:ℝ) / ((n:ℝ)+1)
lemma ratio_nn (n : ℕ) : 0 ≤ ratio n := by unfold ratio; positivity
lemma ratio_lt (n : ℕ) : ratio n < 1 := by
  rw [ratio,div_lt_one (by positivity)]; linarith

lemma Lin.vertex {f : Δ n → ℝ} (h : Lin f) (x : Δ n) :
    f x = ∑ i, x.val i * f (stdSimplex.vertex i) := by
  obtain ⟨c,hc⟩ := h
  simp_rw [hc]
  simp [Pi.single_apply]

lemma Lin.face {f : Δ (n+1) → ℝ} (h : Lin f) (i : Fin (n+2)) :
    Lin (n := n) (fun x => f (ExteriorH.face i x)) := by
  obtain ⟨c,hc⟩ := h
  refine ⟨fun j => c (i.succAbove j),fun x => ?_⟩
  refine (hc (ExteriorH.face i x)).trans ?_
  erw [Fin.sum_univ_succAbove _ i,face_miss,zero_mul,zero_add]
  exact Finset.sum_congr rfl fun j _ => congrArg (· * c (i.succAbove j)) (face_hit i x j)

lemma Lin.mix {f : Δ n → ℝ} (h : Lin f) (p x : Δ n) (t : I) :
    f ((ExteriorH.mix p).H (t,x)) = (t:ℝ)*f p + (1-(t:ℝ))*f x := by
  obtain ⟨c,hc⟩ := h
  simp only [hc, ExteriorH.mix, ContinuousMap.coe_mk, Pi.add_apply, Pi.smul_apply,smul_eq_mul,
    add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

lemma Lin.apex {f : Δ m → ℝ} (h : Lin f) (p : Δ m) (s : Cell (Δ m) n)
    (hs : Lin (n := n) (fun x => f (s x))) :
    Lin (n := n+1) (fun x => f ((ExteriorH.mix p).apex s x)) := by
  obtain ⟨c,hc⟩ := hs
  refine ⟨Fin.cons (α := fun _ => ℝ) (f p) c,fun x => ?_⟩
  obtain ⟨⟨t,y⟩,rfl⟩ := join_surj x
  refine (congrArg f ((ExteriorH.mix p).eval s t y)).trans ?_
  refine (h.mix p (s y) t).trans ?_
  have e := hc y
  dsimp only at e
  rw [e]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [joinP, Fin.cons_zero,Fin.cons_succ,Finset.mul_sum,mul_assoc]

lemma center_diff {f : Δ n → ℝ} {r : ℝ} (h : Lin f) (hw : Width f r) (x : Δ n) :
    |f (center n) - f x| ≤ ratio n * r := by
  have hs (i : Fin (n+1)) : |f (center n) - f (stdSimplex.vertex i)| ≤ ratio n*r := by
    let a := fun j : Fin (n+1) => f (stdSimplex.vertex j)
    have hb : f (center n) = (∑ j, a j) / ((n:ℝ)+1) := by
      rw [h.vertex]
      simp only [a,center,stdSimplex.barycenter_apply,Fintype.card_fin,Nat.cast_add,Nat.cast_one,
        ← Finset.mul_sum,div_eq_inv_mul]
    have e : f (center n) - a i = (∑ j, (a j - a i)) / ((n:ℝ)+1) := by
      rw [hb,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      field_simp
    have b : |∑ j, (a j - a i)| ≤ n*r := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, zero_add]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ => r) (fun j _ => abs_le.mpr
        ⟨by linarith [show a i - a j ≤ r from hw _ _], hw _ _⟩)).trans ?_
      simp
    change |f (center n) - a i| ≤ _
    rw [e,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+1),ratio,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right b (by positivity)
  have e : f (center n) - f x =
      ∑ i, x.val i * (f (center n) - f (stdSimplex.vertex i)) := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,x.property.2,one_mul]
    rw [← h.vertex x]
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, x.val i * (ratio n*r) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,abs_of_nonneg (x.property.1 i)]
      exact mul_le_mul_of_nonneg_left (hs i) (x.property.1 i)
    _ = _ := by rw [← Finset.sum_mul,x.property.2,one_mul]

def Every (c : Ch X n) (P : Cell X n → Prop) : Prop := ∀ s ∈ c.support, P s

theorem Every.sum {ι : Type} {f : ι → Ch X n} {t : Finset ι} {P : Cell X n → Prop}
    (h : ∀ i ∈ t, Every (f i) P) : Every (∑ i ∈ t, f i) P := by
  intro s hs
  by_contra h'
  apply Finsupp.mem_support_iff.mp hs
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i hi => by
    by_contra hn
    exact h' (h i hi s (Finsupp.mem_support_iff.mpr hn))

theorem Every.scale {P : Cell X n → Prop} (k : ℤ) (h : Every x P) : Every (k • x) P :=
  fun s hs => h s (Finsupp.mem_support_iff.mpr (fun he =>
    Finsupp.mem_support_iff.mp hs (by simp [he])))

theorem Every.unit {s : Cell X n} {P : Cell X n → Prop} (h : P s) : Every (unitC s) P := by
  intro t ht
  have e : t = s := by simpa [unitC] using ht
  exact e.symm ▸ h

lemma bary_step {P : Cell (Δ (n+1)) (n+1) → Prop}
    (h : ∀ (i : Fin (n+2)) (s : Cell (Δ n) n), s ∈ (bary n).support →
      P ((mix (center (n+1))).apex (s ≫ face i ≫ base (n+1)))) :
    Every (bary (n+1)) P := by
  rw [bary,atom,d_unit,map_sum,map_sum]
  apply Every.sum
  intro i _
  rw [map_smul,op_one,map_smul]
  apply Every.scale
  rw [expand (bary n),map_sum,map_sum]
  apply Every.sum
  intro s hs
  rw [map_smul,push_one,map_smul,Shrink.cone_one]
  exact Every.scale _ (Every.unit (h i s hs))

theorem width_mix {a b c d r : ℝ} (t u : I)
    (hac : a - c ≤ r) (had : a - d ≤ r) (hbc : b - c ≤ r) (hbd : b - d ≤ r) :
    (t:ℝ)*a + (1-(t:ℝ))*b - ((u:ℝ)*c+(1-(u:ℝ))*d) ≤ r := by
  have e : a - ((u:ℝ)*c + (1-(u:ℝ))*d) ≤ r := by
    nlinarith only [mul_le_mul_of_nonneg_left hac u.property.1,
      mul_le_mul_of_nonneg_left had (sub_nonneg.mpr u.property.2)]
  have g : b - ((u:ℝ)*c + (1-(u:ℝ))*d) ≤ r := by
    nlinarith only [mul_le_mul_of_nonneg_left hbc u.property.1,
      mul_le_mul_of_nonneg_left hbd (sub_nonneg.mpr u.property.2)]
  linarith only [mul_le_mul_of_nonneg_left e t.property.1,
    mul_le_mul_of_nonneg_left g (sub_nonneg.mpr t.property.2)]

theorem bary_width {f : Δ n → ℝ} {r : ℝ} (hf : Lin f) (hr : 0 ≤ r) (hw : Width f r) :
    Every (bary n) (fun s => Lin (n := n) (fun x => f (s x)) ∧
      Width (n := n) (fun x => f (s x)) (ratio n * r)) := by
  induction n with
  | zero =>
    rw [bary,atom]
    apply Every.unit
    refine ⟨hf,?_⟩
    intro x y
    rw [Subsingleton.elim x y,sub_self]
    exact mul_nonneg (ratio_nn _) hr
  | succ n ih =>
    apply bary_step
    intro i s hs
    obtain ⟨h₁,h₂⟩ := ih (hf.face i) (fun x y => hw _ _) _ hs
    let w : Cell (Δ (n+1)) n := s ≫ face i ≫ base (n+1)
    refine ⟨hf.apex _ w h₁,?_⟩
    intro x y
    obtain ⟨⟨t,x⟩,rfl⟩ := join_surj x
    obtain ⟨⟨u,y⟩,rfl⟩ := join_surj y
    change f ((mix (center _)).apex w (joinP (t,x))) - f ((mix (center _)).apex w (joinP (u,y))) ≤ _
    erw [Shrink.eval,Shrink.eval,hf.mix,hf.mix]
    apply width_mix
    · rw [sub_self]; exact mul_nonneg (ratio_nn _) hr
    · exact (abs_le.mp (center_diff hf hw (w y))).2
    · linarith [(abs_le.mp (center_diff hf hw (w x))).1]
    have e : ratio n ≤ ratio (n+1) := by
      unfold ratio
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact (h₂ x y).trans (mul_le_mul_of_nonneg_right e hr)

def iter : ℕ → Ch X n →ₗ[ℤ] Ch X n
  | 0 => LinearMap.id
  | k+1 => sd.comp (iter k)

lemma iter_succ (k : ℕ) (c : Ch X n) : iter (k+1) c = sd (iter k c) := rfl

lemma iter_one (k : ℕ) (s : Cell X n) : iter k (unitC s) = push (cm s) (iter k (atom n)) := by
  induction k with
  | zero => exact (push_atom s).symm
  | succ k ih => rw [iter_succ,ih,iter_succ,sd,op_push]

lemma iter_small (n k : ℕ) :
    Every (iter k (atom n)) (fun s => ∀ i : Fin (n+1),
      Lin (n := n) (fun t => (cm s t).val i) ∧
      Width (n := n) (fun t => (cm s t).val i) (ratio n ^ k)) := by
  induction k with
  | zero =>
    change Every (unitC (base n)) _
    apply Every.unit
    intro i
    change Lin (fun t : Δ n => t.val i) ∧ Width (fun t : Δ n => t.val i) (ratio n ^ 0)
    constructor
    · exact ⟨fun j => if j = i then 1 else 0,fun x => by simp⟩
    intro x y
    rw [pow_zero]
    exact (sub_le_self _ (y.property.1 i)).trans (mem_Icc_of_mem_stdSimplex x.property i).2
  | succ k ih =>
    rw [iter_succ,expand (iter k (atom n)),map_sum]
    apply Every.sum
    intro s hs
    rw [map_smul,sd,op_one]
    apply Every.scale
    rw [expand (bary n),map_sum]
    apply Every.sum
    intro t ht
    rw [map_smul,push_one]
    apply Every.scale
    apply Every.unit
    intro i
    rw [pow_succ']
    exact bary_width (ih s hs i).1 (pow_nonneg (ratio_nn n) k) (ih s hs i).2 t ht

open Filter Topology
def Small (A B : Set X) (c : Ch X n) :=
  Every c (fun s => range s ⊆ A ∨ range s ⊆ B)


lemma small_one (ha : IsOpen A) (hb : IsOpen B) {s : Cell X n} (h : range s ⊆ A ∪ B) :
    ∀ᶠ k : ℕ in atTop, Small A B (iter k (unitC s)) := by
  let U : Bool → Set (Δ n) := fun j => cm s ⁻¹' (if j then A else B)
  have hu : ∀ j, IsOpen (U j) := by
    intro j
    exact IsOpen.preimage (cm s).continuous (by split <;> assumption)
  have hc : univ ⊆ ⋃ j, U j := by
    intro x _
    rcases h (show s x ∈ range s from ⟨x,rfl⟩) with hx|hx
    · exact mem_iUnion.mpr ⟨true,hx⟩
    exact mem_iUnion.mpr ⟨false,hx⟩
  obtain ⟨δ,hδ,hd⟩ := lebesgue_number_lemma_of_metric isCompact_univ hu hc
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (ratio_nn n)
    (ratio_lt n)).eventually_lt_const hδ] with k hk
  rw [iter_one,expand (iter k (atom n)),map_sum]
  apply Every.sum
  intro t ht
  rw [map_smul,push_one]
  apply Every.scale
  apply Every.unit
  obtain ⟨j,hj⟩ := hd (cm t (center n)) (mem_univ _)
  have sub : range (t ≫ TopCat.ofHom (cm s)) ⊆ (if j then A else B) := by
    rintro _ ⟨x,rfl⟩
    apply hj (show cm t x ∈ Metric.ball (cm t (center n)) δ from ?_)
    rw [Metric.mem_ball,Subtype.dist_eq]
    apply lt_of_le_of_lt _ hk
    apply (dist_pi_le_iff (pow_nonneg (ratio_nn n) _)).mpr
    intro i
    rw [Real.dist_eq,abs_le]
    have hw := (iter_small n k t ht i).2
    exact ⟨neg_le_sub_iff_le_add.mpr (by linarith [hw (center n) x]),hw x (center n)⟩
  cases j
  · exact .inr sub
  exact .inl sub

lemma small_iter (ha : IsOpen A) (hb : IsOpen B) (h : On (A ∪ B) x) :
    ∀ᶠ k : ℕ in atTop, Small A B (iter k x) := by
  have hl : ∀ᶠ k : ℕ in atTop, ∀ s ∈ x.support, Small A B (iter k (unitC s)) :=
    (eventually_all_finset x.support).2 fun s hs => small_one ha hb
      (h s (Finsupp.mem_support_iff.mp hs))
  filter_upwards [hl] with k hk
  rw [expand x,map_sum]
  apply Every.sum
  intro s hs
  rw [map_smul]
  exact Every.scale _ (hk s hs)

def Split (A B : Set X) (c : Ch X n) := ∃ u v, On A u ∧ On B v ∧ c = u + v

theorem Small.split {c : Ch X n} (h : Small A B c) : Split A B c := by
  classical
  let u := c.filter (fun s : Cell X n => range s ⊆ A)
  refine ⟨u,c-u,?_,?_,by abel⟩
  · intro s hs
    by_contra hn
    simp [u,hn] at hs
  intro s hs
  by_cases ha : range s ⊆ A
  · simp [u,ha] at hs
  exact (h s (Finsupp.mem_support_iff.mpr (by simpa [u,ha] using hs))).resolve_left ha

lemma Split.apply_op {c : Ch X n} (h : Split A B c) (p : Ch (Δ n) m) :
    Split A B (op p c) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  exact ⟨_,_,hu.op_map _,hv.op_map _,map_add _ _ _⟩

lemma Split.zero : Split A B (0 : Ch X n) := ⟨0,0,.zero,.zero,(add_zero _).symm⟩
lemma Split.iterate (k : ℕ) (h : Split A B x) : Split A B (iter k x) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.apply_op _

lemma d_iter (k : ℕ) (c : Ch X (n+1)) : d (iter k c) = iter k (d c) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter_succ,d_sd,ih,iter_succ]

def Refined (A B : Set X) (c : Ch X n) :=
  ∃ u v w, On A u ∧ On B v ∧ On (A ∪ B) w ∧ c = u + v + d w

lemma On.iterate (k : ℕ) (h : On A x) : On A (iter k x) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.op_map _

theorem refine_cover (ha : IsOpen A) (hb : IsOpen B) {c : Ch X (n+1)}
    (hc : On (A ∪ B) c) (hd : Split A B (d c)) : Refined A B c := by
  obtain ⟨k,hk⟩ := (small_iter ha hb hc).exists
  have hh : Refined A B (iter k c) := by
    obtain ⟨u,v,hu,hv,he⟩ := hk.split
    exact ⟨u,v,0,hu,hv,.zero,by rw [map_zero,add_zero,he]⟩
  clear hk
  induction k with
  | zero => exact hh
  | succ k ih =>
    apply ih
    rw [iter_succ] at hh
    obtain ⟨u,v,w,hu,hv,hw,he⟩ := hh
    have h : Split A B (d (iter k c)) := by rw [d_iter]; exact hd.iterate _
    obtain ⟨a,b,ha',hb',eq⟩ := h.apply_op (prism n)
    refine ⟨u+a,v+b,w+hom (iter k c),hu.add ha',hv.add hb',hw.add ((hc.iterate k).op_map _),?_⟩
    change hom (d (iter k c)) = _ at eq
    rw [map_add, homotopy,he,eq]
    abel

lemma On.both (h : On A x) (hb : On B x) : On (A ∩ B) x :=
  fun s hs => Set.subset_inter (h s hs) (hb s hs)
lemma On.left (h : On (A ∩ B) x) : On A x := h.mono inter_subset_left
lemma On.right (h : On (A ∩ B) x) : On B x := h.mono inter_subset_right

def Bounds (A : Set X) (c : Ch X n) := ∃ w, On A w ∧ d w = c
def Acyclic (A : Set X) (n : ℕ) :=
  ∀ c : Ch X (n+1), On A c → d c = 0 → Bounds A c

def Generates (A : Set X) (n : ℕ) :=
  ∃ g : Ch X (n+1), On A g ∧ d g = 0 ∧ ∀ c : Ch X (n+1), On A c → d c = 0 →
    ∃! k : ℤ, Bounds A (c - k • g)

-- 在链层面证明 Mayer–Vietoris 所需的消失性和生成元传递。

lemma Bounds.mono (h : Bounds A x) (e : A ⊆ B) : Bounds B x := by
  obtain ⟨w,hw,rfl⟩ := h
  exact ⟨w,hw.mono e,rfl⟩
lemma Bounds.add (h : Bounds A x) (k : Bounds A y) : Bounds A (x+y) := by
  obtain ⟨w,hw,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := k
  exact ⟨w+v,hw.add hv,map_add _ _ _⟩
lemma Bounds.sub (h : Bounds A x) (k : Bounds A y) : Bounds A (x-y) := by
  obtain ⟨w,hw,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := k
  exact ⟨w-v,hw.sub hv,map_sub _ _ _⟩
lemma Bounds.smul (k : ℤ) (h : Bounds A x) : Bounds A (k • x) := by
  obtain ⟨w,hw,rfl⟩ := h
  exact ⟨_,hw.smul k,map_smul _ _ _⟩

def Fill (A : Set X) (n : ℕ) (Z : Ch X n → Prop) :=
  ∀ c, On A c → Z c → Bounds A c
def Gen (A : Set X) (n : ℕ) (Z : Ch X n → Prop) :=
  ∃ g, On A g ∧ Z g ∧ ∀ c, On A c → Z c → ∃! k : ℤ, Bounds A (c - k • g)
abbrev Red (A : Set X) := Fill A 0 (fun x => aug x = 0)

theorem bounds_iff (ha : IsOpen A) (hb : IsOpen B) (fa : Acyclic A n) (fb : Acyclic B n)
    {u v : Ch X (n+1)} (hu : On A u) (hv : On B v) (e : d (u+v) = 0) :
    Bounds (A ∪ B) (u+v) ↔ Bounds (A ∩ B) (d u) := by
  constructor
  · rintro ⟨w,hw,he⟩
    obtain ⟨a,b,t,ha',hb',_,rfl⟩ := refine_cover ha hb hw ⟨u,v,hu,hv,he⟩
    rw [map_add,dd,add_zero,map_add] at he
    have h : u - d a = d b - v := by linear_combination (norm := abel) -he
    refine ⟨u-d a,(hu.sub ha'.boundary).both ?_,by rw [map_sub,dd,sub_zero]⟩
    rw [h]; exact hb'.boundary.sub hv
  · rintro ⟨w,hw,he⟩
    have h₁ := fa (u-w) (hu.sub hw.left) (by rw [map_sub,he,sub_self])
    have h₂ := fb (w+v) (hw.right.add hv) (by rw [map_add,he,← map_add,e])
    simpa only [← add_assoc,sub_add_cancel] using
      ((h₁.mono (subset_union_left (t := B))).add (h₂.mono subset_union_right))

lemma inter_d {u v : Ch X (n+1)} (hu : On A u) (hv : On B v) (e : d (u+v) = 0) :
    On (A ∩ B) (d u) := by
  apply hu.boundary.both
  rw [map_add] at e
  rw [eq_neg_of_add_eq_zero_left e,← zero_sub (d v)]
  exact On.zero.sub hv.boundary

theorem ac_union (ha : IsOpen A) (hb : IsOpen B) (fa : Acyclic A n) (fb : Acyclic B n)
    {Z : Ch X n → Prop} (z : ∀ w, Z (d w)) (f : Fill (A ∩ B) n Z) : Acyclic (A ∪ B) n := by
  intro c hc ec
  obtain ⟨u,v,w,hu,hv,hw,rfl⟩ := refine_cover ha hb hc (ec.symm ▸ Split.zero)
  rw [map_add,dd,add_zero] at ec
  exact ((bounds_iff ha hb fa fb hu hv ec).mpr (f _ (inter_d hu hv ec) (z _))).add ⟨w,hw,rfl⟩

theorem gen_union (ha : IsOpen A) (hb : IsOpen B) (fa : Acyclic A n) (fb : Acyclic B n)
    {Z : Ch X n → Prop} (z : ∀ w, Z (d w)) (fa' : Fill A n Z) (fb' : Fill B n Z)
    (g : Gen (A ∩ B) n Z) : Generates (A ∪ B) n := by
  obtain ⟨p,hp,ep,hg⟩ := g
  obtain ⟨a,ha',ea⟩ := fa' p hp.left ep
  obtain ⟨b,hb',eb⟩ := fb' p hp.right ep
  refine ⟨a-b,(ha'.mono subset_union_left).sub (hb'.mono subset_union_right),
    by rw [map_sub,ea,eb,sub_self],?_⟩
  intro c hc ec
  obtain ⟨u,v,w,hu,hv,hw,rfl⟩ := refine_cover ha hb hc (ec.symm ▸ Split.zero)
  rw [map_add,dd,add_zero] at ec
  refine (existsUnique_congr (fun k => ?_)).mp (hg _ (inter_d hu hv ec) (z _))
  have eq : u + v + d w - k • (a - b) = u - k • a + (v + k • b) + d w := by
    rw [smul_sub]; abel
  have he : d (u-k • a + (v+k • b)) = 0 := by
    rw [map_add] at ec
    rw [map_add,map_sub,map_add,map_smul,map_smul,ea,eb]
    rw [show d u - k • p + (d v + k • p) = d u + d v by abel]
    exact ec
  have h := bounds_iff ha hb fa fb (hu.sub (ha'.smul k)) (hv.add (hb'.smul k)) he
  rw [map_sub,map_smul,ea] at h
  rw [eq,← h]
  have hd : Bounds (A ∪ B) (d w) := ⟨w,hw,rfl⟩
  exact ⟨fun hh => hh.add hd, fun hh => by simpa using hh.sub hd⟩

lemma On.empty (h : On (∅ : Set X) x) : x = 0 := by
  ext s
  by_contra e
  exact h s e ⟨center n,rfl⟩

theorem ac_disjoint (ha : IsOpen A) (hb : IsOpen B) (fa : Acyclic A n) (fb : Acyclic B n)
    (hd : Disjoint A B) : Acyclic (A ∪ B) n := by
  apply ac_union ha hb fa fb (Z := fun _ => True) (fun _ => trivial)
  intro c hc _
  rw [Set.disjoint_iff_inter_eq_empty.mp hd] at hc
  exact ⟨0,.zero,by rw [hc.empty,map_zero]⟩

theorem gen_disjoint (ha : IsOpen A) (hb : IsOpen B) (fa : Red A) (fb : Red B)
    (hd : Disjoint A B) (ne : A.Nonempty) (ne' : B.Nonempty) :
    Gen (A ∪ B) 0 (fun x => aug x = 0) := by
  obtain ⟨a,ha'⟩ := ne
  obtain ⟨b,hb'⟩ := ne'
  let u := unitC (Shrink.pt a)
  let v := unitC (Shrink.pt b)
  have hu : On A u := On.one (by rintro _ ⟨x,rfl⟩; exact ha')
  have hv : On B v := On.one (by rintro _ ⟨x,rfl⟩; exact hb')
  have eu : aug u = 1 := aug_unit _
  have ev : aug v = 1 := aug_unit _
  refine ⟨u-v,(hu.mono subset_union_left).sub (hv.mono subset_union_right),
    by dsimp only; rw [map_sub,eu,ev,sub_self],?_⟩
  intro c hc ec
  have hs : Small A B c := by
    intro s hs
    have e : range s ⊆ {s default} := by
      rintro _ ⟨x,rfl⟩
      rw [Subsingleton.elim x default]; rfl
    exact (hc s (Finsupp.mem_support_iff.mp hs) ⟨default,rfl⟩).imp
      (fun h => e.trans (singleton_subset_iff.mpr h)) (fun h => e.trans (singleton_subset_iff.mpr h))
  obtain ⟨x,y,hx,hy,rfl⟩ := hs.split
  rw [map_add] at ec
  have eq (k : ℤ) : x+y-k • (u-v) = x-k • u + (y+k • v) := by rw [smul_sub]; abel
  refine ⟨aug x,?_,?_⟩
  · dsimp only; rw [eq]
    exact ((fa _ (hx.sub (hu.smul _)) (by simp [eu])).mono subset_union_left).add
      ((fb _ (hy.add (hv.smul _)) (by simp [ev,add_comm,ec])).mono subset_union_right)
  intro k hk
  rw [eq] at hk
  obtain ⟨w,hw,eh⟩ := hk
  obtain ⟨p,q,t,hp,hq,_,rfl⟩ := refine_cover ha hb hw
    ⟨_,_,hx.sub (hu.smul k),hy.add (hv.smul k),eh⟩
  rw [map_add,dd,add_zero,map_add] at eh
  have e : x-k • u-d p = d q-(y+k • v) := by
    rw [sub_eq_sub_iff_add_eq_add,add_comm (d q),← eh]
  have hz := ((hx.sub (hu.smul k)).sub hp.boundary).both
    (show On B (x-k • u-d p) by rw [e]; exact hq.boundary.sub (hy.add (hv.smul _)))
  rw [Set.disjoint_iff_inter_eq_empty.mp hd] at hz
  have h := congrArg aug hz.empty
  simp [eu] at h; omega

theorem On.all (c : Ch X n) : On univ c := fun _ _ => subset_univ _
theorem On.incl (A : Set X) (c : Ch A n) : On A (push (ExteriorH.incl A) c) :=
  (On.all c).map (fun x _ => x.property)

theorem ac_shrink (h : Shrink A) (n : ℕ) : Acyclic A n := by
  intro c hc ec
  obtain ⟨v,rfl⟩ := hc.lift
  have e : d v = 0 := push_inj (f := incl A) Subtype.val_injective
    (by rw [push_d,ec,map_zero])
  refine ⟨_,On.incl A (h.cone v),?_⟩
  rw [← push_d,h.boundary,e,map_zero,sub_zero]

theorem red_shrink (h : Shrink A) : Red A := by
  intro c hc ec
  obtain ⟨v,rfl⟩ := hc.lift
  have e : aug v = 0 := by
    have eq : aug (push (incl A) v) = aug v := by
      rw [expand v]
      simp only [map_sum,map_smul,push_one,aug_unit]
    exact eq.symm.trans ec
  refine ⟨_,On.incl A (h.cone v),?_⟩
  rw [← push_d,h.boundary_zero,e,zero_smul,sub_zero]

-- 逐次添加半球，计算三维球面和开实心环面的同调。

open Metric NormedSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {V : Type} [TopologicalSpace V]
abbrev US (E : Type) [NormedAddCommGroup E] := ↥(Metric.sphere (0:E) 1)

def Region (f : US E × V → X) (U : Set E) : Set X :=
  f '' {p | p.1.val ∈ U}

lemma region_open {f : US E × V → X} (hf : IsOpenEmbedding f) {U : Set E} (h : IsOpen U) :
    IsOpen (Region f U) :=
  hf.isOpenMap _ (h.preimage continuous_fst.subtype_val)

lemma region_inter {f : US E × V → X} (hf : IsOpenEmbedding f) (U W : Set E) :
    Region f U ∩ Region f W = Region f (U ∩ W) :=
  (Set.image_inter hf.injective).symm

lemma region_union (f : US E × V → X) (U W : Set E) :
    Region f U ∪ Region f W = Region f (U ∪ W) := by unfold Region; rw [← Set.image_union]; rfl

def NormCone (U : Set E) :=
  0 ∉ U ∧ ∀ x ∈ U, ∀ t : ℝ, 0 < t → t • x ∈ U

lemma NormCone.unit {U : Set E} (h : NormCone U) {x : E} (hx : x ∈ U) :
    normalize x ∈ U ∧ ‖normalize x‖ = 1 := by
  have hn : x ≠ 0 := fun e => h.1 (e ▸ hx)
  exact ⟨h.2 _ hx _ (inv_pos.mpr (norm_pos_iff.mpr hn)),norm_normalize hn⟩

def region_contract {f : US E × V → X} (hf : IsOpenEmbedding f) (v : Shrink V)
    {U : Set E} (h : NormCone U) {p : E} (hp : p ∈ U)
    (hs : ∀ x ∈ U, ∀ t : I, (1-(t:ℝ)) • x + (t:ℝ) • p ∈ U) :
    Shrink (Region f U) := by
  let g : Region f U → US E × V := fun x => x.property.choose
  have hg (x : Region f U) : (g x).1.val ∈ U ∧ f (g x) = x.val := x.property.choose_spec
  have cg : Continuous g := hf.isInducing.continuous_iff.mpr (by
    rw [show f ∘ g = Subtype.val from funext fun x => (hg x).2]
    exact continuous_subtype_val)
  let D := Region f U
  let w (a : I × D) := (1-(a.1:ℝ)) • (g a.2).1.val + (a.1:ℝ) • p
  have hw (a : I × D) : w a ∈ U := hs _ (hg a.2).1 a.1
  have cw : Continuous w :=
    ((continuous_const.sub continuous_fst.subtype_val).smul
      (cg.comp continuous_snd).fst.subtype_val).add (continuous_fst.subtype_val.smul continuous_const)
  let z : I × D → US E := fun a => ⟨normalize (w a),mem_sphere_zero_iff_norm.mpr
    (h.unit (hw a)).2⟩
  have cz : Continuous z := by
    refine Continuous.subtype_mk ?_ _
    exact (cw.norm.inv₀ (fun a => norm_ne_zero_iff.mpr (fun e => h.1 (e ▸ hw a)))).smul cw
  let y : I × D → US E × V := fun a => (z a,v.H (a.1,(g a.2).2))
  have cy : Continuous y := cz.prodMk (v.H.continuous.comp
    (continuous_fst.prodMk (cg.comp continuous_snd).snd))
  let q : US E := ⟨normalize p,mem_sphere_zero_iff_norm.mpr (h.unit hp).2⟩
  refine ⟨⟨f (q,v.p),⟨(q,v.p),(h.unit hp).1,rfl⟩⟩,
    ⟨fun a => ⟨f (y a),⟨y a,(h.unit (hw a)).1,rfl⟩⟩,(hf.continuous.comp cy).subtype_mk _⟩,?_,?_⟩
  · intro x
    apply Subtype.ext
    change f (y (0,x)) = x.val
    have hx : ‖(g x).1.val‖ = 1 := mem_sphere_zero_iff_norm.mp (g x).1.property
    have he : y (0,x) = g x := by
      refine Prod.ext (Subtype.ext ?_) (v.start _)
      simp [y,z,w,normalize_eq_self_of_norm_eq_one hx]
    rw [he,(hg x).2]
  intro x
  apply Subtype.ext
  change f (y (1,x)) = f (q,v.p)
  exact congrArg f (Prod.ext (Subtype.ext (by simp [y,z,w,q])) (v.stop _))

def Joins (S T : Set X) : Prop := ∃ A B : Set X, IsOpen A ∧ IsOpen B ∧
    Nonempty (Shrink A) ∧ Nonempty (Shrink B) ∧ S = A ∪ B ∧ T = A ∩ B

lemma Joins.bottom (h : Joins A ∅) : Gen A 0 (fun x => aug x = 0) ∧ ∀ k, Acyclic A k := by
  obtain ⟨a,b,ha,hb,⟨u⟩,⟨v⟩,rfl,he⟩ := h
  have d : Disjoint a b := Set.disjoint_iff_inter_eq_empty.mpr he.symm
  exact ⟨gen_disjoint ha hb (red_shrink u) (red_shrink v) d ⟨_,u.p.property⟩ ⟨_,v.p.property⟩,
    fun k => ac_disjoint ha hb (ac_shrink u k) (ac_shrink v k) d⟩

lemma Joins.first (h : Joins A B) (g : Gen B 0 (fun x => aug x = 0)) : Generates A 0 := by
  obtain ⟨a,b,ha,hb,⟨u⟩,⟨v⟩,rfl,rfl⟩ := h
  exact gen_union ha hb (ac_shrink u 0) (ac_shrink v 0) aug_d (red_shrink u) (red_shrink v) g

lemma Joins.succ (h : Joins A B) (g : Generates B n) : Generates A (n+1) := by
  obtain ⟨a,b,ha,hb,⟨u⟩,⟨v⟩,rfl,rfl⟩ := h
  exact gen_union ha hb (ac_shrink u _) (ac_shrink v _) (Z := fun x => d x = 0) dd
    (ac_shrink u n) (ac_shrink v n) g
lemma Joins.ac (h : Joins A B) (g : Acyclic B n) : Acyclic A (n+1) := by
  obtain ⟨a,b,ha,hb,⟨u⟩,⟨v⟩,rfl,rfl⟩ := h
  exact ac_union ha hb (ac_shrink u _) (ac_shrink v _) (Z := fun x => d x = 0) dd g

theorem joins_region {f : US E × V → X} (hf : IsOpenEmbedding f) (v : Shrink V)
    {U : Set E} (hu : IsOpen U) (h : NormCone U) (l : E →L[ℝ] ℝ) (p : E) (hp : 0 < l p)
    (hs : ∀ x ∈ U, ∀ r : ℝ, x + r • p ∈ U) :
    Joins (Region f {x | l x ≠ 0 ∨ x ∈ U}) (Region f U) := by
  let D (a : ℝ) := {x | 0 < a * l x ∨ x ∈ U}
  have make (a : ℝ) (ha : a ≠ 0) : IsOpen (Region f (D a)) ∧ Nonempty (Shrink (Region f (D a))) := by
    have hd : IsOpen (D a) := (isOpen_lt continuous_const (continuous_const.mul l.continuous)).union hu
    have hn : NormCone (D a) := by
      refine ⟨fun e => ?_,?_⟩
      · exact e.elim (by simp) h.1
      intro x hx t ht
      rcases hx with hx|hx
      · left
        rw [map_smul,smul_eq_mul,mul_left_comm]
        exact mul_pos ht hx
      exact .inr (h.2 _ hx _ ht)
    have hap : 0 < a*l (a • p) := by
      rw [map_smul,smul_eq_mul,← mul_assoc]
      exact mul_pos (mul_self_pos.mpr ha) hp
    refine ⟨region_open hf hd,⟨region_contract hf v hn (show a • p ∈ D a from .inl hap) ?_⟩⟩
    intro x hx t
    rcases t.property.2.eq_or_lt with e|e
    · simp only [e,sub_self,zero_smul,one_smul,zero_add]
      exact .inl hap
    rcases hx with hx|hx
    · left
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_add,
        mul_left_comm a (1-(t:ℝ)),mul_left_comm a (t:ℝ)]
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr e) hx) (mul_nonneg t.property.1 hap.le)
    right
    rw [smul_smul]
    exact hs _ (h.2 x hx _ (sub_pos.mpr e)) _
  obtain ⟨oa,sa⟩ := make 1 one_ne_zero
  obtain ⟨ob,sb⟩ := make (-1) (by norm_num)
  refine ⟨_,_,oa,ob,sa,sb,?_,?_⟩
  · rw [region_union]
    congr 1
    ext x
    simp only [D,mem_setOf_eq,Set.mem_union,one_mul,neg_one_mul]
    grind
  rw [region_inter hf]
  congr 1
  ext x
  simp only [D,mem_setOf_eq,Set.mem_inter_iff,one_mul,neg_one_mul]
  constructor
  · exact fun hx => ⟨.inr hx,.inr hx⟩
  rintro ⟨h₁|h₁,h₂|h₂⟩ <;> first | assumption | linarith

theorem region_all {f : US E × V → X} {U : Set E} (h : ∀ x : E, x ≠ 0 → x ∈ U) :
    Region f U = range f := by
  apply Set.Subset.antisymm (image_subset_range _ _)
  rintro _ ⟨p,rfl⟩
  exact ⟨p,h p.1 (ne_of_mem_sphere p.1.property one_ne_zero),rfl⟩

abbrev R4 := EuclideanSpace ℝ (Fin 4)
def levels (n : ℕ) : Set R4 := {x | ∃ i : Fin 4, i.val < n ∧ x i ≠ 0}

lemma level_join {f : US R4 × V → X} (hf : IsOpenEmbedding f) (v : Shrink V)
    (n : ℕ) (hn : n < 4) : Joins (Region f (levels (n+1))) (Region f (levels n)) := by
  let i : Fin 4 := ⟨n,hn⟩
  let l : R4 →L[ℝ] ℝ := EuclideanSpace.proj i
  have he : levels (n+1) = {x | l x ≠ 0 ∨ x ∈ levels n} := by
    ext x
    constructor
    · rintro ⟨j,hj,hx⟩
      by_cases h : j = i
      · subst j; exact .inl hx
      exact .inr ⟨j,by have hne : j.val ≠ n := fun e => h (Fin.ext e); omega,hx⟩
    rintro (h|⟨j,hj,hx⟩)
    · exact ⟨i,by simp [i],h⟩
    exact ⟨j,by omega,hx⟩
  rw [he]
  apply joins_region hf v _ _ l (EuclideanSpace.single i 1)
  · simp [l,EuclideanSpace.single_apply]
  · rintro x ⟨j,hj,hx⟩ r
    have h : j ≠ i := by intro h; subst j; exact (lt_irrefl n) hj
    refine ⟨j,hj,?_⟩
    simpa [EuclideanSpace.single_apply,h,h.symm] using hx
  · apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨j,hj,hx⟩
    filter_upwards [((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousAt
      (x := x)).eventually_ne hx] with y hy
    exact ⟨j,hj,hy⟩
  refine ⟨by simp [levels],?_⟩
  rintro x ⟨j,hj,hx⟩ r hr
  exact ⟨j,hj,by simpa using mul_ne_zero hr.ne' hx⟩

theorem sphere_gen : Generates (univ : Set Sphere) 2 := by
  let e : Sphere ≃ₜ US R4 := onePointEquivSphereOfFinrankEq (by simp [Space])
  let f := (Homeomorph.prodUnique (US R4) Unit).trans e.symm
  let v : Shrink Unit := ⟨(), ContinuousMap.const _ (),fun _ => rfl,fun _ => rfl⟩
  have h := level_join f.isOpenEmbedding v
  have h0 : Region f (levels 0) = ∅ := by simp [Region,levels]
  have h4 : Region f (levels 4) = univ := by
    refine (region_all ?_).trans f.surjective.range_eq
    intro x hx
    by_contra hn
    apply hx
    ext i
    by_contra hi
    exact hn ⟨i,i.isLt,hi⟩
  have h1 := h 0 (by decide)
  rw [h0] at h1
  rw [← h4]
  exact (h 3 (by decide)).succ ((h 2 (by decide)).succ ((h 1 (by decide)).first h1.bottom.1))

abbrev Disk := ↥(ball (0 : ℂ) 2)
def diskShrink : Shrink Disk where
  p := ⟨0,by simp⟩
  H := ⟨fun a => ⟨(1-(a.1:ℝ)) • a.2.val,by
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr a.1.property.2)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (by linarith [a.1.property.1]))
      (by simpa only [mem_ball,dist_zero_right] using a.2.property)⟩,
    by apply Continuous.subtype_mk; exact (continuous_const.sub continuous_fst.subtype_val).smul continuous_snd.subtype_val⟩
  start x := by apply Subtype.ext; simp
  stop x := by apply Subtype.ext; simp

theorem solid_ac {tube : TubeDomain → Sphere} (ht : IsOpenEmbedding tube) (k : ℕ) :
    Acyclic (range tube) (k+1) := by
  let f : US ℂ × Disk → Sphere := tube
  have hf : IsOpenEmbedding f := ht
  have h := joins_region hf diskShrink isOpen_empty
    (by exact ⟨by simp, by simp⟩) Complex.reCLM 1 (by simp) (by simp)
  let U := {x : ℂ | x.re ≠ 0}
  have h₀ : Joins (Region f U) ∅ := by
    simpa [U,Region] using h
  have hn : NormCone U := by
    refine ⟨by simp [U],fun x hx t ht => ?_⟩
    change x.re ≠ 0 at hx
    simpa [U] using mul_ne_zero ht.ne' hx
  have h₁ := joins_region hf diskShrink
    (isOpen_ne_fun Complex.continuous_re continuous_const) hn Complex.imCLM Complex.I
    (by simp) (by intro x hx t; simpa [U] using hx)
  have hall : Region f {x | Complex.imCLM x ≠ 0 ∨ x ∈ U} = range tube := by
    apply region_all (f := f)
    intro x hx
    simp only [U,mem_setOf_eq,Complex.imCLM_apply]
    contrapose! hx
    exact Complex.ext hx.2 hx.1
  rw [hall] at h₁
  exact h₁.ac (h₀.bottom.2 k)

-- 在整个空间中计算相对链
def RB (A B : Set X) (c : Ch X 3) :=
  ∃ w : Ch X 4, On A w ∧ On (A ∩ B) (c - d w)

theorem refine_wide {C : Set X} {c : Ch X (n+1)} (ha : IsOpen A) (hb : IsOpen B)
    (h : A ∪ B = univ) (hbc : B ⊆ C) (hd : Split A C (d c)) : Refined A C c := by
  obtain ⟨k,hk⟩ := (small_iter ha hb (show On (A ∪ B) c by rw [h]; exact On.all _)).exists
  have hh : Refined A C (iter k c) := by
    obtain ⟨u,v,hu,hv,he⟩ := hk.split
    exact ⟨u,v,0,hu,hv.mono hbc,.zero,by rw [map_zero,add_zero,he]⟩
  clear hk
  induction k with
  | zero => exact hh
  | succ k ih =>
    apply ih
    rw [iter_succ] at hh
    obtain ⟨u,v,w,hu,hv,hw,he⟩ := hh
    have hl : Split A C (d (iter k c)) := by rw [d_iter]; exact hd.iterate _
    obtain ⟨a,b,ha',hb',eq⟩ := hl.apply_op (prism n)
    have ht : A ∪ C = univ := Set.eq_univ_of_univ_subset (h ▸ Set.union_subset_union_right A hbc)
    refine ⟨u+a,v+b,w+hom (iter k c),hu.add ha',hv.add hb',by rw [ht]; exact On.all _,?_⟩
    change hom (d (iter k c)) = _ at eq
    rw [map_add, homotopy,he,eq]
    abel

theorem pinch_same {K T : Set X} (hk : IsClosed K) (ht : IsOpen T) (hkt : K ⊆ T)
    (f : C(X,X)) (hfix : EqOn f id Kᶜ) (hm : MapsTo f T T) (hac : Acyclic T 2)
    {x : Ch X 3} (e : d x = 0) : Bounds univ (push f x - x) := by
  have hu : Kᶜ ∪ T = univ := Set.eq_univ_of_forall fun z => or_iff_not_imp_left.mpr
    (fun hn => hkt (not_not.mp hn))
  have hx : On (Kᶜ ∪ T) x := by rw [hu]; exact On.all _
  obtain ⟨a,b,w,ha,hb,_,rfl⟩ := refine_cover hk.isOpen_compl ht hx (e.symm ▸ Split.zero)
  rw [map_add,dd,add_zero,map_add] at e
  have hdb : d b = -d a := eq_neg_of_add_eq_zero_right e
  have hz : d (push f b - b) = 0 := by
    rw [map_sub, ← push_d,hdb,map_neg,push_id hfix ha.boundary,sub_self]
  have hbound := (hac _ ((hb.map hm).sub hb) hz).mono (subset_univ T)
  rw [map_add,map_add,push_id hfix ha,push_d,
    show a + push f b + d (push f w) - (a+b+d w) =
      push f b-b + d (push f w-w) by rw [map_sub]; abel]
  exact hbound.add ⟨_,On.all _,rfl⟩

def RelativeGen (A K : Set X) := ∃ g : Ch X 3, On A g ∧ On (A ∩ K) (d g) ∧
  ∀ x : Ch X 3, On A x → On (A ∩ K) (d x) → ∃! k : ℤ, RB A K (x - k • g)

theorem rb_iff {K T U : Set X} (hu : IsOpen U) (hb : IsOpen B)
    (hub : U ∪ B = univ) (hbk : B ⊆ K) (hau : A ⊆ U) (hkt : K ⊆ T)
    (P : C(X,X)) (hfix : EqOn P id A) (pu : MapsTo P U A) (pk : MapsTo P K K)
    (ac : Acyclic T 2) {a b : Ch X 3} (ha : On A a) (h : On K b) (e : d (a+b) = 0) :
    RB A K a ↔ Bounds univ (a+b) := by
  constructor
  · rintro ⟨w,hw,he⟩
    have hh := ac (a - d w + b) ((he.right.add h).mono hkt)
      (by rw [map_add,map_sub,dd,sub_zero,← map_add,e])
    rw [show a+b = a-d w+b+d w by abel]
    exact (hh.mono (subset_univ _)).add ⟨w,On.all _,rfl⟩
  rintro ⟨w,_,he⟩
  obtain ⟨u,v,t,hw,hv,_,rfl⟩ := refine_wide hu hb hub hbk (c := w) ⟨a,b,ha.mono hau,h,he⟩
  rw [map_add,dd,add_zero,map_add] at he
  have hd : a - d u = d v - b := by linear_combination (norm := abel) -he
  refine ⟨_,hw.map pu,(ha.sub (hw.map pu).boundary).both ?_⟩
  have hk : On K (a - d u) := hd.symm ▸ (hv.boundary.sub h)
  simpa only [map_sub,push_d,push_id hfix ha] using hk.map pk

theorem relative_gen {K T U : Set X} (hu : IsOpen U) (hb : IsOpen B)
    (hub : U ∪ B = univ) (hbk : B ⊆ K) (hau : A ⊆ U) (hk : IsClosed K)
    (ht : IsOpen T) (hkt : K ⊆ T) (hca : Kᶜ ⊆ A)
    (P : C(X,X)) (hfix : EqOn P id A) (pu : MapsTo P U A) (pk : MapsTo P K K)
    (pt : MapsTo P T T) (ac₂ : Acyclic K 1) (ac₃ : Acyclic T 2)
    (gen : Generates (univ : Set X) 2) : RelativeGen A K := by
  obtain ⟨G,_,e,hG⟩ := gen
  obtain ⟨u,v,w,hu',hv,_,rfl⟩ := refine_wide hu hb hub hbk (c := G) (e.symm ▸ Split.zero)
  rw [map_add,dd,add_zero] at e
  have hg := hu'.map pu
  have hf := hv.map pk
  have ed : d (push P u + push P v) = 0 := by rw [← map_add,← push_d,e,map_zero]
  have same := pinch_same hk ht hkt P (hfix.mono hca) pt ac₃ e
  have h : Bounds univ ((push P u + push P v) - (u+v+d w)) := by
    rw [← map_add,← sub_sub]
    exact same.sub ⟨w,On.all _,rfl⟩
  refine ⟨_,hg,inter_d hg hf ed,?_⟩
  intro a ha had
  obtain ⟨b,hb',eb⟩ := ac₂ (-d a) (by rw [← zero_sub]; exact On.zero.sub had.right)
    (by rw [map_neg,dd,neg_zero])
  have eab : d (a+b) = 0 := by rw [map_add,eb,add_neg_cancel]
  refine (existsUnique_congr (fun k => ?_)).mp (hG _ (On.all _) eab)
  have eq : a - k • push P u + (b - k • push P v) = a+b - k • (push P u + push P v) := by
    rw [smul_add]; abel
  have hh := rb_iff hu hb hub hbk hau hkt P hfix pu pk ac₃
    (ha.sub (hg.smul k)) (hb'.sub (hf.smul k)) (by rw [eq,map_sub,map_smul,eab,ed,smul_zero,sub_zero])
  rw [hh,eq]
  constructor
  · intro H
    convert H.sub (h.smul k) using 1
    rw [smul_sub]; abel
  · intro H
    convert H.add (h.smul k) using 1
    rw [smul_sub]; abel

lemma on_preimage {f : C(X,Y)} (h : Function.Injective f) {D : Set Y} (hx : On D (push f x)) :
    On (f ⁻¹' D) x := by
  classical
  let F : Cell X n → Cell Y n := fun s => s ≫ TopCat.ofHom f
  have hi : Function.Injective F := by
    intro s t e
    ext p
    exact h (congrArg (fun q : Cell Y n => q p) e)
  have eq : push f x = x.mapDomain F := by
    rw [expand x,map_sum,Finsupp.mapDomain_finsetSum]
    simp only [map_smul,push_one]
    simp only [unitC,Finsupp.smul_single,Finsupp.mapDomain_single]
    rfl
  rintro s hs _ ⟨p,rfl⟩
  exact hx (F s) (by rwa [eq,Finsupp.mapDomain_apply hi]) ⟨p,rfl⟩

lemma retract_ac {K T : Set X} (hkt : K ⊆ T) (ac : Acyclic T 1)
    (q : C(T,X)) (hm : MapsTo q univ K) (he : EqOn q (incl T) ((incl T) ⁻¹' K)) :
    Acyclic K 1 := by
  intro a ha e
  obtain ⟨w,hw,ew⟩ := ac a (ha.mono hkt) e
  obtain ⟨v,rfl⟩ := hw.lift
  rw [← push_d] at ew
  have hv : On K (push (incl T) (d v)) := ew.symm ▸ ha
  refine ⟨_,(On.all v).map hm,?_⟩
  rw [← push_d,push_congr he (on_preimage (f := incl T) Subtype.val_injective hv),ew]

lemma on_incl {K : Set X} {c : Ch A n} :
    On (A ∩ K) (push (incl A) c) ↔ On ((incl A) ⁻¹' K) c :=
  ⟨fun h => on_preimage (f := incl A) Subtype.val_injective h.right,
   fun h => (On.incl A c).both (h.map (fun _ hx => hx))⟩

lemma relative_cycle {K : Set X} {c : Ch A 3} :
    On (A ∩ K) (d (push (incl A) c)) ↔ RelativeCycle (X := TopCat.of A) ((incl A) ⁻¹' K) c := by
  rw [← push_d,on_incl,d_eq]
  rfl

lemma relative_hom {K : Set X} {a b : Ch A 3} :
    RB A K (push (incl A) a - push (incl A) b) ↔
    RelativeHomologous (X := TopCat.of A) ((incl A) ⁻¹' K) a b := by
  constructor
  · rintro ⟨w,hw,he⟩
    obtain ⟨v,rfl⟩ := hw.lift
    rw [← push_d,← map_sub,← map_sub,on_incl] at he
    refine ⟨v,_,he,?_⟩
    rw [← d_eq]; abel
  · rintro ⟨v,c,hc,he⟩
    rw [← d_eq] at he
    refine ⟨_,On.incl A v,?_⟩
    rw [← push_d,← map_sub,← map_sub,on_incl,he,add_sub_cancel_left]
    exact hc

theorem relative_transport {K : Set X} (h : RelativeGen A K) :
    ∃ z : Ch A 3, IsFundamental (X := TopCat.of A) ((incl A) ⁻¹' K) z := by
  obtain ⟨g,hg,hd,hg'⟩ := h
  obtain ⟨z,rfl⟩ := hg.lift
  refine ⟨z,relative_cycle.mp hd,?_⟩
  intro a ha
  refine (existsUnique_congr (fun k => ?_)).mp (hg' _ (On.incl A a) (relative_cycle.mpr ha))
  rw [← map_smul,relative_hom]

-- 用径向收缩与外推把开覆盖上的分解转到题面的闭结外部。

variable {tube : TubeDomain → Sphere}
def coreSet (tube : TubeDomain → Sphere) (r : ℝ) := tubeImage tube (fun z => ‖z‖ ≤ r)
def inner (tube : TubeDomain → Sphere) := tubeImage tube (fun z => ‖z‖ < 1)

lemma core_closed (ht : IsOpenEmbedding tube) {r : ℝ} (hr : r < 2) :
    IsClosed (coreSet tube r) := by
  letI : CompactSpace ↥(closedBall (0:ℂ) r) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let f : Circle × ↥(closedBall (0:ℂ) r) → TubeDomain :=
    fun x => (x.1,⟨x.2.val,(mem_closedBall.mp x.2.property).trans_lt hr⟩)
  have hf : Continuous f := continuous_fst.prodMk (continuous_snd.subtype_val.subtype_mk _)
  have eq : coreSet tube r = range (tube ∘ f) := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨(p.1,⟨p.2.val,by rw [mem_closedBall,dist_zero_right]; exact hp⟩),rfl⟩
    rintro ⟨p,rfl⟩
    exact ⟨f p,by change ‖p.2.val‖ ≤ r; simpa only [mem_closedBall,dist_zero_right] using p.2.property,rfl⟩
  rw [eq]
  exact (isCompact_range (ht.continuous.comp hf)).isClosed

lemma core_at (ht : IsOpenEmbedding tube) (p : TubeDomain) (r : ℝ) :
    tube p ∈ coreSet tube r ↔ ‖p.2.val‖ ≤ r := by
  exact ht.injective.mem_set_image

lemma inner_at (ht : IsOpenEmbedding tube) (p : TubeDomain) :
    tube p ∈ inner tube ↔ ‖p.2.val‖ < 1 := by
  exact ht.injective.mem_set_image

lemma norm_scale {a : ℝ} (ha : 0 < a) (z : ℂ) :
    ‖a⁻¹ • z‖ = a⁻¹ * ‖z‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha)]

lemma cap_norm (z : ℂ) : ‖(max 1 ‖z‖)⁻¹ • z‖ ≤ 1 := by
  have hp : (0:ℝ) < max 1 ‖z‖ := lt_max_of_lt_left zero_lt_one
  rw [norm_scale hp,inv_mul_le_iff₀ hp,mul_one]
  exact le_max_right _ _

def capMap : C(TubeDomain,TubeDomain) :=
  ⟨fun p => (p.1,⟨(max 1 ‖p.2.val‖)⁻¹ • p.2.val,by
    rw [mem_ball,dist_zero_right]; exact (cap_norm _).trans_lt (by norm_num)⟩),by
    apply Continuous.prodMk continuous_fst
    apply Continuous.subtype_mk
    have cc : Continuous (fun x : TubeDomain => x.2.val) := continuous_snd.subtype_val
    have cp : Continuous (fun x : TubeDomain => max 1 ‖x.2.val‖) := continuous_const.max cc.norm
    exact (cp.inv₀ (fun _ => (lt_max_of_lt_left zero_lt_one).ne')).smul cc⟩

lemma core_sub (tube : TubeDomain → Sphere) {r : ℝ} : coreSet tube r ⊆ range tube := by
  rintro _ ⟨p,_,rfl⟩
  exact ⟨p,rfl⟩

theorem core_ac (ht : IsOpenEmbedding tube) : Acyclic (coreSet tube 1) 1 := by
  let g : range tube → TubeDomain := fun x => x.property.choose
  have eg (x : range tube) : tube (g x) = x.val := x.property.choose_spec
  have cg : Continuous g := by
    apply ht.isInducing.continuous_iff.mpr
    rw [show tube ∘ g = Subtype.val from funext eg]
    exact continuous_subtype_val
  let q : C(range tube,Sphere) := ⟨tube ∘ capMap ∘ g,ht.continuous.comp (capMap.continuous.comp cg)⟩
  apply retract_ac (core_sub tube) (solid_ac ht 0) q
  · intro x _
    exact ⟨capMap (g x),cap_norm _,rfl⟩
  intro x hx
  have h : ‖(g x).2.val‖ ≤ 1 := (core_at ht _ _).mp (by rw [eg]; exact hx)
  have eq : capMap (g x) = g x := by
    refine Prod.ext rfl ?_
    apply Subtype.ext
    simp [capMap,max_eq_left h]
  exact (congrArg tube eq).trans (eg x)

def factor (z : ℂ) : ℝ := max (1/2) (min 1 ‖z‖)
lemma factor_pos (z : ℂ) : 0 < factor z := lt_max_of_lt_left (by norm_num)
lemma factor_big {z : ℂ} (h : 1 ≤ ‖z‖) : factor z = 1 := by
  unfold factor
  rw [min_eq_left h,max_eq_right (by norm_num)]
lemma scaled_small {z : ℂ} (h : ‖z‖ ≤ 1) : ‖(factor z)⁻¹ • z‖ ≤ 1 := by
  rw [norm_scale (factor_pos z), inv_mul_le_iff₀ (factor_pos z),mul_one]
  unfold factor
  rw [min_eq_right h]
  exact le_max_right _ _
lemma scaled_big {z : ℂ} (h : 1/2 < ‖z‖) : 1 ≤ ‖(factor z)⁻¹ • z‖ := by
  rw [norm_scale (factor_pos z), le_inv_mul_iff₀ (factor_pos z),mul_one]
  exact max_le h.le (min_le_right _ _)

def squeeze : C(TubeDomain,TubeDomain) :=
  ⟨fun p => (p.1,⟨(factor p.2.val)⁻¹ • p.2.val,by
    rw [mem_ball,dist_zero_right]
    rcases le_total ‖p.2.val‖ 1 with h|h
    · exact (scaled_small h).trans_lt (by norm_num)
    rw [factor_big h,inv_one,one_smul]
    simpa only [mem_ball,dist_zero_right] using p.2.property⟩),by
    apply Continuous.prodMk continuous_fst
    apply Continuous.subtype_mk
    have cc : Continuous (fun x : TubeDomain => x.2.val) := continuous_snd.subtype_val
    have cp : Continuous (fun x : TubeDomain => factor x.2.val) :=
      continuous_const.max (continuous_const.min cc.norm)
    exact (cp.inv₀ (fun p => (factor_pos p.2.val).ne')).smul cc⟩

lemma squeeze_eq {p : TubeDomain} (h : 1 ≤ ‖p.2.val‖) : squeeze p = p := by
  refine Prod.ext rfl ?_
  apply Subtype.ext
  simp [squeeze,factor_big h]

def pinch (tube : TubeDomain → Sphere) := Function.extend tube (tube ∘ squeeze) id

lemma pinch_at (ht : IsOpenEmbedding tube) (p : TubeDomain) :
    pinch tube (tube p) = tube (squeeze p) := ht.injective.extend_apply _ _ _

lemma pinch_fix (ht : IsOpenEmbedding tube) : EqOn (pinch tube) id (inner tube)ᶜ := by
  intro x hx
  by_cases e : x ∈ range tube
  · obtain ⟨p,rfl⟩ := e
    have h : 1 ≤ ‖p.2.val‖ := le_of_not_gt fun hn => hx ((inner_at ht p).mpr hn)
    rw [pinch_at ht,squeeze_eq h]; rfl
  exact Function.extend_apply' _ _ _ e

lemma inner_sub (tube : TubeDomain → Sphere) : inner tube ⊆ coreSet tube 1 := by
  rintro _ ⟨p,h,rfl⟩
  exact ⟨p,(show ‖p.2.val‖ < 1 from h).le,rfl⟩

lemma pinch_cont (ht : IsOpenEmbedding tube) : Continuous (pinch tube) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : x ∈ range tube
  · obtain ⟨p,rfl⟩ := h
    apply ht.continuousAt_iff.mp
    rw [show pinch tube ∘ tube = tube ∘ squeeze from funext (pinch_at ht)]
    exact (ht.continuous.comp squeeze.continuous).continuousAt
  have hx : x ∈ (coreSet tube 1)ᶜ := fun e => h (core_sub tube e)
  apply continuousAt_id.congr
  filter_upwards [(core_closed ht (by norm_num : (1:ℝ) < 2)).isOpen_compl.mem_nhds hx] with y hy
  exact (pinch_fix ht (show y ∈ (inner tube)ᶜ from fun e => hy (inner_sub tube e))).symm

lemma small_inner (tube : TubeDomain → Sphere) : coreSet tube (1/2) ⊆ inner tube := by
  rintro _ ⟨p,h,rfl⟩
  have he : ‖p.2.val‖ ≤ 1/2 := h
  exact ⟨p,he.trans_lt (by norm_num : (1:ℝ)/2 < 1),rfl⟩

lemma pinch_out (ht : IsOpenEmbedding tube) :
    MapsTo (pinch tube) (coreSet tube (1/2))ᶜ (inner tube)ᶜ := by
  intro x hx
  by_cases h : x ∈ range tube
  · obtain ⟨p,rfl⟩ := h
    have e : 1/2 < ‖p.2.val‖ := lt_of_not_ge fun hn => hx ((core_at ht _ _).mpr hn)
    rw [pinch_at ht,mem_compl_iff,inner_at ht]
    exact not_lt.mpr (scaled_big e)
  have he : x ∈ (inner tube)ᶜ := fun he => h (core_sub tube (inner_sub tube he))
  rw [pinch_fix ht he]; exact he

theorem exterior_gen (ht : IsOpenEmbedding tube) : RelativeGen (inner tube)ᶜ (coreSet tube 1) := by
  have hu := (core_closed ht (by norm_num : (1:ℝ)/2 < 2)).isOpen_compl
  have hb : IsOpen (inner tube) :=
    ht.isOpenMap _ (isOpen_lt (continuous_snd.subtype_val.norm) continuous_const)
  have hcov : (coreSet tube (1/2))ᶜ ∪ inner tube = univ :=
    Set.eq_univ_of_forall fun z => or_iff_not_imp_left.mpr
      (fun hn => small_inner tube (not_not.mp hn))
  refine relative_gen hu hb hcov (inner_sub tube) (compl_subset_compl.mpr (small_inner tube))
    (core_closed ht (by norm_num)) ht.isOpen_range (core_sub tube)
    (compl_subset_compl.mpr (inner_sub tube)) ⟨pinch tube,pinch_cont ht⟩
    (pinch_fix ht) (pinch_out ht) ?_ ?_ (core_ac ht) (solid_ac ht 1) sphere_gen
  · rintro _ ⟨p,h,rfl⟩
    change pinch tube (tube p) ∈ _
    rw [pinch_at ht,core_at ht]
    exact scaled_small (show ‖p.2.val‖ ≤ 1 from h)
  · rintro _ ⟨p,rfl⟩
    change pinch tube (tube p) ∈ _
    rw [pinch_at ht]
    exact ⟨_,rfl⟩

theorem fundamental (ht : IsOpenEmbedding tube) :
    ∃ z : SingularChains ℤ (TopCat.of (Exterior tube)) 3,
      IsFundamental (exteriorBoundary tube) z := by
  have eq : exteriorBoundary tube = (incl (inner tube)ᶜ) ⁻¹' coreSet tube 1 := by
    ext x
    change x.val ∈ tubeImage tube (fun z => ‖z‖ = 1) ↔ x.val ∈ coreSet tube 1
    constructor
    · rintro ⟨p,hp,he⟩
      have hh : ‖p.2.val‖ = 1 := hp
      exact ⟨p,hh.le,he⟩
    rintro ⟨p,hp,he⟩
    have hh : ‖p.2.val‖ ≤ 1 := hp
    exact ⟨p,hh.eq_of_not_lt (fun h => x.property ⟨p,h,he⟩),he⟩
  rw [eq]
  exact relative_transport (exterior_gen ht)
end
end ExteriorH

theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_volume_conjecture.main) := by
  obtain ⟨tube,ht,hc⟩ := Knot.tube_exists
  obtain ⟨z,hz⟩ := ExteriorH.fundamental ht
  exact Knot.contradicts tube ht hc z hz
