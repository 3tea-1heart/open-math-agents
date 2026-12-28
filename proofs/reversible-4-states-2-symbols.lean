import OMAStatements.S_reversible_4_states_2_symbols
/-!
# 四状态双符号可逆机的有限输入停机问题可判定

对每台机器，先删去进入非源状态的出口，再把连续的原地移动与下一次左右移动合并。
原地循环没有合并后的移动，也没有停机标记。首次移动以后，合并表仍是部分单射。

对一条停机轨道，保留它所用的最后一个缺口，其他空位任意补成排列。把这个缺口
所在的状态编号为零，并在必要时反射纸带。这样只须考虑四种方向划分、两种缺口
读符号和八个元素的排列。每个排列对应一个位，按 720 个一批作内核计算。

Inv 的正值是两侧纸带二进制长度之和的上界。零值代表永不停止，沿移动保持为零。
对普通表，按移动方向把读头所指单元算在相应的一侧，在两个单元之间定义势函数。
run 只提出候选值，block_ok 检查所有局部不等式，不需要假设迭代已收敛。
其余表用变长自动机或非确定标注，解码后在内核内检查每条边和覆盖的排列集合。
最后用首次停机前相对配置互异的事实导出原始递归步数上界。

势函数方法及例外表的自动机数据来自 Tetsuo Yokoyama 等的 small-machine-zoo，
版本 urtm42-2026-12-27。这里重新计算、合并和编码了证书，文件自包含。
https://github.com/yokoyama-lab/small-machine-zoo/blob/main/docs/four-state-two-symbol-proof.md
https://github.com/yokoyama-lab/small-machine-zoo/tree/main/tools/lb42/cover

MIT License

Copyright (c) 2026 Tetsuo Yokoyama / yokoyama-lab

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

open OMA.S_reversible_4_states_2_symbols
namespace R42

/- Relative positions. The two natural numbers record the two half tapes,
   with the nearest bit least significant, leaving out the scanned bit. -/
def Inv (d h : Nat) (m : Nat → Nat) : Prop :=
  ∃ (k : Nat) (P : Nat → Nat → Nat → Nat → Prop),
    (∀ i < 8, ∀ l r : Nat, ∃ a, P i l r a ∧ a ≤ k * (l.size + r.size + 1)) ∧
    (∀ i l r a, P i l r a → 0 < a → l.size + r.size ≤ a) ∧
    (∀ l r a, P h l r a → 0 < a) ∧
    ∀ i < 8, i ≠ h → ∀ l r a, P i l r a →
      let e := m i
      let x := if e / 2 < d then l else r
      ∃ b, b ≤ a ∧ P (e / 2 * 2 + x % 2)
        (if e / 2 < d then l / 2 else 2*l+e%2)
        (if e / 2 < d then 2*r+e%2 else r / 2) b

def cap (v w : Nat) := if v == 0 then 0 else v + w

structure Aut where
  n : Nat
  f : Nat → Nat → Nat
  w : Nat → Nat → Nat

def Aut.Ok (D : Aut) (c : Nat) : Prop :=
  0 < D.n ∧ D.f 0 0 = 0 ∧ D.w 0 0 = 0 ∧
  ∀ i < D.n, ∀ s < 2, D.f i s < D.n ∧ D.w i s ≤ c ∧
     (i ≠ 0 ∨ s ≠ 0 → 0 < D.f i s ∧ 0 < D.w i s)

def Aut.ev (D : Aut) (x : Nat) : Nat × Nat :=
  if _h : x = 0 then (0,0)
  else
    let p := D.ev (x/2)
    (D.f p.1 (x%2), p.2 + D.w p.1 (x%2))
termination_by x
decreasing_by omega

theorem sz {x : Nat} (h : x ≠ 0) : x.size = (x/2).size + 1 := by
  have e : x = Nat.bit (decide (x%2=1)) (x/2) := by
    rw [Nat.bit_val]
    by_cases b : x%2 = 1 <;> simp [b] <;> omega
  exact (congrArg Nat.size e).trans (Nat.size_bit (e ▸ h))

variable {D : Aut} {c : Nat}
theorem eval_cons (hd : D.Ok c) (x s : Nat) (hs : s < 2) :
    D.ev (2*x+s) = (D.f (D.ev x).1 s, (D.ev x).2 + D.w (D.ev x).1 s) := by
  by_cases b : 2*x+s=0
  · obtain ⟨rfl,rfl⟩ : x=0 ∧ s=0 := by omega
    have e : D.ev 0 = (0,0) := by rw [Aut.ev]; simp
    simp [e, hd.2.1, hd.2.2.1]
  rw [Aut.ev, dif_neg b]
  rw [show (2*x+s)/2=x by omega, show (2*x+s)%2=s by omega]

theorem ev_ok (hd : D.Ok c) (x : Nat) :
    (D.ev x).1 < D.n ∧ x.size ≤ (D.ev x).2 ∧ (D.ev x).2 ≤ c*x.size ∧
    (x ≠ 0 → (D.ev x).1 ≠ 0) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases b : x = 0
    · subst x; rw [Aut.ev]; simp [hd.1]
    obtain ⟨u,v,w,y⟩ := ih (x/2) (by omega)
    obtain ⟨i,j,z⟩ := hd.2.2.2 _ u (x%2) (by omega)
    obtain ⟨g,h⟩ := z (by by_cases k : x/2 = 0; exact .inr (by omega); exact .inl (y k))
    rw [sz b, Aut.ev, dif_neg b, Nat.mul_add, Nat.mul_one]
    dsimp only
    omega

def cut (d : Nat) (L R : Aut) (G : Nat → Nat → Nat → Nat) (i l r : Nat) :=
  if i/2 < d then cap (G (i/2) (L.f l (i%2)) r) (L.w l (i%2))
  else cap (G (i/2) l (R.f r (i%2))) (R.w r (i%2))
def arrive (d : Nat) (L R : Aut) (G : Nat → Nat → Nat → Nat) (e l r : Nat) :=
  if e/2 < d then cap (G (e/2) l (R.f r (e%2))) (R.w r (e%2))
  else cap (G (e/2) (L.f l (e%2)) r) (L.w l (e%2))

def Legal (d h : Nat) (m : Nat → Nat) (L R : Aut) (G : Nat → Nat → Nat → Nat) : Prop :=
  ∀ i < 8, ∀ l < L.n, ∀ r < R.n,
    (if i=h then 1 else arrive d L R G (m i) l r) ≤ cut d L R G i l r

theorem cap_add (v w a b : Nat) : cap (cap v w) (a+b) = cap v (a+w+b) := by
  unfold cap
  split_ifs <;> simp_all; omega

theorem cap_le {x y : Nat} (h : x ≤ y) (a : Nat) : cap x a ≤ cap y a := by
  unfold cap; split_ifs <;> simp_all

theorem inv_of_legal {d h : Nat} {m : Nat → Nat} {L R : Aut} {G : Nat → Nat → Nat → Nat}
    (hh : h < 8) (hl : L.Ok c) (hr : R.Ok c) (hg : ∀ q l r, G q l r ≤ c)
    (hc : Legal d h m L R G) : Inv d h m := by
  let cost := fun i l r => cap (cut d L R G i (L.ev l).1 (R.ev r).1) ((L.ev l).2+(R.ev r).2)
  refine ⟨c+c, fun i l r v => v = cost i l r, ?_, ?_, ?_, ?_⟩
  · intro i hi l r
    refine ⟨_, rfl, ?_⟩
    have a := ev_ok hl l
    have b := ev_ok hr r
    have x := (hl.2.2.2 _ a.1 (i%2) (by omega)).2.1
    have y := (hr.2.2.2 _ b.1 (i%2) (by omega)).2.1
    have f := hg (i/2) (L.f (L.ev l).1 (i%2)) (R.ev r).1
    have g := hg (i/2) (L.ev l).1 (R.f (R.ev r).1 (i%2))
    dsimp [cost, cut, cap]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
    split_ifs <;> omega
  · rintro i l r _ rfl ha
    have x := (ev_ok hl l).2.1
    have y := (ev_ok hr r).2.1
    unfold cost cap at *
    split at ha <;> simp_all; omega
  · rintro l r _ rfl
    have a := hc h hh _ (ev_ok hl l).1 _ (ev_ok hr r).1
    rw [if_pos rfl] at a
    unfold cost cap
    split <;> simp_all; omega
  · rintro i hi ne l r _ rfl
    dsimp only
    refine ⟨_, ?_, rfl⟩
    have a := hc i hi _ (ev_ok hl l).1 _ (ev_ok hr r).1
    rw [if_neg ne] at a
    apply le_trans _ (cap_le a _)
    dsimp only [cost, cut, arrive]
    by_cases e : m i / 2 < d
    · have u := eval_cons hl (l/2) (l%2) (by omega)
      rw [show 2*(l/2)+l%2=l by omega] at u
      simp only [e, if_true, show (m i / 2 * 2 + l % 2) / 2 = m i / 2 by omega,
        show (m i / 2 * 2 + l % 2) % 2 = l%2 by omega, u, eval_cons hr r (m i%2) (by omega), cap_add]
      apply le_of_eq; congr 1; omega
    · have u := eval_cons hr (r/2) (r%2) (by omega)
      rw [show 2*(r/2)+r%2=r by omega] at u
      simp only [e, if_false, show (m i / 2 * 2 + r % 2) / 2 = m i / 2 by omega,
        show (m i / 2 * 2 + r % 2) % 2 = r%2 by omega, u, eval_cons hl l (m i%2) (by omega), cap_add]
      apply le_of_eq; congr 1; omega


/- 按位并集和排列枚举 -/
def anyN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f n ||| anyN f n

def bit (x i : Nat) : Prop := x.testBit i = true

@[simp] theorem bitOr {x y i : Nat} : bit (x ||| y) i ↔ bit x i ∨ bit y i := by
  simp [bit, Nat.testBit_or]
@[simp] theorem bitAnd {x y i : Nat} : bit (x &&& y) i ↔ bit x i ∧ bit y i := by
  simp [bit, Nat.testBit_and]
@[simp] theorem bitL {x i j : Nat} : bit (x <<< i) j ↔ j ≥ i ∧ bit x (j-i) := by
  simp [bit, Nat.testBit_shiftLeft]
@[simp] theorem bitR {x i j : Nat} : bit (x >>> i) j ↔ bit x (i+j) := by
  simp [bit, Nat.testBit_shiftRight]
@[simp] theorem bit0 {i : Nat} : ¬ bit 0 i := by simp [bit]
@[simp] theorem bitAny {f : Nat → Nat} {n i : Nat} :
    bit (anyN f n) i ↔ ∃ j < n, bit (f j) i := by
  induction n with
  | zero => simp [anyN]
  | succ n ih =>
    rw [anyN, bitOr, ih]
    constructor
    · rintro (a|⟨j,h,b⟩)
      · exact ⟨n, by omega, a⟩
      · exact ⟨j, by omega, b⟩
    rintro ⟨j,h,b⟩
    by_cases e : j=n
    · exact Or.inl (e ▸ b)
    exact Or.inr ⟨j, by omega, b⟩

def ones (n : Nat) : Nat := (1 <<< n) - 1
@[simp] theorem bitOnes {n i : Nat} : bit (ones n) i ↔ i < n := by
  simp [ones, bit, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one]

def pack (f : Nat → Nat) (w n : Nat) := anyN (fun i => (f i &&& ones w) <<< (w*i)) n
theorem bitPack {f : Nat → Nat} {w n i j : Nat} (hi : i<n) (hj : j<w) :
    bit (pack f w n) (w*i+j) ↔ bit (f i) j := by
  simp only [pack,bitAny,bitL,bitAnd,bitOnes]
  constructor
  · rintro ⟨k,h,u,v,t⟩
    have e : k = i := by
      rcases lt_trichotomy k i with a|a|a
      · have p := Nat.mul_le_mul_left w (show k+1 ≤ i by omega)
        rw [Nat.mul_add, Nat.mul_one] at p
        omega
      · exact a
      · have p := Nat.mul_le_mul_left w (show i+1 ≤ k by omega)
        rw [Nat.mul_add, Nat.mul_one] at p
        omega
    subst k; simpa using v
  intro b
  exact ⟨i,hi,by omega,by simpa,by omega⟩

def swapAt (a b i : Nat) := if i == a then b else if i == b then a else i
theorem swap_inv (a b i : Nat) : swapAt a b (swapAt a b i) = i := by
  simp only [swapAt, beq_iff_eq]; split_ifs <;> omega

def columns : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, i, e => pack (fun j =>
      if i == n then if j == e then ones n.factorial else 0
      else columns n i (swapAt n j e)) n.factorial (n+1)
def cols (a b i e : Nat) :=
  if i == 7 then if e == a then ones 720 else 0
  else if i == 6 then if swapAt 7 a e == b then ones 720 else 0
  else columns 6 i (swapAt 6 b (swapAt 7 a e))

def Injects (n : Nat) (m : Nat → Nat) :=
  (∀ i < n, m i < n) ∧ ∀ i < n, ∀ j < n, m i = m j → i = j

theorem inj_drop {n : Nat} {m : Nat → Nat} (hm : Injects (n+1) m) :
    Injects n (fun i => swapAt n (m n) (m i)) := by
  constructor
  · intro i hi
    have h := hm.1 i (by omega)
    have g := hm.1 n (by omega)
    have v := hm.2 i (by omega) n (by omega)
    simp only [swapAt, beq_iff_eq]; split_ifs <;> omega
  · intro i hi j hj eq
    have e := congrArg (swapAt n (m n)) eq
    rw [swap_inv,swap_inv] at e
    exact hm.2 _ (by omega) _ (by omega) e

theorem columns_cover {n : Nat} {m : Nat → Nat} (hm : Injects n m) :
    ∃ k < n.factorial, ∀ i < n, ∀ e, bit (columns n i e) k ↔ e=m i := by
  induction n generalizing m with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ n ih =>
    obtain ⟨k,hk,ok⟩ := ih (inj_drop hm)
    have h := hm.1 n (by omega)
    refine ⟨n.factorial*m n+k, ?_, ?_⟩
    · rw [Nat.factorial_succ, Nat.mul_comm (n+1)]
      have a := Nat.mul_le_mul_left n.factorial (show m n+1 ≤ n+1 by omega)
      rw [Nat.mul_add, Nat.mul_one] at a
      omega
    intro i hi e
    rw [columns, bitPack h hk]
    by_cases q : i=n
    · subst i; by_cases b : m n=e <;> simp [b,hk]; omega
    simp only [beq_iff_eq, if_neg q, ok i (by omega)]
    exact ⟨fun a => by simpa only [swap_inv] using congrArg (swapAt n (m n)) a,
      fun a => by rw [a]⟩

def Lane (a b k : Nat) (m : Nat → Nat) :=
  k < 720 ∧ ∀ i < 8, ∀ e, bit (cols a b i e) k ↔ e = m i

theorem lane_cover {m : Nat → Nat} (hm : Injects 8 m) :
    ∃ a < 8, ∃ b < 7, ∃ k, Lane a b k m := by
  let a := m 7
  let b := swapAt 7 a (m 6)
  have u := inj_drop (n:=7) hm
  have v := inj_drop (n:=6) u
  obtain ⟨k,hk,ok⟩ := columns_cover v
  have h : k < 720 := hk
  refine ⟨a,hm.1 7 (by decide),b,u.1 6 (by decide),k,h,?_⟩
  intro i hi e
  by_cases x : i=7
  · subst i; by_cases t : e=a <;> simp [cols,t,h,a] at *
  by_cases y : i=6
  · subst i
    simp only [cols,beq_iff_eq, if_neg (by decide : 6 ≠ 7)]
    have z : swapAt 7 a e = b ↔ e=m 6 := by
      unfold b; exact ⟨fun q => by simpa only [swap_inv] using congrArg (swapAt 7 a) q,fun q => by rw [q]⟩
    simp only [if_true, z]; by_cases u1 : e = m 6 <;> simp [u1,h]
  simp only [cols,beq_iff_eq,if_neg x,if_neg y,ok i (by omega)]
  change swapAt 6 b (swapAt 7 a e) = swapAt 6 b (swapAt 7 a (m i)) ↔ _
  refine ⟨?_,fun q => by rw [q]⟩
  intro t
  have p := congrArg (swapAt 6 b) t
  rw [swap_inv,swap_inv] at p
  simpa only [swap_inv] using congrArg (swapAt 7 a) p

def six (i e : Nat) := if e < 6 then (0xffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffff000000000000000000000000000000ffffff000000000000000000000000000000ffffff000000000000000000000000000000ffffff000000000000000000000000000000ffffff000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000ffffff000000000000000000000000ffffff000000000000000000000000ffffff000000000000000000000000ffffff000000000000000000000000000000ffffff000000000000000000000000ffffff000000000000000000000000000000000000000000000000000000ffffff000000000000000000000000ffffff000000000000000000000000ffffff000000000000000000000000000000ffffff000000000000000000000000ffffff000000000000000000000000ffffff000000000000000000000000000000000000000000000000000000ffffff000000000000000000000000ffffff000000000000000000000000000000ffffff000000000000000000000000ffffff000000000000000000000000ffffff000000000000000000000000ffffff000000000000000000000000000000000000000000000000000000ffffff000000000000000000000000000000ffffff000000000000000000000000ffffff000000000000000000000000ffffff000000000000000000000000ffffff000000000000000000000000ffffff000000000000000000000000000000000000000000000000000000000000000000fc000003f000000fc000003ffc0000000000fc0000fc0000fc000003f00003f00000000003f00003f000000fc0000fc0000fc0000000000fc000003f00003f00003f00003f000000000000fc000003f000000fc000003f000000000000000000000000000000000000fc000003f000000fc000003f000000fc000003f000000fc000003f000000fc000003f000000fc000003f000000fc000003f000000fc000003ffc0000000000fc0000fc0000fc0000fc0000000000fc0000fc0000fc0000000000000000000000000000000000fc0000000000fc0000fc0000fc0000fc0000000000fc0000fc0000fc0000fc0000000000fc0000fc0000fc000003f00003f00000000003f00003f00003f00003f00000000003f00003f00003f00003f00000000003f00003f00000000000000000000000000000000003f00003f00000000003f00003f00003f00003f00000000003f00003f000000fc0000fc0000fc0000000000fc0000fc0000fc0000fc0000000000fc0000fc0000fc0000fc0000000000fc0000fc0000fc0000fc0000000000fc0000000000000000000000000000000000fc0000fc0000fc0000000000fc000003f00003f00003f00003f00000000003f00003f00003f00003f00000000003f00003f00003f00003f00000000003f00003f00003f00003f00000000003f00003f00003f00003f000000000000000000000000000000000000000000000000000000000000000000000000030303c00c3030c00c0c30c0030303000000030303030303030303c00c30c00c30000000c00c30c00c3030c00c30c00c30c00c00000030c00c0c30c00c30c00c30c00c30c0000000000000030303c00c3030c00c0c30c0000000000000000000000000000000000000030303c00c3030c00c0c30c0000000030303c00c3030c00c0c30c0000000030303c00c3030c00c0c30c0000000030303c00c3030c00c0c30c0030303000000030303030303030303030303000000030303030303030303000000000000000000000000000000030303000000030303030303030303030303000000030303030303030303030303000000030303030303030303c00c30c00c30000000c00c30c00c30c00c30c00c30000000c00c30c00c30c00c30c00c30000000c00c30c00c30000000000000000000000000000000c00c30c00c30000000c00c30c00c30c00c30c00c30000000c00c30c00c3030c00c30c00c30c00c00000030c00c30c00c30c00c30c00c00000030c00c30c00c30c00c30c00c00000030c00c30c00c30c00c30c00c00000030c00c00000000000000000000000000000030c00c30c00c30c00c00000030c00c0c30c00c30c00c30c00c30c00000000c30c00c30c00c30c00c30c00000000c30c00c30c00c30c00c30c00000000c30c00c30c00c30c00c30c00000000c30c00c30c00c30c00c30c00000000000000000000000000000000000000000000000000000000000000000000000000098942402498a20225145000098940000000098940098940098942402492402490000002402492402498a20228a20228a20220000008a20225145005145005145005145000000000000000098942402498a20225145000000000000000000000000000000000000000098942402498a20225145000000000098942402498a20225145000000000098942402498a20225145000000000098942402498a20225145000098940000000098940098940098940098940000000098940098940098940000000000000000000000000000000098940000000098940098940098940098940000000098940098940098940098940000000098940098940098942402492402490000002402492402492402492402490000002402492402492402492402490000002402492402490000000000000000000000000000002402492402490000002402492402492402492402490000002402492402498a20228a20228a20220000008a20228a20228a20228a20220000008a20228a20228a20228a20220000008a20228a20228a20228a20220000008a20220000000000000000000000000000008a20228a20228a20220000008a2022514500514500514500514500000000514500514500514500514500000000514500514500514500514500000000514500514500514500514500000000514500514500514500514500000000000000000000000000000000000000000000000000000000000000000000000000006468180186451011a28a00006468000000006468006468006468180186180186000000180186180186451011451011451011000000451011a28a00a28a00a28a00a28a00000000000000006468180186451011a28a00000000000000000000000000000000000000006468180186451011a28a00000000006468180186451011a28a00000000006468180186451011a28a00000000006468180186451011a28a00006468000000006468006468006468006468000000006468006468006468000000000000000000000000000000006468000000006468006468006468006468000000006468006468006468006468000000006468006468006468180186180186000000180186180186180186180186000000180186180186180186180186000000180186180186000000000000000000000000000000180186180186000000180186180186180186180186000000180186180186451011451011451011000000451011451011451011451011000000451011451011451011451011000000451011451011451011451011000000451011000000000000000000000000000000451011451011451011000000451011a28a00a28a00a28a00a28a00000000a28a00a28a00a28a00a28a00000000a28a00a28a00a28a00a28a00000000a28a00a28a00a28a00a28a00000000a28a00a28a00a28a00a28a00000000000000000000000000000000000000 >>> (720*(6*i+e))) &&& ones 720 else 0
def fastCols (a b i e : Nat) :=
  if i == 7 then if e == a then ones 720 else 0
  else if i == 6 then if swapAt 7 a e == b then ones 720 else 0
  else six i (swapAt 6 b (swapAt 7 a e))


/- One register has a 9 by 9 array of cells. Each cell contains eight
   layers of 720 lanes. A nonempty set of layers encodes one plus its
   largest element, and the empty set represents nontermination. -/
def atCell (l r j k : Nat) := 51840*l + (5760*r + (720*j + k))
def dup (x w n : Nat) := pack (fun _ => x) w n
def layers (x : Nat) := dup (dup (dup x 720 8) 5760 9) 51840 9
def bottom := dup (ones 720) 5760 81
def bodyMask := dup (ones 5040) 5760 81
def row (left : Bool) (i : Nat) :=
  if left then (ones 51840) <<< (51840*i)
  else dup ((ones 5760) <<< (5760*i)) 51840 9
def off (left : Bool) (i : Nat) := if left then 51840*i else 5760*i
def pick (left : Bool) (v i j : Nat) :=
  (((v &&& row left i) >>> off left i) <<< off left j)
def delta (x s : Nat) :=
  if x < 4 then 2*x+s else if x == 5 || x == 8 then 6+2*s else if x == 7 then 6+s else 4+s
def window : Aut := ⟨9, delta, fun x s => if x+s == 0 then 0 else 1⟩
def liftW (left : Bool) (s v : Nat) :=
  let g := v &&& bodyMask
  g ||| (if s == 0 then ((g ^^^ (g &&& row left 0)) <<< 720) else (g <<< 720))
def putW (left : Bool) (s v : Nat) :=
  liftW left s (anyN (fun x => pick left v (delta x s) x) 9)
def popW (left : Bool) (s v : Nat) :=
  let a := (v &&& bottom) ||| ((v ^^^ (v &&& bottom)) >>> 720)
  let b := if s == 0 then a ||| (v &&& row left 0) else a
  anyN (fun x => pick left b x (delta x s)) 9
def give (d : Nat) (g : Nat → Nat) (e : Nat) :=
  putW (decide (d ≤ e/2)) (e%2) (g (e/2))
def takeW (d : Nat) (g : Nat → Nat) (i : Nat) :=
  putW (decide (i/2 < d)) (i%2) (g (i/2))
def need (d h a b : Nat) (g : Nat → Nat) (i : Nat) :=
  if i == h then bottom else
    anyN (fun e => give d g e &&& layers (fastCols a b i e)) 8
def run (d h a b : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, q =>
    let v := run d h a b n
    (v q ||| popW (decide (q < d)) 0 (need d h a b v (2*q)) |||
     popW (decide (q < d)) 1 (need d h a b v (2*q+1))) &&& bodyMask
def bad (d h a b : Nat) (v : Nat → Nat) :=
  anyN (fun i => let x := need d h a b v i; x ^^^ (x &&& takeW d v i)) 8
def testBlock (d h a b n except : Nat) :=
  let x := bad d h a b (run d h a b n)
  (x &&& layers except) == x


def loc (u : Bool) (x y j k : Nat) :=
  if u then atCell x y j k else atCell y x j k
theorem bitDup {x w n i j : Nat} (hi : i < n) (hj : j < w) :
    bit (dup x w n) (w*i+j) ↔ bit x j := bitPack hi hj

section
variable {u : Bool} {x y j k i p : Nat}
theorem loc_cell (hx : x < 9) (hy : y < 9) (hj : j < 8) (hk : k < 720)
    (v : Nat) (u : Bool) :
    bit (dup v 5760 81) (loc u x y j k) ↔ bit v (720*j+k) := by
  cases u
  · rw [show loc false x y j k = 5760*(9*y+x)+(720*j+k) by simp [loc,atCell]; omega]
    exact bitDup (by omega) (by omega)
  · rw [show loc true x y j k = 5760*(9*x+y)+(720*j+k) by simp [loc,atCell]; omega]
    exact bitDup (by omega) (by omega)

theorem bitRow (hx : x < 9) (hy : y < 9) (hj : j < 8) (hk : k < 720) (_hi : i < 9) :
    bit (row u i) (loc u x y j k) ↔ x=i := by
  cases u
  · simp only [row,loc,Bool.false_eq_true,if_false,atCell]
    rw [bitDup hy (by omega)]
    simp only [bitL,bitOnes]
    omega
  · simp [row,loc,atCell]; omega

theorem bitPick (hx : x < 9) (hy : y < 9) (hj : j < 8) (hk : k < 720)
    (hi : i < 9) (hp : p < 9) (v : Nat) :
    bit (pick u v i p) (loc u x y j k) ↔ x=p ∧ bit v (loc u i y j k) := by
  simp only [pick,bitL,bitR,bitAnd]
  by_cases he : x=p
  · subst x
    have e : off u i + (loc u p y j k - off u p) = loc u i y j k := by
      cases u <;> simp [off,loc,atCell]; omega
    rw [e,bitRow hi hy hj hk hi]
    simp only [and_true,true_and]
    exact and_iff_right (by cases u <;> simp [off,loc,atCell]; omega)
  · simp only [he, false_and, iff_false]
    all_goals
      rintro ⟨h,_,b⟩
      cases u
      · simp [row,loc,atCell,off,dup,pack] at h b
        obtain ⟨t,ht,h1,h2,h3⟩ := b
        omega
      · simp [row,loc,atCell,off] at h b; omega

theorem bitLayer (hx : x < 9) (hy : y < 9) (hj : j < 8) (hk : k < 720) (v : Nat) :
    bit (layers v) (atCell x y j k) ↔ bit v k :=
  (bitDup hx (by omega : 5760*y+(720*j+k)<51840)).trans ((bitDup hy (by omega : 720*j+k<5760)).trans (bitDup hj hk))
end

theorem window_ok : window.Ok 7 := by
  unfold Aut.Ok
  change 0 < 9 ∧ _ = 0 ∧ _ = 0 ∧ ∀ i < 9, ∀ s < 2, _
  refine ⟨by decide,rfl,rfl,?_⟩
  intro i hi s hs
  interval_cases i <;> interval_cases s <;> decide


def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && every f n

theorem all_ok {n : Nat} {f : Nat → Bool} (h : every f n) (i : Nat) (hi : i < n) :
    f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (show i ≤ n by omega) with e|l
    · exact e.symm ▸ h.1
    exact ih h.2 l

set_option maxHeartbeats 0 in
theorem six_ok : every (fun i => every (fun e => six i e == columns 6 i e) 8) 6 := by
  decide +kernel

theorem cols_eq {a b i e : Nat} (ha : a < 8) (hb : b < 7) (hi : i < 8) (he : e < 8) :
    fastCols a b i e = cols a b i e := by
  unfold fastCols cols
  split
  · rfl
  split
  · rfl
  next h1 h2 =>
    simp only [beq_iff_eq] at h1 h2
    exact eq_of_beq (all_ok (all_ok six_ok i (by omega)) _
      (by simp only [swapAt,beq_iff_eq]; split_ifs <;> omega))


open Finset
noncomputable def height (v l r k : Nat) : Nat :=
  (range 7).sup (fun j => if (v.testBit (atCell l r j k)) then j+1 else 0)
theorem height_le (v l r k : Nat) : height v l r k ≤ 7 := by
  apply Finset.sup_le
  intro j hj
  have := mem_range.mp hj
  split <;> omega
theorem height_upper {v l r k y : Nat}
    (f : ∀ j < 7, bit v (atCell l r j k) → j+1 ≤ y) :
    height v l r k ≤ y := by
  apply Finset.sup_le
  intro j hj
  split
  · exact f j (mem_range.mp hj) (by assumption)
  · omega
theorem height_lower {v l r k j : Nat} (hj : j < 7) (h : bit v (atCell l r j k)) :
    j+1 ≤ height v l r k := by
  unfold height
  apply le_trans _ (Finset.le_sup (f:=fun j => if v.testBit (atCell l r j k) then j+1 else 0)
    (mem_range.mpr hj))
  unfold bit at h; rw [if_pos h]

theorem cap_upper {v l r k w y : Nat}
    (f : ∀ j < 7, bit v (atCell l r j k) → j+1+w ≤ y) :
    cap (height v l r k) w ≤ y := by
  have e : height v l r k ≤ y-w := height_upper fun j hj h => by have := f j hj h; omega
  unfold cap
  split <;> simp_all; omega

theorem cap_lower {v l r k j w : Nat} (hj : j < 7) (h : bit v (atCell l r j k)) :
    j+1+w ≤ cap (height v l r k) w := by
  have a := height_lower hj h
  unfold cap; split <;> simp_all


theorem xorAnd {a b i : Nat} : bit (a ^^^ (a &&& b)) i ↔ bit a i ∧ ¬ bit b i := by
  simp only [bit, Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> decide

noncomputable def valAt (u : Bool) (s v x y k : Nat) :=
  cap (if u then height v (delta x s) y k else height v y (delta x s) k) (window.w x s)

theorem wp {u : Bool} {x y s j k : Nat} (hx : x < 9) (hy : y < 9)
    (hs : s < 2) (hj : j < 8) (hk : k < 720) (v : Nat) :
    bit ((anyN (fun t => pick u v (delta t s) t) 9) &&& bodyMask) (loc u x y j k) ↔
    j < 7 ∧ bit v (loc u (delta x s) y j k) := by
  rw [bitAnd, bodyMask, loc_cell hx hy hj hk, bitOnes, bitAny]
  constructor
  · rintro ⟨⟨t,ht,h⟩,b⟩
    obtain ⟨rfl,e⟩ := (bitPick hx hy hj hk ((window_ok.2.2.2 t ht s hs).1) ht v).mp h
    exact ⟨by omega,e⟩
  rintro ⟨a,b⟩
  exact ⟨⟨x,hx,(bitPick hx hy hj hk ((window_ok.2.2.2 _ hx s hs).1) hx v).mpr ⟨rfl,b⟩⟩,by omega⟩

theorem put_lower {u : Bool} {x y s j k v : Nat} (hx : x < 9) (hy : y < 9)
    (hs : s < 2) (hj : j < 8) (hk : k < 720)
    (hv : bit (putW u s v) (loc u x y j k)) :
    j+1 ≤ valAt u s v x y k := by
  have aux : ∀ i < 7, bit v (loc u (delta x s) y i k) →
      i+1+window.w x s ≤ valAt u s v x y k := by
    intro i hi h
    cases u <;> exact cap_lower hi h
  simp only [putW, liftW, bitOr] at hv
  rcases hv with hv|hv
  · obtain ⟨a,b⟩ := (wp hx hy hs hj hk v).mp hv
    have := aux j a b; omega
  cases j with
  | zero =>
    split at hv
    · rw [bitL] at hv
      obtain ⟨a,h⟩ := hv
      apply xorAnd.mp at h
      have g := h.1
      rw [bitAnd,bodyMask] at g
      have z := g.2
      cases u <;> simp [loc,atCell,dup,pack] at a z <;> obtain ⟨t,ht,u1,u2,u3⟩ := z <;> omega
    · rw [bitL] at hv
      obtain ⟨a,h⟩ := hv
      rw [bitAnd,bodyMask] at h
      have z := h.2
      cases u <;> simp [loc,atCell,dup,pack] at a z <;> obtain ⟨t,ht,u1,u2,u3⟩ := z <;> omega
  | succ j =>
    have e : loc u x y (j+1) k = 720 + loc u x y j k := by
      cases u <;> simp [loc,atCell] <;> omega
    rw [e] at hv
    split at hv
    · simp only [bitL, Nat.add_sub_cancel_left, xorAnd, wp hx hy hs (by omega : j<8) hk,
        bitRow hx hy (by omega : j<8) hk (by decide : 0<9)] at hv
      have t := aux j hv.2.1.1 hv.2.1.2
      simp only [window,beq_iff_eq] at t
      split at t <;> omega
    · simp only [bitL, Nat.add_sub_cancel_left, wp hx hy hs (by omega : j<8) hk] at hv
      have t := aux j hv.2.1 hv.2.2
      simp only [window,beq_iff_eq] at t
      rename_i g; simp only [beq_iff_eq] at g
      split at t <;> omega

theorem put_upper {u : Bool} {x y s k v n : Nat} (hx : x < 9) (hy : y < 9)
    (hs : s < 2) (hk : k < 720)
    (f : ∀ j < 8, bit (putW u s v) (loc u x y j k) → j+1 ≤ n) :
    valAt u s v x y k ≤ n := by
  suffices h : ∀ i < 7, bit v (loc u (delta x s) y i k) →
      i+1+window.w x s ≤ n by
    cases u <;> exact cap_upper h
  intro i hi hv
  by_cases z : x+s = 0
  · have w : window.w x s = 0 := by simp [window]; omega
    rw [w,Nat.add_zero]
    exact f i (by omega) (bitOr.mpr (.inl ((wp hx hy hs (by omega) hk v).mpr ⟨hi,hv⟩)))
  have w : window.w x s = 1 := by simp [window]; omega
  rw [w]
  apply f (i+1) (by omega)
  have e : loc u x y (i+1) k = 720 + loc u x y i k := by cases u <;> simp [loc,atCell] <;> omega
  rw [e]
  unfold putW liftW
  apply bitOr.mpr
  right
  have h := (wp (u:=u) hx hy hs (by omega : i<8) hk v).mpr ⟨hi,hv⟩
  split
  · rename_i b
    simp only [beq_iff_eq] at b
    simp only [bitL, Nat.add_sub_cancel_left, xorAnd, bitRow hx hy (by omega : i<8) hk (by decide : 0<9)]
    exact ⟨by omega,h,by omega⟩
  · simp only [bitL,Nat.add_sub_cancel_left]
    exact ⟨by omega,h⟩


def Solved (d h a b code : Nat) : Prop :=
  ∀ m, Injects 8 m → ∀ k, Lane a b k m → bit code k → Inv d h m

theorem block_ok {d h a b n rest : Nat} (hh : h < 8) (ha : a < 8) (hb : b < 7)
    (t : testBlock d h a b n rest) (e : Solved d h a b rest) :
    ∀ m, Injects 8 m → ∀ k, Lane a b k m → Inv d h m := by
  intro m hm k lane
  by_cases z : bit rest k
  · exact e m hm k lane z
  let v := run d h a b n
  let G := fun q l r => height (v q) l r k
  have te : bad d h a b v &&& layers rest = bad d h a b v := eq_of_beq t
  refine inv_of_legal hh window_ok window_ok (G:=G) (fun _ _ _ => height_le ..) ?_
  intro i hi l hl r hr
  change l < 9 at hl
  change r < 9 at hr
  have step : ∀ j < 8, bit (need d h a b v i) (atCell l r j k) →
      j+1 ≤ cut d window window G i l r := by
    intro j hj u
    have g : bit (takeW d v i) (atCell l r j k) := by
      by_contra x
      have p : bit (bad d h a b v) (atCell l r j k) :=
        bitAny.mpr ⟨i,hi,xorAnd.mpr ⟨u,x⟩⟩
      rw [← te,bitAnd,bitLayer hl hr hj lane.1] at p
      exact z p.2
    unfold takeW at g
    unfold cut
    split
    · rename_i a
      rw [decide_eq_true a] at g
      exact put_lower (u:=true) hl hr (s:=i%2) (by omega) hj lane.1 g
    · rename_i a
      rw [decide_eq_false a] at g
      exact put_lower (u:=false) hr hl (s:=i%2) (by omega) hj lane.1 g
  split
  · rename_i w
    apply step 0 (by decide)
    simp only [need,beq_iff_eq,if_pos w,bottom]
    exact (loc_cell hl hr (by decide : 0<8) lane.1 _ true).mpr
      (bitOnes.mpr (by have := lane.1;omega))
  · rename_i w
    have s : ∀ j < 8, bit (give d v (m i)) (atCell l r j k) →
        j+1 ≤ cut d window window G i l r := by
      intro j hj g
      apply step j hj
      simp only [need,beq_iff_eq,if_neg w]
      apply bitAny.mpr
      refine ⟨m i, hm.1 i hi, bitAnd.mpr ⟨g,(bitLayer hl hr hj lane.1 _).mpr ?_⟩⟩
      rw [cols_eq ha hb hi (hm.1 i hi)]
      exact (lane.2 i hi (m i)).mpr rfl
    unfold give at s
    unfold arrive
    split
    · rename_i a
      rw [decide_eq_false (not_le.mpr a)] at s
      exact put_upper (u:=false) hr hl (s:=m i%2) (by omega) lane.1 s
    · rename_i a
      rw [decide_eq_true (le_of_not_gt a)] at s
      exact put_upper (u:=true) hl hr (s:=m i%2) (by omega) lane.1 s


/- 压缩的确定性自动机证书 -/
def get (a pos len : Nat) := (a >>> pos) &&& ones len
def key (a i : Nat) := get a (3*i) 3
def anum (a side : Nat) := get a (24+16*side) 8
def fw (a side : Nat) := get a (32+16*side) 4
def ww (a side : Nat) := get a (36+16*side) 4
def gw (a q : Nat) := get a (56+4*q) 4
def tlen (a side : Nat) := 2*(fw a side + ww a side)
def alen (a side : Nat) := anum a side * tlen a side
def autom (a side : Nat) : Aut :=
  let b := if side == 0 then 72 else 72 + alen a 0
  ⟨anum a side,
   fun i s => get a (b+tlen a side*i+fw a side*s) (fw a side),
   fun i s => get a (b+tlen a side*i+2*fw a side+ww a side*s) (ww a side)⟩
def before (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => before f n + f n
def score (a q l r : Nat) :=
  get a (72+alen a 0+alen a 1+anum a 0*anum a 1*before (gw a) q+
    gw a q*(l*anum a 1+r)) (gw a q)

theorem get_lt (a p n : Nat) : get a p n < 2^n := by
  have h : get a p n ≤ ones n := Nat.and_le_right
  simp [ones,Nat.shiftLeft_eq] at h
  have := Nat.two_pow_pos n
  omega

def aok (L : Aut) :=
  decide (0 < L.n) && (L.f 0 0 == 0) && (L.w 0 0 == 0) &&
  every (fun i => every (fun s =>
    decide (L.f i s < L.n) && decide (L.w i s ≤ 65536) &&
    (i+s == 0 || decide (0 < L.f i s) && decide (0 < L.w i s))) 2) L.n
theorem aok_sound {L : Aut} (h : aok L) : L.Ok 65536 := by
  simp only [aok,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  refine ⟨h.1.1.1,h.1.1.2,h.1.2,?_⟩
  intro i hi s hs
  have b := all_ok (all_ok h.2 i hi) s hs
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,decide_eq_true_eq] at b
  omega

def verify (d h a : Nat) :=
  let L := autom a 0
  let R := autom a 1
  aok L && aok R &&
  every (fun i => every (fun l => every (fun r =>
    decide ((if i=h then 1 else arrive d L R (score a) (key a i) l r)
      ≤ cut d L R (score a) i l r)) R.n) L.n) 8

theorem verify_ok {d h a : Nat} (hh : h < 8) (hv : verify d h a) :
    Inv d h (key a) := by
  unfold verify at hv
  simp only [Bool.and_eq_true] at hv
  refine inv_of_legal hh (aok_sound hv.1.1) (aok_sound hv.1.2) (G:=score a) ?_ ?_
  · intro q l r
    apply le_trans (Nat.le_of_lt (get_lt ..))
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt (get_lt a (56+4*q) 4))
  · intro i hi l hl r hr
    exact of_decide_eq_true (all_ok (all_ok (all_ok hv.2 i hi) l hl) r hr)


def twin (d q : Nat) := if d = 2 then swapAt 2 3 q else swapAt 1 2 q
def sw (d i : Nat) := twin d (i/2)*2+i%2
def mate (d : Nat) (m : Nat → Nat) (i : Nat) := sw d (m (sw d i))

theorem twin_inv (d q : Nat) : twin d (twin d q) = q := by
  unfold twin; split <;> exact swap_inv ..
theorem sw_inv (d i : Nat) : sw d (sw d i) = i := by
  unfold sw
  rw [show (twin d (i/2)*2+i%2)/2 = twin d (i/2) by omega,twin_inv];omega
theorem sw_lt {d i : Nat} (h : i<8) : sw d i < 8 := by
  simp only [sw,twin,swapAt,beq_iff_eq]; split_ifs <;> omega
theorem sw_h {d h : Nat} (hh : h < 2) : sw d h = h := by
  simp only [sw,twin,swapAt,beq_iff_eq]; split_ifs <;> omega
theorem inv_mate {d h : Nat} {m : Nat → Nat} (_hd : d=2 ∨ d=3) (hh : h<2)
    (a : Inv d h m) : Inv d h (mate d m) := by
  obtain ⟨k,P,s,l,f,t⟩ := a
  refine ⟨k,fun i => P (sw d i),fun i hi => s _ (sw_lt hi),fun _ => l _,?_,?_⟩
  · dsimp only; rw [sw_h hh];exact f
  intro i hi ne x y a b
  have ni : sw d i ≠ h := fun g => ne (by rw [← sw_inv d i, g, sw_h hh])
  have H := t _ (sw_lt hi) ni x y a b
  let u := m (sw d i)
  have e : sw d u/2 < d ↔ u/2 < d := by
    simp only [sw,twin,swapAt,beq_iff_eq]; split_ifs <;> omega
  have j : sw d u%2=u%2 := by unfold sw;omega
  have p (x : Nat) : sw d (sw d u/2*2+x%2) = u/2*2+x%2 := by
    unfold sw
    rw [show ((twin d (u/2)*2+u%2)/2*2+x%2)/2=twin d (u/2) by omega,twin_inv]
    omega
  simp only [mate, show m (sw d i) = u from rfl, e,j,p]
  exact H

theorem inv_congr {d h : Nat} {m u : Nat → Nat} (a : Inv d h m)
    (e : ∀ i < 8, u i = m i) : Inv d h u := by
  obtain ⟨k,P,s,l,f,t⟩ := a
  exact ⟨k,P,s,l,f,fun i hi => by rw [e i hi];exact t i hi⟩

def corr (a b k : Nat) := 720*(7*a+b)+k
def Covered (d h v : Nat) :=
  ∀ a < 8, ∀ b < 7, ∀ m, Injects 8 m → ∀ k, Lane a b k m → bit v (corr a b k) → Inv d h m
theorem cover_or {d h u v : Nat} (a : Covered d h u) (b : Covered d h v) :
    Covered d h (u ||| v) := by
  intro i hi j hj m hm k l h
  exact (bitOr.mp h).elim (a i hi j hj m hm k l) (b i hi j hj m hm k l)

def matching (a b : Nat) (m : Nat → Nat) : Nat → Nat
  | 0 => ones 720
  | n+1 => fastCols a b n (m n) &&& matching a b m n
def mark (m : Nat → Nat) :=
  let a := m 7
  let b := swapAt 7 a (m 6) % 7
  ((matching a b m 8 &&& ones 720) <<< (720*(7*a+b)))

theorem cover_mark {d h : Nat} {m : Nat → Nat} (im : Inv d h m)
    (u : ∀ i < 8, m i < 8) : Covered d h (mark m) := by
  intro a ha b hb t ht k l g
  let x := m 7
  let y := swapAt 7 x (m 6) % 7
  have hx : x < 8 := u 7 (by decide)
  have hy : y < 7 := Nat.mod_lt _ (by decide)
  have hk := l.1
  change bit ((matching x y m 8 &&& ones 720) <<< (720*(7*x+y))) (corr a b k) at g
  simp only [bitL,bitAnd,bitOnes,corr] at g
  obtain ⟨rfl,rfl⟩ : x=a ∧ y=b := by omega
  have s : bit (matching x y m 8) k := by simpa using g.2.1
  apply inv_congr im
  suffices st : ∀ z ≤ 8, bit (matching x y m z) k → ∀ i < z, t i=m i from st _ le_rfl s
  intro z
  induction z with
  | zero => simp
  | succ z ih =>
    intro hz h1 i hi
    rw [matching,bitAnd] at h1
    rcases Nat.eq_or_lt_of_le (show i ≤ z by omega) with e|q
    · subst i
      rw [cols_eq hx hy (by omega) (u _ (by omega)), l.2 z (by omega)] at h1
      exact h1.1.symm
    exact ih (by omega) h1.2 i q

def marks (d a : Nat) := mark (key a) ||| mark (mate d (key a))
theorem covers {d h a : Nat} (hd : d=2 ∨ d=3) (hh : h<2) (t : Inv d h (key a)) :
    Covered d h (marks d a) := by
  have e : ∀ i, key a i < 8 := fun i => get_lt a (3*i) 3
  exact cover_or (cover_mark t fun i _ => e i)
    (cover_mark (inv_mate hd hh t) fun _ _ => sw_lt (e _))

def marked (d : Nat) (xs : List Nat) := xs.foldr (fun a r => marks d a ||| r) 0
theorem covers_list {d h : Nat} (hd : d=2 ∨ d=3) (hh : h<2)
    {f : Nat → Bool} (hf : ∀ a, f a → Inv d h (key a))
    (xs : List Nat) (t : xs.all f) : Covered d h (marked d xs) := by
  induction xs with
  | nil => intro a ha b hb m hm k l g; exact (bit0 g).elim
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at t
    exact cover_or (covers hd hh (hf x t.1)) (ih t.2)


theorem byD {d h : Nat} (hd : d=2 ∨ d=3) (hh : h<2)
    (xs : List Nat) (t : xs.all (verify d h)) : Covered d h (marked d xs) :=
  covers_list hd hh (fun _ => verify_ok (by omega)) xs t

theorem mergeCover {d h v : Nat} {x : Nat} (t : Covered d h x) (e : x = v) : Covered d h v := e ▸ t


/- Nondeterministic annotations. A block of k states is available at
   initialization. At a push the new annotation may depend on the pop. -/
def someN (f : Nat → Bool) (n : Nat) := (!(every (fun i => !(f i)) n))
theorem exists_ok {f : Nat → Bool} {n : Nat} (h : someN f n) : ∃ i < n, f i := by
  by_contra! b
  unfold someN at h
  have p : every (fun i => !(f i)) n := by
    clear h
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [every,Bool.and_eq_true]
      exact ⟨by simp [b n (by omega)],ih fun i hi => b i (by omega)⟩
  simp [p] at h

structure Graph where
  n : Nat
  k : Nat
  m : Nat
  E : Nat → Nat → Nat → Nat

def verG (A : Graph) : Bool :=
  decide (0<A.m) && decide (A.k*A.m ≤ A.n) &&
  every (fun i => every (fun s => every (fun t =>
    let z := A.E i s t
    z%8 == 7 || (decide (z/8 < A.n) &&
      (decide (A.k ≤ z/8) && decide (0 < z%8) ||
      decide (i<A.k) && s == 0 && z%8 == 0))) 3) 2) A.n &&
  every (fun x => every (fun s => someN (fun y => every (fun b =>
    someN (fun a => someN (fun t =>
      let z := A.E (A.k*x+a) s t
      z%8 != 7 && z/8 == A.k*y+b) 3) A.k) A.k) A.m) 2) A.m &&
  every (fun b => someN (fun a => someN (fun t =>
    A.E a 0 t == 8*b) 3) A.k) A.k

inductive Label (A : Graph) : Nat → Nat → Nat → Prop where
  | blank {a} : a < A.k → Label A 0 a 0
  | push {x a w s t} : Label A x a w → s < 2 → t < 3 → A.E a s t % 8 ≠ 7 →
    Label A (2*x+s) (A.E a s t / 8) (w + A.E a s t % 8)

variable {A : Graph}
theorem label_ok (ha : verG A) {x a w} (h : Label A x a w) :
    a < A.n ∧ x.size ≤ w ∧ (a < A.k → x=0) := by
  simp only [verG,Bool.and_eq_true,decide_eq_true_eq] at ha
  induction h with
  | blank hi =>
    have := Nat.mul_le_mul_left A.k ha.1.1.1.1
    have := ha.1.1.1.2
    simp;omega
  | @push x a w s t _ hs ht ne ih =>
    have b := all_ok (all_ok (all_ok ha.1.1.2 a ih.1) s hs) t ht
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at b
    by_cases z : 2*x+s=0
    · simp [z];omega
    have u := sz z
    rw [show (2*x+s)/2 = x by omega] at u
    omega

theorem label_pop (ha : verG A) {x a w} (h : Label A x a w) :
    ∃ i j t, Label A (x/2) i j ∧ t < 3 ∧ A.E i (x%2) t % 8 ≠ 7 ∧
      A.E i (x%2) t / 8 = a ∧ w = j+A.E i (x%2) t%8 := by
  cases h with
  | blank hb =>
    simp only [verG,Bool.and_eq_true] at ha
    obtain ⟨i,hi,u⟩ := exists_ok (all_ok ha.2 a hb)
    obtain ⟨t,ht,e⟩ := exists_ok u
    have := eq_of_beq e
    exact ⟨i,0,t,Label.blank hi,ht,by change A.E i 0 t%8 ≠ 7;omega,
      by change A.E i 0 t/8 = a;omega,by change 0=0+A.E i 0 t%8;omega⟩
  | @push x i j s t H hs ht e =>
    rw [show (2*x+s)/2=x by omega,show (2*x+s)%2=s by omega]
    exact ⟨i,j,t,H,ht,e,rfl,rfl⟩

theorem label_start (ha : verG A) (x : Nat) :
    ∃ i < A.m, ∀ b < A.k, ∃ w, Label A x (A.k*i+b) w ∧ w ≤ 7*x.size := by
  simp only [verG,Bool.and_eq_true,decide_eq_true_eq] at ha
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases z : x=0
    · subst x
      exact ⟨0,ha.1.1.1.1,fun b hb => ⟨0,by simpa using Label.blank hb,by omega⟩⟩
    obtain ⟨i,hi,q⟩ := ih (x/2) (by omega)
    obtain ⟨y,hy,e⟩ := exists_ok (all_ok (all_ok ha.1.2 _ hi) (x%2) (by omega))
    refine ⟨y,hy,?_⟩
    intro b hb
    obtain ⟨a,hc,g⟩ := exists_ok (all_ok e b hb)
    obtain ⟨t,ht,r⟩ := exists_ok g
    simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at r
    obtain ⟨w,hw,le⟩ := q a hc
    have u := hw.push (s:=x%2) (by omega) ht r.1
    rw [show 2*(x/2)+x%2=x by omega,r.2] at u
    exact ⟨_,u,by rw [sz z];omega⟩


def graph (a i : Nat) : Graph :=
  let b := 24 + 15*i
  let u := if i == 0 then 54 else 54 + 48 * get a 24 5
  ⟨get a b 5,get a (b+5) 5,get a (b+10) 5,fun x s t => get a (u+8*(6*x+3*s+t)) 8⟩
def tab (a i l r : Nat) :=
  let x := get a 24 5
  let y := get a 39 5
  get a (54+48*(x+y)+4*((i*x+l)*y+r)) 4
def ncost (v p : Nat) := if v == 1 then 0 else p+v
def checkEdge (L R : Graph) (G : Nat → Nat → Nat → Nat) (i e : Nat) :=
  every (fun l => every (fun r => every (fun s => every (fun t =>
    let z := L.E l s t
    let v := G i (z/8) r
    z%8 == 7 || v == 0 || someN (fun t' =>
      let b := R.E r (e%2) t'
      let q := G (e/2*2+s) l (b/8)
      b%8 != 7 && q != 0 && (q == 1 || (v != 1 && decide (q+b%8 ≤ v+z%8)))) 3
    ) 3) 2) R.n) L.n
def flipG (G : Nat → Nat → Nat → Nat) (i l r : Nat) := G i r l
def nverify (d h a : Nat) :=
  let L := graph a 0
  let R := graph a 1
  let G := tab a
  verG L && verG R &&
  every (fun l => every (fun r => G h l r != 1) R.n) L.n &&
  every (fun i =>
    every (fun x => every (fun y => someN (fun u => someN (fun v =>
      G i (L.k*x+u) (R.k*y+v) != 0) R.k) L.k) R.m) L.m &&
    (i==h || if key a i / 2 < d then checkEdge L R G i (key a i)
      else checkEdge R L (flipG G) i (key a i))) 8

def Pay (L R : Graph) (G : Nat → Nat → Nat → Nat) (i x y p : Nat) : Prop :=
  ∃ l r v w, Label L x l v ∧ Label R y r w ∧ G i l r ≠ 0 ∧ p=ncost (G i l r) (v+w)

theorem pay_flip {L R : Graph} {G : Nat → Nat → Nat → Nat} {i x y p : Nat} :
    Pay R L (flipG G) i y x p ↔ Pay L R G i x y p := by
  unfold Pay flipG
  constructor <;> rintro ⟨l,r,v,w,u,b,q,e⟩ <;>
    exact ⟨r,l,w,v,b,u,q,by rw [Nat.add_comm w v];exact e⟩

theorem pay_step {L R : Graph} {G : Nat → Nat → Nat → Nat} {i x y p e : Nat}
    (hl : verG L) (hr : verG R) (c : checkEdge L R G i e) (he : Pay L R G i x y p) :
    ∃ v ≤ p, Pay L R G (e/2*2+x%2) (x/2) (2*y+e%2) v := by
  obtain ⟨l,r,v,w,j,g,b,rfl⟩ := he
  obtain ⟨m,n,t,f,u,z,rfl,rfl⟩ := label_pop hl j
  have a := all_ok (all_ok (all_ok (all_ok c _ (label_ok hl f).1) _ (label_ok hr g).1)
    (x%2) (by omega)) _ u
  simp only [Bool.or_eq_true,beq_iff_eq, z,b,false_or] at a
  obtain ⟨t',ht',q⟩ := exists_ok a
  simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq] at q
  have s := g.push (s:=e%2) (by omega) ht' q.1.1
  refine ⟨_,?_,m,_,n,_,f,s,q.1.2,rfl⟩
  unfold ncost; simp only [beq_iff_eq];split_ifs <;> omega

theorem nverify_ok {d h a : Nat} (hv : nverify d h a) : Inv d h (key a) := by
  let L := graph a 0
  let R := graph a 1
  let G := tab a
  unfold nverify at hv
  simp only [Bool.and_eq_true] at hv
  have hl : verG L := hv.1.1.1
  have hr : verG R := hv.1.1.2
  refine ⟨16,Pay L R G,?_,?_,?_,?_⟩
  · intro i hi x y
    obtain ⟨l,u,b⟩ := label_start hl x
    obtain ⟨r,v,c⟩ := label_start hr y
    have e := all_ok hv.2 i hi
    rw [Bool.and_eq_true] at e
    obtain ⟨s,hs,j⟩ := exists_ok (all_ok (all_ok e.1 l u) r v)
    obtain ⟨t,ht,k⟩ := exists_ok j
    obtain ⟨p,f,hp⟩ := b s hs
    obtain ⟨q,g,hq⟩ := c t ht
    have z : G i (L.k*l+s) (R.k*r+t) < 16 := get_lt _ _ 4
    refine ⟨_,⟨_,_,_,_,f,g,bne_iff_ne.mp k,rfl⟩,?_⟩
    unfold ncost;split <;> omega
  · rintro i x y _ ⟨l,r,v,w,j,g,b,rfl⟩ hp
    have f := (label_ok hl j).2.1
    have q := (label_ok hr g).2.1
    unfold ncost at hp ⊢; split at hp <;> simp_all only [Bool.false_eq_true, if_false, if_true] <;> omega
  · rintro x y _ ⟨l,r,v,w,j,g,b,rfl⟩
    have e : G h l r ≠ 1 := bne_iff_ne.mp (all_ok (all_ok hv.1.2 l (label_ok hl j).1) r (label_ok hr g).1)
    unfold ncost;simp only [beq_iff_eq,if_neg e];omega
  · intro i hi ne x y p f
    have v := all_ok hv.2 i hi
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,ne,false_or] at v
    dsimp only
    split at v
    · rename_i b; simp only [if_pos b]
      exact pay_step hl hr v.2 f
    · rename_i b; simp only [if_neg b]
      obtain ⟨z,l,r⟩ := pay_step hr hl v.2 (pay_flip.mpr f)
      exact ⟨z,l,pay_flip.mp r⟩

theorem byN {d h : Nat} (hd : d=2 ∨ d=3) (hh : h<2)
    (xs : List Nat) (t : xs.all (nverify d h)) : Covered d h (marked d xs) :=
  covers_list hd hh (fun _ => nverify_ok) xs t


def passes (d h v a b : Nat) :=
  testBlock d h a b (if d=1 then 20 else if d=2 then 38 else if d=3 then 29 else 12)
    (v >>> (720*(7*a+b)))
def Done (d h : Nat) := ∀ m, Injects 8 m → Inv d h m

theorem assemble {d h v : Nat} (hh : h < 8) (e : Covered d h v)
    (u : ∀ a < 8, ∀ b < 7, passes d h v a b) : Done d h := by
  intro m hm
  obtain ⟨a,ha,b,hb,k,t⟩ := lane_cover hm
  exact block_ok hh ha hb (u a ha b hb) (fun m hm k w z =>
    e _ ha _ hb m hm k w (bitR.mp z)) m hm k t

theorem cover_zero (d h : Nat) : Covered d h 0 := by
  intro a ha b hb m hm k l q
  exact (bit0 q).elim

theorem seven {P : Nat → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3)
    (e : P 4) (f : P 5) (g : P 6) : ∀ b < 7,P b := by
  intro i hi
  interval_cases i <;> assumption
theorem eight {P : Nat → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3)
    (e : P 4) (f : P 5) (g : P 6) (h : P 7) : ∀ b < 8,P b := by
  intro i hi
  interval_cases i <;> assumption


/- 从单缺口表回到一般部分表 -/
abbrev X := Nat × Nat × Nat
abbrev Rel8 := Nat → Dir → Nat → Prop

def adv (d : Dir) (o l r : Nat) : X :=
  match d with
  | .Z => (o,l,r)
  | .L => (o/2*2+l%2,l/2,2*r+o%2)
  | .R => (o/2*2+r%2,2*l+o%2,r/2)
def width (x : X) := x.2.1.size + x.2.2.size
def Dom (S : Finset Nat) (x : X) := x.1/2 ∈ S

structure Tiny (S : Finset Nat) (R : Rel8) : Prop where
  small : S.card ≤ 4
  src : ∀ {i d e}, R i d e → i/2 ∈ S
  dst : ∀ {i d e}, R i d e → e/2 ∈ S
  moves : ∀ {i d e}, R i d e → d ≠ .Z
  det : ∀ {i d e d' e'}, R i d e → R i d' e' → e=e'
  rev : ∀ {i j d e d'}, R i d e → R j d' e → i=j
  dir : ∀ {i j d e d' e'}, R i d e → R j d' e' → e/2=e'/2 → d=d'

theorem completeTable {R : Nat → Nat → Prop}
    (bd : ∀ i j, R i j → i<8 ∧ j<8)
    (det : ∀ i j k, R i j → R i k → j=k)
    (rev : ∀ i j k, R i k → R j k → i=j) :
    ∃ m, Injects 8 m ∧ ∀ i j, R i j → m i=j := by
  classical
  let S := (range 8).filter fun i => ∃ j,R i j
  have sub (i j) (u : R i j) : i ∈ S :=
    mem_filter.mpr ⟨mem_range.mpr (bd i j u).1, j,u⟩
  have aux : ∀ n : Nat, ∀ A : Finset Nat, S ⊆ A → A ⊆ range 8 → A.card ≤ n →
      ∃ f : Nat → Nat, (∀ i ∈ A, f i < 8) ∧ (∀ i ∈ A, ∀ j ∈ A, f i=f j → i=j) ∧
        ∀ i j, R i j → f i=j := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A sa ar ca
      by_cases t : A ⊆ S
      · have g : ∀ i ∈ A, ∃ j, R i j := fun i hi => (mem_filter.mp (t hi)).2
        choose! f hf using g
        exact ⟨f,fun i hi => (bd _ _ (hf _ hi)).2,fun i hi j hj e =>
          rev i j _ (hf _ hi) (e.symm ▸ hf j hj),fun i j r => det _ _ _ (hf _ (sa (sub i j r))) r⟩
      obtain ⟨a,ha,na⟩ := Set.not_subset.mp t
      have se : S ⊆ A.erase a := by
        intro i hi; exact mem_erase.mpr ⟨fun e => na (e ▸ hi), sa hi⟩
      have ec := card_erase_lt_of_mem ha
      obtain ⟨f,b,h,c⟩ := ih (A.erase a).card (by omega) _ se
        (Subset.trans (erase_subset _ _) ar) le_rfl
      have ac : A.card ≤ 8 := by simpa using card_le_card ar
      have g : ¬ range 8 ⊆ (A.erase a).image f := by
        intro p
        have w := (card_le_card p).trans card_image_le
        rw [card_range] at w;omega
      obtain ⟨y,uy,ny⟩ := Set.not_subset.mp g
      have miss (i) (hi : i ∈ A) (z : i ≠ a) : f i ≠ y := fun w =>
        ny (mem_image.mpr ⟨i,mem_erase.mpr ⟨z,hi⟩,w⟩)
      refine ⟨fun i => if i=a then y else f i,?_,?_,?_⟩
      · intro i hi; dsimp only; split
        · exact mem_range.mp uy
        · exact b i (mem_erase.mpr ⟨by assumption,hi⟩)
      · intro i hi j hj e
        dsimp only at e
        split_ifs at e with u v w
        · exact u.trans v.symm
        · exact (miss j hj v e.symm).elim
        · exact (miss i hi u e).elim
        exact h i (mem_erase.mpr ⟨u,hi⟩) j (mem_erase.mpr ⟨w,hj⟩) e
      intro i j r
      dsimp only
      rw [if_neg (mem_erase.mp (se (sub i j r))).1]
      exact c i j r
  obtain ⟨m,u,v,z⟩ := aux 8 (range 8) (filter_subset _ _) (Subset.refl _) (by simp)
  exact ⟨m,⟨fun i hi => u _ (mem_range.mpr hi),fun i hi j hj => v _ (mem_range.mpr hi)
    _ (mem_range.mpr hj)⟩,z⟩


noncomputable def idx (A : Finset Nat) (i : Nat) := if h : i ∈ A then (A.equivFin ⟨i,h⟩).val else 0
theorem idx_lt {A : Finset Nat} {i : Nat} (h : i ∈ A) : idx A i < A.card := by
  rw [idx,dif_pos h]; exact Fin.isLt _
theorem idx_eq {A : Finset Nat} {i j : Nat} (h : i ∈ A) (g : j ∈ A) (e : idx A i = idx A j) :
    i=j := by
  rw [idx,idx,dif_pos h,dif_pos g] at e
  exact congrArg Subtype.val (A.equivFin.injective (Fin.ext e))

theorem label {A S : Finset Nat} {x : Nat} (hs : S.card ≤ 4) (ha : A ⊆ S) (hx : x ∈ A) :
    ∃ f : Nat → Nat, f x=0 ∧ (∀ i ∈ S, f i < 4 ∧ (f i < A.card ↔ i ∈ A)) ∧
      ∀ i ∈ S, ∀ j ∈ S, f i=f j → i=j := by
  let g := fun i => if i ∈ A then idx A i else A.card+idx (S \ A) i
  have u (i) (hi : i ∈ S) : g i < 4 ∧ (g i < A.card ↔ i ∈ A) := by
    have ac := card_le_card ha
    have cc := card_sdiff_add_card_eq_card ha
    unfold g
    split
    · rename_i h; have := idx_lt h; simp only [h,iff_true];omega
    · rename_i h; have := idx_lt (mem_sdiff.mpr ⟨hi,h⟩);simp only [h,iff_false];omega
  have eq (i) (hi : i ∈ S) (j) (hj : j ∈ S) (e : g i = g j) : i=j := by
    have hi' := (u i hi).2
    have hj' := (u j hj).2
    by_cases h : i ∈ A
    · have k := hj'.mp (e ▸ hi'.mpr h)
      exact idx_eq h k (by simpa [g,h,k] using e)
    · have k : j ∉ A := fun p => h (hi'.mp (e.symm ▸ hj'.mpr p))
      exact idx_eq (mem_sdiff.mpr ⟨hi,h⟩) (mem_sdiff.mpr ⟨hj,k⟩) (by simpa [g,h,k] using e)
  let v := Equiv.swap (g x) 0
  refine ⟨fun i => v (g i),Equiv.swap_apply_left ..,?_,fun i hi j hj e => eq _ hi _ hj (v.injective e)⟩
  intro i hi
  dsimp only
  have p := u i hi
  have q := (u x (ha hx)).2.mpr hx
  have t := (u x (ha hx)).1
  by_cases e : g i = g x
  · rw [e,show v (g x) = 0 from Equiv.swap_apply_left ..];rw [← p.2];omega
  by_cases z : g i = 0
  · rw [z,show v 0 = g x from Equiv.swap_apply_right ..];rw [← p.2];omega
  rw [show v (g i)=g i from Equiv.swap_apply_of_ne_of_ne e z];exact p

def ch (f : Nat → Nat) (i : Nat) := 2*f (i/2)+i%2

def Guarded (S : Finset Nat) (R : Rel8) (h : Nat) (K : Nat) :=
  ∃ P : X → Nat → Prop,
    (∀ x, Dom S x → ∃ a, P x a ∧ a ≤ K*(width x+1)) ∧
    (∀ x a, P x a → 0<a → width x ≤ a) ∧
    (∀ x : X, x.1=h → ∀ a, P x a → 0<a) ∧
    ∀ i d e, R i d e → ∀ l r a, P (i,l,r) a → ∃ b ≤ a, P (adv d e l r) b


def Verified := ∀ d, 0 < d → d ≤ 4 → ∀ h < 2, Done d h

set_option maxHeartbeats 800000 in
theorem guarded (ok : Verified) {S : Finset Nat} {R : Rel8} (t : Tiny S R) (h : Nat)
    (hs : h/2 ∈ S) (he : ∀ d e, ¬ R h d e) : ∃ K, Guarded S R h K := by
  classical
  let left := fun q => ∃ i e, R i .L e ∧ e/2=q
  let A := S.filter fun q => (left q ↔ left (h/2))
  have hx : h/2 ∈ A := mem_filter.mpr ⟨hs,Iff.rfl⟩
  obtain ⟨f,f0,fr,fi⟩ := label t.small (filter_subset _ _) hx
  have bound (i) (u : i/2 ∈ S) : ch f i < 8 := by
    have := (fr _ u).1;unfold ch;omega
  have inj (i j) (u : i/2 ∈ S) (v : j/2 ∈ S) (e : ch f i = ch f j) : i=j := by
    unfold ch at e
    have z := fi _ u _ v (by omega);omega
  let M := fun x y => ∃ i d e, R i d e ∧ ch f i=x ∧ ch f e=y
  have c : ∃ m, Injects 8 m ∧ ∀ i j, M i j → m i=j := by
    apply completeTable
    · rintro _ _ ⟨i,d,e,u,rfl,rfl⟩
      exact ⟨bound _ (t.src u),bound _ (t.dst u)⟩
    · rintro _ _ _ ⟨i,d,e,u,rfl,rfl⟩ ⟨j,d',e',v,p,rfl⟩
      obtain rfl := inj _ _ (t.src v) (t.src u) p
      rw [t.det u v]
    · rintro _ _ _ ⟨i,d,e,u,rfl,rfl⟩ ⟨j,d',e',v,rfl,p⟩
      obtain rfl := inj _ _ (t.dst v) (t.dst u) p
      rw [t.rev u v]
  obtain ⟨m,hm,q⟩ := c
  have bh : ch f h < 2 := by simp [ch,f0];omega
  obtain ⟨K,P,startP,szP,finP,stepP⟩ := ok A.card (card_pos.mpr ⟨_,hx⟩)
    ((card_le_card (show A ⊆ S from filter_subset _ _)).trans t.small) (ch f h) bh m hm
  let F := fun (x : X) => if left (h/2) then P (ch f x.1) x.2.1 x.2.2
    else P (ch f x.1) x.2.2 x.2.1
  refine ⟨K,F,?_,?_,?_,?_⟩
  · intro x u
    unfold F width
    split
    · exact startP _ (bound _ u) _ _
    · rw [Nat.add_comm x.2.1.size];exact startP _ (bound _ u) _ _
  · rintro x a u w
    unfold F at u;unfold width
    split at u
    · exact szP _ _ _ _ u w
    · rw [Nat.add_comm];exact szP _ _ _ _ u w
  · intro x u a w
    unfold F at w;rw [u] at w
    split at w <;> exact finP _ _ _ w
  · intro i d e u l r a w
    have ne : ch f i ≠ ch f h := fun g => he d e (inj _ _ (t.src u) hs g ▸ u)
    have g := stepP _ (bound _ (t.src u)) ne
    have v := q _ _ ⟨i,d,e,u,rfl,rfl⟩
    have z : left (e/2) ↔ d=.L := by
      constructor
      · rintro ⟨j,o,y,jj⟩
        exact t.dir u y jj.symm
      rintro rfl; exact ⟨_,_,u,rfl⟩
    have y : m (ch f i) / 2 < A.card ↔ (d=.L ↔ left (h/2)) := by
      rw [v, show ch f e/2 = f (e/2) by unfold ch;omega,(fr _ (t.dst u)).2]
      simp only [mem_filter,t.dst u,true_and,z]
    have p (x : Nat) : m (ch f i)/2*2+x%2 = ch f (e/2*2+x%2) := by
      rw [v];unfold ch;rw [show (e/2*2+x%2)/2=e/2 by omega];omega
    have s : m (ch f i)%2=e%2 := by rw [v];unfold ch;omega
    have nd := t.moves u

    cases d with
    | Z => exact (nd rfl).elim
    | L =>
      by_cases b : left (h/2)
      · have g1 : m (ch f i)/2 < A.card := y.mpr (by simp [b])
        simp only [F, if_pos b, adv] at w ⊢
        have j := g _ _ _ w
        simp only [if_pos g1,p,s] at j
        exact j
      · have g1 : ¬ m (ch f i)/2 < A.card := by rw [y];simp [b]
        simp only [F, if_neg b, adv] at w ⊢
        have j := g _ _ _ w
        simp only [if_neg g1,p,s] at j
        exact j
    | R =>
      by_cases b : left (h/2)
      · have g1 : ¬ m (ch f i)/2 < A.card := by rw [y];simp [b]
        simp only [F, if_pos b, adv] at w ⊢
        have j := g _ _ _ w
        simp only [if_neg g1,p,s] at j
        exact j
      · have g1 : m (ch f i)/2 < A.card := y.mpr (by simp [b])
        simp only [F, if_neg b, adv] at w ⊢
        have j := g _ _ _ w
        simp only [if_pos g1,p,s] at j
        exact j

/- 相对配置数量和首次停机时间 -/
def maxId (S : Finset Nat) := (S.sup id + 1)*2
theorem inside {S : Finset Nat} {i : Nat} (h : i/2 ∈ S) : i < maxId S := by
  have p : i/2 ≤ S.sup id := le_sup (f:=id) h
  unfold maxId;omega

def limit (S : Finset Nat) (K : Nat) (x : X) :=
  let m := 2^(K*(x.2.1+x.2.2+1))
  maxId S * (m*m)

set_option maxHeartbeats 600000 in
theorem orbit_limit (ok : Verified) {S : Finset Nat} {R : Rel8} (t : Tiny S R)
    (F : X → X) (H : Nat → Prop)
    (stop : ∀ i, H i → ∀ d e, ¬R i d e)
    (st : ∀ i l r, F (i,l,r) = (i,l,r) ∨ ∃ d e, R i d e ∧ F (i,l,r) = adv d e l r)
    (fix : ∀ x : X, H x.1 → F x=x) :
    ∃ K, ∀ x, Dom S x → ((∃ n : Nat, H (F^[n] x).1) ↔ H (F^[limit S K x] x).1) := by
  classical
  have all : ∀ i, i/2 ∈ S → H i → ∃ k, Guarded S R i k :=
    fun i u v => guarded ok t i u (stop i v)
  choose! c g using all
  let K := (range (maxId S)).sup c
  refine ⟨K,?_⟩
  intro x hx
  refine ⟨fun e => ?_,fun v => ⟨_,v⟩⟩
  let n := Nat.find e
  have endH : H (F^[n] x).1 := Nat.find_spec e
  have dom : ∀ j, Dom S (F^[j] x) := by
    intro j
    induction j with
    | zero => exact hx
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      generalize F^[j] x = y at ih ⊢
      obtain ⟨i,l,r⟩ := y
      rcases st i l r with u|⟨d,o,u,v⟩
      · rw [u];exact ih
      rw [v]
      have := t.dst u
      cases d <;> simp only [Dom,adv] <;>
        first | assumption | rw [show (o/2*2+l%2)/2=o/2 by omega];assumption
              | rw [show (o/2*2+r%2)/2=o/2 by omega];assumption
  let h := (F^[n] x).1
  obtain ⟨P,b,s,u,v⟩ := g h (dom n) endH
  obtain ⟨a,ha,ca⟩ := b x hx
  have advance (y : X) (w : Nat) (py : P y w) (j : Nat) :
      ∃ z ≤ w, P (F^[j] y) z := by
    induction j with
    | zero => exact ⟨w,le_rfl,py⟩
    | succ j ih =>
      obtain ⟨z,zle,pz⟩ := ih
      rw [Function.iterate_succ_apply']
      generalize F^[j] y = o at pz ⊢
      obtain ⟨i,l,r⟩ := o
      rcases st i l r with q|⟨d,e,e1,e2⟩
      · rw [q]; exact ⟨z,zle,pz⟩
      rw [e2]
      obtain ⟨b',le,q⟩ := v _ _ _ e1 _ _ _ pz
      exact ⟨b',le.trans zle,q⟩
  have size (j) (hj : j ≤ n) : width (F^[j] x) ≤ K*(x.2.1+x.2.2+1) := by
    obtain ⟨w,l,p⟩ := advance x a ha j
    obtain ⟨w',l',p'⟩ := advance _ _ p (n-j)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj] at p'
    have up : c h ≤ K := le_sup (mem_range.mpr (inside (dom n)))
    have aa := (s _ _ p ((u _ rfl _ p').trans_le l')).trans (l.trans ca)
    apply aa.trans
    exact Nat.mul_le_mul up (by
      have m := Nat.size_le.mpr (Nat.lt_two_pow_self (n:=x.2.1))
      have b := Nat.size_le.mpr (Nat.lt_two_pow_self (n:=x.2.2))
      unfold width;omega)
  have unique (i j : Nat) (hj : j ≤ n) (ij : i < j) (eq : F^[i] x=F^[j] x) : False := by
    have v := congrArg (F^[n-j]) eq
    simp only [← Function.iterate_add_apply,Nat.sub_add_cancel hj] at v
    exact Nat.find_min e (show n-j+i<n by omega) (by rw [v];exact endH)
  let B := K*(x.2.1+x.2.2+1)
  have le : n ≤ limit S K x := by
    let box := range (maxId S) ×ˢ (range (2^B) ×ˢ range (2^B))
    have z : (range n).card ≤ box.card := by
      apply card_le_card_of_injOn (fun i => F^[i] x)
      · intro i hi
        have a := size i (Nat.le_of_lt (mem_range.mp hi))
        unfold width at a
        exact mem_product.mpr ⟨mem_range.mpr (inside (dom i)), mem_product.mpr
          ⟨mem_range.mpr (Nat.size_le.mp (by dsimp only [B];omega)),
           mem_range.mpr (Nat.size_le.mp (by dsimp only [B];omega))⟩⟩
      · intro i hi j hj eq
        rcases lt_trichotomy i j with q|q|q
        · exact (unique i j (mem_range.mp hj).le q eq).elim
        · exact q
        · exact (unique j i (mem_range.mp hi).le q eq.symm).elim
    simpa only [box,B,card_range,card_product,limit] using z
  rw [← Nat.sub_add_cancel le, Function.iterate_add_apply, Function.iterate_fixed (fix _ endH)]
  exact endH


/- 消去原地移动 -/
structure Raw (S : Finset Nat) (R : Rel8) : Prop where
  small : S.card ≤ 4
  src : ∀ {i d e}, R i d e → i/2 ∈ S
  dst : ∀ {i d e}, R i d e → e/2 ∈ S
  det : ∀ {i d e d' e'}, R i d e → R i d' e' → d=d' ∧ e=e'
  rev : ∀ {i j d e d'}, R i d e → R j d' e → i=j
  dir : ∀ {i j d e d' e'}, R i d e → R j d' e' → e/2=e'/2 → d=d'

abbrev Zpath (R : Rel8) := Relation.ReflTransGen (fun i j => R i .Z j)
def noneAt (R : Rel8) (i : Nat) := ∀ d e, ¬ R i d e
def ends (R : Rel8) (i : Nat) := ∃ j, Zpath R i j ∧ noneAt R j
def move (R : Rel8) (i : Nat) (d : Dir) (e : Nat) :=
  d ≠ .Z ∧ ∃ j, Zpath R i j ∧ R j d e
def freeAt (R : Rel8) (q : Nat) := ∀ i e, R i .Z e → e/2 ≠ q
noncomputable def active (S : Finset Nat) (R : Rel8) : Finset Nat := by
  classical exact S.filter (freeAt R)
def reduced (R : Rel8) (i : Nat) (d : Dir) (e : Nat) := freeAt R (i/2) ∧ move R i d e

variable {S : Finset Nat} {R : Rel8}
theorem quiet {i j : Nat} (t : Raw S R) (v : Zpath R i j) (h : j/2 ∈ S) : i/2 ∈ S := by
  rcases v.cases_head with e | ⟨a,u,_⟩
  · exact e.symm ▸ h
  exact t.src u

theorem zunique (t : Raw S R) {i j k : Nat} (p : Zpath R i j) (q : Zpath R i k)
    (a : ∀ x, ¬R j .Z x) (b : ∀ x, ¬R k .Z x) : j=k := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl =>
    rcases q.cases_head with h|⟨x,h,_⟩
    · exact h
    exact (a x h).elim
  | @head x y e _ ih =>
    rcases q.cases_head with h|⟨z,u,v⟩
    · exact (b y (h ▸ e)).elim
    obtain rfl := (t.det e u).2
    exact ih v

theorem zback (t : Raw S R) {i j k : Nat} (p : Zpath R i k) (q : Zpath R j k)
    (a : freeAt R (i/2)) (b : freeAt R (j/2)) : i=j := by
  induction p with
  | refl =>
    rcases q.cases_tail with h|⟨x,_,e⟩
    · exact h
    exact (a _ _ e rfl).elim
  | @tail x y _ e ih =>
    rcases q.cases_tail with g|⟨z,u,v⟩
    · exact (b _ _ e (by rw [g])).elim
    obtain rfl := t.rev e v
    exact ih u

theorem move_det (t : Raw S R) {i d e d' e'} (x : move R i d e) (y : move R i d' e') :
    d=d' ∧ e=e' := by
  obtain ⟨n,j,u,g⟩ := x
  obtain ⟨n',k,v,h⟩ := y
  obtain rfl := zunique t u v (fun _ e => n (t.det g e).1) (fun _ e => n' (t.det h e).1)
  exact t.det g h
theorem ends_move (t : Raw S R) (i) (z : ends R i) : noneAt (move R) i := by
  rintro d e ⟨n,k,v,h⟩
  obtain ⟨j,u,a⟩ := z
  obtain rfl := zunique t u v (a _) (fun _ e => n (t.det h e).1)
  exact a _ _ h

theorem active_iff {q : Nat} : q ∈ active S R ↔ q ∈ S ∧ freeAt R q := by
  classical simp [active]
theorem active_out (t : Raw S R) {i d e} (u : move R i d e) : e/2 ∈ active S R := by
  obtain ⟨ne,j,_,r⟩ := u
  exact active_iff.mpr ⟨t.dst r,fun _ _ q h => ne (t.dir r q h.symm)⟩
theorem tiny (t : Raw S R) : Tiny (active S R) (reduced R) where
  small := (card_le_card (by intro q h;exact (active_iff.mp h).1 : active S R ⊆ S)).trans t.small
  src := by rintro _ _ _ ⟨f,_,j,u,g⟩;exact active_iff.mpr ⟨quiet t u (t.src g),f⟩
  dst := fun h => active_out t h.2
  moves := fun h => h.2.1
  det := fun g h => (move_det t g.2 h.2).2
  rev := by
    rintro _ _ _ _ _ ⟨f,_,j,u,g⟩ ⟨v,_,k,w,h⟩
    obtain rfl := t.rev g h
    exact zback t u w f v
  dir := by
    rintro _ _ _ _ _ _ ⟨_,_,_,_,g⟩ ⟨_,_,_,_,h⟩
    exact t.dir g h



theorem pr_mem (S : Finset Nat) : PrimrecPred (fun i => i ∈ S) := by
  induction S using Finset.induction_on with
  | empty =>
    exact ((Primrec.eq.comp (Primrec.const 0) (Primrec.const 1)) : PrimrecPred
      (fun _ : Nat => (0:Nat)=1)).of_eq (by simp)
  | @insert x s h ih =>
    exact ((Primrec.eq.comp Primrec.id (Primrec.const x)).or ih).of_eq (by simp)

theorem pr_small (P : Nat → Prop) (n : Nat) (h : ∀ i, P i → i<n) : PrimrecPred P := by
  classical
  exact (pr_mem ((range n).filter P)).of_eq fun i => by
    simp only [mem_filter,mem_range]
    exact ⟨And.right,fun p => ⟨h i p,p⟩⟩

theorem pr_finite (f : Nat → X → X) (g : ∀ i, Primrec (f i)) (n : Nat)
    (b : ∀ i ≥ n, f i = id) : Primrec (fun x : X => f x.1 x) := by
  have a (m : Nat) : Primrec (fun x : X => if x.1 < m then f x.1 x else x) := by
    induction m with
    | zero => simp; exact Primrec.id
    | succ m ih =>
      apply (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const m)) (g m) ih).of_eq
      intro x
      by_cases e : x.1=m
      · simp [e]
      split_ifs <;> first | rfl | omega
  apply (a n).of_eq
  intro x
  split
  · rfl
  · rw [b _ (by omega)];rfl

theorem pr_adv (d : Dir) (e : Nat) : Primrec (fun x : X => adv d e x.2.1 x.2.2) := by
  have l : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have r : Primrec (fun x : X => x.2.2) := Primrec.snd.comp Primrec.snd
  cases d with
  | Z => exact (Primrec.const e).pair (l.pair r)
  | L =>
    exact (Primrec.nat_add.comp (Primrec.const (e/2*2)) (Primrec.nat_mod.comp l (Primrec.const 2))).pair
      ((Primrec.nat_div.comp l (Primrec.const 2)).pair
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) r) (Primrec.const (e%2))))
  | R =>
    exact (Primrec.nat_add.comp (Primrec.const (e/2*2)) (Primrec.nat_mod.comp r (Primrec.const 2))).pair
      ((Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) l) (Primrec.const (e%2))).pair
      (Primrec.nat_div.comp r (Primrec.const 2)))

theorem pr_pow : Primrec (fun n : Nat => 2^n : Nat → Nat) := by
  have p : Primrec (fun n : Nat => (fun a : Nat => a*2)^[n] 1) :=
    Primrec.nat_iterate (h:=fun _ a => a*2) Primrec.id (Primrec.const 1)
      (Primrec.nat_mul.comp Primrec.snd (Primrec.const 2))
  apply p.of_eq
  intro n; induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,pow_succ]

theorem pr_limit (S : Finset Nat) (k : Nat) : Primrec (limit S k) := by
  have m : Primrec (fun x : X => 2^(k*(x.2.1+x.2.2+1)) : X → Nat) :=
    pr_pow.comp (Primrec.nat_mul.comp (Primrec.const k) (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.const 1)))
  exact Primrec.nat_mul.comp (Primrec.const _) (Primrec.nat_mul.comp m m)


inductive Runs (R : Rel8) : X → Prop
  | final (i l r) : noneAt R i → Runs R (i,l,r)
  | prev (i l r d e) : R i d e → Runs R (adv d e l r) → Runs R (i,l,r)

theorem runs_z {i j l r} (u : Zpath R i j) (h : Runs R (j,l,r)) : Runs R (i,l,r) := by
  induction u using Relation.ReflTransGen.head_induction_on with
  | refl => exact h
  | head e _ ih => exact .prev _ _ _ .Z _ e ih

def Follows (F : X → X) (R : Rel8) :=
  (∀ i d e, move R i d e → ∀ l r, F (i,l,r) = adv d e l r) ∧
  (∀ i, noneAt (move R) i → ∀ l r, F (i,l,r) = (i,l,r))

theorem has_follow (t : Raw S R) : ∃ F, Primrec F ∧ Follows F R := by
  classical
  have u (i : Nat) : ∃ f : X → X, Primrec f ∧
      (∀ d e, move R i d e → ∀ l r, f (i,l,r) = adv d e l r) ∧
      (noneAt (move R) i → f=id) := by
    by_cases b : ∃ d e, move R i d e
    · obtain ⟨d,e,g⟩ := b
      refine ⟨_,pr_adv d e,?_,fun p => (p _ _ g).elim⟩
      intro d' e' h l r
      obtain ⟨rfl,rfl⟩ := move_det t g h
      rfl
    exact ⟨id,Primrec.id,fun d e h => (b ⟨d,e,h⟩).elim,fun _ => rfl⟩
  choose f p q v using u
  have e : ∀ i ≥ maxId S, f i = id := by
    intro i hi
    apply v
    rintro d o ⟨_,j,g,h⟩
    exact (not_lt_of_ge hi) (inside (quiet t g (t.src h)))
  refine ⟨_,pr_finite f p _ e,q,?_⟩
  intro i g l r
  exact congrFun (v i g) _

theorem run_iter {F : X → X} (g : Follows F R) (x : X) :
    Runs R x ↔ ∃ n : Nat, ends R (F^[n] x).1 := by
  classical
  constructor
  · intro h
    suffices p : ∀ i, Zpath R i x.1 → ∃ n : Nat, ends R (F^[n] (i,x.2)).1 from p _ .refl
    induction h with
    | final j l r z => exact fun i u => ⟨0,j,u,z⟩
    | prev j l r d e u _ ih =>
      intro i w
      by_cases b : d=.Z
      · subst d
        exact ih _ (w.tail u)
      obtain ⟨n,v⟩ := ih _ .refl
      refine ⟨n+1,?_⟩
      change ends R (F^[n+1] (i,l,r)).1
      rw [Function.iterate_succ_apply,g.1 i d e ⟨b,j,w,u⟩]
      exact v
  rintro ⟨n,h⟩
  induction n generalizing x with
  | zero =>
    obtain ⟨j,u,b⟩ := h
    exact runs_z u (Runs.final j _ _ b)
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    obtain ⟨i,l,r⟩ := x
    by_cases w : ∃ d e, move R i d e
    · obtain ⟨d,e,u⟩ := w
      rw [g.1 i d e u] at h
      obtain ⟨_,j,a,b⟩ := u
      exact runs_z a (Runs.prev _ _ _ d e b (ih _ h))
    rw [g.2 i (by simpa [noneAt] using w)] at h
    exact ih _ h

theorem pr_runs (ok : Verified) (t : Raw S R) : PrimrecPred (Runs R) := by
  classical
  obtain ⟨F,p,g⟩ := has_follow t
  have fix : ∀ x : X, ends R x.1 → F x=x := by
    rintro ⟨i,l,r⟩ b
    exact g.2 i (ends_move t i b) l r
  let G := fun x : X => if freeAt R (x.1/2) then F x else x
  have st (i l r) : G (i,l,r) = (i,l,r) ∨
        ∃ d e, reduced R i d e ∧ G (i,l,r) = adv d e l r := by
    by_cases a : freeAt R (i/2)
    · have v : G (i,l,r) = F (i,l,r) := if_pos a
      rw [v]
      by_cases w : ∃ d e, move R i d e
      · obtain ⟨d,e,b⟩ := w;exact .inr ⟨_,_,⟨a,b⟩,g.1 _ _ _ b _ _⟩
      · exact .inl (g.2 _ (by simpa [noneAt] using w) _ _)
    exact .inl (if_neg a)
  have ge (x : X) (h : ends R x.1) : G x=x := by unfold G;rw [fix x h];simp
  have s (i) (h : ends R i) : noneAt (reduced R) i := fun d e b => ends_move t i h d e b.2
  obtain ⟨K,q⟩ := orbit_limit ok (tiny t) G (ends R) s st ge
  have same (x : X) (hx : Dom (active S R) x) (n : Nat) : G^[n] x = F^[n] x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply,Function.iterate_succ_apply,
        show G x=F x from if_pos (active_iff.mp hx).2]
      apply ih
      obtain ⟨i,l,r⟩ := x
      by_cases w : ∃ d e, move R i d e
      · obtain ⟨d,e,b⟩ := w
        rw [g.1 i d e b]
        have z := active_out t b
        suffices w : (adv d e l r).1/2 = e/2 by unfold Dom; rw [w];exact z
        cases d <;> simp only [adv] <;> omega
      rw [g.2 i (by simpa [noneAt] using w)]
      exact hx
  have en : PrimrecPred (ends R) := by
    apply PrimrecPred.of_eq (PrimrecPred.not (pr_small (fun i => ¬ ends R i) (maxId S) ?_))
    · simp
    intro i h
    by_contra b
    exact h ⟨i,.refl,fun d e u => b (inside (t.src u))⟩
  have pp : Primrec (fun x => F^[limit (active S R) K (F x)] (F x)) :=
    Primrec.nat_iterate (h:=fun _ => F) ((pr_limit _ _).comp p) p (p.comp Primrec.snd)
  apply (en.comp (Primrec.fst.comp pp)).of_eq
  rintro ⟨i,l,r⟩
  rw [run_iter g]
  by_cases w : ∃ d e, move R i d e
  · obtain ⟨d,e,b⟩ := w
    have hx : Dom (active S R) (F (i,l,r)) := by
      rw [g.1 i d e b]
      have z := active_out t b
      suffices w : (adv d e l r).1/2 = e/2 by unfold Dom; rw [w];exact z
      cases d <;> simp only [adv] <;> omega
    have z := q _ hx
    simp only [same _ hx] at z
    rw [← z]
    constructor
    · rintro ⟨m,j⟩;exact ⟨m+1,by rw [Function.iterate_succ_apply];exact j⟩
    rintro ⟨_|m,j⟩
    · exact (ends_move t _ j d e b).elim
    rw [Function.iterate_succ_apply] at j
    exact ⟨m,j⟩
  have z := g.2 i (by simpa [noneAt] using w) l r
  simp only [z,Function.iterate_fixed z,exists_const]


/- 把原声明的瞬时描述与两个二进制栈对应 -/
def digit (s : Nat) := if s = 0 then 0 else 1
theorem dig_lt (s) : digit s < 2 := by unfold digit;split <;> decide
def srcs (T : List Quint) := (T.map Quint.p).toFinset
def orig (T : List Quint) : Rel8 := fun i d e => ∃ r ∈ T, r.q ∈ srcs T ∧
    i = 2*r.p + digit r.s ∧ d = r.d ∧ e = 2*r.q+digit r.t

variable {T : List Quint}
theorem rS {r : Quint} (hr : r ∈ T) : r.s ∈ syms T :=
  mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨r,hr,by simp⟩))
theorem rT {r : Quint} (hr : r ∈ T) : r.t ∈ syms T :=
  mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨r,hr,by simp⟩))
theorem dig_inj (h : NSyms T ≤ 2) {x y : Nat} (a : x ∈ syms T) (b : y ∈ syms T)
    (e : digit x=digit y) : x=y := by
  by_contra n
  have p : x ≠ 0 := by unfold digit at e; split_ifs at e <;> omega
  have q : y ≠ 0 := by unfold digit at e; split_ifs at e <;> omega
  have w : ({0,x,y} : Finset Nat) ⊆ syms T := by
    intro i hi
    simp at hi
    rcases hi with rfl|rfl|rfl
    · simp [syms]
    · exact a
    · exact b
  have d : ({0,x,y} : Finset Nat).card = 3 := by simp [n,Ne.symm p,Ne.symm q]
  have := card_le_card w
  unfold NSyms at h
  omega

theorem raw_ok (d : Deterministic T) (v : Reversible T) (s : NStates T ≤ 4) (u : NSyms T ≤ 2) :
    Raw (srcs T) (orig T) where
  small := s
  src := by
    rintro _ _ _ ⟨r,h,_,rfl,_,_⟩
    have := dig_lt r.s
    rw [show (2*r.p+digit r.s)/2=r.p by omega]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,h,rfl⟩)
  dst := by
    rintro _ _ _ ⟨r,h,b,_,_,rfl⟩
    have := dig_lt r.t
    rw [show (2*r.q+digit r.t)/2=r.q by omega];exact b
  det := by
    rintro _ _ _ _ _ ⟨r,h,_,rfl,rfl,rfl⟩ ⟨r',h',_,p,rfl,rfl⟩
    have := dig_lt r.s
    have := dig_lt r'.s
    obtain rfl := d r h r' h' (by omega) (dig_inj u (rS h) (rS h') (by omega))
    exact ⟨rfl,rfl⟩
  rev := by
    rintro _ _ _ _ _ ⟨r,h,_,rfl,rfl,rfl⟩ ⟨r',h',_,rfl,rfl,p⟩
    have := dig_lt r.t
    have := dig_lt r'.t
    by_cases z : r=r'
    · rw [z]
    exact ((v r h r' h' z (by omega)).2 (dig_inj u (rT h) (rT h') (by omega))).elim
  dir := by
    rintro _ _ _ _ _ _ ⟨r,h,_,rfl,rfl,rfl⟩ ⟨r',h',_,rfl,rfl,rfl⟩ w
    have := dig_lt r.t
    have := dig_lt r'.t
    by_cases z : r=r'
    · rw [z]
    exact (v r h r' h' z (by omega)).1

def bin (n : Nat) : Nat → Nat
  | 0 => n%2
  | k+1 => bin (n/2) k
def digits (xs : List Nat) := xs.foldr (fun b a => 2*a+digit b) 0
theorem bin_list (xs : List Nat) (k) : bin (digits xs) k = digit (xs.getD k 0) := by
  induction xs generalizing k with
  | nil =>
    have u : bin 0 k = 0 := by
      induction k with
      | zero => rfl
      | succ k ih => exact ih
    simp [digits,u,digit,List.getD]
  | cons i l ih =>
    have e : digits (i::l) = 2*digits l+digit i := rfl
    have := dig_lt i
    rw [e]
    cases k with
    | zero => rw [bin,List.getD_cons_zero];omega
    | succ k =>
      rw [bin,List.getD_cons_succ,show (2*digits l+digit i)/2=digits l by omega]
      exact ih k

def encodeInput (c : Code) : X :=
  (2*c.1 + digits c.2.2%2,digits c.2.1,digits c.2.2/2)

def Fits (T : List Quint) (a : ID) (x : X) : Prop :=
  (∀ i, a.tape i ∈ syms T) ∧
  x.1 = 2*a.st+digit (a.tape a.pos) ∧
  (∀ n : Nat, bin x.2.1 n = digit (a.tape (a.pos-n-1))) ∧
  (∀ n : Nat, bin x.2.2 n = digit (a.tape (a.pos+n+1)))

theorem symbol_get {l : List Nat} (h : ∀ x ∈ l,x ∈ syms T) (i : Nat) :
    l.getD i 0 ∈ syms T := by
  unfold List.getD
  cases e : l[i]? with
  | none => simp [syms]
  | some a => exact h a (List.mem_of_getElem? e)

theorem fits_input {c : Code} (h : IsIDOf T c) : Fits T (start c) (encodeInput c) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    simp only [start]
    split
    · exact symbol_get h.2.2 _
    · exact symbol_get h.2.1 _
  · simpa [start,encodeInput,bin] using congrArg (2*c.1+·) (bin_list c.2.2 0)
  · intro n
    simp only [start,encodeInput]
    rw [if_neg (by omega : ¬(0:ℤ) ≤ 0-(n:ℤ)-1),show (-(0-(n:ℤ)-1)-1).toNat=n by omega]
    exact bin_list _ _
  · intro n
    simp only [start,encodeInput]
    rw [if_pos (by omega : (0:ℤ) ≤ 0+(n:ℤ)+1),show (0+(n:ℤ)+1).toNat=n+1 by omega]
    exact bin_list _ (n+1)


def upd (a : ID) (r : Quint) : ID :=
  ⟨r.q,a.pos+r.d.disp,Function.update a.tape a.pos r.t⟩

theorem fits_upd {x : X} {a : ID} {r : Quint} (h : Fits T a x) (hr : r ∈ T) :
    Fits T (upd a r) (adv r.d (2*r.q+digit r.t) x.2.1 x.2.2) := by
  obtain ⟨good,_,l,w⟩ := h
  have dt := dig_lt r.t
  have l0 : x.2.1%2 = digit (a.tape (a.pos-1)) := by simpa [bin] using l 0
  have r0 : x.2.2%2 = digit (a.tape (a.pos+1)) := by simpa [bin] using w 0
  refine ⟨?_,?_⟩
  · intro i; simp only [upd]
    by_cases b : i=a.pos
    · subst i;rw [Function.update_self];exact rT hr
    rw [Function.update_of_ne b];exact good _
  have k : (2*r.q+digit r.t)/2 = r.q := by omega
  have b : (2*r.q+digit r.t)%2 = digit r.t := by omega
  cases e : r.d with
  | Z =>
    simp only [upd,e,adv,Dir.disp,add_zero,Function.update_self]
    refine ⟨trivial,fun n => ?_,fun n => ?_⟩
    · rw [Function.update_of_ne (by omega)];exact l n
    · rw [Function.update_of_ne (by omega)];exact w n
  | L =>
    simp only [upd,e,adv,k,b,Dir.disp]
    refine ⟨?_,fun n => ?_,fun n => ?_⟩
    · rw [Function.update_of_ne (by omega),show a.pos + -1=a.pos-1 by omega,l0,Nat.mul_comm r.q 2]
    · rw [Function.update_of_ne (by omega),show a.pos + -1-n-1=a.pos-↑(n+1 : Nat)-1 by omega]
      exact l (n+1)
    · cases n with
      | zero =>
        rw [bin,show a.pos + -1+(0:Nat)+1 = a.pos by omega,Function.update_self]
        omega
      | succ n =>
        rw [bin,show (2*x.2.2+digit r.t)/2=x.2.2 by omega,Function.update_of_ne (by omega),
          show a.pos + -1+↑(n+1 : Nat)+1=a.pos+n+1 by omega]
        exact w n
  | R =>
    simp only [upd,e,adv,k,b,Dir.disp]
    refine ⟨?_,fun n => ?_,fun n => ?_⟩
    · rw [Function.update_of_ne (by omega),r0,Nat.mul_comm r.q 2]
    · cases n with
      | zero =>
        rw [bin,show a.pos + 1 - (0:Nat) - 1 = a.pos by omega,Function.update_self]
        omega
      | succ n =>
        rw [bin,show (2*x.2.1+digit r.t)/2=x.2.1 by omega,Function.update_of_ne (by omega),
          show a.pos+1-↑(n+1 : Nat)-1=a.pos-n-1 by omega]
        exact l n
    · rw [Function.update_of_ne (by omega),show a.pos+1+n+1=a.pos+↑(n+1 : Nat)+1 by omega]
      exact w (n+1)

theorem applies {a : ID} {x : X} (u : NSyms T ≤ 2) (b : Fits T a x) {r : Quint}
    (hr : r ∈ T) (e : x.1=2*r.p+digit r.s) :
    r.p=a.st ∧ r.s=a.tape a.pos := by
  have p := b.2.1
  have := dig_lt r.s
  have := dig_lt (a.tape a.pos)
  exact ⟨by omega,dig_inj u (rS hr) (b.1 _) (by omega)⟩

theorem runs_iff (d : Deterministic T) (u : NSyms T ≤ 2) {a : ID} {x : X} (b : Fits T a x) :
    Runs (orig T) x ↔ Halts T a := by
  constructor
  · intro h
    induction h generalizing a with
    | final i l w stop =>
      by_cases y : ∃ z, Step T a z
      · obtain ⟨_,r,hr,hp,hs,rfl⟩ := y
        have e : i = 2*r.p+digit r.s := by rw [hp,hs];exact b.2.1
        have nq : r.q ∉ srcs T := fun q => stop r.d _ ⟨r,hr,q,e,rfl,rfl⟩
        refine Halts.later a (upd a r) ⟨r,hr,hp,hs,rfl⟩ (.now _ ?_)
        rintro _ ⟨r',h',v,_,_⟩
        exact nq (List.mem_toFinset.mpr (List.mem_map.mpr ⟨r',h',v⟩))
      exact .now a (by simpa using y)
    | prev i l w D e h _ ih =>
      obtain ⟨r,hr,_,p,rfl,rfl⟩ := h
      have z := applies u b hr p
      exact .later a (upd a r) ⟨r,hr,z.1,z.2,rfl⟩ (ih (fits_upd b hr))
  · intro h
    induction h generalizing x with
    | now a n =>
      apply Runs.final
      rintro D e ⟨r,hr,_,p,_,_⟩
      have z := applies u b hr p
      exact n (upd a r) ⟨r,hr,z.1,z.2,rfl⟩
    | later a a' step _ ih =>
      obtain ⟨r,hr,hp,hs,rfl⟩ := step
      have e : x.1 = 2*r.p+digit r.s := by rw [hp,hs];exact b.2.1
      by_cases z : r.q ∈ srcs T
      · exact Runs.prev x.1 x.2.1 x.2.2 r.d _ ⟨r,hr,z,e,rfl,rfl⟩
          (ih (fits_upd b hr))
      apply Runs.final
      rintro D o ⟨r',h',q,p,_,_⟩
      have v := applies u b h' p
      obtain rfl := d r hr r' h' (hp.trans v.1.symm) (hs.trans v.2.symm)
      exact z q


theorem pr_digit : Primrec digit :=
  Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const 0) (Primrec.const 1)

theorem pr_digits : Primrec digits :=
  Primrec.list_foldr (h:=fun (_ : List Nat) (x : Nat × Nat) => 2*x.2+digit x.1)
    Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))
      (pr_digit.comp (Primrec.fst.comp Primrec.snd)))

theorem pr_input : Primrec encodeInput := by
  have r : Primrec (fun c : Code => digits c.2.2) :=
    pr_digits.comp (Primrec.snd.comp Primrec.snd)
  exact (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst)
    (Primrec.nat_mod.comp r (Primrec.const 2))).pair
    ((pr_digits.comp (Primrec.fst.comp Primrec.snd)).pair (Primrec.nat_div.comp r (Primrec.const 2)))

theorem pr_syms (S : Finset Nat) : PrimrecPred (fun l : List Nat => ∀ i ∈ l, i ∈ S) := by
  let f (l : List Nat) := l.foldr (fun i b => decide (i ∈ S) && b) true
  have p : Primrec f :=
    Primrec.list_foldr (h:=fun (_ : List Nat) (x : Nat × Bool) => decide (x.1 ∈ S) && x.2)
      Primrec.id (Primrec.const true)
      (Primrec.and.comp ((pr_mem S).decide.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd))
  apply (Primrec.eq.comp p (Primrec.const true)).of_eq
  intro l
  induction l with
  | nil => simp [f]
  | cons i l ih =>
    rw [show f (i::l) = (decide (i ∈ S) && f l) by rfl]
    simp [ih]

theorem pr_id (T : List Quint) : PrimrecPred (IsIDOf T) := by
  let A := srcs T ∪ (T.map Quint.q).toFinset
  have p : PrimrecPred (fun c : Code => c.1 ∈ A) := (pr_mem A).comp Primrec.fst
  apply (p.and (((pr_syms (syms T)).comp (Primrec.fst.comp Primrec.snd)).and
    ((pr_syms (syms T)).comp (Primrec.snd.comp Primrec.snd)))).of_eq
  intro c
  simp only [A,srcs,mem_union,List.mem_toFinset,List.mem_map,IsIDOf]
  constructor
  · rintro ⟨(⟨r,h,e⟩|⟨r,h,e⟩),u⟩
    · exact ⟨⟨r,h,.inl e⟩,u⟩
    · exact ⟨⟨r,h,.inr e⟩,u⟩
  rintro ⟨⟨r,h,e|e⟩,u⟩
  · exact ⟨.inl ⟨r,h,e⟩,u⟩
  · exact ⟨.inr ⟨r,h,e⟩,u⟩

theorem conclude (ok : Verified) : ¬ (type_of% @OMA.S_reversible_4_states_2_symbols.main) := by
  rintro ⟨T,d,r,n,s,w⟩
  apply w
  apply PrimrecPred.computablePred
  apply ((pr_id T).and ((pr_runs ok (raw_ok d r n s)).comp pr_input)).of_eq
  intro c
  exact ⟨fun h => ⟨h.1,(runs_iff d s (fits_input h.1)).mp h.2⟩,
    fun h => ⟨h.1,(runs_iff d s (fits_input h.1)).mpr h.2⟩⟩



/- 分组检查全部证书。每组的 V 是用独立证书处理的排列集合。 -/
def V10 : Nat := 0
theorem E10 : Covered 1 0 V10 := cover_zero _ _
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1000 : passes 1 0 V10 0 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1001 : passes 1 0 V10 0 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1002 : passes 1 0 V10 0 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1003 : passes 1 0 V10 0 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1004 : passes 1 0 V10 0 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1005 : passes 1 0 V10 0 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1006 : passes 1 0 V10 0 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1010 : passes 1 0 V10 1 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1011 : passes 1 0 V10 1 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1012 : passes 1 0 V10 1 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1013 : passes 1 0 V10 1 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1014 : passes 1 0 V10 1 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1015 : passes 1 0 V10 1 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1016 : passes 1 0 V10 1 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1020 : passes 1 0 V10 2 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1021 : passes 1 0 V10 2 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1022 : passes 1 0 V10 2 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1023 : passes 1 0 V10 2 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1024 : passes 1 0 V10 2 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1025 : passes 1 0 V10 2 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1026 : passes 1 0 V10 2 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1030 : passes 1 0 V10 3 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1031 : passes 1 0 V10 3 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1032 : passes 1 0 V10 3 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1033 : passes 1 0 V10 3 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1034 : passes 1 0 V10 3 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1035 : passes 1 0 V10 3 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1036 : passes 1 0 V10 3 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1040 : passes 1 0 V10 4 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1041 : passes 1 0 V10 4 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1042 : passes 1 0 V10 4 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1043 : passes 1 0 V10 4 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1044 : passes 1 0 V10 4 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1045 : passes 1 0 V10 4 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1046 : passes 1 0 V10 4 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1050 : passes 1 0 V10 5 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1051 : passes 1 0 V10 5 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1052 : passes 1 0 V10 5 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1053 : passes 1 0 V10 5 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1054 : passes 1 0 V10 5 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1055 : passes 1 0 V10 5 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1056 : passes 1 0 V10 5 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1060 : passes 1 0 V10 6 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1061 : passes 1 0 V10 6 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1062 : passes 1 0 V10 6 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1063 : passes 1 0 V10 6 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1064 : passes 1 0 V10 6 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1065 : passes 1 0 V10 6 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1066 : passes 1 0 V10 6 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1070 : passes 1 0 V10 7 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1071 : passes 1 0 V10 7 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1072 : passes 1 0 V10 7 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1073 : passes 1 0 V10 7 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1074 : passes 1 0 V10 7 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1075 : passes 1 0 V10 7 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1076 : passes 1 0 V10 7 6 := by decide +kernel
theorem d10 : Done 1 0 := assemble (by decide) E10 (by
  apply eight
  · apply seven
    · exact w1000
    · exact w1001
    · exact w1002
    · exact w1003
    · exact w1004
    · exact w1005
    · exact w1006
  · apply seven
    · exact w1010
    · exact w1011
    · exact w1012
    · exact w1013
    · exact w1014
    · exact w1015
    · exact w1016
  · apply seven
    · exact w1020
    · exact w1021
    · exact w1022
    · exact w1023
    · exact w1024
    · exact w1025
    · exact w1026
  · apply seven
    · exact w1030
    · exact w1031
    · exact w1032
    · exact w1033
    · exact w1034
    · exact w1035
    · exact w1036
  · apply seven
    · exact w1040
    · exact w1041
    · exact w1042
    · exact w1043
    · exact w1044
    · exact w1045
    · exact w1046
  · apply seven
    · exact w1050
    · exact w1051
    · exact w1052
    · exact w1053
    · exact w1054
    · exact w1055
    · exact w1056
  · apply seven
    · exact w1060
    · exact w1061
    · exact w1062
    · exact w1063
    · exact w1064
    · exact w1065
    · exact w1066
  · apply seven
    · exact w1070
    · exact w1071
    · exact w1072
    · exact w1073
    · exact w1074
    · exact w1075
    · exact w1076)
def V11 : Nat := 0
theorem E11 : Covered 1 1 V11 := cover_zero _ _
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1100 : passes 1 1 V11 0 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1101 : passes 1 1 V11 0 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1102 : passes 1 1 V11 0 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1103 : passes 1 1 V11 0 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1104 : passes 1 1 V11 0 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1105 : passes 1 1 V11 0 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1106 : passes 1 1 V11 0 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1110 : passes 1 1 V11 1 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1111 : passes 1 1 V11 1 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1112 : passes 1 1 V11 1 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1113 : passes 1 1 V11 1 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1114 : passes 1 1 V11 1 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1115 : passes 1 1 V11 1 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1116 : passes 1 1 V11 1 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1120 : passes 1 1 V11 2 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1121 : passes 1 1 V11 2 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1122 : passes 1 1 V11 2 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1123 : passes 1 1 V11 2 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1124 : passes 1 1 V11 2 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1125 : passes 1 1 V11 2 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1126 : passes 1 1 V11 2 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1130 : passes 1 1 V11 3 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1131 : passes 1 1 V11 3 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1132 : passes 1 1 V11 3 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1133 : passes 1 1 V11 3 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1134 : passes 1 1 V11 3 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1135 : passes 1 1 V11 3 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1136 : passes 1 1 V11 3 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1140 : passes 1 1 V11 4 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1141 : passes 1 1 V11 4 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1142 : passes 1 1 V11 4 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1143 : passes 1 1 V11 4 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1144 : passes 1 1 V11 4 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1145 : passes 1 1 V11 4 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1146 : passes 1 1 V11 4 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1150 : passes 1 1 V11 5 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1151 : passes 1 1 V11 5 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1152 : passes 1 1 V11 5 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1153 : passes 1 1 V11 5 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1154 : passes 1 1 V11 5 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1155 : passes 1 1 V11 5 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1156 : passes 1 1 V11 5 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1160 : passes 1 1 V11 6 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1161 : passes 1 1 V11 6 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1162 : passes 1 1 V11 6 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1163 : passes 1 1 V11 6 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1164 : passes 1 1 V11 6 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1165 : passes 1 1 V11 6 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1166 : passes 1 1 V11 6 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1170 : passes 1 1 V11 7 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1171 : passes 1 1 V11 7 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1172 : passes 1 1 V11 7 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1173 : passes 1 1 V11 7 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1174 : passes 1 1 V11 7 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1175 : passes 1 1 V11 7 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w1176 : passes 1 1 V11 7 6 := by decide +kernel
theorem d11 : Done 1 1 := assemble (by decide) E11 (by
  apply eight
  · apply seven
    · exact w1100
    · exact w1101
    · exact w1102
    · exact w1103
    · exact w1104
    · exact w1105
    · exact w1106
  · apply seven
    · exact w1110
    · exact w1111
    · exact w1112
    · exact w1113
    · exact w1114
    · exact w1115
    · exact w1116
  · apply seven
    · exact w1120
    · exact w1121
    · exact w1122
    · exact w1123
    · exact w1124
    · exact w1125
    · exact w1126
  · apply seven
    · exact w1130
    · exact w1131
    · exact w1132
    · exact w1133
    · exact w1134
    · exact w1135
    · exact w1136
  · apply seven
    · exact w1140
    · exact w1141
    · exact w1142
    · exact w1143
    · exact w1144
    · exact w1145
    · exact w1146
  · apply seven
    · exact w1150
    · exact w1151
    · exact w1152
    · exact w1153
    · exact w1154
    · exact w1155
    · exact w1156
  · apply seven
    · exact w1160
    · exact w1161
    · exact w1162
    · exact w1163
    · exact w1164
    · exact w1165
    · exact w1166
  · apply seven
    · exact w1170
    · exact w1171
    · exact w1172
    · exact w1173
    · exact w1174
    · exact w1175
    · exact w1176)
def s20_0 : List Nat := [0x1b1a181b921854565a555a5418969259960055551b551b55dbafa4cccacdccda88222212041306f022f5,0xa8aaaaa9aaa82b2a282ba22828a6a269a60055552b552b55dbafa4cccacdccda88222212041306eae2e0,0x585959515816141696146dff05516551655566a6e44cacccada88221222041305abe2e0,0x282828ccfeb6ea4221111021203af9194,0x383c3cccfeb6ea4221111021203acf194,0xb6cb6c8e5315b23b2296452d9658d3b6456450924d8d324924926d919249dce4dada88db6fa4333313051204afe111,0x383c3cccfeb6ea4221111021203ac7394,0x14528914618714628b15558576da4fffda42222120312043de560,0xb38b2eeeeb15b15e15d7a936ea4222212031203bd9194,0x6af5ace2cb15b15e15e76936ea4222212031203c7d113,0x27bee7ba3a393a1579157a1577dbe936ea4222212041203e75113,0x3c3838ccfeb6ea4221111021203779194,0xe2ce3bbbbe15e15b15d7a936ea4222212031203bcb194,0xa26a20820815815815eb9936ea4222212031203ef5111,0xa2ca3babbed5ed5b95d7a936ea4222212031203bbb111,0x1bb5bb1ab3d7d797eb6ea433221102120317b394,0x1556a6559a6dd59aaed5566576da4fffda4222212031204e32761,0x1449a5134e28cb71c71c7ffdba935ea4333112031203a727c4,0x228d38a269445a8e38e39ffdba935ea4333112031203ab17c4,0x38c39269259c59ffd76935ea422211203120374e5c4,0x69268c38c71671ffd76935ea422211203120335e5c4,0x6f36ecbacf7777ffdba935ea4222112031203ab07cc,0x69268c38c71671ffd76935ea422211203120315e5cc,0x3acbb36f35ddddffdba935ea4222112031203a327cc,0x38c39269259c59ffd76935ea42221120312037465cc,0xde6dd9759eeeed9755dba935ea4222212031203ab07e1,0x3493461c638b3865d575559135ea422222203120315e5e1,0xeeeef8b38ed5ed5b95d7a936ea4222212031203ec5394,0x3bbbbed5ed5b95d7a936ea4022212031203deb310,0x1d8aa71aaa391caac3258ecb2cb23849aa9249632884d75fa4333332031204a727e0,0x718724d24b38b25d55d76935ea422221203120374e5e0,0x64b860b4e098ec9060b8ecb05599e055db7da4eb7ea422221204120435e5e0,0x3bbbbed5ed5b95d7a936ea4022212031203fab310,0xa2ca3babbed5ed5b95d7a936ea4222212031203bbb310,0x59ae489dc8a6fb8448aefb8c55a6c855db6fa4eb7ea4222212041204a327e1,0x24da0ffae64fa11111203110298be85,0x24da4ffae64fa111112031102bcb584,0x24da0ffae64fa111112031102983e8d,0x24da4ffae64fa111112031102bc358c,0xfbffb8e24e78a55e55eb9936da4222212031203e74a13,0x8629239248a3890890898650249891898491249249891249ffefa4df7da4333312041204ef4a11,0x5120a38144c28e03130492a492185a92465148924a8e05132a3812489249513049254489249dcdbdcda88d4daccda88333313051305b99e14,0x45249445249324a4904e04984e04982494e04994e049155ac55a955ffffa4d4daccda88333212041305c7ca13,0xffcaf0c30e70a55e55eb9936da4222212031203cfca11,0xc0ccc0ccfcdaff9acce9cca9c055e955ffefa4fb6fa4222212041204bd9c14,0xfbffb8e38e78a55e55eb9936da4222212031203e75813,0x461005e1185c24884938922d24a248b200bcaa4bcaa55523155aa555dcdbdcda88dadccada882322130513059cbc15,0xffcaf0c30e70a55e55eb9936da4222212031203cfd811,0x92412491451c9245146206040008d81030234040008d8492223612489249103049252489249dcdbdcda88dadccada88333313051305ef5811,0x1b6626db6db65a6db71b66266241969066241969065a21b8e466241b862662400000555fe9555fff555edecdde2da88ccdadcda88333213061305e758d0,0x776666546d6e59486966550066665555ff6fa4fbde6422221204120433a0f5,0xfbfaffd9ddc868c68c69b68a69a648fffefb55550024924968c24968c249ffffa4cdcddccada88232312041306abe0e1,0x14901493d3d393d3d39554957fef6936da4222212041203e6e710,0xb52aedb6db6db89493555915b67555915b67492495564b52ad249256d9c924956d9c9249eae2ebe3ca88fb6fa4333313061204cef460,0x780bef033cc08c0540a6acd5573576da4e2cbe3ca88222212031305eee460,0x3affaffff7ee7aa95e95eaaeba55557ada4e1d9e2da88222212031305f72660,0x3bf32afc3c3c3e7c2a557b557ff76936da4222212041203ce7a11,0x2226a22828242815641562157ff76936ea4222212041203eee111,0x28a2c62aefbed5efba5556e575ea4ef7da42222120312049bba11,0x75d6ebb5d75aae576b4e969dae3a5a74b4ebb5d2d0000b6924926dae1249e3dbe3da88fb6fa4333313051204d798d0,0x75daebadd76baeb76b8e969dad285275dae969d75a852b6b84926da49249e3dbe3da88fb6fa4333313051204f71710,0x330cf330cb3c0d23c8d233cd2330d2fc955fd555e3dbe3da88fb6fa4222213051204d79710,0x62188a81882a0a025850a80a05545055555a2155dbdbe1da88db6fa4222213051204bf3111,0x948948aa0948a20612612512616612949512aa1555555555e5edd5dde288db6fa4222213061204bf1710,0x6c361b0da6e071b0da0db8c36e36db0c36e20db8c36e36e07036e2ff3555f3e555d4e4cdecda88db6fa4333213061204a7e710,0x3ca1cb3ca2f4eecaf4af4dcb2f4bde7fd955753932fb36a236ea4222213061203bb9710,0x6db6db75d2d36ec6ee65a6ee6db6ee2496ee24924975d249fb5fa4db6fa4333312041204d7b310,0x3ff7befe3b3e3e157e157b157fd7e936ea4222212041203cfd111,0x5354a34625b74624424462646284424361822424424462822423618923491249db7249db6fa4dae2cada88344312041305a77710,0xb4c56d96d91daa3b2296452c96571424936c8ac8a249124924926d919249e4e4cada88df7da4333313051204af7811,0xfcf0fdf3fef2fe323f3a3c323f3af0fc55fff2aaaa553a5532553a55ebafa4ecdaccdeecda88222212041307abe660,0xa2a3aaa8a36b292c292f2e2e55a855a3aaaa2f2955552f555a5a6e44eacaebe3ca88222222041306d7a660,0x410996526596810526596a185a18bdbb18bdbb1bbdb70000014d30c30c14130c36c271cfffffffffeacceaccda88eacceaccda88323113061306477744,0x821b24c48a2c024848a2e428d04901925d04901925d04961925d0000012580104012400124024a0fffffffffcdcddaccda88eacceaccda883331130613062fe544,0x111995999115999dd914696614696616696600016622214622a2bbfffffffffeacceaccda88eacceaccda8822211306130643774c,0x821b24c48a2c024848a2e428d04901925d04901925d04961925d0000012580104012400124024a0fffffffffcdcddaccda88eacceaccda883331130613060fe54c,0xaa19aa02aba32ab8c2308023080230a81558c2a98c2a955555a3155aa555e4dcdbda88ccccddccda88222213051306cef811,0xaebaebaeda6ba5ab5cb5c893249b5ab5c491249249aeb249ff5fa4df7da4333312041204f33a11,0x17852178501494751d4451d445545e51c5e001555555554955dbdbe3da88dcdaccda88222213051305847cd5,0xc36187430d86180c361874360066a0d8419a836204620cd4db6c335361d0cd40001b6212496d924925b6d1249dbdbe3da88daccdaecda88333313051306f718d0,0x6c241b0906c281b0986c241b0904db1136c34e10938424db08a2424e10938426db71b6a04e1080000fffff8555555ff5555e4e4e4ecda88cacaebe3ca88333213061306bf18d0,0x2baebb6baed7296a44ed7092644c926bac927fd7e936ea4333312041203f73111,0x2a1a2a25a9959569959a555575fbe935e64222212041203bf3310,0xaaaaaa8a9219a2a9218406101840610184066999a261015556102a595555555a921555ddedddeeecd588e2e2cada88222213071305eee310,0x64b4cb71935365a64d44b2db6d92cb259a4b2c924924964d44b3593512496db849249249249dadae2da88e2e2cada88333313051305a47794,0xe8b43aec0e8b43ae80e8b43aec6db60924a6db10d34e6da6ca28b6db1092496db6dba2d4924524920ebb092490eba092490ebb09249e4e4dcecda88daccdaecda88333313061306f43474,0xb6a76cb6dab5b2ab62162fec5258bfb14f62e2dab58a7b6da49240001249b17e4926c5f9249e4dcd4da88cadccada88333313051305eee2a0,0x25b6e12db7092cb44b91c24d2d325b6e131c6496dba4d75a26c89a4db7128a325b6e54acb1296ca496db24b6d924924931b249249daf5f5daccda88e2e2e2da88333313071305a5e5e0,0x554104055495546981444698db74504141051415585041558524169c410000051114508201410a2228e05561558556155555615555561555f5dadcf5dcda88f2f2faecf2ecda882222130713080fe561,0x1862d2ce91c7402c849a6f630f0d902b65f0d902b65f0d9a2b65f0000036680208036400144048b0ad97c9249ad97c9249ad97c9249cdcddaccda88eacceaccda883333130613062fe560]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cs20_0 : Covered 2 0 (marked 2 s20_0) := byD (by decide) (by decide) s20_0 (by decide +kernel)
def s20_1 : List Nat := [0x25369931b949a59c4a6d325165931b949a59c5229a2914d130bd4c86384a2f3369ae954cb9249245229a26372a9145094da6ad5654ac97128bcc985ea4924925179924924985ea49249f5ccccf5ccda88f2daccf2ecda883333130713071727e1,0x43f74447f740de52dede50de545552555600554747554355ffffa4e2dacde2da882222120413065790f4,0x69b6c20c34934d965a8a38c105a65b6a9a620d85036140db51b6940d851b6940dc5236cb0c30c00000826836d41041036140c38c495d6da51b6946da5092496da509249692289249eacceaccda88f2f2faecf2ecda88333313061308477760,0xa6a8a6a8659aaab0a6abaaaca66bec00e8c0e880ec00e8c0ec00e8c0e880aab05555e8c0aaabe880aaaa555555555555ec005555aaae5555f7f6f7f4f4ecda88dcccf4ddccda88222213081307cfd850,0x282424ccfeb6ea4221111021203af8394,0xb2ca65aacb219628eb71d6e3adb75a8eb725aa3ad8000b6ca4926bad9249d4ccd2da88dbeda4333313051204e6e898,0x18a8188a0a050a0a001568957bebe936da4222212041203e74a98,0xaab5acb2cb2c015ad5eb9936da4222212031203c7ca98,0xdb4b0eab6d243a27367b679cd9974a73671ec9cd98000db4c49276cf1249d3d4d2e288dbfda4333313051204e66a98,0x71d92d95c76269b4d36eb81d70571875c05142b8cbae1ae329245248bae075c04925d709249cbccc9da88dae2d9ca88333313051305ef4429,0x18a8188a0a090a0a001568957bebe936da4222212041203e75898,0x89c1134234c44e089c1248e129490c9248922e26892498d331b65248c4e089a249262701249e4e2e3e288cadae3ca88333313051305b8b43c,0x9247098a48a492449271382268469889c1138226892498d331b65248c4e089a249262701249e4e2e3e288cadae3ca88333313051305cfc429,0x1e6549a79266405675555e5135da42222220312038be2e8,0x64b86c746984506984602984d06984e05599ec55db7da4eb7ea423321204120431e5e8,0x1ab1ab5bb79797d7eb6ea4332211021203a5719c,0x3c3838ccfeb6ea422111102120357919c,0xaab5acb2cb2cb15ad5eb9936da4222212031203c7d518,0x18a8188a0a090a0a091568957bebe936da4222212041203e75518,0x1b6cbaeb2dd86a2d1ab5ddedff555575da4db6fa433221203120417959c,0x59ae7b5d6d348a6d350c2d349a6d351c55a6fb55db6fa4eb7ea42332120412048327e9,0x242828ccfeb6ea4221111021203ab919c,0xa288a286814689554554a1576ebe936ea4222212041203f7031a,0x288a288a0a450a154515689576ebe936ea4222212041203f72318,0x242828ccfeb6ea4221111021203a8739c,0xeeeef9bb9ed5ed5b95d7a936ea4222212031203f5039c,0x56657bbbbed5ed5b95dba936ea4222212031203c2f31a,0x282424ccfeb6ea422111102120357839c,0x659996996655556944fa222222031102a3731a,0xbbbbaee6eb95b95ed5d7a936ea4222212031203f4239c,0xaa99aeeeeb95b95ed5dba936ea4222212031203caf318,0xa0a2a9a22a2a2826282a55265555a255dbafa4db6fa4222212041204ab7318,0x2a9bb9ae7597659999aa555575da4db6fa422221203120437859c,0xfcfffe00c8c8e0c8e0e9e500c855c855ffdfa4db6fa4222212041204cfd0a1,0x545458585458686c6568b9bc9955ed55db7da4fffda422221204120499f151,0xa34d269a6d44a77754d46a12555e5135e68332322031203ab7660,0x14528a14618715629b15569576da4fffda42222120312049de151,0x6d345a924862e8e8e8ec2496908d98d86902498d9249df5fa4ebeda4323312041204e74153,0x26a3ef20820815835c2057557ae64ebeda4222212031204ef4151,0x2e67bdfbaae576ea4fa222212031102837a5a,0xeeeed5b95ed5ed5b95d7a936ea4222212031203ee0395,0xeeeef9bb9ed5ed5b95d7a936ea4222212031203ee8394,0x2eb7b9aea7b575ea4fa222212031102ab1e1c,0x8d471a4e371b89c6e3489263849d7a936da433331203120387ea1a,0xbbbbace2cb95b95ed5d7a936ea4222212031203e5519c,0x2eeeeb95b95ed5d7a936ea4022212031203de911a,0x4d47134e369b89c649711263849d7a936ea4333312031203a7e11a,0xbbbbbcf2cb95b95ed5d7a936ea4222212031203e5419d,0x2eeeeb95b95ed5d7a936ea4022212031203fa911a,0xbbbbbef6eb95b95ed5d7a936ea4222212031203e6219d,0xbbbbaee6eb95b95ed5d7a936ea4222212031203e6a19c,0xefbb99eeab95556944fa222222031102af0e54,0x3ebe7a7ebe797eb5ea42222110212037703d4,0xeeeed4b14ed5ed5b95d7a936ea4222212031203ec4395,0x1212122561657eb5ea4222211021203337153,0x848484958595fa55694422221102220374e1d4,0x121212256165674b5ea4222221021203d1f151,0xefbb99eeab95556944fa222222031102570e5c,0x92586286a8e486295b91b91b95b6ca95b24992395b49192424924991b249fffda4cacbe3ca88333312041305e66a1a,0x97e96497e96797e55cb6e24ab6db6ab6b48a97e24997eb6e97e491b6d249967249492249fbafa4daccdaecda88333312041306d51e1c,0x383fc3742414268f3fae2cbe3ca88222111021305ef046c,0xaa0909090f333faccdccada88221111021305cf82ac,0x5a5a52005247676743464755524300fff0fdf7da4e2e3cbca88222112041305e46a9c,0x780befc3cf30600540a6ac15570576da4e2cbe3ca88222212031305ef4468,0x2fbda680a2ca2c628a1554056c56c57ada4ccdccada88222212031305cfc0a9,0x34d01441440c01f8560560576da4ccdccada88221212031305cfc2a8,0x16dd259a4b2cb6e92cd24b449a893532dc24c45b75b6db2dc2dba00017755555ffd55dadccada88cacbe3ca88333213051305171e9c,0xa494ca5fa9d22212110221023320fd,0xcb2255731f856e576da45696442212120322038be0e9,0x8008e48208c44dc00024a30d69b28b0002498204914928002492498c4249fb6fa4e2cbe3ca88333312041305d4347c,0x56e45255556b29397f96496797c55cb6e24996749149297f24924997c249fbafa4e2cbe3ca88333312041305ce7468,0x383fc3fc2c14268f3fae2cbe3ca88222111021305ec646c,0x383fc3fc2c14264f3fae2cbe3ca88222111021305ece42c,0x780bef33ffccac0540a6931554c576da4e2cbe3ca88222212031305ee6429,0x1c92b26291d8db92255c95d8e371c6e4aeb7136dc4492638db6d949252574924924992ba49278f2f8f2a214a52d6352a08333313052305ee6468,0x9249649249098a402030c6cc91e30c6c20c090988c31b24924000024924c91e30c6c9249eae2ebe3ca88d7be64333313061204ee62a8,0x2082aa90a20a61a2081554056056157ada4ccdccada88222212031305d3a2e8,0x780bef00c300200540a6931554c576da4e2cbe3ca88222212031305ef5421,0x180401a0481815456d56568441004855555001551a1551a155dcdbdcda88ccdccada882222130513059cb0b5,0xfe3ff769de320e0300e8320e0300c855555001553a1553a155dcdbdcda88ccdccada88222213051305ef50a1,0x34d01181181181f8563563576da4ccdccada88221212031305cef2a0,0x14901493d3d193d3c01554957fef6936da4222212041203e66ad0,0x1452491461871562ab25579575da4fffda4222212031204d1f350,0x14901493d3d393d3c01554957fef6936da4222212041203e6e8d0,0x8a54a34a34a351490e51450c4a35144924924a32494a3249ff7fa4dbeda4333312041204ac7474,0x196e165a24b4596810c2eeffaeebbaeeef2eeaaaaa00124965b8492492d1249dcdaccda88cadccada88322313051305ac72b4,0x9246618a4925965b6d9aeba44c4898912122425504ae09122492644c4aa0b5b373a2448c89024924926d6c9249dcdcdada88ebebe3e3ca88333313051306cfc151,0x148001484f13c46043620902121249120649278b2f8f2a236da4223313051203e66750,0x24da4ffae64fa111112031102bcb5a0,0x159d599549271269c2992538934e2495ad5a956a5a44d4daccda88233222031305c27a5a]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cs20_1 : Covered 2 0 (marked 2 s20_1) := byD (by decide) (by decide) s20_1 (by decide +kernel)
def s20_2 : List Nat := [0x4d24dc4d34dc2d355fff9fea52494dc4d34dc49255bb55ba55fbafa4d4daccda88323212041305d50e5c,0x71b71b71a71c71b71b7117237117117224d171171124971b71149224971b24924971a249fbafa4cbcaebe3ca88333312041306f7085a,0x464644464650595951554655514600effffffffa4cacbe3ca88222112041305370e9c,0x659651659aa05519469469849469845559466519460005556595559a4555e3ede3e3ea88dcdaccda88222213061305837a99,0x383fc3b82814264f3fae2cbe3ca88222111021305ef142c,0x8387848787a09e9ea25aa855a2aaa98355558755ffffa4cacbe3ca8822221204130557163c,0x9a88decca0a0a0a055a0f5f08855dd55ffdda4ebeda4222212041204ee6151,0x8ec92c961a9bb1c96d872aecb35b61ca5af373575b96badcd5d6e5af373575a9abaddb65ca6aeb76db6d9abada49246db2cc4924996bcd924926db6da49249f4e4e4deecda88daecdcccda88333313071306e6e81a,0x8c022008816280802a2c08c2a2c08006123848a120800e12288ce122848a12a8b1555384aaaa284aaa9a88d555555555508c1555aaa9555f4f4e4ddecda88dadcfcf4ddccda88222213071308bb981a,0x393b333103f3faebd936da41111120412030f4ea9,0x688aa8aa06889a8aa0192192aa219219269a688192000aa0555555aa5555d4dcdcecda88dacbe3da88222213061305bb98d0,0x9208d89208d88d892485a91d8a36938da2498e349149291d24924991d249ff6fa4e2cbe3ca88333312041305bf3460,0x4968d15a2516d515a24a65929964a651298e4a6d12996516d5298e4b65892494b6989249edebccd2da88db6fa4333313061204a77518,0xffc044f74f30054f88c64f10fdcfdcf54f10f54190954000fff000fdcffff100cc2e0000ffef745550005550a8555cdcddaccda88fcf4fcf4f4ecda882222130613083c6754,0x9fa7fff7feff7fd9e678beafabfeffadab7ad972aeabbae6be595555940055555adafaadafa59555e2e2d2da88d7d7e6e6e9e1d988222213051308ab72e0,0x1b6c5348b6d0cb2292457586491534294432eba4db4db6936926965d649a614e12616db36db2db5b6daa6db6dad975d75ca9cadb6e926db6da49a4925b6d924989284927336b736a2384d9364e1374d9354cca103333130514093f055c,0xb2cd2490c315965b23e646ec8f971355555544371111165548b6d849275d79249dcdadcda88fb6fa4334313051204ce7350,0x6dc66a65a4522ed2db2ed2cb2ed66d2ed0006dc24924c249ebeda4fb5fa4333312041204877ad0,0xa494ca5fa9d22212110221021322fd,0x6d46d46db6d26da6d04e34e24e44d14d12806db6da6d42492490002492494e42494d12495a5a6e44cdcddccada88333322041306f322e8,0xae2baaf2bbaf17bbc6b1bc2f1bcaf1ac555bc6bbac6aa55555af155ae955e2e2d2da88dcecdaccda88222213051306d7885a,0x6e080370311b8200dc0c56e080370311b6db84924a71b90432149a6d368a44a6e062124925b818ae37236e062249245b6db8492498e0801249252492449249e5f2e5dde2da88daccdaecda88333313071306f51c1c,0x30a6a491c30a6a491a2c92942d350b8d42e350b8cc2d23098542e330a8942e3000009249924709249924309249e3e4e3e5d488ccdadcda8833331306130587ea98,0x55565b565a549a9a9f9b9f9855569b5a9a0055559f559f55ebafa4cdcddaccda882222120413060be8e9,0xaaaaa894aaa294a86786785786745695995985794a456aa6aa2555aa5555edebebecd588e2e2cada88222213061305e4651d,0x9224a48903088a48843088842db10b6c42db10b6c42da30984c26110b6cc22210b6a490c9241092499246c9249e3e4e3e5d488e2e2cada88333313061305e6e518,0x6da69b6982c869b69c2c86832d30cb4c32e30cb0c32e22c964b2590cb8cb21a0cb89b6cb6db0c92496db709249e3e4e3e5d488e2e2cada88333313061305a7e518,0x9247228a452c9256d56a4b948a2914525c645a48a1249914b248d249292e249249254971249dbdbe3d288cae3e3ca883333130513058f7468,0x65b4db6d94d369c6db8934da72b4e569a6d36da72b4e32492db4c924b69c6db49245a72b4e524924925a729249e4e4e3d288cacaebe3ca883333130513068fe429,0x71c71c71b71a31372372171172271171b71b71124971171b24924971a249fbafa4e2e2cada88333312041305d7831a,0x55445655645654045601754441755401754420928004b20928804b209280094541555545555002555e9e9e9e2da88daccdaecda88223213061306847d5a,0xffad5dd59d5d5f65e67e75e65555e6d595e67f6555d5d555dbecececda88eb6fa4222213061204a37519,0x66b76654ae596e14a659660055556e55df7ea4db7da4222212041204132ee9,0x924905145028a48249240b2d304a28851450128b21042008c2086565969a9a6a69a9a5959a9e9959312115d24924924924945149249225145248a4524924922d249a89881060924925149149248a4924534d3249249514711249240000049249dedacedaecda88e5394e1364e1374d9354cca1032331307140a3f0754,0x8201165969a6110414924198616086e86086e86386e800000a0d00c300a0106820d31186e85556e85556e8555caecdaecda88eacceaccda88323213061306437761,0xdb6d2e3b18b6db6db6da3db6da65b28f43121a1890d34546862434d13151650cb6511249274d15196c92d344c2492489249249249d14481249272492249249f6e5f2f5e2da88ccccddccda88333313071306ef4a50,0xa02f0bc2915e482c9059208241650315255547556aa179555545e5576f6f8f6a214a52d6352a082322130523058c7475,0x33033f33033f33333f0db60365a0db68361c0d9682493ff3555ff533f555aaa0d87092490d87092490d9689249ece4ece4da88eacceaccda88232313061306f73062,0x50282450282450482050282450282490490044286250492588288328269b892883249249922824492492492492442862249249249249504925249249e6dce4fcdeecda88cacbe3ca88333313081305f73460,0x7c7cfc7cd6fbf6ab55ebf6aa5555be55d7efa4df7da42222120412049f3a50,0x9249249147149249238926938a289a8926938e489d2cc28d8e48952cc28d4d448c28b24b8e489d8a289a8e48954924924d448c492492914714249249914713249249492491249249fcecfaecfeecda88ecccecccda88333313081306ec6a54,0x959aa6a8951a9992951a4567456745674567455655559992456755554556555555555555951a5555faecfcecfeecda88e2e2cada88222213081305ec6315,0x19a11228b11a2abaa8654664a98654a9822255555522a555aaa28b55528b55519a555eacceaccda88eacceaccda88222213061306ed5074,0x19a11228b11a2ab22255555522a555aaa28b55528b55519a555eacceaccda88eacceaccda88022213061306deb062,0xdb29a65b49b6ca694e51ccb6d2e5b69f24947924a3d9251ed94d12492492492c92519249272db4e49249f4f4f3ebcbf288dbdda4333313071204d7b460,0x666665166132666666766765666663166132867867d9b436ce8d9b4366d0d9b436ee8b9a41199110444445998d411dd11198cc80444445de11809249da48c9249249249249fe4809249dde5e2dada88ecf2ecececda88434313061307cfc350,0x64b3592cd64b3492cb64b7592cd6c9b0925a249a9b26c6c97002206cb6992cd6cb2db25c64b74000024924926a2492492496c9b09249cdcddbccda88cdcacde3ca88333313061306173ea1,0x154662a844164aa144882449ae6b9ac4856848568405495559aaa59a6baa848a2080666aaaa4005562055400557736b336a2384e1364e1374d9354cca102222130514091f1754,0x50cb0f32b50cb0f31348c4a3b6627ab6626227a6dc313b6d24932bb0f24955c249249b6e2492494ab249df7da4cee3eacee3ea883333120413071333d5,0x6d36d869269b65964268a0937147186490526616428cb0d420a2cc4124d44114d320a2cc20a2cc20a2cc4114d320a2cc69a6834924922492494124d48a288420a2cc24924961a71c24924949249369209b2492492492492492498920a3249249faecfcecfeecda88f4f4faecf4ecda88333313081308ec6354,0x6d971b24a6e195b8658c929304010929b2db2496e431b48a6c92630088c925a6db6db65c6cb6db6db6e195b4e470201b6db2492649249144c9249000009249e9e9d3e9e3a0f5f5f5f5e2da88333313061307a467d4,0xaaaaaa8668aa48ffffffc610184061018406102a4066999a25555840bbeec80a965555a921555feb9555ddedddeeecd588eaeae2daca88222213071306ee6350,0x6db74b2ce2cb30928b45148c30e6dbbdb6ef2d359b6ef68990b4d66db95b6ef6da6cb4d62492634ad6db789249249249249493509249daeadaecda88ececcdecda883333130613062fe154,0x49248449248024a44249240524a4424924006d26c025240324a44292280049202649101649202649101049200649101049101649101045b0046d901049249a4924842492494920262492494920064937034910162492496a40054924912492494924e324924949240524924924924924924949c804249249e6e6e7edede3da88e5b76e5b54e1b54ddb54cca1033331308140a8fe151,0x15121523552554656265775626582552553867278925755392555525267557925555252675579157573911111112575539666666626755795555525378668a757275811111116666665111111186838691111111eceaecceecda88caecdaecda884444130713068fe350,0x2c928a4db2934db6db6d96494520c10c26db2934cb2cb2d470351c2c92ca4592514b3d74d712892cb25125964b24b2c840869928b2cc25165984b24b2c944965969b6d415595ca4a24b2c92492496516532d36da84924924840869965165325165982062070944965924924919eba5c4924928924925124924900000064924924b24a2d12492492492492db2d36eca2bb29249249d5372d5338d5376d5332843a2e8b28e8b54e4b28ddb54cca1033331409140bcc7354,0x628a28920a286286206225225225525556695226695529a09a6555555555d4ead4d2da88cadae2da88222213061305bf111a]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cs20_2 : Covered 2 0 (marked 2 s20_2) := byD (by decide) (by decide) s20_2 (by decide +kernel)
def s20_3 : List Nat := [0x61b2cbadb0d965d4d86cb62cac124b20861b2dbaab0492c835890c32c6c486316d6092610730010851202490710db2c32c06d96196212c9049a8964824d4db2c32ec2592093548cc10c15265045564c2412720210011812c9a4909b65865d8db2c32ec6db6db6db0d96c595b6db6db4c365b75d6d96197636db6db6d890c72dadc4c34f4800418c2b6db6db11b6db6db6d92cb20d24924924b6db6db6c92492493249249259128a20b1249249240000000049249249e1384deb76e1379e1376d533284387e1f65e9765e5787d9742cca103333140b140b1715dc,0x2cb6622cb65a2c96524db6db2c96526db6dc2cb6628e18908596908e18908596908616908596902916486db6db8596902cb65b8596902c965a85969000000024924924924a2492498e26902492496db6da249249e7dde7f2dde2da88cedaeedaecda88333313081307e74ad0,0x188584485c6189985999d9d88584585c5c4844444484989985899da189185191d1d89185091d204858458485d88904909c9448504504855081440c141d08404405440924a24a3b6d963be2b62b15f9389449e763b2c72d2691433c90c8a18a1389449e53952a5dc4e25127902008114120985905999989859d9999999999959999999999988584585c5d999989859dd99999999995999989859d989985999da19919919191989185191d1d11590d8919d4c18810182092492493b6db6db628e271479249249276db6db6d24924924924924921249249253552a9ac492492490000000012492492734d533ae1f34ce787cdb54cca10e63a4e93b4e63a4e6374d8b54cca104343140b140c3705dc,0x28514b14524529555e1556a576da4dfafa42222120312045a7159,0x69a45b4928e55577576d348b69251c56afd5576da4d9d9d4d990323212031305ca7159,0x14528a15965d95969e9556a576da4fffda42222120312049f2159,0x4dc45a6d34dc4dcee5577ff66ae55fbffaa4dc45a2494dc249db6fa4cadae3ca88322312041305d4267c,0x7e7df77f664dc4da6d34dc4dcbe55fbffaa4dc4da2494dc249dbafa4cadae3ca88232312041305ca7668,0x3debeabaffbdd5ebaaba57b57ada4fb7da42222120312048b7668,0xa062f0722828282428283c3ca255f355efafa4fbeda4222212041204e74558,0xb4ec76578d56d75b6ebb32af5b1d8dad3925b6dbb69276da4d2ccccda883333120313058561dd,0x28514b14518528555b15568576da4dfafa42222120312047bc151,0x28514b1451852a555b15569576da4dfafa42222120312047bc350,0x14924624a28524719a2456c555568576da4e2cbccda8822221203130531e1d5,0x514a2851861c558a6c555a55569644fffda4222222031204f1e151,0x14528a1461871562ab15569576da4fffda4222212031204f1e350,0x14528a1461871562ab25579575da4fffda42222120312049de350,0x1966667b666dfb666ed956e576ea4d75fa42222120312048323dd,0x599d5b55dba6db4459a65b005555db55d75fa4db7da4222212041204833ea9,0x19eafd9efaafba97aeafea9556fb5576b33336a236da4222213051203a72e1c,0x27a7ebfebe797eb5ea4222211021203837353,0xda9f9aeeadafeaf5a5f56d2daccccda8822222102130583e35a,0xa5a5a5a5a5a5fa556944222211022203ab03dc,0xaa0b0b0b0f333faccdccada88221111021305ccf0ac,0x34d01799799581f854c54c576da4ccdccada88221212031305ce70a9,0xaa0b0b0b0f333faccdccada88221111021305cc72ac,0x724b23b1b72326200011c6e4aec71b92badc4db71471b6db24924000124992ba49264ae9249e3cbe3ca88cadccada88333313051305ce72a8,0xfcbf4a511088220556085578b2f8f2a236da4112213051203c27751,0x1a4916d146365949249a6d369c5124926db4db71c6d245b449919276da4e4e4daecda88333312031306837751,0x9249248db91b8e491b8db92391b2498a290b89a48991b91b24949291b4924918e48db2498e42498db249fffda4f2f2ccdaecda88333312041307f4a634,0xf33d8c6140a0280554a05578b8f2f2a236da41122130512033a7750,0x2cb2cc2cb2cb7f7f6e6d777faaa92cb2492cc249f76fa4dbdda432231204120437a634,0xfabf8c6140a02805548855733732b6a236da4112213051203c3c559,0x82838a88838b91a055a6a2a555a855a2aaa9828355558355ffffa4eacaebe3ca88222212041306d4a63c,0x24da0ffae64fa111112031102983ea9,0x24da0ffae64fa11111203110298bea8,0x965ae470a2d145a00209b8e576a6d38daa8b0e371b91c24924924000124995da492636a9249caccccda88cbdccada883333130513058f70a9,0x91c5048e282471b04b89025c6800e201a9208d49036a482b46109a30848860091c6c48e34247140492492492480000092492492496a482924925a308449249dbdbf4dbecda88cdcddccada883333130713069f32a8,0x9236208926d89236209136c092362088a2988e08c08e02428e08c48e09058e04838e048391c6c02492498db6d99236204924914924928e02422492498e09052492498e0242249249fffdfbf5f3e3ea88daccdaecda88333313081306bbb460,0xa0a0686810a828a626a0a1a25555005528552655ebaf64ccdccada882222120413059bb2a8,0x4da4924524926d245229a4d489a69345a26b55249249249249a6d349a4924d36926944e26a24da4924524936da24929a4dc8da69b2492eb94924a49a2492db8d349924924924925c6e1249e2cbe3d288e1f87e1f62e5f87d8b54cca1033331305140a8b7159,0xfff111dddccc115ee2d1961821b6cc6db31964a61821964a0882d124a00001b6db00001b6cc6db6986080c30c3414000fffddd55500055522a555eacceaccda88fcf4fcf4f4ecda88233213061308e3155c,0xd34b6dab6d86924b2cbaea2c92aa68d28da4aacb569aa9255a4aacb54929c294249b6dadb6edb6da6a6db76db6b2d3aeb95366925b6d5b6c24926925b6d1249512449272b732b6a2365dd765e1775d9745cca10333313051409e0e754,0xd75aee736d4bc5ad75aed776d4bc5ad75aec736d4b85ad75aee79db09a4aaf591b8ebd766f3af591b8ebd766e3af591b8ebd756ebaf591b8ebd66672af591b8f5d75b6daf591b8f5d75aebaf591b8f5d6bb1caf591b8c0000000db5db6689249249db5dae8c9249249db5ba5689249249db5db6b09249249ddf67ddf66e6787d9749cca10dacedafedaecda883333140a130887ead0,0x96db64b55965aedb2db6b8ad4d4b558e5aed70d4598ad4d47538a2ad351549996cb6c75d3a5b2a92d95d96c75c75d3a5b2a91d6cb96c6dc75d325b1a71d4cb96cb24b5db65b2bb2d963492494b5dae5b2b64924949249475b6924924924918eba71249263ad971d74c8eba71249263ad96492498eba61249263ad9649249f6e2e4f5e2da88eeb94e0bb6deb94e0b14ddb54cca1033331307140cab7621,0x28a04920a28124828905960a24125030a0aa2a94a328aa5292a5a9ca14512492924892494484d349120924b89055655ea59455555556e855727732b6a2377ddf62e1f77d8b54cca1032321305140973e350,0x8b97948b97a09daea2aaa855a2aaaa8b55558b55fffea4cacbe3ca8822221204130517267c,0x4936a44926a249049949c49149224149349c2492490002496a42496a2249ebafa4ccdccada88333312041305af02bc,0x2288b2288a11849069a112212642490755d58aaaab5492494d0849253211249e2d2e2da88cadccada882323130513059bb22a,0x120a49129145b28905325931195555555495551b6bf12494922924836122122492227000aa95555555f3d55cacbe3ca88ecececf4ecda883232130513072b715c,0x1555555550b2a3b3324b2a3945045428a08a85120150a28222144805329228925145108a2402a128920b28900a65141150a2822a124924928a0888492492758ddb57ddb58ddb54cca10e2e2cada882333140913052fe528,0x24920020848a00924824922451824100924a24928924a29870924a24924904001040924a249253825000555555555fb0555e1e1ebe1d390d2d2ecd2da883332130613065b915c,0x269a6836da6db09a49a6cb2882d06186008e28e3059041083103001841042a26de89bba26de4577804ee013f115dc0133115d8b2882d12492494924922904534cb2882d249249240021b6a20828c00108224924924d34d0692492489249248000003104100849249240000001249249d5372d5378d5376d533284375d9765e1775d9742cca10323314091409e4655c,0x9224a489092210c222b6db4d36a10b6c42db10b6c42db10b6e424a30984c2613088842db552ac55249243249049246c9249b6d949249e3e4e3e5d488eaeae2daca88333313061306e66558,0x1115566551999d9559565495661a595555622152556cb0015555555a8955ccdcccda88e4e4ece4da8822221305130663e354,0x19a11228b11a2ab22255555522a555aaa28b55528b55519a555eacceaccda88eacceaccda88022213061306fab062,0x19a11228b11a2ab9a855456499856499822255555522a555aaa28b55528b55519a555eacceaccda88eacceaccda88222213061306ed4075,0x2288a218a4ea2a8e69a9aaa556935579333936a236da4222213051203bbb062,0x19a11228b11a2ab66a55555966655966622255555522a555aaa28b55528b55519a555eacceaccda88eacceaccda88222213061306ee2075,0x19a11228b11a2abaaa955999a66995a6622255555522a555aaa28b55528b55519a555eacceaccda88eacceaccda88222213061306eea074,0x44464442468a5059515951a95455555155a9425542554655ffffa4eacceaccda8822221204130677a234,0xbfbb96bfaba7bd6ba7fbef59fbdf79f99f6affa555ff5fb9555aaaba7555ba7555b96555e4e4ece4da88eacceaccda88222213061306afa074,0x924925228a29149249248b65a6494515228a1251650084089841659996aa6aa9aaa6a9966a6b996624c9d4524924924924928a29249124a28a45249249229149a4935106840c924925229249249249249369a6492495228e1249240000049249f4ccccf5ccda88e5394e1364e1374d9354cca1032331307140ae0e55c,0x36db2cb2494514518616db8996db6e14ca4cb6db71b69a65b24929c4fff55555ab955cccaccda88e4cce4da8833321305130543735c,0xb6db6db64b25b6d92c9256e4b1c75b8eb96db2db5c75bb6d51d6a3ad351292c91d723adc9638eb4934a3ad2492249325924ad924992b692492691249e2e2d2da88f2f7ecf2eccada90333313051308f72858]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cs20_3 : Covered 2 0 (marked 2 s20_3) := byD (by decide) (by decide) s20_3 (by decide +kernel)
def s20_4 : List Nat := [0xd9248edb65768a25b2c9148a28ed344d430a3b6594d1c692c714650c2181051492496db2ca45144b6c922514549a2889c515b2cb27654d138a280c10448349db6596db6db6d965b6db6d9648edb6db69a27b6cb2da69a6db6566b9c77081849248edb6d649244b2c9124924c9248c92493b6db475d6d1249240000049249daecf2eccada88e1fa2e1fa2edfa2e4b87d9742cca1033331307140ca0e7d4,0x49451145249481251349461229349c0125184e40127004e40127004947092494e40127144e401249224924924949c8092494948c9249ededecd2da88ccd4ddccda88333313061306cfca50,0x6c30db0eb6c36db0c06c3adb0c56c1ac36dc6db60b65a0ed71b6dc0ed7128930db71b6c5249243b5c6db6c3b5c4924892492492492496c3ac92496db709249e4e4ede4da88dcccf4ddccda88333313061307f33a50,0x28514b1452452a555e1556a576da4dfafa42222120312045a7358,0x29a5e9ea966a69966a5565d577dfe936da4222212041203af223c,0x1bb0968820b2dd3492379dc01557957edfe935da43322120412038c62bd,0x6da71c6599236db9656d26d26d37146d271c6d271424991b6d395d2492496d291b249249fbeda4d9d9e9d4d990333312041306ca7358,0xf9fefba6bfbebfbe55bebfaa5555fb55dbafa4db7da42222120412048bea58,0x2aabffd22d26944d22d26d46d3449719276ea4fffda4233312031204f32159,0x95391491174d52252252432276b52424976d249249b5d249566a5e44db6fa43333220412048b7358,0x514a285669b7566abb555a95665644fffda42222220312049f2358,0x5125125142ca52156351156251176324975a24924995c249566a5e44df7ea4333322041204d3a358,0x1212122561697eb5ea422221102120333e15a,0x19ba6999aa6575ea45e2222212032102a86e5c,0xe9eafae9eaf5fa556944222211022203a8e1dc,0x121296a969695b4b5ea42222210212039ba358,0xaa0a0a0a0f333faccdccada88221111021305cf90ac,0xf53d8c6140a02805562055773336b2a236da41122130512033bc558,0x1852852c914518618714528628b2a56a57f576da4e4e4daecda8822221203130633e558,0x8387848387a09daea2a9a855a2aaa98355558355ffffa4cacbe3ca8822221204130537263c,0x91a099aaa2a98a8b86848b8755a855a2aaa98a8b55558b55ffffa4eacaebe3ca882222120413068b7629,0x23202f232e64ab66a766202faa2faa552355aa55fbafa4dadccada88222212041305f02c5d,0x8a4aa28d251a4a352488c3128a12cb5146945124924928a4a49252519249dcdaccda88dbeda4333313051204ac647c,0x1b8ec6d3a9b0cd6eb2d96886e374924900125d84975127aea4ccdccada88333312031305ac62bc,0x6ed6ed6db6db2806dc76e65a66a6186dc6ed24924900024976e24966a249fbfda4ccdccada88333312041305d3b2a8,0xfcfffefffe33303f333e303faa3faa553355aa55fbafa4dadccada88222212041305eae858,0x14518615965d95969e9956e576ea4fffda42222120312049ba159,0xa2a228a229382936293c553e5555f355566a5e44df7ea4222222041204f32358,0x33f33033f33331f0d860361c0d968365a0924cccccfddd5556aa492490d87092490d9689249eae4eae4da88cadccada88232313061305f3322a,0x65b8e3b596d386a6536db6db72b6cb6596922db6e36e56d924925248924971da4925c351249e4e4e4da88cadccada88333313051305ad623c,0xfcf3fef3fe3f3c3f3f3e3c3fbe3faa55f355fb55dbafa4cadccada88222212041305abe858,0x49240929025241b69024a424650aa8aa8aa4aa46ace644924892494922124db2492536e049249249324924924949b709249e9e9e1dada88edede5e5d388323313061306537358,0xb6d769a6b6ed35d658a1836daf126968db6b800800b4d75924924934b40000036daf124924db6b849249dcdcf4ddccda88f76fa4333313071204f332a8,0x1dd1111417903283ffffd7e935da4221112041203333e85,0x179410111dd12b03ffffd7e935da42211120412038cee85,0x1417941dd11df2b3ffffd7e936ea4221112041203acf584,0x111dd1179417ab2bffffd7e936ea422111204120337b584,0x1dd1111417903283ffffd7e935da4221112041203133e8d,0x179410111dd12b03ffffd7e935da42211120412038c6e8d,0x1417941dd11df2b3ffffd7e936ea4221112041203ac758c,0x111dd1179417ab2bffffd7e936ea422111204120317b58c,0x230800c48000008c20031200008230a06c461011884181a10472002000480411c80480012010269a0e00dc8030924839040201000240241008c40009004924923006e40124924892492499048040492492641207012492494924922492492788ce376e2383ddb54cca10eaeeeaeccada883333140913079f3a11,0x1b0016db6c30a470f095adea6bc0557ccaa4f0555555555a56e4c569085d565e84322223052204d59e14,0xf0f0efa09090595faf76fa4222211021204af1e14,0x240240228da09090595faf76fa4332211021204771e14,0xb0afafaf4184d441871d8c558ca9b05555555f559e845d565e84232222042204877a13,0x48009431208250c0900928d251a49ba02a9a22a928155aa555dadbccda88f76fa4332213051204373e14,0x55568587525355544243583858685535583855255856586822215838222111118587111122211111fbffa4dadccada884444120413058f7a11,0x2302302491b09090595faf76fa4332211021204acee14,0x8cbfbfbb4c049a4c06e3b055b0a98c5555555f959e445d565e84232222042204d3ba11,0x2d0c5b13b5b16c4ed62d745a28b5d16ba25545a28b5d49242d752491249a2d849252489249daccd2da88dadccada88333313051305af7850,0x3ff33efc37bc3c157c1573157fd7e936ea4222212041203d7b111,0x773393779337773393773373779339773393777936377332977a3857773437733246882377975711311177a778577734113111468823511511975973511511111111c77c8711111178d64d35e356908caeacae2da88444423061306f73310,0x240848ca912123122824504820913120824509248913249249260919249daccd2da88db6fa4333313051204afe310,0x37bc37b33ef3331573157c157fd7e936ea4222212041203a77113,0xc0d8c3ccf3cfcd57cd54f9575ebe936ea4222212041203cef310,0x91b6d06da4d0e0a0a090faa0a590e955e955aa9b5a4496565e44322222042204ef5310,0xf0f8f3cfcecfcfdecd55f9579ebe936da4222212041203af7310,0x5a519898a2862ea15e5565a644569684322222032203e75710,0x4a325a5145144a3491514249ff7fa4fa333312041102857c1d,0x9049041209041201221230da122523122491904249914249d7afa4db6fa4333312041204f7181a,0x78bcbcbcb6b6fba655beb6a95555fb55d7afa4ef7da4222212041204bf181a,0x1200048061200248201201a492492099c51c104004100104144072104144872102cc4872101c84872101c84105121c924a3121c924a1120184800920989249920989249492509249569645896c76908fcecfcf2eccada88333323061308d7981a,0xcc3fccf3fc3c2a6feea6cc2a9cfaa93cd55aa955dae1d2da88f76fa4222213051204b91e1c,0x240240228da090905a5faf76fa4332211021204571e1c,0x16569665a59596568015659555969b9136da4222222041203a31e9c,0x84b4c959e29e222122102210298b0bd,0xfc84c959e29e2221221022102ef40a9,0x5224c94522514825102492940a05028229045028140c05028140a00944140a00000144922492492498a4109249e3d2cde4da88cacae3ca88333313061305c67a98,0x4948d152245409052024b0921104844129144844121084844121204148121100000129142492492494a4109249edebccd2da88cacae3ca88333313061305877a98,0xa494ca5fa9e2221211022102d022fd,0x2d75daed75da9db1489db0925488926d749279ebe936ea4333312041203f7111a,0xc0ccc0f8f0f8f954f957cd579ebe936ea4222212041203d7911a,0x2471c89c89c6dc6dc68925c8dc6a4709249275ebe935e68333312041203e6e11a,0x379410113ed12b0157ed57fd7e935da42212120412038c6ea9,0x179410111dd12b0155dd57fd7e935da42212120412038ceea8,0x1b6036ec6d80d169a2d22006ebad8618aeb6d361b6d843f1f3bf355555000924924962ba492586d9249e4e4c9da88cccddccada883323130513068fe2a8,0x2f1e2f2dbeedaf956d957ed575ebe936ea4222212041203bb911a,0x5224c945209440924a5028140a08a41140a05028140a00944140a05124892498a4109249e3d2cde4da88db6fa4333313061204c6f518,0x2db6cd2dd2dbacb2cb35394e2ce6cb69b2dab4d709669d8e7492696db6dd75d6db6cb6eb75d75672e6db69b2dab5db09249d96949249dcccddccda88eadaeae4da883333130613063707d4,0x5dd44501445795e14152feb00ffd9fdadbccda88ef7da4221113051204171ed4,0x28a23cf3fadfafa411111102120478f154,0xbc68fbfbfbaabe55d7afa4fa2222120411029bba50,0x292a152a252a3aa57a297e557bdf6935ea422221204120399f350,0x15aab723923f1dab39a3f4dcb34d5a493212515325049d555e843333320322048f7a50,0x1417941dd11df2b1dddd57fd7e936ea4221212041203acf5a0,0x5142cb4a34a35144924a3249ff7fa4fa33331204110213bc55,0x2302302491b0a0a0595faf76fa4332211021204ac6e54,0x6db6dba93753b1dceb24b75dc9224925da495a7a44df7da4333322031204d3ba50,0x48048c48e41241246e41245124948d2449279ebe939e64333312041203afe850]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cs20_4 : Covered 2 0 (marked 2 s20_4) := byD (by decide) (by decide) s20_4 (by decide +kernel)
def s20_5 : List Nat := [0x71149c0596a390208b72351c818e9ac155596844b94a4b884333222033204e31754,0x4e429b4e42e39aed18594e469b4e40e09ae508556b5796849eaa9e84323222042204e70754,0x154949555d54949495114505555d58891058d54988959d549889199588911199549495961105444d5558891519958891159d54989458d10505050d549498991589448d9558949099154949155d10505454d548c4c54d54948c54d1450551599cd8cc1c110545054d548c4014158948058eaaaab6d5952b3aaacaeb0c349aeac94ba5592934861864955556ba1a6175d55552c86186cb55591c61a6134d5564b4aaa65d70c30a8a1a61b6559527186984d7554c9a6186996555322d86984d356550c2164130aaaaaaab32aaaaaaabaab12a2b32aaaa922aaaaaab1332aaaab1332aa9312332aaaaaab32aaa920aaaaaab12b32aa9312332b12a2ab3aa93122332aaaaab342aaaaa92ab331a92332aab12a332a93122b3aaaaa91aabba31a9baaab12a2b33bbba29bbab12a2a333bba2983bbba2980385b6db6d49249276db6db4924925db6db6c924924924924936db6db36db6db92492496db6db492492492492494924928db6db6d2492495b6db6c2492492492492c924924c924924000000a49249240000001249249a82a82a72a62a52a42a32a128104b174b0d490b4a67497349734a6c4f0c4aa24e8c4a6c4acb4a424a2b4ae56a0c49e249cd49426925490788c548824c624020434324093519a707d4,0x3414144664623146844623135853416126864623133843414146664414462863315124763313151714612362864623134843313131513416123865734252964426224863313141614623131864426231814623144853314161815636330883314141614623100804525201713141414663131416683131315574161236883131313554141446683141612844262314863141611834242622843131314563141411634262313853131512744262314863141611833141411634262311833131414663141611834262310803141611834252520703131011534444444884462414884442623884444462883341612884444444884444446884446352884426235874444626884442622883416123864444462885574635994446262884426224864444623886845463a84462624884624146866668453aa4626244876684530aa6845300a0444444446666666664555555555666666666333333334666666666222222226444444446111111111222222226444444444111111111333333336222222226444444446111111111111111116111111111444444445111111111000000008111111111000000000111111111a82a82a72a62a52a42a32a128104ae24a08496c4a2b496c4af74a4449464aa44e8f496c4a624a266a0f49c649a44962694649284ac488e648a44c624020444424093518a317d4,0x9249249218a492272445a913685b6db6db650a34c051a6028d30146980a34c051a6049230248db64924991369924925469816d9247638048db6a46db44924951a6c124926d924649249eeedf2e3e2da88f2f2eae2daca88333313071307ef4350,0x4d2aaeab270561c0e04d4a2eb706492746496596449e679684333322032204e74750,0x288bba88af0a0af699a5795e5576b6f336a236ea422121305120317b5a1,0x8c22230c84c46100508c26230c0ba6315665a44aeabae443332220322043c655c,0xb3b3990b3999909191550b3999509191910a2626209191510b399970c4a4500919171091510009171010bb39990991919099151509919150dd5bb109917120b99951099191709915100b99951099171005310110dddbb90bb3b3909999910dd99990b3b3990aaaa260d599950ccbb990ddd5950c4a4660dd59500d59500099999999999999555555555555551111111222222211111117777777000000011111110000000111111190e90e90d90c90b90a808d12e4b792164b79aaec9292224b7f19644890ca01044443307340c3465dc,0x4e02984e029898ec18544e06984e009845468b0142499e5d69849eaa9e443233220422041ce55c,0xb3b3990b3999909191550b3999509191910a2626209191510b399970c4a4500919171091510009171010bb39990991919099151509919150dd5bb109917120b99951099191709915100b99951099171005310110dddbb90bb3b3909999910dd99990b3b3990aaaa260d599950ccbb990ddd5950c4a4660dd59500d59500099999999999999555555555555551111111222222211111117777777000000011111110000000111111190e90e90d90c90b90a808d12e4b792164b79aaec9292224b7f19644890ca01044443307340c14e5dc,0x9149625339169614628d5d2147a5245149145a6591c615e75c9c499248b49349248e45a5d24d2c7bd9249149149b69892497ef7c9249daccecccda88eadaeae4da88333313061306a705dc,0x91c722b6db6a71b71b71b72224972396c96491c249b65249d7afa4ebeda4333312041204e6615a,0x65b61935865ba192c86558193882d960b6582e9a0d2c82f1c0d2486db6eb75d6db6d96e8add7627a86db68b65976bb09249532c09249ccdddaccda88eadaeae4da8833331306130614e7d4,0x2db6c9adb2dd7496592ac709c5965b6996daa6ba8b34cc73c893496db69baec6db6cb75d6ebb13d656db6d96dbaedb49249cb4d09249dcecdaccda88eadaeae4da88333313061306a0e5dc,0x2eea2088282bc2033405555e5576b6f336a235da4221213051203133ea9,0x511775304424b4090192e020051050530002492492592e1249dadbccda88db7da4232313051204333ea8,0x3cf33cf3fadfafa4111111021204cb835c,0x40c01000040c01040246c012302468471800460471b00460471a11c6034ca0040001180048c01184924847184924892490041092490246c9249492489249eaeae2d2da88eaeeeaeccada88333313061307f32a58,0xaafae99ee95e5af5fa565a6e44222211022204d3a159,0xb5ae2c030e002c0b5b22c89c0b02d6c8b22002c0b8b22c3b40b02d6c8b00702c0b5b22c8c40b5ae2c030e902c0b5b22c89c0b0accc3b0e302c0b5b22c39c0f1bd105c165581713b166795605800c5996058160031665ad60580ec59805581608b1665bd605800c5996b581713b166795605800c5996b581673b16629560580ec59965781ab4c1ea4940b02d6c8b012581673b16629560580ec59805581600322c5c96059cec598a5581713b1667940b02d6c8b0ec581673b166294210842130427581673b1662946318c6340c6308421084210840b8ae4c0325002e2b930ec60c210842108421582209316c9400b8ae4c3b18308421084210840b8ae4c3b183084210842108421304e1084e508421084210848a608a1c9e508a1ca1908911c8948910a0c8804126249692544a492874951262495121248cb0105555440a340beee850]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cs20_5 : Covered 2 0 (marked 2 s20_5) := byD (by decide) (by decide) s20_5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
def u20_0 : List Nat := [0x1410100c0c08040501008040100c08050100c0c0c0c0404141410100808080801c1c641c1c1c1c1c481c64441c1c641c1c1c1c1c441c20001c1c281c1c241c1c241c1c004220822ea62e8,0x15802aaa800000c0000000880880000000001902aaa9c0c00140000000000000000000c00d41401a00000100000000000000000000101500001e808001000000088880000008c0800d110015000000000000080888c0000800800d0c010d40000000000000000000000000c00e81401688888888888888888888888888888888888881c1ca41c1ca41ca4841c1ca41c1ca41c1c441c1ca41c1c441ca4281ca430a48c2c6844001ca4841c1c841c1c841c1c841c1c841c1c4c1c1c8c1c1c4c1ca428a48428ac84301c4c004130826caf660,0x180000019c0298000000100190019800000014019801a40004100019841dd800000c000da59194101000000d610d08140c00081154115888888888888888881c1c681c1c681c1c681c64441c1c281c64281c28481c1c001c1c681c68481c1c441c1c646844281c44241c68281c44004120824cfd421,0x80008c0081dc81dc8000800c99d499d480080000d58c02a800008008d9cc02a800000801cddd9198080000000d990d108c0080009194915488888888888888881c1c281c1c441c1c441c1c241c1c281c1c281c1c281c44001c1c681c1c441c1c441c1c681c1c281c24481c1c281c48004120824f42674,0x140154019800041000118425d000180000011402a800000010015402a800280c280da991a811a800280d510d08158400101148115088888888888888881c1c681c1c681c1c681c68441c1c241c1c281c28481c24001c1c682868481c1c441c1c682868442464441c28481c44004120824bcb434]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cu20_0 : Covered 2 0 (marked 2 u20_0) := byN (by decide) (by decide) u20_0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
def V20 : Nat := 0x204000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008205208800200284000084000000048a00200800008000000080000000000000000000000000000000000000000000000000001000000800000000000000080000000000000000000000004000100080000000000000000000208a01008200208a84000000000000240880008a10000000000000000201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008200000000000000000204208a01000004000000000200000204009a01000004000000000200249211041211000000001000008000000004000000000004000000000000000000002000000000000000000000000200004248000000000000000200000000000004008200000004000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000004208a84000000000004000000000004208a84000000000000000000000000000000000000000004000000000004000000000000208a48000000000000208a48200000000000000000000000009010000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000208000000000000000040000041000000000000000000204000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008201200000200284000084000000048a10200810000800040004000000000000000000040000000000000810000000000000001000008000200000000000080000000000000000000000004000100000000000000000000000009a01000200208a84000000000000240800000a10000000000000000201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000048a00000000000000000000000000048a10000000000000000000241a11241011000000000010000800000000000000000000000000000000000000000020000000000000000000000000000440000000000000000000000000000004200800000004000000000000000000200810000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000840000000000000008008000000000000000000000000000000000000000000000200000000000000000080000000000000000000000000040004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000008205000000200284000000000000241a1100000000084000100000020100000000000004000000000000000000000000000000100000000000800000200000000000000000000000000000000000000000000000000000000000820100000020028400000000000024101100000000800800000000000000000000000004000100000000000000000000000000000000000000000000e008000000000000000000000000002000000000000000000000000000200201208201208004000000000000001a01008201000a8000008000020000000000000000000000020000000000000000000000000000000000800402c00800000000000000000000000000300001000000000000000000820520020100000400000100020000820124080000000000000000000024088024020000008004000020080000000000004000000000000000000000000000004000000003400100000000000020440800000000000002ba40000000000004208201000010000000200000000000000a10000000000000000000000080000000000000000000000810000000240a00401000c008000000000000000000050800000000000000000000000000040000000008002002840000010000102080040000002002840000100000000000000000000000000000010000000200000000000000100000000000150000000000000000000000003000802080082080000000000000000000000400002010000000000002000000000000000000000000840008000008000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000080002080000000000000000c0000040010001080000000249211000000208a48000000000000240880000810000000000000000201000000000000000000000000000000000000000000000000000000000000c00010000000000000000000000000c00010000000000000000000000000248010240810000a40040054000000240200240a002080080010800000000000000000000000000000000000000000000008003000000c0080000000000000000010000008000000000000000000000000000000000000000000041211000000208a48000000000000240800000810000000000000000201000000000000000000000000000000000000000000000000000000000000040010000000000000000000000000000000000000000000000000008205240880000000000000000000008201001a01000000000000000000248010240800000000000000400000000000000000000000000000000000000040c00c00000000000000000000008010c00870000000000000000000208800000000008a100000000400000000000000800082013000800c0000000000000000000000000000000000240810000000000810000000400800080000000000000002000000000000140000000000000101000000000000200284001000000000000000041000200284040000401000000a80040010040000000000000000000000000000041080000000000000000004000000000a40000000000000000000000000001291000000000000000000040000000084008000000000200000000000000000200800c0080020800000008000020000000000000000000000000000800000000000000000000000000020880000000000000020800000000004005440000040080000000000000000000000000000000000000000000000000000000000000000000000000000020100000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000020100000000000004000000020000020100000000000000000000000000000000000000008000000100000000000000000000000000000000000000000000000000000003000100000000000000000000000000000002000000020100000000000000000000000000020100000000000000000000000000020000000000000002000000000000000000000000000000000000000000800800c0000000000200000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000400000400010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000040000000000000000000008100000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000410800080000000000000000000000000000000000000000000000000000000000000000000000000000000000000150008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000040000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c008000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000004008000000000020880000000000002000000000000000000000000800c000000000000000000000000000000000000000000000000000000000034001080000000000008000000000000000000000000000008000000000002000000000000000208000000000c00c00000002000008000000008008000000000000030001000000000000000000000000000000000000008004000040000005000000208000000000000000000000041000008000000000000000000000000000000000000000000000000000000000000000c0001004001000000000000000000000000000000000000000000000000000200002c00800000000e00800000000000000000000000000000000000000000000000000000008000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000020800000000000000000000004100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000801014000000129100000000000000044000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000004100000000000000002ba40000800201000000000000000004248000000009010000000000000c00870000101000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000041000008000000000204408000004040000000000000000000000000000000000004000000000000000000000000000004000c00010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000002000000000000000008200000000100080000000000000000200000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000040000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem E20 : Covered 2 0 V20 := mergeCover (cover_or (cover_or cs20_5 (cover_or cs20_4 (cover_or cs20_3 (cover_or cs20_2 (cover_or cs20_1 (cs20_0)))))) (cu20_0)) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2000 : passes 2 0 V20 0 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2001 : passes 2 0 V20 0 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2002 : passes 2 0 V20 0 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2003 : passes 2 0 V20 0 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2004 : passes 2 0 V20 0 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2005 : passes 2 0 V20 0 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2006 : passes 2 0 V20 0 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2010 : passes 2 0 V20 1 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2011 : passes 2 0 V20 1 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2012 : passes 2 0 V20 1 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2013 : passes 2 0 V20 1 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2014 : passes 2 0 V20 1 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2015 : passes 2 0 V20 1 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2016 : passes 2 0 V20 1 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2020 : passes 2 0 V20 2 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2021 : passes 2 0 V20 2 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2022 : passes 2 0 V20 2 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2023 : passes 2 0 V20 2 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2024 : passes 2 0 V20 2 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2025 : passes 2 0 V20 2 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2026 : passes 2 0 V20 2 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2030 : passes 2 0 V20 3 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2031 : passes 2 0 V20 3 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2032 : passes 2 0 V20 3 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2033 : passes 2 0 V20 3 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2034 : passes 2 0 V20 3 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2035 : passes 2 0 V20 3 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2036 : passes 2 0 V20 3 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2040 : passes 2 0 V20 4 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2041 : passes 2 0 V20 4 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2042 : passes 2 0 V20 4 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2043 : passes 2 0 V20 4 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2044 : passes 2 0 V20 4 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2045 : passes 2 0 V20 4 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2046 : passes 2 0 V20 4 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2050 : passes 2 0 V20 5 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2051 : passes 2 0 V20 5 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2052 : passes 2 0 V20 5 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2053 : passes 2 0 V20 5 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2054 : passes 2 0 V20 5 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2055 : passes 2 0 V20 5 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2056 : passes 2 0 V20 5 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2060 : passes 2 0 V20 6 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2061 : passes 2 0 V20 6 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2062 : passes 2 0 V20 6 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2063 : passes 2 0 V20 6 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2064 : passes 2 0 V20 6 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2065 : passes 2 0 V20 6 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2066 : passes 2 0 V20 6 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2070 : passes 2 0 V20 7 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2071 : passes 2 0 V20 7 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2072 : passes 2 0 V20 7 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2073 : passes 2 0 V20 7 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2074 : passes 2 0 V20 7 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2075 : passes 2 0 V20 7 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2076 : passes 2 0 V20 7 6 := by decide +kernel
theorem d20 : Done 2 0 := assemble (by decide) E20 (by
  apply eight
  · apply seven
    · exact w2000
    · exact w2001
    · exact w2002
    · exact w2003
    · exact w2004
    · exact w2005
    · exact w2006
  · apply seven
    · exact w2010
    · exact w2011
    · exact w2012
    · exact w2013
    · exact w2014
    · exact w2015
    · exact w2016
  · apply seven
    · exact w2020
    · exact w2021
    · exact w2022
    · exact w2023
    · exact w2024
    · exact w2025
    · exact w2026
  · apply seven
    · exact w2030
    · exact w2031
    · exact w2032
    · exact w2033
    · exact w2034
    · exact w2035
    · exact w2036
  · apply seven
    · exact w2040
    · exact w2041
    · exact w2042
    · exact w2043
    · exact w2044
    · exact w2045
    · exact w2046
  · apply seven
    · exact w2050
    · exact w2051
    · exact w2052
    · exact w2053
    · exact w2054
    · exact w2055
    · exact w2056
  · apply seven
    · exact w2060
    · exact w2061
    · exact w2062
    · exact w2063
    · exact w2064
    · exact w2065
    · exact w2066
  · apply seven
    · exact w2070
    · exact w2071
    · exact w2072
    · exact w2073
    · exact w2074
    · exact w2075
    · exact w2076)
def s21_0 : List Nat := [0x9239094a491c90c8001136226844e08d31130234c924989a31a6400044d889a31380924c4c0e4e2e3e288cacbccda883333130513052f50bc,0x4d465149c8e26a30000a26144c289889a0a26226892495133134400028985132a260924a898cbccc9da88cacbccda88333313051305cfd08c,0x9249098a491c9148041136226844e08d31130234c924989a31a6400044d889a31380924c4c0e4e2e3e288cacbccda88333313051305ef508c,0x909044381452491592ae0929124c836da4ffeda43223120312041a774a,0x1201121601563ebae642222110212037bc08d,0x14a28028a24615a6a025a15e36da4df6fa42222120312047bc285,0x9090443814518614628b0929224c936da4ffeda43223120312043bc543,0x14f34b3cf34b192d86d4415fd5ff6da4df6fa42232120312043bc153,0x1681121681563ebae64222211021203cbc0cd,0x5aa088485aa058586d2df5fa4222221021204cbc2c5,0x929228c714518614628b0929224c936da4ffeda4322312031204c3c54b,0x3777bd34d1915d883acb2ebdba935da4223312031203c3c353,0x480848590558fa566a4422221102220378f0a5,0x48808848599058589d2df5fa42222210212047a708d,0x1201121681563ebae642222110212037a7285,0x2ee6a22f2f152f2f003ed54037dbe936da4222212041203e74a83,0x2818800a0a0a0a0a002895403bebe936da4222212041203c7ca83,0x14f34b1b0d82c380b2d86ca815f55f36da4df6fa423321203120439f162,0x1cd2c71c70b0e9505659358d76935da42233120312033a715a,0x909044381452491592ae0929124c836da4ffeda43223120312043a7742,0x1b75d65801d85a3500357b703f555035da4db7da4332212031204131eab,0x2121691692969b4b6ea4222221021203bba303,0x48095a5a055afa566a442222110222037b82a5,0xe2c03bb8056c038540d7a935da4222212031203999e2a,0xada238b1456c038540d76935da4222212031203e74a1a,0xb3802eec057802c540d7a935da422221203120398be2a,0x6464b84ce4ec982065edb90055e499ecdb7da4d75fa422221204120431e0bd,0x61c434908e6d024978d76935da422221203120370e0bd,0x6db6d86dab6db68610610680610800691680689b20b00249610610249818ffdfa4e2e2e3ca88333312041305ef440d,0x2818800a0a0a0a0a002895403bebe936da4222212041203c7d883,0x1201121681563ebae642222110212035bc0cd,0x9090284614524914928e0929224c8f9e64ffeda43223120312041bc54b,0x14a18a1862461962f625e95eb5e68df7fa42222120312041af313,0x1201121681563ebae642222110212035a72c5,0x24804484db019214b408a2288a328ca104820906120c36206c24822492db0c924db44e2e3e2da88dcdcdaca88323313051305c7c543,0x2211050441c125296dcc5b78844621a1ac280933124cc35da4dadaccda88333312031305b991e2,0x3f8222160214274b5da4222221021203c7ca1a,0x9a8020820560020540eb9935da4222212031203cfca0a,0x534b1b4ca8db29b513555ff6da4567a442332120322033ba163,0x2800283033eb5da42211110212038f1e2a,0xb28a2aed457b02e540d7a935da42222120312039f3a0a,0x3c00383033eb5da4221111021203731e2a,0x3f8222160214274b5da4222221021203c7d81a,0x9a8020820560020540eb9935da4222212031203cfd80a,0xb6cb298ad919818b2296cb2c8a5504b6444926c8a000024936c8c9248000dce4dada88db7da43333130512048f7a0a,0x38003c3033eb5da42211110212038cee2a,0xde6dd9758eeeed9558dba936ea4222212031203ab8674,0xff55ee77004db45a4dc6d3418fb55aefb004db45a4dc249418db6fa4cacbccda882323120413050ae2fc,0x7f7d7ef77c4db4da4dc6d34d8fb55befb004db4da4dc2494d8dbafa4cacbccda88232312041305eae2c4,0x3dfbaf3aeffe15eba03aed5e3ada4df6fa4222212031204abe2c4,0x48a94589d26d221222102210237711a,0x24928900825b50948b4ad78925b05290925b4818014a42492800836c96d2414b42b4924924924925b2492414a4cacaeae3ca88e2cae2da883333130613050ef474,0x62461871862d639978d76935da422221203120339f12a,0x62461861862d639978d76935da42222120312033af11a,0x88a94989d2fa2122210211023bd11a,0x212121165256274b6ea4222221021203d5f10a,0xb99ba6ee6bbbba6566dba936ea4222212031203a3a674,0xe24e18b18e6de19558d76936ea422221203120335f434,0x718724d24b79b25564d76936ea422221203120374f434,0xdc5498dc64547468ec55b8ec55555568db7da4dbafa422221204120477740c,0x288a042828681568800a154036ebe935da4222212041203d38a53,0x99552eed457b02e540dba935da4222212031203e26a53,0xbbb02ee4057b02e540d7a935da4222212031203d10e6b,0xd14934614718e15b38555558955644dbafa4222222031204d5f40c,0xa28840a4a0a154a0028954036ebe935da4222212041203d3aa43,0xa6aa3bb9456e03b540dba935da4222212031203ea6a43,0xeee039b8056e03b540d7a935da4222212031203d02e6b,0x5aa0bb6b5aa06b5bfadf6fa4222211021204c8f0e5,0x15aaa02fbdead5aaa00b49b2d28f6da4df5fa4222312031204ca70cd,0x126926e59659659624c92dceb9936da4322312031203e75503,0x2818bc0a0a0a0a0a0a28957cfbebe936da4222212041203c7d503,0x49144925b65b518db1549e36c49344925b69b518555555576ccacbccda88dbafa4323213051204cbd60c,0x4920924524924924a28d47108aa1154120920908ab72541208a45241248a924924109249249422a8454924b15ee2cae2da88cacaeae3ca88333313051306ca7645,0xb6c96d961b56da572d6e5aedaeb96b72d6e5ae3b5396bb6bb6d94924eda6d3d4d2e288df7fa4333313051204c6f503,0x4488484c44885a5ffafffda4222211021204f0e543,0x5565165a75aaafb5584a8558a484a8556082959a2bf8c5555555585554a8d9dad5dcd988e2cae2da8822221306130547d634,0x450554658b6c5885545205880005558a0a30555555555588e5cde2e3ca88dbafa42222130612045bd60c,0x1449a5034e28cb71c71c7f8dba935ea4333112031203a727e0,0x228d38a26944588e38e39f8dba935ea4333112031203ab17e0,0x38c39269259c59f8d76935ea422211203120374e5e0,0x69268c38c71671f8d76935ea422211203120335e5e0,0x3bb8056e03b540d7a935da4022212031203fa1a13,0x2eec057b02e540d7a935da4022212031203fa3a42,0xeee038b0056e03b540d7a935da4222212031203c54e2b,0xbbb02ce0057b02e540d7a935da4222212031203cc4e6a,0xde6dd9758eeeed9758dba935ea4222212031203ab07cc,0x1871c61cf24a34a18b1ce2cf15a15a35da4daccccda882222120313057465cc,0x718724d24b38b25d64d76935ea422221203120374e5c4,0x64b864b8e498ec9864b8ecb8e4995598db7da4eb7ea422221204120435e5c4,0x59ae59aed9a6fba659aefbaed9a655a6db6fa4eb7ea4222212041204a327cc]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cs21_0 : Covered 2 1 (marked 2 s21_0) := byD (by decide) (by decide) s21_0 (by decide +kernel)
def s21_1 : List Nat := [0xeee039b8056e03b540d7a935da4222212031203c62e2b,0xeee03dfbc56e03b540d7a935da4222212031203c6ae23,0x20c20e3ae64fa11111203110298bea8,0x24da4e3ae64fa111112031102bcb5a0,0x830f3ebae64011111021203f9c08d,0xc30f3ebae64011111021203fa22c5,0x551546519455198952dc65254ba3a8666ee557ffcadccada88fffda422221305120498754b,0x5474dcb85454d4946492486db8902c96db24975bdbdda4ff7fa42233120412045f4343,0x555c766c5454d4946492486da8902596db2496ebeb6fa4ff7fa4223312041204eb414b,0xaa0000a0a0f00ccfaccdccada88221111021305cf90ac,0xaa0000b0b0f00ccfaccdccada88221111021305ccf0ac,0x34d0000065e65e67e00315315336da4ccdccada88221212031305cef08c,0x52851598856a01557bdb693ae642222120312039ba2c5,0x1332abbbce8262d0aa2d0b6301552abddd7800124824924920924a4e0ccdccada88dcdbdcda88222313051305eb40cd,0x57d58c6140a02802215533333732b6a236da4112213051203e3454b,0x556677cc5468689055aabb00555455bcfb6fa4ffefa42222120412040b42fd,0x1145124965968b202102d0aa2d0b6581552abddd7800124824924920924a4e0ccdccada88dcdbdcda883223130513052b40fd,0x5598dd3054a4a41855a9ee00555455f8fb6fa4ffefa42222120412046342bd,0x692a8eb36c662a8661b8556a9be9b8556aa556efe2cbe3ca88fbafa42222130512045af10b,0x554110988dec2492882082492834cc2492882080820434cc555000555ecedaccdaecda88ffffa42332130612045b912b,0xc8ad8dcdd2fa2122210211027bc14a,0x2cb049209241a6828a0c921924364864912921b6d92496490ebae24812492492db68924dad8ccdccada88dadae2da883333130513057bc342,0x5ddff5dd3324b4cb70b2d0210555de5dc0024b4cb709248210dcdaccda88df7da42323130512041732bc,0x45224a0002cc000e3efc0ccc0555500cc00e355c055c0fb6fa4ccdccada883222120413050ee2bc,0x52245252551452073371b73671e73024924992571e000733249736249730fbafa4ccdccada88333312041305eee284,0xaa0000b0b0f00ccfaccdccada88221111021305cc72ac,0x6dc8c989c92c8ec0001257638dc95d8e372575b6c92496dc51c6c000495d24932574924c95de3cbe3ca88ccdcccda88333313051305cef284,0x34d0000105105107e00815815836da4ccdccada88221212031305cfd284,0xaa0830f3ebae64211111021203c5c0bd,0xaa8830f3ebae64211111021203e5c0b5,0x2a830f3ebae641111110212033dc0b5,0x830f3ebae64011111021203ddc08d,0x24528815a3ae64fa12121203110298be85,0x20c20e3ae64fa111112031102983ea9,0x554410556690692c30550500550500580600555000555820a00000550550555550555ac0e5dddae2da88dddcdddcda882222130613064740fd,0x4415466198881405514052140001558828000154555545568cdcccdaca88dcdbdcda882222130513055f40cd,0xa7a98c6140a028088155cc373336b2a236da41122130512033f4543,0x52851462056801556cdb693ae6422221203120399f08d,0x52851490856a015578e7993ae642222120312039970cd,0x4484486484488484486582502508602506582502506902508904986da24a2499222496dc6d5e5e44dcdcdddcda8833332204130698f543,0x36610a4066c569644fa1222220311029de08d,0x4844485805589d25a6a4422222102220373708d,0x52851462056801556cdb693ae64222212031203d1f08d,0x1453ca34734b192c8adc40b6ed24bb75e68fb7fa42233120312045a7343,0x1462461461461562a615a55a36da4ff7fa42222120312041bd31a,0x28c30f3ebae641111110212031a22fd,0x1a68000002302303f0020c928324b136da4ccdccada88221312031305ce7285,0xaa00009090f00ccfaccdccada88221111021305cf82ac,0x36da2cb35b83d4f52d46c90ebae44836da24936b6333732b6a236da4323313051203c3c35a,0x1b24364895305965d7558d06db6ebae44812496db56b6333732b6a239e64333313051203b983e2,0x4520492196843180c008a20924228845901881248924969a31468000124824924920924b510d1cbd1e388dcdbdcda88333313051305737285,0x12c2a9ae6b0384c8aa4c93a10954aabd6f7400124824924920924b510e2cbe3ca88dcdbdcda882223130513057e6285,0x28830f3ebae6411111102120339c0bd,0x34d0000001001007e00215215336da4ccdccada88221212031305cfc08d,0x55156661decc150541a06824055555aa2ec0015055550556f0dcdadcda88dcdcdada882222130513056660bd,0x448440c684c8c689d8249209653249289a4b6db292aa4608018290249258290a592604d8249248610249259a49249258a20dbdcdddcda88dcecdaccda88233313061306b8b1e2,0x6db61b6db2c969b6dbb6d6a491c6c041b000ac241d010ac2425250ac002b09024926b090f492740d824925d01024926f24924926f020e4e5e3e3e288dcecdaccda88333313061306cfc14a,0x52841491856a015578db693ae6422221203120373e285,0x24920924a2494c96526cb21b8c54604684404484e08c020800924920840924961801862024924924920a4086902492508c0dddcdddcda88eae2ebe3ca883233130613062fc435,0x6db4096526db6c965ab5d42d96561a01869061801861062a020a00618009249618409249a28028a2024924924961a418a90249260cc0dddcdddcda88eae2ebe3ca88333313061306cfc40d,0x249259098a4924900824b6692d82d02030c6cc31b324784100104004b070c402426224924c31b00002d028145000000144436144436111111144436144436111111056508eae2ebe3ca88e5e5e6e3e3e288333413061307ee6285,0x24b2c82482cd3482482893186586cbb0020824968228b08a2c04085de0015770898aa00024968925a24968925a2492434d4dcecdaccda88dbdcdddcda883323130613061332bd,0x24908940924b25864a2140154991549927432155aa555eb7ba000924124824924920924b510e2cbe3ca88dddcdddcda883223130513066262bd,0x36d82d90dca1dc771d82cb0ed7145036db2492ebb78b2f8f2a236da43233130512033a7153,0x924862923818890898890880898249890000249890249000ffefa4fbdfa4333312041204ef580a,0xa49169a31c4ccb326c24914d34a38d99554d8d4daccda886a5a44323213052203778474,0xa0a0090090cc30cfae2cbe3ca88221111021305ef046c,0x34034001441051071c0560815836da4e2cbe3ca88221212031305ef5444,0x10148013d3d3d3d3c01495403fef6936da4222212041203c6f8c2,0x51595059104256425440ffed04255425540efbea4ccdcccda88221212041305a8e0fc,0x91a255a0a68082838a83888055aa55a8a200828355835580ffffa4cdccddccda882222120413062ae0fc,0x45240924865a6218a09945549949f449244924969a6628e25555555559f4daccdaecda88fbafa432321306120477e444,0xa8aa0aa99166488a2e8ba128aa1994aaaa8a895555400a2e8b5568a55594dcdce4da88ddddccdaca88222213051306abe0cc,0x54545c54586855a8685555acdf7da45a6a442222120422033f511a,0x92496492490082426292d9a4b4030c6cc91e10400c31b104004b0790988c31b000009249b40a0514024924c91e24924c31b249244b07eae2ebe3ca88d2ecdad4da88333313061306cef444,0xa0a00b00b0cc30cfae2cbe3ca88221111021305ec646c,0xa0a00b00b0cc30cfae2cbe3ca88221111021305ece42c,0x3403400179865e671c054c315336da4e2cbe3ca88221212031305eee40c,0xa4ec294b65a9baed75371d24b6c932392126bb5d24c775da4e2cbe3ca88333312031305eee444,0x525e505e50474743444055555452004755435540ffffa4ccdcccda88222212041305a560fc,0x6db2da8e43228e47106d07106d07107102497109197106d1249919249918dfbe64ccdcccda88333312041305c7d11a,0x8954526d4452ad65284905284a05285282495286e05284a02496d82496e8df7fa4ccd9ccda88333312041305e7511a,0x950550950650950554556664ddf664950555950bba950655555aa9555ba0d3e5d3e3d188ccdcccda882222130613059c33aa,0x54a454a454a4946455a4fa6455e955e8fbde64ff6fa42222120412041f531a,0x1014a013d3d3d3d3d3d49568ffef6936da4222212041203c6f702,0xaaa0aaa0a099a091a86055a055a0a055a0915560fbeda4e2cbe3ca88222212041305f72644,0xa0a00a00a0cc30cfae2cbe3ca88221111021305ef142c,0x149c8527239120e07024130af8af9e125c0e024a63ada4e2cbe3ca88332312031305ef540c,0x9129129249244c0861851963953820249249b5bb5b000953249953249b9c5e6e5644ccdccada88333322041305d3a2c5,0x1b4da2c965b4d22c94596ca24926391ca6d3440306db6db2d26db6db2d26da6db2926e3b5b8ed70501b4d224925b4d224925b6d2249264924b2d9400006da6db69b6ca49b2922492492496da6c924992cdb8f972f8f2a2348d1f48d1f36cd742cca103333130614092a60fd]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cs21_1 : Covered 2 1 (marked 2 s21_1) := byD (by decide) (by decide) s21_1 (by decide +kernel)
def s21_2 : List Nat := [0x2ac30f3ebae641111110212031e22f5,0xc30f3ebae64011111021203de22c5,0xfc0002402407e004954958f6da4ccdccada88121212031305ca72c5,0x24da4e3ae64fa111112031102bc35a1,0x51595059a24646464446465546514659555855ae5f5f9e44ccdcccda88222222041305a3e50b,0x28ca328ca2200a8ab2a82b22028caaa8ca8a01fffbe0dbdcdbda88ccdcccda882221130513053385ab,0x16dd259a5b74965908065b849a892d126a04305b75b6d96dd65b84203ff5557755400dadccada88ccdcccda883332130513051395ab,0x5a5a00520047674367434755435243ff0f0df7da4ccdccada88222112041305c4752b,0x20b4496882d491d01864b2c47188e300004924082412324924b2c92488e3dadccada885e7a5e44333313052204a57634,0x5415454158101549224800155202a05555555648cbe3cbca88fbafa4222213051204b9760c,0x18710d24139b40925e15759135da422222203120373e08d,0x24d0471842de40619b35559135da4222222031203f1e08d,0x28b4e470a2d4b2d72389b4e576c6d54dc6eab0924b91c24931b8dc8e124995db1b54924baaccaccccda88e2cbe3da88333313051305afe40c,0x26a2002828282968002655403ff76936da4222212041203cef80a,0x26a2002828282968002655403ff76936da4222212041203ce7a0a,0x88a94989d2fa2122210211027f510a,0x288a6a88a82a0642a0a9590a6555a237373672a236da4222213051203eee10a,0x1b6d30c36da6186494c20db69a01925348392282072451410009401b41b61b6836c02d02c84da0db10b40b214684904ad0b28c1960801b6d34836da6802492492db69860924924c9238d896d74500000001b41b6216816426d06d884924924924924b6836c42492493a31ae1f78ce338ce364ce354cca10e7e7e5dedde2da883333140913089f3285,0x6db0da41b6c369092d0e001b6d965a6da8594a38e8a286d224925b4d124992480001b6a36d424924925b6a5966dcdccada88dddcd5d4d9883333130513069bb285,0x1462461461861562a625a55e35da4ff7fa4222212031204b9f302,0x28b28b2aefb995efb995b95bb5ea4f76fa4222212031204bf310a,0x1141550511962593efbeb9e00055555428a1545555558a15558a8e3cdcbe3ca88dbdbe3da882122130613057f5302,0xa8aab8fcb8a0a0e0b0e04806896808c06804c9249700249700ebbe64dcdcccda88223312041305ef510a,0x554554144550964510554510598500000555510288500555555a20555aa0ccdcddccda88dbdbe3da88222213061305d5f302,0x2486c82d86e02492cb6599652492486db5202496db24975dfb6fa4ff5fa43333120412049903eb,0x948aa0948540a20612612610616949612000aa1555555000e5edd5dde288db7da42222130612049b9ac2,0x622a0620402a09628080a8155280005568855400dbdbe1da88db7da42222130512049bba0a,0x494712d4a510258512ca25144b1890517912f544b00005d2eba9c924800025324c25239a208db7da433333305120487ea83,0xd75aee7b6d4bc5ad75aee735d6bb1cdb52f16b5d6bb5ddb52e16bdfb3b5daf591b8ebd766f3af591b8ebd646e3af5d9b8ebd646e3af5d5baead644e3af591b8f5d75b6daf591b8ebd646e3d75d6baebd646e3d75aec72ad644e3db5db6b09249249db5db66b6d6e95a249249276d76ba324924927ffb7ba3ddf67ddf66e6787d9749cca10ccf7ccccf5ccda883333140a1308a77702,0xf4fcf4ac2592592db31c2592596eb524249b5d6cbb5d56765e44fb5fa42333220412049ba343,0x37bff33b3e20157e003b15403ff7e935da4222212041203ef4a0a,0x4924a289169c5124934d24d449c4924a384971c70929324a4c929c666a44eaeccaecda88333322031306abe644,0x6dc65a66a71d2ed2ed2db2ed2ed2ed66d2ed6dc24c249925ebeda4df7ea4333312041204a7e702,0xdc5498dc645474a4ed55b9ee555555a4fb5fa4dbafa4222212041204747474,0x51595059504656465440ffed04655465540fffea4ccdcccda88221212041305a862fc,0x1b6a36d46ca4db6db2d37154e4ad38da5134516a48d145a9635ae6db6da68924b714249324924cf124924924925a9234512492d6b9e26894a66908f2f2e2ebe3ca88333323051307d7a644,0x4920d24834910914904514924c44535134a048269209844145209b4414530e34c495160049249249024925248324925b6db6dc1400004826d10514826c924924925209b24925c16e6b16a5a96266908e7e7e5dedde2da88333323061308f322c5,0x410996526596810526596a081818bdbb18bdbb1bbdb30000014d30c30c14130c36c271cfffffffc0eacceaccda88eacceaccda88323113061306477760,0x821b24c48a2c024848a2e408504901925d04901925d04961921d0000012580104012400124024a0fffffffc0cdcddaccda88eacceaccda883331130613062fe560,0x10420514810520d05000000c30c92492492492490c36c51450d050341424924145224924461deacceaccda88cdcddaccda88033313061306fa3215,0x141545135c9e154551541525400155550f22a15555400557cfcacbe3ca88dbdbe3da882222130513055f414b,0x965924926ba5ea0bb417682ed0a4a1b6d92496edaa6c092492496ebadfbd626894a56908e79f64333323051204eb4343,0x65b4db7194d36db6d38c361a72b4e569a6d395a6db4c52492db68924b6d36d380001a72b4e52492d394924b4c5e4e4e3d288ccccddccda88333313051306af708c,0x6db60b2c82c920b2486d962bb280000010420514810520d05000000c30c92492492492490c36c51450d050341424924145224924461deacceaccda88cdcddaccda883333130613065a323d,0x924b228a491c8a59140a4b948a292e5228a4a2491924992292294000292e2492a4b8924a928dbdbe3d288ccdaccda88333313051305afe284,0x6515455154451546519495545955559556515676aaa5565655a2a558a8aa5540155555556a9557fecae2daca88faecfcecfeecda882222130513089b874a,0x2a1a1525a9a11569801a554035fbe935da42222120412039bba42,0x141545535c96154551441527400155550f22a15555400557cfcacbe3ca88dbdbe3da882222130513055a714b,0x6a4aa86a4e6c594aa8f9ca94555aaaafaa94555aaa555bfacaebe3e3ca88fbafa4222213061204b97303,0x655455555545565655b495154951549515415254aaa5465654a2a548a8a85540155555556a9557fccae2daca88faecfcecfeecda88222213051308c3c74a,0xdc74986498dc5cdcdcd8dcffdceed8fe55b975b8fb5fa4d9dcd9da8822221204130538772a,0x6596120e38c2a196584836db0986596120c30c20196584838e30a84a26130db4db0e368d2136d06008da3484db4590a368d2136d47050da20851b4eb12368d2149249258da3484e38daa2368d2149208208da3485041230048d041b6db6d024924920000000924924924924924924932492490924924b6db6dbd9384d9384dd364d533284354dcb54de354ddb54cca103333140914099b9742,0x959aa6a89992951a00004567456745674567012355555555951a4567000055559992555555550000faecfcecfeecda88cccccbca88222213081305c478ab,0x9224a489092210c2220000042db10b6c42db10b6c42db30984c2613088842db00002490c92412491b249240000e3e4e3e5d488cccccbca88333313061305c6f883,0x5915055154511585916c65154651546515445194aa19459194a8194a22285540055555556aa557ffcccccbca88faecfcecfeecda882222130513081a754b,0x1040554155455494448201410504155851415585040048d9ab200556155855555585556aacf5dadcf5dcda88cdcddaccda882212130713060f788d,0x5915055144561645b19464194651984519caa194652a0652888a15500155556aa557ffcccccbca88f2f4f4f5f4da8822221305130718f563,0x2494092502494090500494126e000920928b2492890d36c97127140000c925024928925001b70249824924925224924001b24925b0e0dcdcd5d4d188dcdcdcecda88333313061306b833e2,0x6db6e365b6c30c30d96db2cb2d365b6ebaebd1a51c26368331c4098da0dc72026368311c0018da12c7702cb2d931b40000004c6d024924931b405145a1591824924924928924930c718249248000109249386ba8ecdeecdaecda88dedcdefcdeecda88333313071308cfc342,0x1b2d969b319a9b0d861b25949b6db6db21909b8dc75b319a9ab1d94b65242366a40b65242366a40b65242366a40b65240364242386b42366a42492496366a41b319aa366a42412082366a4244220c488360924924924924000000924925369a409249264924909249265b2c83cbd797ebd78b6a2354dcb54de354ddb54cca10333313081409c7c742,0x50282450282450482050282450182350282450582010060090490084184230491d88288324185a94594034595ea00800849842249249921823492492249249a92a83b6aa2c00000024185a24185a24924930491d24924924185a249249586ba7dedcdcfcdeecda88ececdfecdeecda88333313081308d3b285,0xb2d341965908925148b2cb31861800924928c31440c30c368a2800b0586cb0586cb0586ca0da60b0586ca05a6cb01860211a00401801965908924924924925b6586c000000924926082002482080000000a05a6ca0da60a05a6c924924a0da60924924a05a6c9249243163037b737bf37bb36a2357d5f57ce357cdb54cca103333130814090e62bd,0x16d2ebb6975d36b76da5d76d0e8a6e6f5d00c29b6b94925aa6daf5200629db3b46d9fa00005a4968924936d2eb000016c008f6c268000005111132515553611111115155536511113211111116077748f4f4f3ebcbf288e5e5eee5e3ea88333413071307f33285,0x2482ca2cc24820920b28b31a6d804900124204968125a08a6d842024908924a2482c924b49250000004968125a2492492492496834e4dcdcdcecda88dcd9d5d4d18833331306130613b2b5,0x2d82d86d82d88986d364a6ca7136ca6932496ca8946ca2492494db249522d7efa4dadae2da88333312041305bbb302,0xaaaaa8aa294a00086786786785784395995994a857000aa6aa2aa5555000edebebecd588cccccbca88222213061305c47aa3,0x9224a489092210c2220000042db10b6c42db10b6c425330984c2613088842db00002490c92412491b249240000e3e4e3e5d488cccccbca88333313061305c67a83,0x6da69b6986da70b21a0804032d30cb4c32c30cb8c32432c964b2592c86832e300001b6cb6db0db6dc249240000e3e4e3e5d488cccccbca88333313061305877a83]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cs21_2 : Covered 2 1 (marked 2 s21_2) := byD (by decide) (by decide) s21_2 (by decide +kernel)
def s21_3 : List Nat := [0x5915055154511585916c65154651546515445194aa19459194a8194a22285540055555556aa557ffcccccbca88faecfcecfeecda882222130513083a7543,0x5915055144561645b19464194651984519caa194652a0652888a15500155556aa557ffcccccbca88f2f4f4f5f4da88222213051307387563,0x1555555550ccc92ca8e4000145045428a08a85141110a2402a144004429228925145108944905944805400000005141150a2822a14504442492492510011358ddb57ddb58ddb54cca10cccccbca882333140913052f7a84,0x882a8a23b8dc124a2494082092132d40015655b30a8d5555400557ccdcdaccda88dbdbe3da882322130513055f1163,0x4906920120024424808900100ea01d4020801500820054922920d0029249403a00012491249249290109248000e4e4e3da88cdcddaccda88333313051306af780a,0xb6db6db6da6bac86a076db19a5a6edb98a18aeb7092496edb800006db6ebaed249240000d9ecd9ecda88df7da4333313061204d3ba0a,0x959aa6a89992951a0000456745674567456701235555999255554567000055555555951a55550000faecfcecfeecda88cccccbca88222213081305cc786a,0xaaaaaa8668aa4800018406101840610184066999a255558400002a595556a485554000ddedddeeecd588cccccbca88222213071305cef842,0xdb6d1edb6976db6d8ec62db6da61b0834d131a6898d0c4869a2a343121a0680cb64965b28b4d15049249d344c000003649224924924924eca2409249200000f6e6f2f5e2da88cdcddaccda88333313071306ef5842,0xaadd55aeab6556aaadf55a0955a0955a095494954e095494914215555555494954e044444955a000002db61249249355bc9248000d2e4d2da88cdcddaccda88344313051306af7842,0xc73cf1cf3db6db1cf3defdb4d9d2716b3d9cf37773d9c934889249cf6724f23cf6709249249274d3324927cf3cdaccddccda88dadae2da88333313061305d7b10a,0x64b6992d284c69b4d384c6ac51b6db51b6946db51b6948db5246d36db69b4d38dc6db6d491c72c91d24924924924925b6942492646d3eccbc9ecd188eae2eae2da8833331306130667e544,0x821b86448a2c0860b4d3a46a504c01933504c01933504c6192f500000131801040130002aa025602492593352492593352492592f5cdcddaccda88eacceaccda883333130613060fe54c,0x820824924844a24448a28b04824048a28869328504120005121844920504120044920505121845120500000004824005121801041004120009048009a420249249249249449205249249449205249249451205efecdeefdeecda88f2daecf2ecda883333130813072fe544,0x549864982532532dc2535b5bee5b66b955bbfb5fa4df7fa42322120412043bb12a,0x1b65a69b6db6db2592ca44b65968964a2900c86129188a296b95d95924945b2db6946492516c92ca31924945b20108b6492516c5b2a9496cb2932db6946492516c92ca30924924b20108b0241036c5b2a94924924b6cb4d324924924b25148924924800000224924936c15d7754d5368d9f54d8b54cca10ddfedcfedddcda88333314091308cc732a,0x77777756373773547777777717177152777777758787785786776878775152207751522077575260775152207753524077515220775852702727725233333333775752601111111177535240383883637758527011111111111111117772522011111111333333321111111188836330e7f7e7f2f5e2da88dadaf4daecda88444413081307cfd302,0x82132db41b2ca40b0d090c2144a36032806d95030ca01b6540c32986d15030000006530c06186194030e08c089c1092492d950324924b6540c92492d1503f2daecf2ecda88eacceaccda88333313071306477744,0x6515455154451546519495144951549516415278aa25465254a22548a0a85540255555556aa557ffd1d4d3d188faecfcecfeecda88222213051308d0754b,0x192db7098e3add7692596896db84b91c6934d44a38ea56584924925b6e12e4736bd7d76b336a239e64333313071203779434,0x65b35b2dd64b7596cd6cb3496cb68a9596ec65b71965c24ba892da659b2189d6db69b2dd64b75b6cb6cb35965c68a94924965bb1966c2492492ea2492628b5cdcbcdcbe288f5ccccf5ccda8833331306130713b58d,0x6db6d96596492596496cb2d57650000010420514810520d05000000c30c92492492492490c36c51450d050341424924145224924461deacceaccda88cdcddaccda88333313061306ca323d,0x4d369b6dc2ca69b6db2ca69b6dd4cb8d32e34cb4d32e34cb6d22e34cb8d32e32894532e32ca6922e349229b6dc24925b6d324925b6e5e3e2e3e5d288ccccddccda88333313061306a77503,0x54f454746482486584602496486db8a02496da6c9b58df7da4fb5fa4233312041204f1e342,0x4524934934525154525154aa49a51c46945952c3654924aa52c2494699247752495555552499242499e76e567e44daf5f5daccda88333322041307f32343,0x1b8dc6d36db0e370b89a280fff57903f57e5405a6a44cccccbca88332222031305f30a53,0x14f3cb092da6546c92ca6d44c92db24baf6ea4ff6fa42333120312049ba14b,0x15dc57714ec54715dc544040115e454915e45791504578140555515e5554577457853b0001555555554755555525554000e4e6e4e4ecda88deccdeddccda88222213071307139cab,0x2a8aa3a9ae5b0492492cb2ca2cd2d38092432592490dbae25016492492db68924bad8cacccada88dcdccbda882333130513059983ea,0x5101445545dcd749ec55455455455054456c5540005555543cca88000555555f30555ff0ccdcddccda88dbdddbe3da882222130613061bc35a,0x6766676059596a4c6a67690055556600ff6fa4e7be64222212041204338cab,0x55505550551055505550515015d09d9020104024924804820804920024924a2d964864b2cc8da7002492402492400000002490402492492492400db61b09288000005555555555545555c3325555f3fcecdadff4daecda88dededfdedeecda882332130813089833ea,0xa28a286289200106225226205224206696685555220009a65559a0555000d4ead4d2da88cccccbca882222130613059b9a13,0x45208045208045209045208004208049208024a09041208086208071a08049208241200025204245204225204249208025204251210005204270a10025204225204228a29025204200000325204224924925204210412009b08345244a000000249249249249249249452480249249824804249249824900e6fae6e2e6eada88cd334ce734ce374cdb54cca1033331308140a9f1153,0x1c0db19b61b6036c36c00d86d86db0dc03381b6334db525cd80db61b01b6e4603d9c6c165b5180f671c11c6ec603d9c6c3780cd80db72301ece12492498c07b392493c9e301ece12492492492492f0cf0cc924924cf3cf3e249249338f38f347e0f65d0f47dcf65c8e10dadcf4ddccda88333314091307d7b302,0x6db6dc2cb6624db6db2c96522cb65a2c96526a351c8596908e18908596908e18908596908616908596908596906db6db8596902cb65b8596902c965a8596906db6da2492498e269024924924924a249249b2b8d8e7dde7f2dde2da88cceecceaccda88333313081307c7d702,0x49209241449451071a09241288c4a033171d8124845114921268ebac289249252490924cd24cae2cbca88dcdccbda88333313051305d0a1eb,0x4a84934904984924a84954a84c25414c14c04815045413004815554815412494819e7782aaa249249aa8249f3c249f387a7e5a44ccdfdcf4ddccda88333322041308f30353,0x3a52ae16c2941b4b5da422222102120383ea53,0xa0a9a2502a282a2828552a0055a25500dbafa4db7da42222120412048bea43,0xfaf9fbf8bebfbebcbe55bf0055fb5500dbafa4db7da4222212041204abe843,0x24904925b313662259923b086a90d520a0510886aa6e520a04944a21144a71c8e310924924921aa4354924a11ee2cae2da88cacaeae3ca883333130513060a7675,0x2400283033eb5da4221111021203886e6b,0x49144925b65b518db1549e36c49344925b69b518555555576ccacbccda88dbafa43232130512042bd634,0x48a2cb69b2cc4e29fa7edba7e49a4ca6db4dc4e45567e5567ecadae3ca88db6fa432321305120462f474,0x2251251449c4a448ada42f68944a25a4ada90933624cdb5e68dadaccda88333312031305d503e3,0x5464644854989c1055aab8002492482496a0db7da4ffefa4222312041204f160cd,0x4488484c44885a5ffafffda4222211021204f0654b,0x4488484c44885a5ffafffda42222110212049c654b,0x2400283033eb5da42211110212038b1e2b,0x2800243033eb5da4221111021203530e6b,0x30c80c26130c8cc24130e84d2cb8443211088462a190c84432239284420c24199c2cc249d0e65e6c324926118a24926118c24926a155e2eacae2da88daeacadcda883333130613068b7645,0x4488484c44885a5ffafffda42222110212049ce543,0x595b9d5bdbdba6db595ba65b55db55dbd75fa4db6fa4222212041204a3b58c,0xee6019b80666019980d7a935da4222212031203330eab,0xf67fbffbfbeffbfefa7b557bfefa7b557fb557fbe2cae2da88db6fa4222213051204ab7303,0x55f65dfb2da2da25a2e225a2da6db4a35dfe55ffdf7da4df7fa4233212041204c1f362,0x55665d59f75d7bd5e695f7f7a6f795a69dfbf7aefbd5e69555f755f7db6fa4e6e6dacde4da88222212041307c3a74c,0x1c518b265779ae57bb955559b6ea4dbafa4222212031204bba644,0x48a04921b2c44e09f154db27c49a44925b4dc4e4555555567ccadae3ca88dbafa43232130512047af444,0xb4593196998cc65a32e77bb892cc24a309532484db6fa4332332031204ab7644,0x175fdb9a31b2d23177eeb9a30925231999979136da4232322041203ab307c,0x5a095a5a055afa566a44222211022203cb82e5,0x3dd75edd35d35e39d36d76659bac965baf6dbe935da4233312041203c3a363,0xaa9bf9beebaeeae4d12534e44d348931b24c6f5e68ccccccda88223312031305c2f313,0x9999a492493b92e66edba935da4222212031203c3d313,0xaafe45a462a9fe45a262fafffda4232311021204f3074a,0x1565dcd5de6215eee015555ef6ea4ffdfa42222120312048322fd,0x9b711d662bbb01966edba935da42222120312038b02fd,0x2d6c06ac017c3943eb5da4332211021203133e6a,0x38003c3033eb5da42211110212038c6e6a,0x3c00383033eb5da4221111021203531e2b,0x75e65e9a6de69a6ee666e56e557944df7fa4222222031204a3e313,0x2c6806ed01783d43eb5da4332211021203856e2b,0x9999a4de493b92e66edba935da4222212031203c3a32b,0x268a2634d14114d369a31a1333ddc0231a6d3463549532484dbccc9da883323320313058be2c5,0xb98efbb98efb556944fa2222220311028b91ab,0x1c70c69c7238e38e26e38e38e26dc70925c71a55da5136da4333322041203a77113,0xeee03cf3c56e03b540d7a935da4222212031203c55e23,0x3bb8056e03b540d7a935da4022212031203de1a13,0x69268c38c71671f8d76935ea422211203120315e5e1,0x2e63beee63bef5ea4fa2222120311028873ab,0x84848459455afa55694422221102220337e113,0x8e268a0d371b4c92e3004709200d7a935da4333312031203877a13,0x6c22120c85030e38c38c58e71636c929224c935da4daccccda88322312031305337543]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cs21_3 : Covered 2 1 (marked 2 s21_3) := byD (by decide) (by decide) s21_3 (by decide +kernel)
def s21_4 : List Nat := [0x2bf67a7bbefeabeebfeba7bbed55bef6b33336a236da422221305120387a1ab,0x55a996ed656a9559846d2222222032102a3731a,0x9a666e9a666e5569445e22222220321028f83aa,0xbbb02c51457b02e540d7a935da4222212031203cc5e62,0x2eec057b02e540d7a935da4022212031203de3a42,0xb28a2aed457b02e540d7a935da42222120312039f3a42,0x9a666e9a666e5569445e22222220321025383ab,0x6f36ecbac77777f8dba935ea4222112031203ab07e1,0x6d145225989cdbef36f377bdddb68929124c8f6ea4daccccda8832231203130583e74a,0x38c39269259c59f8d76935ea42221120312037465e1,0x659649669a6b4e325b44b6896d22eb6db64966baeb6eb24924b68924a523ccdcccda88fbefa43333130512042be625,0x91c76473d85c6e473d95c7e46fd414142444444111112454546818182453545443435443475111111443475585857443375111111473437111111555555111111584548eaccdaecda88dcccddccda88344413061306f111ab,0x45252545252569b73671e6f52497369fe6f52499e72499e7f76fa4f76fa4333312041204e6e113,0x92486296ea7296d99b91b99b91b99b99b24999bb6c99b91b249b6d249b64fbdda4ccdcccda88333312041305c6f113,0x5511051198554449904055444880405540055688dcdaccda88ffffa42222130512043ba12b,0x45350c729b2820045968b2e166841049251452ab28000859a8b2c924d516ccd9ccda88df7fa433331305120488e0fd,0x29245a68c711042665997662649249a69471800028a25144924a89ad4daccda88ffffa43233130512047302bd,0xa99fcc29148b4d4a99fc029124a4a3566644efbe642323220312048b70cd,0x7bded3954554506965855155550a115155554005568acacbe3ca88dcdcdcda88122213051305f0a1ab,0x5505055258f7b4e5555428454554005568acacbe3ca88ffffa42122130512043ee113,0x33b2e33be3b53cf30c30c5d73236db79e7b530c24930c555f76fa4df9ee433331204120488f635,0x2596806186db70905a01860985a1507992cb6430d96db04b2d98e304b2e16db6db7012cb64b2c061804b2c421509450924900001b6db24926410424925b0ecccccddccda88f4f4f4ddf4da88333313061307847d5a,0x5498549c54a464a455a4aaa455aa55badbdda4ff6fa42222120412041ee313,0x2cb24b28d34a71b25b44b6896d155a6db64b2dd76375d24924b68924a523dcdaccda88fbefa4333313051204637465,0x55444546665591266902559122210255400556a2ccdcccda88ffffa4222213051204c1f32a,0x55444546666699a6698a6699a2218a55400556a2ccdcccda88ffffa4222213051204c2f31a,0x1566561491491592a915a55a39e64ff7fa4222212031204c3d31a,0x9955556444546666a96a59922599826a96aaa92222182aa55955400556a2ccdcccda88dcdcdddcda88222213051306c0f72a,0x5544455664f7b9a555542214455400556a0ccdcccda88ffffa4212213051204e3531a,0xf7b9a5544466664555542214455400556a0ccdcccda88ffffa41222130512049d83aa,0x10148013d3d2d3d3c01495403fef6936da4222212041203c67ac2,0x2cb6dd2cb2cd6dd65a6ec66a6dc4e42496dd2496dc6dd2496ec66a2494e4fbefa4e2cbe3ca8833331204130517347c,0x6db6ed6db6ed6ed65a76e66a6dc5662496ed2496dc6ed24976e66a249566fbeda4e2cbe3ca88333312041305f73444,0x54745c785454d4946492486db8902c96da249758d77da4ff7fa42233120412047e6342,0x67998c6140a0280281553c38b8f2f2a236da41122130512033e6742,0x52851462056a01556cdb693ae64222212031203d170cd,0x6534994d26d34dc8e455b91b4da6516594597146de9a46516594598dc6e471c95d9238e22492492499248f6db4eaccdaecda88d3d3d4d188333313061305d3874a,0x97e54a51108822082155c338b2f8f2a236da4112213051203e2674a,0x6615459110511989a96a56448566409a96aaa44888240aa9665540055688dcdaccda88dcdcdddcda882222130513063b852b,0x522689451492d9549a68a8915128a4454472ba491924945453695a75924924932490924cd36e2cbe3ca88dadae2da88333313051305ca714b,0x3cc30f3ebae64111111021203c222fd,0x3ec30f3ebae64111111021203e222f5,0x94516d38c9451b559765a645229350c45a49350c55cb892496db6c9249b5d7767ae24924924945a48924955cbb333377336a2162569a256908333313062305ab760c,0x45350c729b2a2cb459703352494514aaca8b2c924c0cdccd9ccda886a5a44333313052203a8f634,0x46125964966a9524a54a2954a4952b714a9424b6c92dd6a5a44ccd9ccda88333322031305e2e313,0xb2d965b55ca5b29dae38ac6db4ed7145212496db6ebb78b2f8f2a239e64333313051203d4a1e3,0x25968905a25968905a26169b0dc65b6c10c364b2c18e30534c20846db6c00002596841044828c000064b2d92cb2492592cb24924271cdcccddccda88dddcdddcda883333130613068560fd,0x541545415858040552489204000155202a000154555545578ccbe3cbca88dcdbdcda882222130513059d60cd,0x14624614914915929915a95ab6da4ff7fa42222120312043af113,0x5511051198f7bdc55554881505540055688dcdaccda88ffffa42122130512043bd113,0x1461cc15de6215eee015555ef6ea4ffdfa42222120312049f22c5,0x928924120804940920925124a25a4cc6a302020804120a25104220944108825346248b41c1492092492090410092492412492da8d46e000020844108825124920944924924904a2494da8d925296266908d9f68d2737d2337cd741cca1033332305140a8b72c5,0x8a8a9292969b4b6da4212221021203eae303,0x1462861491892693b919b95bb5e64ff7fa42222120312045ee303,0x444554555150665958fbefbee9e0005545555542a1154555555555888555a8adaccdcecda88dcdcdcecda88212213061306eae10b,0x5545541505449584445554446650440005554442a1044555555888555a8adaccdcecda88dbdbe3da88222213061305bba10b,0x2aeeeee9e3ae29e3ee134db24b8f6ea4ff7fa4222312031204d7a10b,0x9a2a09a2a0a81a68a126aa218556a2556a2a8d558a12655618d4d4d4d988e2cbe3ca88222213051305bf3444,0x13933313133f3aebd936da41111120412030fd58c,0x75daebb5d75988076b8ed69d2d3a1875daebadd2d0000b6b96d249248000e3dbe3da88df7da4333313051204d39ac2,0x330cc33ccc3c0f23488033ccc34800fcbf555400e3dbe3da88df7da4222213051204f31ac2,0x1cb3ca0c82ecaf4d801cb2f4c003fdbde400353932fb36a235da42222130612039f1ac2,0x6c361b81c6c36920100db8db6c30db8c32c30db8db81c0db8c0000ff3f3e555000d4e4cdecda88db7da4333213061204877ac2,0x9241368b490492093412d8b4904da24741b48249049609241b48369049a0b641b60a69069a09249249a6d15d60924bae8aed0492492496c8249249209249b482492a44292e93092c92882375e0b53d5775c5b54cca1033333305140973740d,0x74b28a69d2cb45946baea69128bb1c4658e9651f7cdae4d269949245a44a4ca49aad22526ab54c494355312b7e48a2924892492494aaa9268924a52c924849264f3c9be48944925329244a24929948924a44a2492a988924bcab2e236224a2da208e9ba9d5b5bea776d6376ccb54cca1033333305140c8be645,0x11110cd11110d05084c44508511108d10910891110d11091051110d1104d105084c44508491108d10890851108d1084c915194d55519485084c44488449104c8844c445084c4444851519cd55d19c5d1a0dde05a1c18014001c010d110d110d110d104d108d090d090d110c910d048d110c4c8d050c9108550d084d108c890d048d110c4c8d050c9108550d114d118d190d044d108c488d048c91084c8d044c9088490d054d118c588d05cd11886191e00d941a011110cd110ccc44444444444511108d108cc911090d110c9091110d11091044444444444511088d108c8891108d10890955555155511444444444444489084c8848844444444444455555d155d15d5d5e11de15e00000000000008d050c9108548d050c9108548d048c91084c8d044c9088484444444444448d048c91084c8d044c9088484444444444448d050c9108548d044c9088484444444444444444444444448d044c908848444444444444d14a1155cca795e4f94ecf17dab93e4f87d9723843aeeb77ed333bdf74ccefa6d2738cd746cca104444140c140f8be0cd,0x38e5b6d9e7a7df73b56f6b4ed5bba5249276adb6daff411111363621111138384dcdadcda88fb6fa4333413051204ce714a,0xaebb5d76badd79e53554531525375852756aeba4927fff7bef53758537581111164869e2dae2da88df7da4343413051204f33445,0x53453424120b06024921b2a057d57cd6d644fb5fa4233222031204d1f14a,0x9142516d391429a28a2a269c91c2496e391c24928a24969cdf7ea4566a5e44333312042204ab9634,0x6db75d6db6186ec65a6ee4006db2496ee00024975d249000ff5fa4db7da4333312041204f33a42,0x5354a35b74622184424462644244628422022424424224246280000923491db7249000db6fa4cbcccbca8834431204130587eac2,0xa228a220292928282955280055a25500dbafa4fb5fa4222212041204d7a843,0x48a29271229245949389149352266249265270924a49c2492924d24e12494d489988924949ce2e2e2da88e2cbe3ca88333313051305a3347c,0xac989898ac4d448a4ca493294ae5555abaf4d42494ca249294f7de64ccdadcda88232312041305bf3054,0x6dca4b2c965b6db6dcae3b592d386a65b89b95b7292492492db71b72b8ed2492e1a8924a6e5e2e2e2da88ccdadcda8833331305130557307c,0xffa75975d600d76de7d66d44555759d66000df675d555000e3ede3e3ea88d77da422221306120483ea8b,0xb2cb34d7575e72d9b0b66c35bd9b6db75d75f7ef24924b66c522d7ab33ab336a239e643333130612030b7665,0x6db60b2c82cb62bae851280b6582d960b6d82d960b7586db6c92492d961d75d52280924924925b6db24925d76deacceaccda88dadae2da88333313061305537343,0x6d24d368aa9b28b2d92696d24929a6d9a6da6d349368b29345149a8e1adebaf6d3493692489249249249913516db6d9a69264924969a49924925a28a51d956f4f4caeccada88e5d1e5d1e3883333130713068b323d,0x1699aad69999daad59a3615659a99a99bd5655b91215559a9999aad565698000929a28a6c929a24924a29b2492524e3edccedccda88ceccceddccda8822231306130713accd,0x111995999115999cc814696614696616696200016622214622a2bbfffffffc0eacceaccda88eacceaccda88222113061306437761,0x1119999a6999126ddddfa14a16a96a14a96a16a97a00022616a22214a33b2bf55555596a55596a55597aeacceaccda88f2daecf2ecda8822221306130743774c,0x6515065154651584519c5915055154511585916caa19459194a8194a22285540055555556aa557ffcccccbca88faecfcecfeecda8822221305130814e5e3,0x4900928924124a24905149470024104808904120a24145009c10124824824924924924949052481425554255546556c3dcdcdcda88eedaeedaecda8833321305130789e07d,0x2cb6c92592492492592cb2cd35d0000010420514810520d05000000c30c92492492492490c36c51450d050341424924145224924461deacceaccda88cdcddaccda88333313061306ea3235]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cs21_4 : Covered 2 1 (marked 2 s21_4) := byD (by decide) (by decide) s21_4 (by decide +kernel)
def s21_5 : List Nat := [0x65b6092c82492092c8659629ae80000010420514810520d05000000c30c92492492492490c36c51450d050341424924145224924461deacceaccda88cdcddaccda883333130613065e3235,0x10420514810520d05000000c30c92492492492490c36c51450d050341424924145224924461deacceaccda88cdcddaccda88033313061306de3215,0x4824120904824220804910d24824d011d14048a45248a6c362db4524925244324925c605ececd4ecda88fbefa43333130612049f3215,0x55552355552655545551545277572867566755427755427755424455424757427967728955552655555555424711111177777877646911111111111155427757427911111168538aececddd4da88e2e2ebe3ca88444413061306ce7445,0x555444551666556556667506556556888506555000555aa2ecccecccda88ffffa4222213061204c3b32a,0x959aa6a89992951a0000456745674567456701235555999255554567000055555555951a55550000faecfcecfeecda88cccccbca88222213081305cc7a62,0xaaaaaa8668aa4800018406101840610184066999a255558400002a595556a485554000ddedddeeecd588cccccbca88222213071305ce7a42,0x6666b766ae6e596ea6665966556e556edf7ea4db6fa422221204120417a78c,0x759afffff7bbfffef7bb7dda348824b28b64b2cb24b28b64b2cb2db68c2db6942020402492492db6942d96522db68c2d965224b28b0000005555555555555555f7baf7bb0000ecf4f7ecf2ecda88cee9cee9ccda88233213081307ec686a,0x48a29b24b88976428c4896e428caca99265b89975966c4996d966c89976266d49249b25b8997644944996e44a4ae298924924925966c24925966c24926266dcdcdd2d4da88f2daecf2ecda883333130613070b774c,0x24b0492097417702e905d20bb429786db24925bb429b024924925b74b778cccccbca88e79f643333130512047ce162,0x92c124825d05dc0bb417682ed0a581b6c92496ed0a6c092492496dd2dde14c9314b52908e79f643333230512047e614a,0x2914d224944c86386d35d25165a45228945964c6e54924912492548a28ad56524924a45228924924c6e5f5ccccf5ccda885e6a5e44333313072204a87674,0x545c545c2c82482d82a02492c86d95202496d92596e8df7da4fb5fa42333120412049de14a,0x591545515451154591646515065154651584519caa19459194a8194a22285540055555556aa557ffcccccbca88faecfcecfeecda88222213051308d0f543,0xf75da659a66cc2ca6cc6cc68c6cc6db6cc6d468cff55ae5daedf7ea4d9dcd9da88233212041305c3952b,0x55a659a666667e666666fb6659ae55aedf7ea4df7fa4222212041204c1732b,0x96592cb2db64b2c96592cb01804b2c698165a65b8596892d06180030496a8af0a182492596896592490186000c9248a2c028a4968924b2dc2492496892480182493869f736b336a2356d6376d6376ccb54cca1033331305140913347d,0x259649249ae97ae2cd259a4bb6a9ef6db64925bb6a9b624924925baeb7efe2e2cada88e79f64333313051204eb0363,0x64b4cb71b2d326a00004b2db6d92cd259600009249249259ac9a800012496db849249248000dadae2da88cccccbca88333313051305846eea,0x554510544598554554598450555554a20450555000555a88dddddaccda88ffffa422221306120439712b,0x54dc545c6492496ca50b2496496da9132496db659aebfb6fa4fb5fa42333120412049f214b,0x98a898b464a8ac6855a9ba6855aa55efdbfda4fbafa4222212041204d5710b,0x6515065154651584519c5915055154511585916caa19459194a8194a22285540055555556aa557ffcccccbca88faecfcecfeecda882222130513083465e3,0x554144554550d7496c5105545545dc5445ec5540005555543cca88000555555f30555ff0ccdcddccda88dbdddbe3da88222213061306f0635a,0xab13136357374b5da41222210212039ce15a,0x14f3cb090d86446092c86dc4092da24ba39ea8ff6fa4233312031204d1f342,0x5525459254552949929495694ea694997ba557bae2d1e3d188ff7fa4222213051204b9710b,0x55f65dfb7e7e5e7a25a2da6db4a35dfe55ffdf7da4df7fa4223212041204c2735a,0x55a659fb565666665666abbb2514922496e357575684fffda4222322041204c2774a,0x4488595e55aa595efafffda42222110212049f074a,0x2800243033eb5da42211110212038f0e6a,0x54587464dc746cd4d894dcdc98dc9498b4ecdcb8ecd4d89555dc55dcdb7da4e6e6dacde4da8822221204130739f544,0x3acb936f35ddddf8dba935ea4222112031203a327e1,0xbbb02ee4057b02e540d7a935da4222212031203ce0e6a,0xbbb02e55457b02e540d7a935da4222212031203ce8e62,0x1a7148a34e29254d37144dc69c7228e38e49492dc24b736ea4daccccda88333312031305ab17c4,0x4904b2c1242454101de98e6300155220a8555de55663ccdadcda885e7a5e4432221305220417b474,0x24da4fbae64fa111112031102bc358c,0x24da4fbae64fa111112031102bcb584,0x520004f13c4b04362090212090324921b138b2f8f2a236da4223313051203c67742,0x4925114925102d3202a222a200923090921000db0822493092491045e7a5e44ccdadcda88323322041305ca7343,0x1a01a0008c0023038e0125068324b136da4e2cbe3ca88221312031305ee6445,0x1c49441c49ce9d9892486cb29b6ca2cb26c75b24100b0d22c349b2c95046c92492c109b2c924925d0c4ead4daecda88cbe3cbca88233313061305d423e3,0x664646664644614162776766784856d1e6f479bd1e6f479bdefdf479bd1e6f5b72f6eefd9e4665656663633111111775757885855eaecdcecda88d3d3d4d188433413061305c67543,0x648aa0648648ffcbbc0920014420510834c30510934c4192649196192bef2e3aa1555555ffa555fffd4dce4ecda88e3dde3e3ca882322130613069f1742,0x2491c5049238a03097121248e360c25c68596baa8b2d7651235241246a481c2d184291a920b0b4610a56ada2ccd6b8792471b1248e340924924c9238a024924936db2c835da67812492492492492492492646a482c2d18422492493335ae1f37e1f37cdf64cdf54cca10f2f2e2ebe3ca88333314091307bbb444,0x75d6ebb5d75baeb79ecf2d1dae3a5a76b4f675d2d2fdc74b4ebb5d2d3a5a9a6d328ddae124936933694924bfdbe2dbe3da88e3e5e3e3ca88333313051306f31742,0x65b2032cb0196480cb6406596022dc00b2590592c82d966365b60da69d62b286592032cb0196cb2cb240aed74451400b2592592c824924badd60924936bb68f2dcf5f2dcca88dcdaddccda88333313071306d0b1ea,0xd34da69b4d269e764665642636416263867d0e5a1c92497abb64646222221111186868e2dae2da88df7da4343413051204f31543,0x44443541413244443465653668486685c8e172b85c8f1733f6ebe172b8a28a172baacafa97c444444111111444435555555888858eaeceaecda88dadcdad988433413061305877543,0xb5d76d75bb5d76d75bbdd7d54d55154cd5144c54958d155a0a19d5554cd54d4d444444599191a22219ad6ec24926d6ec249277976ececdcecda88dcdadcda88344313061305f33215,0xd86d86c300361b61b0c30d86d87030036c301b61c0cb2d06596838c301c61d0d86186c36c924924924912082090490924921b61c24924865968924921c61df2ececf2ecda88daecdadcda88333313071306d7b054,0x2b2a22aaa8acaacaf65128a04144a2894522c82514ccaa99665a8865aa28ad5500155556a9557ffe2e2cada88f2f4f4f5f4da88232213051307c39762,0x4496892104496892524496892930494912dc59d54a55955a51956a59d5bfaaf95e59f95ea8f95ea2f2af555002555556555aaa555fffe2e2eadaca88faecfcecfeecda88322213061308a707e2,0xb6688b66a9b66ba866fa48b4904122924934884935122d22d4ffed9abad9f32d9fcf2e55400556a9557fe557fee2e2cada88faecfcecfeecda88232213051308a317e2,0x945a2484092522414892932516894dc95d94e95d95d96e15997eaaf95d95da8f95da2f2ae555002555555aaa555ffee2e2eadaca88f2f4f4f5f4da88322213061307c78762,0x34d6ddb6bb4d143169aeb3450c5ba000934b46db5e005001b6d706d70036b8724924da6bac0000049a5a006006c30c0924926db5e249249b6d709249236b87dcdcf4ddccda88ead4daecda88333313071306d7b444,0x12c004b24920804b24820004b24a21809424920920020928924a20928929020928a2dc4564564174560174568178ab541001555545555a81555fcfe9e9e9e2da88ececdfecdeecda88332213061308139d53,0x821b24c48a2c024848a2e408504901925d04901925d04961921d0000012580104012400124024a0fffffffc0cdcddaccda88eacceaccda883331130613060fe561,0x65b6cb6d96db21b05b70d6c12116dc64b440629352b660000cb6db6d32db16881490924b6db24920000924da2dcacbe3ca88dcdcdcecda88333313051306d511e3,0x41120204989045068126241951495c75248284a2084920a128831b6e376ca9540931128831024c49249449a32b113ad145064924949249924925a699965963dcdef4deecda88e3d5e3d3d188333313071306a467e2,0x45264948108145a24a4414a18aa8ab25168b2c945a4d32516834c145b92328a44a2c000128b24924a2c41204d424924924924a2922492000c924c124daccdaca88dedcdefcdeecda88333313051308ec6362,0x2c161b2c36182c161b2c161b2c461e2e275c6c36c08416726416427047058416728c36f48416726dc61e841672841672925927a828bb71c7052492492492499659662492496db6dbdedcdefcdeecda88e3cde3e3ca88333313081306d39742,0x4820914941048627040920228024808a00d30228045098a01a626ba02820249331c4924cc30dbdcd9ca88dcdaccda88333313051305ee614a,0x45249b2d34010820d34d824a2930d30218a2b245282db4026db00b6d009b6c02db4026db0036d00db50028a2916da00000005b6802492496da0041048248c02492492492492492cb4d02492480000c9249345960ecdeecdaecda88dedcdefcdeecda88333313071308ee6342,0x77777477117142774744379979478856534774472477447247747774774472477497747667662111111177447249669664885583511111111111111776767311111119969695f5dadcf5dcda88dadae2da884444130713058fe14a,0xd86006c36c361801b0db0d86186c36c4a1001b6d80db0e06596832cb41965a0e30e879e61b61861b0db249249249249249224124db0c306d870924921b61c249248659689249225826f4ececf2ecda88eedaeedaecda88333313071307d3b215,0x45050889918cce16114994526514de444444344646444868524925499476f7737376b336a239e6443431306120367e425,0x52525e505e00de004447434447f7000052555452555600004747554355005700ffffa4ecdfdeecded9ca8822221204130885663d]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cs21_5 : Covered 2 1 (marked 2 s21_5) := byD (by decide) (by decide) s21_5 (by decide +kernel)
def s21_6 : List Nat := [0x69a21869b41869a21865221469b41869a21864221069b41864a21369a0186222166e582045248b45b6884400886c92da49b6d044928a90932241b68048929246488db4936ab6dba864a21364a21364a21345b68865221464a21302480364221025244964a21382db0082b41f4912926da2180000002492496da2182492492492496da218249249920124249249b6c028fcfbfdcdf5d4fb90ceb87ceb3be1f3ace787cdb54cca1033331308140cd111eb,0x2db6d96da2d100b4da69569b4c285201855b6db2c34926156fb7cffd3f9e56bf6f7eb4db1d769b63acd32c75da6d8eb34cb1d76db6bacd32c75da2d8eb14cb1d7afd3aacd32c759a658eb361324469963ac0000029a658eb249249669963ac7c06da0caeb34b4da61800000009249249249249249249369b63ac924924fe3f1862492493f8ff5f776dc783ddb76d4f23d0e20cd334ce734ce374cdb54cca1033331409140ac67153,0x1dd1001417803283fc3fd7e935da4221112041203333ea8,0x179400111dc02b03fc3fd7e935da42211120412038ceea8,0x1417941dd11df2b3fc3fd7e936ea4221112041203acf5a0,0x111dd1179417ab2bfc3fd7e936ea422111204120337b5a0,0x3441550c215c15c35da4ff5fa4012212031204f8c15a,0x32815530815315335da4ff5fa4012212031204f9c14a,0x3d41554c215cd5cf6ea4ff5fa4012212031204fa2343,0x3aa15573895315336ea4ff5fa4012212031204fa0353,0x248ae8358b2024965835cba824924875c5a02496db249aeddbdda4ff5fa433331204120498a1eb,0x4c855f5fa55ffa5a7a442222110222039b8353,0x54a8a898545464a455aaaaa45555aabadbeda4ffde642222120412045af303,0x411151f000929b70928801b71573154c3310159595603ed7e915353152769082322120423051bb465,0xe06828186182838530e128b825a99135da43233220312033bc15a,0x5410544454dc1074dc001454d4545454d45414e44511755555dd3155ce3355555514555555d45528fb5fa4e1796d1758d5772c5b54cca1022221204140a7bc445,0x5f844c5f855f7d25a7a44222221022203cbc343,0x11115fc053c510f15315ccc41555581d9e911535315276908222222032305cbc645,0x3440a4627224d550c215c15c35da4ff5fa41322120312043a31ea,0x3440a4626e28d550c215c15c35da4ff5fa41322120312043ab1e2,0x34414d1ce1550c215c15c35da4ff5fa412221203120439d1e2,0x11053c014f1413c57054cc04555548d769153531527690822221203230578f425,0x4414f0053c504f15c15330115555235759115353152769082222220323057a740d,0x177510881415e1019a0125a24b4928f6b6f336a235da4221313051203133e8d,0x14a24514915aa4555a39e645a6a442222120322037bd302,0x3441550c215c15c35da4ff5fa4012212031204dcc15a,0x10fa1b3ad0c8a0d65424d41ac0440400105e80d41ac0000000d658249214e00000009a3428888d5691a1a20214551904344443063203e66a83,0x1dd1001417803283fc3fd7e935da4221112041203133ea9,0x88a90589d2fa2122210211027f408d,0x4c844c5f855cfa5a7a4422221102220398735a,0x53cb0905870125b6a0555f36da45a7a4423321203220399f342,0x2cb049219641a68aac0c96092436c864b09b81b6d92492490ebae25012492492dd68924db58ccdcc9da88dadbe4da883333130513057f4342,0x24361c0a696125b510555ff6da45a7a443232120322035bc14b,0x3aa14d3ca15573895315336ea4ff5fa4122212031204c143eb,0x5b520018a1c62f015e4065a684596944322222032203c7cac2,0x91b6d0000b0a0a0f6a000b955009aaa5e84665644322222042203cfca42,0x34414d1c61550c215c15c35da4ff5fa412221203120439c1ea,0x32814734b15530815315335da4ff5fa412221203120478c1ea,0x3280a4e4313715530815315335da4ff5fa41322120312047a11ea,0x3280a4dc293715530815315335da4ff5fa41322120312047a91e2,0x32814714715530815315335da4ff5fa412221203120478d1e2,0x40453c014f1443c54c570310555560d769153531527690822221203230539f425,0x179410111de22b00b2cb2d453fd7e935da42213120412038cee85,0x155184929a40550826a69139e682122220312036740bd,0x4920024900124800a24004920829100248800ec4004924845224124925244805122545244269085aed0049208249041248212440051224a49042690016d60049200291001248929240024924c920009249336800ebe4eeebf2da88dfdfdfdeddccda883333130713089991ea,0x248c8ad4410d60d55c36965136da413222203120398b1ea,0x110d1562082040425810924c036965136da4323322031203ef414a,0x2582482c82582e054545c7c6c2d82492486d85202482596d82496e8df7da4dbdbccda883233120413057f414a,0x828848325b4e200a25a6900512104806cb28b48265555a00a24a29212185189508869a40124944a48a262895169a51a90acdaae40260244002cb1a40012c6da00075a4800038936830268eb8000e34910004c04880059634800132522100eb4900004e0488a0471d3000000000000530491004c948840264a44200a65b6980e24da0c04c94884001049049130122000492492494c9488400945b6501ca1b43004924924975b4c8003ada64000000000064924924975b4c00016492492492492492eb69900024924924cd2082480924924937db2800054976955954958a55958756355352341053958768a5c463661b53a5395875365545324103333240b240def4342,0x4c844c5c855cfa5a7a4422221102220398f15a,0x53cb0905870125b0a0555f36da45a7a4423321203220399f14a,0x130504c4a1c08a4547115654d144932a69a29151c24b8d55a5119b572a4669083333220323059b9153,0x6d82486d82c8b28545474d4b46482492486db8902c92496db24975bdbeda4dcdbccda883233120413051a7353,0x3d414f34f1554c215cd5cf6ea4ff5fa4122212031204c843eb,0x51b59d4aa7ee850850468a58468851ce18f8851ce1249f28519164b88457575a84333332042204c7c15a,0x1104153f00157755547b954c15730c1455555568b6ff6915353152769082222120423057b8465,0x24361c0a39c125b0a0555f36da45a7a443232120322037a714a,0x32815530815315335da4ff5fa4012212031204ddc14a,0x179400111dc02b03fc3fd7e935da42211120412038c6ea9,0x3c37a03ef3321573003c15403fd7e935da422221204120387ea1a,0x333ff337bc20157c003315403fd7e935da4222212041203f33a0a,0x6dab68d35000ac0758880d30649ac09230002c92499a1000aeafae44ab9d6984333322042204cfd842,0x4d38e58004c34130e04c38e580024b4634005596445a5d6944333322032204c7d8c2,0xa000a0a0c0ccfaf76fa42211110212048f91aa,0xe000f0f0c0ccfaf76fa42211110212048cf1aa,0xffccffccdef0f0a055f0f0a055cc55ccff5fa4f76fa4222212041204f7310a,0x6dc31240049020940025989048069b8d0480555a80ac8580555ca0555ca0dbdaddccda88f76fa433221306120433b1aa,0xf000e0e0c0ccfaf76fa42211110212047391aa,0xdfffc0fccac0556cf05decf0555fc0fccac0555cf0555cf0dddaddccda88f76fa4222213061204f191aa,0x65a90065a9006d3820820618249820820618249900249900ff5fa4f76fa4333312041204a7e11a,0x5246618ac9f4925b27d275e48a49ef93aee6ba4eb924993df2795cd712492493fcf8924ff3edadaccda88dadccada88333313051305afe10a,0xe000f0f0c0ccfaf76fa42211110212048c73aa,0x75b75d75b75d76a76e76c52524976e75d52524976d24976dffafa4fb6fa4333312041204f73302,0x28e28e2abef695bef695e95eb5ea8f76fa4222212031204bf3302,0x9246618a4bf492592fd275e48a49ef93aee6ba4eb924993df279dcd71249249327f8924d9fedbdccada88dadccada88333313051305afe302,0x4d84e04e87b822233344224388792914e07207b824929124997897a796845e6e7e843433220422049d91aa,0x54150a4190a415455aa49a2e454155a42a0a4155556a0556e0dadcdad188dcdccada882222130513059cb1aa,0x2491986292496db2cb2c890912122624484aa09122492644c5ad895404924924c89124936b6373736b6a215a5696266908333313052305cfd10a,0x8088c0ccfaff6fa411111102120478f12a,0x84a94989d2fa2122210211027bd10a,0xa88989cdd25e2122221022102b9f10a,0x44949455b3925b06494d351a3125a82494514932d25a06494d65933915706d64ae013794d8069e4a601b795d806ce496c13594b8069e4a601150cb80514496993794d806db6df7db795d80249249253594b8075e6e7bd150cb80249249273b9ebb02492492729969b524924927b7df7fe24924927bbdfbf8e0b79d5332d6782d5362cca10dccedafed9ecda883333140a1308ef5302,0x65169b6c06db01945a6dbd5b6c06db4db19e6de79b0db6d861319e24925b6c36dc0892496d88db70424925b19e24925b0db24925319eecececc9da88eacccaecda88333313061306af7444,0x90482412406c96480490482492482592586c964889985815445154154455545554515415749d6400000024924801b0d80492082492492492480db0d80925102492490000002492492c92492c92497436c02492497436d85d7715e9745d57456938defcdedbdbecda883233230813085e614b,0x6482482c86588d0545474d4b46482492486db8902492cb6db24975ddbfdacdbdbccda883233120413055e6343,0x125a6d94b9239152eb9229192bb925244949b9e64ff5fa4333312031204d3a14b,0x155559555595554d5560d555595548d555655560d0d5196148961c954948949ca161ca1494896148949c95620994948949c9549489ddde149ca04444949489dde558e0d95548d5d48c44448444455548c44445ddde844445e5d14988e48b88a6902317c5f38ccb17cdb54cca10444433051409d3a343,0x2486ca2c824965874cb202482d82d82486582d87102486da2d824924875c5202492492492496db249aeddbfda4dedadadeecda88333312041307ea614b,0x69b62292092492469b42391824c709365a666845e9e5e84323322032204ea6343,0x28140c0a0705814bb030181caf012534511145869b98457575684333422032204d023eb]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cs21_6 : Covered 2 1 (marked 2 s21_6) := byD (by decide) (by decide) s21_6 (by decide +kernel)
def s21_7 : List Nat := [0x1c89b7271670e18cb839578559684665a4432322203220367d434,0x8c489c589d25e22222210221027bd40c,0x1b6dc6db6db4dbaf471c6d168b89a37568dd1a2db68b4492d1b6c69b64924b68936d24db09a32884f4dfdcf4ddccda88333332031308d38353,0x41241064d6591104b54a3d554307a5644e7be68232222031204d103eb,0x547f70115dfdc0064984b29926324c0490d1515dfdc0c577f303012412ca2594c9309248490ccccccda88e3d2cde4da88232313051306c8f625,0x54404557ff000a3138d428a42181a6e2aa062abf98182180a29145224922aa33333336a21535315276908232313052305ca760d,0x2cc2936ca2ca2d330b49b4cc2d26d3ff6bfefa7b556fb556fbdacccada886e565e443322130522048395ab,0x4144094524944c945261d4121204848121204a411212048481212048481052048481290424925291424925bb45edebccd2da88ccccccda88333313061305e6e503,0x25014a24946520837020904120824144a20904120828104804a04120a210924a8942492db0d535315276908ccccccda88333323051305a7e503,0xa6efbbeeebbba6efbb24a6892e35696445a6e6e44222322032204caf10b,0xb4db6d72d513b544ed24bb5d6ed24bac93346965485e965e84333322032204caf303,0x1c8656a64a56dc2653342566644323331022203c27353,0x3aa15573895315336ea4ff5fa4012212031204de0353,0x3aa14d3ce15573895315336ea4ff5fa4122212031204c153e3,0x111dd1179417ab2bfc3fd7e936ea422111204120317b5a1,0x2482c82482586c85182582482486582c86a82482c82492486d85102582482496d82496e8df7da4dbdddbccda88333312041306f0e15a,0x32cb6915530815315335da4ff5fa4112212031204f1e14a,0xaa88aa88a9a98040491491800600492820492820f76fa4ff5fa4223312041204f3214b,0x34d3649550c215c15c35da4ff5fa411221203120433e15a,0x1545d010ff3fc08154513dcff1f0d315555430fffcc0c092496c02492db64924a900cacae3ca88edebccd2da8822231305130673e445,0x4c8a976357374b6ea421222102120373e14a,0x54747c6854dcd45c2496486db8902496da249758db7da4ff6fa422331204120473e342,0x2801041510c215cd5cf6ea4f76fa41122120312048be343,0xa6088c4040d58044dd55ccf76fa4ef7da411221204120453e14b,0x44c84c4c54e85f5ffaff7fa422221102120453714b,0xbe2bceb27855afb67afb556bceba78556fb556fbdaccccda88d76fa42222130512049d11ab,0xf000e0e0c0ccfaf76fa42211110212045391ab,0x192191269a289148a8230ca220288836ea4ff5fa4223312031204837353,0x64b0492196c325885a05b2492496cb6c929d2db2496cb2492ed7644932d964b35bac924d76bdacae2da88dcdbccda883333130513059f0353,0xa088e0ccfaff5fa411111102120470e1ea,0x88a0f0ccfaffdda411111102120431e43d,0x1e2f0e3eed98156f803ed54035ebe935da42222120412039f1a13,0x545464a4555466ec5554aaa4555555badbeda45e5e6e44222212042204f023ab,0x2471c88001c6dc6dc6c925c8c0024709240035ebe935da4333312041203c6f813,0x1231c48c312f4c26ca4e4559684555a842223220322035ee10b,0x6db51b6d469a4db6d460041b6d46db71925269a4d925a76d59965969a4d801866965a69364969925964949db5e60041925976d5980286da3586886da35968b2da35d68f6da72b68d61a2036842da35969b65a2cb68c25a2dd68fadab01683a5a2cb68c35a3e96ab21a2058876db7036c469a6cb6cc60062b6ec6db51925a09a0d925276d78924929a2d801024926a6ab64948924924929db56a00a0924916d1a8020249249249249249249249249249ada34924924925868824926b68d24926968ba5a2c9249b5a3d868824926968b24925d68f2492508d056d4c5b14c56a08eece6ceece0cec6daceb1e89e6cd6ae42cb1e0cdeeca7dacd64caaca9d07c26ca4c628203333230615188b760d,0xc80cc0f83e80c00c80c034d20034034d00d34400d00d44000d00036800d00d340924900340010000340924901b4892492492401032492401035a96a5899256908daf2dddccada88233323061307d7a303,0x2471c88001c6dc6d46c925c8c0024709240035ebe935da4333312041203c67a13,0xe8e8eecc5554f0a055c055c0ef7da4ff5fa4112212041204337153,0x9900a0a09900a0a0faff5fa422221102120488e1eb,0x4021128824129148544000228da88d8a37146c201c51b52291288482291480402410201a88d511b146c9248604d2e3e3d288e3d2cde4da88333313051306c57625,0x240548909180d81228241048a05041208492448a00002493048c9248000daccd2da88db7da43333130512048f7a42,0x1437943ed13ef2b3ed57effd7e936ea4221212041203ac758c,0x1417941dd11df2b1dd55dffd7e936ea4221212041203acf584,0x44c5104104904084083118904805128d0480aaa888a8a4845558a1aa98a0dddadde1da88f76fa43322130612041397aa,0xa68a1a41056081a5506a66446a66442222220322030af674,0xd8c0c0f3cc8157cc00f954035ebe935da4222212041203ee6a42,0x77339377973977339377973777337366020097793837733277793637733257773407703077977711311177975711311157773400000031131197797631131197597311111100000078964d35e256908cccdcccbca88444423061306d3ba42,0x2001041510c215c15c35da4f76fa4112212031204d0f15a,0x44c4c85c855cfa59794422221102220335e1e2,0x584990435804755335da4ef7da411221203120473714a,0x4cc84c4c5cf85e5cfa5fde5e44222211022204d0735a,0x4925228a4b254919134a1dad492492924aed491923491da5df7da4ff5fa4333312041204d183ea,0xc0ccc0ccfaff6fa4111111021204cb832b,0x15444fff01557df51f9554cff3315455f558b6ea4edebccd2da88222212031306cb8665,0x3aa15777995573895315336ea4ff5fa4122212031204c223eb,0x3d415ddded554c215cd5cf6ea4ff5fa4122212031204ca03eb,0x3aa15777b95573895315336ea4ff5fa4122212031204c2a3e3,0x92272489c9224e489c9224ad8a596252d8a59246a491b86446591c24926db23a6d46eb2592272489c9224e489c24926d8a5b6b6ed8a59224a489324926589424926dadb24926eadddcecdcd3d388eeeedfeeddccda88333313061308f103ab,0xf0ccf0ccfaff5fa41111110212048b03eb,0xccf0f0ccfaffdda411111102120483267d,0x2482582482c82582e02482482582d86484e82586482592586db8902492482c96da249758db7da4dddbddccda883333120413069c635a,0xf8f8565644445656cc8855c055c05d565e84ff5fa412222204120483e35a,0xf8f083c3cfc157cc00f954039ebe935da42222120412038fea42,0x88a3228a491badb9145245244949142493228b491dadb2493b490924ed34e3e2cada88f76fa43333130512048b714b,0x5551664656155465a166475b26949a915545552658df9265865aaaaa55515559962ebf996155555556666566eae5556bbbddd3f1dde1d3a0dbdaf3dbecda88222213071307d57303,0xaa009090aa009090faff5fa42222110212047303ea,0xececee885554c08055f055f0ef7da4ff5fa41122120412049de342,0x1daed74c41db1da9da0925db0002d749240039ebe935da4333312041203d39a13,0xccc0c0f0f88154f803cd54039ebe935da4222212041203f31a13,0x111dd1179417ab297955797f5579136ea422122204120317b58c,0x5114c5dd4c24b4c970120325c5114c1414c2492c970924b25cdadbccda88db6fa423231305120437b584,0x2cb2cb75d25a6ec4a32cb75d51425a2496ecff7fa45a7a443333120422031733e2,0x1e48003333730c30c334d1040da36c24916cf76fa4ef7da42233120412048f7342,0x1417941dd11df2b3fc3fd7e936ea4221112041203ac75a1,0x3d41554c215cd5cf6ea4ff5fa4012212031204de2343,0x3d414f14f1554c215cd5cf6ea4ff5fa4122212031204c853e3,0x4751ddd037777dc4df7773dcccc475ddd5236ea4e3d2cde4da88222212031306c3a665,0x3d415dd5dd554c215cd5cf6ea4ff5fa4122212031204ca83e3,0x3364001e1e0c05a0da36c0a30c334d249145f76fa4ef7da4223312041204d39153,0x553003300553003305553003300553003305553033330553003300553033335753003300553333333573003305753033330871003300553303004553303000553303000553303004551103052753303000551103052553303004551103352775503000751103052975502000551103052551103352551103052551103352557703004551103052551103352751103052111111132551103352779905006862204063553033335553003300553003305553033335111111111573003305111111113553033335111111111775005500111111111795005507578588537547525536535725410de77bde77bceb79ce376cd714cca1044442409140cf31153,0x9092929992b0631a1a181a381a380500520522490520e009b2492494422498c42498c4665a6e44dcdcf4ddccda882233220413078b7343,0x32cbf9155708153d53f5e68ff5fa41122120312049f2343,0xd5f5fa5fa55ffa557944222211022203a323e3,0x25a25a6ec2cb75d51425a6ec4a32cb24975dff7fa45a7a44333312042203a561e3,0x240848d0919522424606818ae09141228241048a09841228261048209141228492448a0d8616ba4924924c123249386d4924e1b5daccd2da88dcdcf4ddccda883333130513078fe342,0x2da4c304040b6930c10106db6c300060b6930c10106db6c300000b6930c10d03224c30404237230c000029a4c305a4247230c00003224c304042c76b0800006d86db6980db61b6da6006d86c360301b81c9226006d86c360301b61b0da4c07207248a001b61b0d80c06486894890a381b1180c072876daa002381b1180c06db6c30c341b6db0c30c06d86c36030247230c30c06d86c360301b61b0da4c092490410001b61b0d80c024924924926381b1180c0b65b0410402381b1180c02492492492492492492496db6c30da6092492492498dc8c30d860924924924924924924925c8db0c361824924924926c96c104020249249249265b24104820e33dbf5b8ce3398e9f98e9f88e5743d4a10cdf37edf37e9f39ccb87cdb54cca103333140e140cbbb10a,0x2d6b3c4e051c005816759e2789c0b02cf13c5476816059d6789e2002c0b3acf1380e05816759e2789c0b5acf1381474816059d6789e3102c0b3acf139ce07816759e2b8d40b0aceb39c87181e059d6b89ea703deb3d57571e20881676ae6dadd605c4273acef2ac0b0040759d605816009ceb380ab02c0101d675ad60580313aceb7ac0b0040759d6b5817109ceb3bcab02c0101d675ad60580273aceb2ac0b0040759d6b5816709ceb394ab03c01a9d6b5cde05d4275acf32b62f98ea97ae3302c0b3acf1381cb02ce139d6729560580e03c4eb72c0b004e759c055816709ceb394ab02ce139d672940b02ceb3c4e772c0b884e759de55816709ceb394af02ea13ad6799421084210ac2142c0b384e759ca57bdef5bd755be51036e34b5a9a9c2108421084210816e59e27029cc0842108421084205b96789cea70d60700f13ad4e6016e59e273a9c30842108421084205b96789cea70c214042b084883016e59e273a9c308421084210842f7c9ebaadee940210842108421081f27aeab5ba4722a9229829a2229822622c722242c265254229322010a39ad6a3ca76abaa76a39a76a38a76a35a14a328105555440b240ece7342]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cs21_7 : Covered 2 1 (marked 2 s21_7) := byD (by decide) (by decide) s21_7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
def u21_0 : List Nat := [0x80808080c0c0c080c0c0c08040404040808080808080804080808080c0c0c048080404080804040808040408080404008080804080808040808080404080404808080808080404080808080c0c0404080808080c0c08080c0c080804040404080808080808080808080808080808080808040408080404080804040808040401c1ce41c1c1c1c1cc81ca4841c1ce41c1c1c1c1cc81ca4841c1c641c1c1c1c1c481ca4841c1c641c1c1c1c1c441c20001c1c641c1c441c1c641c1c441c1c241c1c441c1c241c1c0082410244262fd,0x8080808080808081008080c0808080c0c0408080c08080808080c08080810100410100408081008080c08081008080c0c0c040c0c0481004080c04081004080c040c04040c0404080c04080808080c04080808100404100404080808080808081004080c040808080c0404080808080808080808080808080808080808080c04080c040c1404081004080c0408040401c1c1c1c1ca41ca4841c1c881c1c1c1c1c641ca4841c1c481c1c1c1c1c201c64441c1c001c1ca41c1c441c1c841c1c441c1ca41c1c681c1c841c1c641c1c241c1c441c1c241c1c0062318262fd434,0xc1408100c0c1408100c141c10181410180c14100c1408100c0c040c0404101010100c0808080808101010100c0808080808141414140414141414040c100c0c100810080c0c0c100c0c100810080c0c1010100c041010100c0501010100410100c0c04101010100410100c0c041010040404101004040410100c0c04080808080810100c0c0408080808081414040404141404040408080808080808080808101010100410100c0c040808080808101004040408080808080808080808080808080808080808080808080808080808080810100c0c0410100c0c041414141404101010100410100c0c040c0c04040401c1c1c1c1d241d25081c1d081c1c1c1c1d241ce4c81c1d081c1c1c1c1ca41d25041c1c881c1c1c1c1ca41ce4c41c1c881c1c1c1c1c201c64441c1c001c1ca41c1c441c1c841c1c441c1ca41c1c681c1c841c1c641c1c241c1c441c1c241c1c00a251826cfd40c,0x18141814181418141008140c140c140d41014141410141401410140c1410140d81818181818181800001414000014140808080808080808000014100000100c01c1c641c1c1c1c1c481c64441c1c641c1c1c1c1c441c20001c1c441c1c1c1c1c641c68441c1c441c1c1c1c1c641c2000422084442f674,0x100c100c0c040804c040c0400c040c0501010100c0c0c0c080808080c04080401c1c641c1c1c1c1c481c64441c1c641c1c1c1c1c441c20001c1c241c1c241c1c241c1c0042208225af644,0xc08100c100c14100c08100c080c0404080c0808080c08081014100410141004c0c10100c0c10100c0c04040c0c0404008080c0c08080c0c08100c0408100c048080c0c08080c0c1010040410100404080808080c0c1010080808080c0c0404080808080808080808080808080808080c0c1010101014140c0c10100808040401c1ce41c1c1c1c1cc81ca4841c1ce41c1c1c1c1cc41ca8881c1c641c1c1c1c1c481ca4841c1c641c1c1c1c1c441c20001c1c641c1c441c1c641c1c481c1c241c1c441c1c241c1c008241024caf644,0xc0804040804080480408040080408048080c0c0c0c0404080808080804080401c1c641c1c1c1c1c481c64441c1c641c1c1c1c1c441c20001c1c241c1c241c1c241c1c0042208225e62c5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cu21_0 : Covered 2 1 (marked 2 u21_0) := byN (by decide) (by decide) u21_0 (by decide +kernel)
def u21_1 : List Nat := [0xccccd0000000000008c8ccc000000000010d0d0400000000000ccccd0000000000008c8ccc00000000000ccccd0000000000008c8ccc00000000000ccccd000000000000ccccd0000000000008c8ccc000000000008c8ccc00000000000ccccd0000000000008c8ccc000000000010d0d040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000008000000000000000040000000000000000c00000000000ccccc800000000001d5d5c4000000000004444440000000000195958c0000000000151514c000000000021a1a04000000000008888880000000000195958c00000000000ccccc80000000000151514c00000000000888888000000000021a1a0400000000001d5d5c400000000000444444000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000c000000000000000040000000000000001000000000000d0d14c000000000014d4d44000000000004c504400000000001515150000000000010d0d1000000000001919184000000000008c8d0c0000000000151515400000000000d0d150000000000010d0d10000000000008c8d0c00000000001919184000000000014d4d44000000000004c504400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000c00000c000000000040000040000000001000001000000195c4195598c40000191c45511984400000000000d044440000195c4195599040000151851511550400001d6041955dc44000015184d51154c4000000000015599440000000000155990400000000001115504000000000011154c40000000000155dc440000000000111984400000000000d0444400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015180d40000000000088c08c0000000000191c054000000000015180d40000000000088c08c000000000015180d40000000000088c08c000000000015184d51154c4000015184d51154c40000088c88c8888880000088c88c888888000015184d51154c40000088c88c88888800001d6045955dc44000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000008000000000000000040000000000000000c000000000001114094000000000021a405c0000000000044404400000000001da00dc0000000000195c0d8000000000025e806000000000000cd009000000000001da04dd99dcc4000011148951110880000195c4d95598c400000cd0890cccc88000025e8461de6444000021a445d9a2044000004444444444440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008088000000000000080880000000000000808800000000000008088000000000000080880000000000000808800000000000008088000000000000088888888880000000888888888800000008888888888000000088888888880000000888888888800000008888888888000000088888888880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014110000000000000140d00000000000001805000000000000014110000000000000140d000000000000014110000000000000140d000000000000014510cd110400000014510cd1104000000144d0cd10c4000000144d0cd10c400000014510cd1104000000144d0cd10c400000018450cd54441c1d841c1e041c1d841c1de41c1dc41c1e041c1d841c1da41c1dc41c1de41c1dc41c1d241c1dc41c1cc41c1d841c1d281c1da41c1d041c1d841c1ce41c1d841c1cc81d64441cc4b01d44841cc4a81d64441d24701d44841d24681d64441ce4301ce4241d04001c1e441c1ee41c1e441c1ec41c1ea41c1ee41c1e441c1e841c1ea41c1ec41c1ea41c1e841c1e641c1e241c1e441c1e041c1e441c1de41c1e441c1dc41c1d241e05a81c1ce41de5041c1d841e25641c1d241dc5481c1ce41dc5441c1d241de5081c1ce41e05a41d24841d48c81d24841da8a81ce4641d44c41ce4641da4a41d24841d08481ce4641d04441d84241d6400c189c38ef408d]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cu21_1 : Covered 2 1 (marked 2 u21_1) := byN (by decide) (by decide) u21_1 (by decide +kernel)
def u21_2 : List Nat := [0x8c8888c00000000000000948988400000000000000ccc888c000000000000008c8888c000000000000008c8888c00000000000000948988400000000000000000000000000000000000000000000000000000000000000400000000000000000000400000000000000000000800000000000000d0cd50800000000000000444444400000000000001615660400000000000000d0cd5080000000000000161566040000000000000044444440000000000000000000000000000000000000000000000000440400000040440000000000000000040440000000cc0c000000c0d00000000cd0d595110ccd00000000000000158444440000000450561d1185444000000000000011110d1400000000000001118544400000000000001584444400000000000000000000000000000000000000000000000000000000000000400000000000000000000400000000000000000000c00000000000000d0ccccc00000000000001058844400000000000000d8cdcc400000000000000d0cccd000000000000000d8cdcc4000000000000010588444000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088c915000000000000000450561c0000000000000088c91500000000000000088c9150cd0908c000000088c9150cd0908c00000004545a61560604400000000000000000000000000000000000000000000000004404000000000000000004404000000000000000008808000000000000000008909594000000000000004444444000000000000004585ea4000000000000008909595114948c00000004585ea59a4644400000004444444444444400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000808880000000000000000808880000000000000000808880000000000000000808880888888800000000808880888888800000000808880888888800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0d1400000000000000004051c0000000000000000c0d140000000000000000c0d140cccc8d000000000c0d140cccc8d0000000004051c0cd450441c1e841c1de41c1e841c1dc41c1e441c1de41c1e241c1de41c1e641c1e041c1e441c1dc41c1e241c1dc41c1d841c1e041c1d441c1dc41c1d241c1dc41c1d441c1de41c1d281c1de41c1d081c1de41c1d041c1dc41d24c81d64a41d24c81ce44c1d04881d64a41d44641d64a41d04841ce8501d44641ce44c1d88281da4001c1d241c1d441c1d241c1d241c1d241c1d041c1d441c1ce41c1d241c1cc41c1ca41cc4a81c1c641ce4841c1ca41d04681ca4441ca8481ca4441c68281c64241c8400e1a8c2bea62c5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cu21_2 : Covered 2 1 (marked 2 u21_2) := byN (by decide) (by decide) u21_2 (by decide +kernel)
def u21_3 : List Nat := [0xcccccc00000000000000000000000000014d4d4400000000000cccccc00000000000cccccc0000000000000000000000000000cccccc00000000000cccccc000000000008888880000000000088888800000000000cccccc00000000000888888000000000019191840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000004000000000000000080000000000000000c0000000000000000000000000000ccccc800000000000000000000000000004444440000000000155554c000000000021a1a04000000000000000000000000000155554c00000000000ccccc80000000000111110c00000000000888888000000000021a1a0400000000001d5d5c40000000000044444400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000040000000000000000c00000000000000010000000000010d0cd000000000000d0d10c000000000014d4d44000000000004c54440000000000151511000000000001919184000000000008c8ccc0000000000151511400000000000d0d110000000000010d0cd0000000000008c8ccc00000000001919184000000000014d4d44000000000004c54440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000004000000000000000040000000000c00000c00000000010000010000001590515115504000015944195554c4000019d045511984400000000001144444000019d441955990400001e1441955dc44000011504d51110c4000000000015599440000000000155550400000000001115504000000000011110c40000000000155dc44000000000011198440000000000114444400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c008c000000000001400d4000000000000c008c000000000001c0054000000000001400d4000000000001400d4000000000000c008c000000000011504d51110c4000011504d51110c4000008c888c888888000008c888c888888000011504d51110c4000008c888c88888800001e1445955dc44000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000004000000000000000080000000000000000c0000000000015940d8000000000011500940000000000225805c00000000000444044000000000019d80dc0000000000269c06000000000000d0c090000000000019d84dd9998c400001150895111088000015944d95554c400000d0c890cccc880000269c461de64440000225845d9a2044000004444444444440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080088000000000000800880000000000008008800000000000080088000000000000800880000000000008008800000000000080088000000000008888888888880000088888888888800000888888888888000008888888888880000088888888888800000888888888888000008888888888880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d0c0d00000000000114c11400000000000d0c0d00000000000158c0500000000000114c1140000000000114c11400000000000d0c0d00000000000114c510cd11040000114c510cd110400000d0c4d0ccccc400000d0c4d0ccccc40000114c510cd110400000d0c4d0ccccc40000158c450cd54441c1d841c1e041c1d841c1de41c1dc41c1e041c1d841c1da41c1dc41c1de41c1dc41c1d441c1d841c1d481c1dc41c1cc41c1da41c1d041c1d841c1ce41c1d841c1cc81d64441cc4b01d24841cc4a81d64441d44701d24841d44681d64441ce4301ce4241d04001c1e441c1ee41c1e441c1ec41c1ea41c1ee41c1e441c1e841c1ea41c1ec41c1ea41c1e841c1e441c1e241c1e641c1e041c1e441c1de41c1e441c1dc41c1ce41dc5241c1da41de5881c1ce41e25041c1d641e05441c1da41dc5281c1da41e25081c1ce41de5841da4841d28c81da4841d88a81ce4641d24c41ce4641d84a41da4841d08481ce4641d04441d64241d4400c189c382f40bd]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cu21_3 : Covered 2 1 (marked 2 u21_3) := byN (by decide) (by decide) u21_3 (by decide +kernel)
def u21_4 : List Nat := [0xc00000000000000000001000000000000044000000000000000000000000000000000140000c01195618c000001400010011955d4800000280002802aaaaa84000000000000000000008000000000000000000000000000000000000000004000000000000000000004000000000000000004004000000000000000000004000002400010021e65d4c00000200001801e6225c4000000400044004444444000000c0000810000c11000800000000000000000000000000c00004000000000800040c00404000404400000000000000000000000000000000000000000401c00cc0c0080114d1550c0000c40000404d0c544682800440400406a84444400000000000000000000c00000000000000000000000000000000000000014400000000000c040000004000000000000000000000000000000000000000004000001800008015d99510000001800000015999d440040028040040286a844400000000000000000000000000000000000000000000000000000c00000c01000000000000000000c1100000804008004000048440000000000040000040440000088080100159110cc0000088100080158910cd0000104180040115058440000008000000000000cc00000000000000000000000000000000000000404400000040000000000004444004440404040400404444004440440400000404400000c810008019d114cc000014418004015945c4444444444040400444444488888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888800000000000000000000000000000000000000000000000140000000000019800000100001000000015400000000000000000404000000040000000000004001800900800c114c8d11400c008c08008014c911108240084180040098858441e8a641c1e241c1e641c1e241c1e641c1d641c1e641c1d641c1e041c1e241e05e81c1e25c5a4641cb2241c1da41c1e241e05e81c1d641c1e041c1d641c1da41c1d65c5ac658c45641c1d441c1d0c1c1d4c1c1d041cca641cae268cce641c51648a05e81cb225c5a4641cb2249205f01c5165c9a4681c4965492c2504e4001c1cf01d04e41c1cf01c1ce41d0cf01cccac1d08e81cc8a81cc4ac1c1c641ccca41c1c6504ec4504e44904e444c8a828c4a4241c6400e1a8c290a62fd]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cu21_4 : Covered 2 1 (marked 2 u21_4) := byN (by decide) (by decide) u21_4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
def V21 : Nat := 0x1000400005000000400000400000220000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000041021000000000000000000000001844201004201045480000c000400000000000000000000000400010042000000000000000000010000000000c00000000000000000000000000004000800020000000000000000000000000640200052000400800004000000018444000052010414808004800012200000000000000000400000000000200000000042000000800004000400400000000002200000800000000208000040000050000000000004000000000640200000000000000000000000010450200000000000000000008212218612200000000100000800000000000000000000000000000000000000400200000000000000000000000000010408000000000000000000000000000000000052000000000000000000000004000452000004000004000000000000000000000000000000000042200000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000400800000000000000000000000000040000000000002200000000000000000000000000000000000000000000000000000000048000000000000000400400000000000000000000000000000000000000000000000000000000000000004000000010000000050000000008000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000008000000000000000000000000000000000000010004000050000004000004000002200000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000410a1044200000000000000000001845021805221045480800c000242200210200000000000000000000052000000000042000002000040010400c0000000000080000000000000820400000002000400000000000000000001045020045200004000800080000001804400045201001480800480001220005020000000000100008800000020000000005200000080002480040040000020000221000000000000020800004000045000000000000001000401844200000400000001000001000401845020000400000001000001821221825220000000000100008000000400000000000400000000000000000040000200000000000000000001000001005040000000000001000000005000000001004200000000005000005000000401805220000400005400000000000000000000000000000001005020000000800000000001001400000000000000400010000000000000005000000000000000000000005000000400000000000401045480000000000400000000000401045480000000000220000000000000000000000000000400000000000400800000000001045840000000000001045841000000000000000000000000044200000000000400000000000400000000000c00000401000000005400000000800c00000000000000000000000000001800000400000000000400000000000400000000000000000000000000800000820c00001002804400840000000c00000000041021004200000000000000000001821221005021045840820c000452200010200000000000200010000002200000008042000000000000000400c00100400000000000000000000208000008000000000000000000000000000410a0000000000000000000000001825220800001045840000c000210200000000000000200000000008000000000000000008000000000000000c00d0000400000000000000000000800230000000000000000000000000000025021041021040040020400000001001021045020005800800a800452200400000000001200000000000002000000000000000000000000000000400c00004000000000800000000000000300000000000000000000000410200250200000000000000200000410a18044000000000000000010018040018402000000000000000000000000000000000000000000000000000000200000200000003c000000000008000020800000000000000037000100420000000104102040000300000104420000000004520000000280440000000000000000000000000000000000520000008180400c00008c000000000280000000000020400000000000000000000000201000000002800000000000000000400001040040000000000000000100000001001480840000000000010000000000000040000000000080000000800000000290000001001480000022000201040081020000000000000000000001844400000000000000020003000000000000020400000000008001001401000000800480044000080000000000000000000000000000000000000000000000000400020000000000000000000000020200800400041000c0040080000000080000000082122000422000480002000000000180400000520100148080040000122000122000000000094000880000002000000000422000001000040004004c800220000220040000000000020804001000001000000000000000000001801001805220045400000400000001840201804001040080000800020000024220000000000000080000000000000000004203000000c000000000440000000000000400800000000000000002090000000000000000000000018612200000000400400008000000018044000052010014808004000012200010200000000000400008000000200000000000000000800000000400400002200000000000400000000208000010000000000000000008000410218444000000000000000000000410a100102000008000002004100180100180440000080000080000004000008000000000000000000000000000002c808000000000000000000000045805044340000000000000000001000000000000005200000000000000000000000001045022000200c0040000000000000000008000000000000180522000080000520000040200340040000000000000021000000000000000400000000004000000000000000000000001000000000104148000000000000000000c00008000580080000000000000000000000080000000000000000000000000020082042000000004540000080000040100148000000000080000000000000000120000000000000008000000400000000080048000000000000c000001020000800a800000000000000000000000000090000000000000000000000000000400000000000000000000000000000040000004000000420034000000008004000002200400000000000002200000000002200242200000000002200000000452200210200000000000000440000000000000000000000000000000000002600101200000000002200000000000000000000000000000000000000012200200000000000000000000000012200210200000000000000018000010200400000000000100000800000000000000000000000000000000001200600300000000003000000000000000000400000000000000003000000012200000000000000000000000000012200242200000808000000090000452200000000000000000400000000000000000000000000000000000000203200c0040000000000000000000000000010000000000000000000000000000000000000000000000000000000000005020000000000000000000001220001020000000000000000000000000000000000000000000000000000040000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000100000000000020020000000000120000000000000000000000000000000000000000000940000000000000000040000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000008800001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008800080000000000000000000800000000000001004200000000000000000000000400005200000400000400000000000000000000000000000000000220000000800000000080000000000000000000000000000000000000000000000000000000000000000000000020000080000000000000000000000020000000004200800000000400000000000000000000000000000000804200000000000000800000000000000080000000000000000000000000000000000000000000000000000000000020000000000000000000000000000020000000004200820420040000000000000000000000000000000000000200000000000000000290000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004200000000000000000000000400005200000400000400000000000000000000000000000000004220000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000200000080000000000000000000000000000000000000000000000000800000000000000000000010000003000000000080000000000000000000000000000000000000000000000001000000000000000400000000000000004000000000002480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000c000000000000000000000400000400000000000c00000000000400000400000010400c00000000002600000400000001200600000000000000000000000000000800000000400c00000200002800000c00200000000000000000000010200000000000400400000204000000000400000000400400002004000100000008000000101200c00400000000300000000000000000000000000000000000000000000003c000040000000008000000004000000000000000000000004000004004002000000000000000000000004004c80800000021004008000400002032000004000000030000000000000000000000000000000000000000000004000002000002000000002020000000000000000000002000000000000000000000000000000000000000000000000002000000000000000000c8002200002200000040000000000000000000000000000000000000000000100400c00000000000d000000000000000000000000000000000000000000000000000000022000000000000000000000000000022000008000000000000000000000000000000000000000022000000000000000000000000000000000000040000040000000000000000000000000000000000000000000000000000000000000008000000000000000000000000100000000000000022000000000000000000000000000000000000000000000000000000004000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000100000000500000000082040000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000002080008000000000000000000080002080004580000400000080000000002080100504000000004420000000000000001000000000000000004000000000000000000000000000000000102000000000000000002000000000000000037000280000000000000000002080104080000000000000000000002080504434004000000120000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000004000000000020800020100184440000000000000000400000000000000008000000000000400000000000000000000400100000100000000000000000020000000000000000000000000000000000000000000000000000000000000000080003000000000000000023000000000000000000500000000200000000000000000004500000000200040000000000000000000000000000000000100000000000000000000900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000100000000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem E21 : Covered 2 1 V21 := mergeCover (cover_or (cover_or cs21_7 (cover_or cs21_6 (cover_or cs21_5 (cover_or cs21_4 (cover_or cs21_3 (cover_or cs21_2 (cover_or cs21_1 (cs21_0)))))))) (cover_or cu21_4 (cover_or cu21_3 (cover_or cu21_2 (cover_or cu21_1 (cu21_0)))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2100 : passes 2 1 V21 0 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2101 : passes 2 1 V21 0 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2102 : passes 2 1 V21 0 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2103 : passes 2 1 V21 0 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2104 : passes 2 1 V21 0 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2105 : passes 2 1 V21 0 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2106 : passes 2 1 V21 0 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2110 : passes 2 1 V21 1 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2111 : passes 2 1 V21 1 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2112 : passes 2 1 V21 1 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2113 : passes 2 1 V21 1 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2114 : passes 2 1 V21 1 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2115 : passes 2 1 V21 1 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2116 : passes 2 1 V21 1 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2120 : passes 2 1 V21 2 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2121 : passes 2 1 V21 2 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2122 : passes 2 1 V21 2 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2123 : passes 2 1 V21 2 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2124 : passes 2 1 V21 2 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2125 : passes 2 1 V21 2 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2126 : passes 2 1 V21 2 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2130 : passes 2 1 V21 3 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2131 : passes 2 1 V21 3 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2132 : passes 2 1 V21 3 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2133 : passes 2 1 V21 3 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2134 : passes 2 1 V21 3 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2135 : passes 2 1 V21 3 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2136 : passes 2 1 V21 3 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2140 : passes 2 1 V21 4 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2141 : passes 2 1 V21 4 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2142 : passes 2 1 V21 4 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2143 : passes 2 1 V21 4 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2144 : passes 2 1 V21 4 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2145 : passes 2 1 V21 4 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2146 : passes 2 1 V21 4 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2150 : passes 2 1 V21 5 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2151 : passes 2 1 V21 5 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2152 : passes 2 1 V21 5 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2153 : passes 2 1 V21 5 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2154 : passes 2 1 V21 5 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2155 : passes 2 1 V21 5 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2156 : passes 2 1 V21 5 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2160 : passes 2 1 V21 6 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2161 : passes 2 1 V21 6 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2162 : passes 2 1 V21 6 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2163 : passes 2 1 V21 6 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2164 : passes 2 1 V21 6 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2165 : passes 2 1 V21 6 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2166 : passes 2 1 V21 6 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2170 : passes 2 1 V21 7 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2171 : passes 2 1 V21 7 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2172 : passes 2 1 V21 7 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2173 : passes 2 1 V21 7 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2174 : passes 2 1 V21 7 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2175 : passes 2 1 V21 7 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w2176 : passes 2 1 V21 7 6 := by decide +kernel
theorem d21 : Done 2 1 := assemble (by decide) E21 (by
  apply eight
  · apply seven
    · exact w2100
    · exact w2101
    · exact w2102
    · exact w2103
    · exact w2104
    · exact w2105
    · exact w2106
  · apply seven
    · exact w2110
    · exact w2111
    · exact w2112
    · exact w2113
    · exact w2114
    · exact w2115
    · exact w2116
  · apply seven
    · exact w2120
    · exact w2121
    · exact w2122
    · exact w2123
    · exact w2124
    · exact w2125
    · exact w2126
  · apply seven
    · exact w2130
    · exact w2131
    · exact w2132
    · exact w2133
    · exact w2134
    · exact w2135
    · exact w2136
  · apply seven
    · exact w2140
    · exact w2141
    · exact w2142
    · exact w2143
    · exact w2144
    · exact w2145
    · exact w2146
  · apply seven
    · exact w2150
    · exact w2151
    · exact w2152
    · exact w2153
    · exact w2154
    · exact w2155
    · exact w2156
  · apply seven
    · exact w2160
    · exact w2161
    · exact w2162
    · exact w2163
    · exact w2164
    · exact w2165
    · exact w2166
  · apply seven
    · exact w2170
    · exact w2171
    · exact w2172
    · exact w2173
    · exact w2174
    · exact w2175
    · exact w2176)
def s30_0 : List Nat := [0x1a8e471a8da8d349a8d24a47124648d2449276dfe90c632884333312043203ee6a11,0x18918e55e3f55856d575da4765a44222212032203bc23a3,0x26507f08555215560575da4dbafa4112212031204bce113,0x24f1892cf95b15fff915f78575da4dbafa42222120312043c2ba3,0x168bf0a0555815548575da4dbafa4112212031204bde111,0x918925564b55b15e55d76936ea42222120312033ee113,0x62462aa98e55e15b55d76936ea42222120312037ee111,0x10a8441800aa558888a9551855a92055db7da4dbafa4222212041204bca1a3,0x10a84418aaaaaa1800aa558855a92055db7da4dbafa42222120412047ee310,0x1b91c95b71b91b91249b6dc95b68925b90927fff6936da4333312041203ce9f10,0x169ac0169680155ac01556957fff6936da4222212041203ccdf10,0x5a6b0000555a00005a6b55005a555555fffda4fbeda4222212041204f63390,0x137126d372bebea937124937156bd57fff6936da4323212041203ee9990,0x1ad69ad696801ad55ad556957fff6936da4222212041203ecd990,0x137126db7126d37124abeabfd56bd57fff6936da4332212041203ef1162,0x4dc49b6e4afaaff49b4dc49255af55fffda4565684323212042203f63c50,0x5dd80af605ca81ffd7a935da4222112031203d7b302,0x77701daa02b701ffd7a935da4222112031203d4bf02,0x1c71c71a4a389271a45c7ffd7a936ea4333112031203f59982,0x1c71c8e24a391c71a4525ffd7a935e68333112031203f5e842,0x1c71c8e24a391c71a4523ffd7a935e68333112031203f5e80a,0x1c71c71a4a389171a45c7ffd7a936ea4333112031203f5898a,0x77701daa02b701ffd7a935da4222112031203d43f0a,0x5dd80af605ca81ffd7a935da4222112031203d7b10a,0xeeeefb57bfd5015b95d7a936ea4222212031203f4e0e2,0x3bbbbed5ed5b95d7a936ea4202212031203ee5390,0x94645864b965556455aa55ac5555e955d77da47a665e442222120422043c6b13,0x20b9200201555500015554008154015421575df6914a68952569081222120423057c6b11,0x20c3cffebae64111111021203b943c3,0x30c3cffebae64111111021203d1d3c2,0x20c3cffebae64111111021203b941cb,0x30c3cffebae64111111021203d1d1ca,0x6e391b9258e4b534dc24925b6db8e4b524916db69b8e46e495b6d92492492496e3909249e4e4daecda88df7da4333313061204cf8b11,0x566999e56ad88c555599e555588c555555556ac00056695555555555f4f4f4daecda88fb6fa4222213071204ec6b11,0x92571a95af5a5e5fa56d644332211022203d7a063,0x123b1b72362060c45372496c8ec91d920b6055b6da6db60010924b6dbffd55557fe5578b8b6b2a21a358d6358908333213052305cef111,0x123b1b72362060c45372496c8ec91d920b6055b6db6db60010924b6dbffd55557fe5578b8b6b2a21a358d6358908333213052305cef310,0x137126d371371249372beaaa956bd57fff6936da4332212041203f56063,0x49b7136e549a6d26dcaaaaefaa9aaa49a6d36e54924926dc49b70924949a6c9249ededdae4da88dbeda4323313061204ee1b90,0x114914d265165145a04204008229329a5082082884526db4a50420406810006d201249249244924924900000000249a4926892492492526db4a561861b6190006d20092492492934d24d22492492492492492408200200934d26d424924924871c60461b4d36d324924924990412410369a6da6c92492492492492499041241012492492798e8b54ccb54e8b98ddb54cca106c97a569725a962669083333140b2308f5e111,0x110111546424400155557309115500155556e000155554885576733672a215a589d2769082222130523051deb11,0x14520410824130414836dc28b55528b55519aaaa22255555522a555ffffffffffffeacceaccda885a94c5a94c56a08322113062306ef1942,0x10420514810520d05000000d050341424924145224924461d0c30c92492492492490c36c5145fffffffffeacceaccda88cdcddaccda88333113061306ccfb02,0x14520410824130414836dc28b55528b55519aaa922255555522a555ffffffffffffeacceaccda885a94c5a94c56a08322113062306ef094a,0x10420514810520d05000000d050341424924145224924461d0c30c92492492492490c36c5145fffffffffeacceaccda88cdcddaccda88333113061306cc7b0a,0xf8a8fca0f0886caaf8fff000aaccfc55fea9a9f0a9a955fd55fca955df7da4e4f5e4f5e4d388222212041307b9f811,0x1b71c49c6d667ffad6d684332111022203d7b811,0x124934db715ae9fd556fa7fffaea457d7d684322112032204d63e11,0x1b71c49c6d66bffad6d684332111022203d7b850,0x4920922249024584590924924949242492da8124912499249249116424912493248db681249cccccbca88e2e2d2da883333130513051caba3,0xa92a8a4240556aa00240aaaaa557e0556a9fe155cccccbca88ebafa4222213051204bde310,0xa9154a7274555555567449244924924b6a055555fe155cccccbca889a5a5e442232130522041ee313,0xab154ad2d0ff155556d049244925249371049224925b701249cccccbca88ba7a5e44223313052204bc6711,0xa82a8a1210002aa55610aaaaaaabc8aa6a9fc155cccccbca88ebafa4222213051204bce710,0xa92a8a7274aaaaa5567424929248924b6a0556a9fe155cccccbca88ebafa42232130512041ceb13,0xa92a8a4240aaaaa55640556aa003e0002a9fe155cccccbca88ebafa42222130512047ceb10,0xfd3fcf6364557fffff646db6db6c924c8982492db6a4881249cccccbca88ebafa42233130512043deb10,0xc00038e40c31038250c39038e40e09492490e095b6db0e39124920c311b6db6db6c30e46db69b6dbfff555ffd555fff555eae4eae4da88eacceaccda88333213061306ef1950,0x6db0db2092436482480486086427286db44925b6412492480db64924b6286db6db61b2412496c904860924a11055555557fd55555fc155cccccbca88e7e7e5fee5e3d288333213051308b823e3,0xb68748a682582e82c8648298b6db49b6db59b6db49b49758b6bb68a69a68ae92e8a69890b6c249b6c2493692496e9249d77da4ffebfee9ececda88333312041308b8a1e3,0x92412442450450872e1249249048a249255d424924911924849276984923249249276d01249cccccbca88e4e4e3d2883333130513057af310,0xb6d16d62da45ac8acb05382db6d65824936d21b6de8a0b6db6da2db6b6da2493fd62db6124924924927ff49249cccccbca88edededccda88333313051306b9f310,0x4db72faaafa9576da49e2322212032102cf9b10,0x4105000000824b2d02412d20c416001042821a6a00905220a41400000020c41620c416924923824b2d24924920c416924923821a6a24924941361d92492400410592492492492202412d24924924924924924901209b004105249249249249924923249249924924249249924924249249924924249249f2f2faecf2ecda88d6358ddb59ccb58ddb54cca1033331308140acc7b11,0x4105000000824b2d02412d20c416001042821a6a00905220a41400000020c41620c416924924824b2d24924920c416924924821a6a24924941361d92492400410592492492492302412d24924924924924924901209b004105249249249249924923249249924924249249924924249249924924249249f2f2faecf2ecda88d6358ddb59ccb58ddb54cca1033331308140accfb10,0xaa3b8ae7f8ba3a0b6165824925961b6cb6d82492a20096436db6db0db6c92480006eb04925b6c92496db44925b741249cccccbca88eedaeedbecda88233313051307787b11,0x55150511105b15555144556205555055400f315555555fc155cccccbca88e4e4e3d28822221305130578fb10,0x8208238e48610a015000001b6db24926bac32492638e46db6a01506db65b6dba28a09249eacceaccda885a6a5e44333313062204f43991,0x15aa79484685a5569e557cf16955aa9555572f55555009555572b8b6b2a2163a8d6364d08222213052305e5e162,0xa8c55aa1e85e4924892524924db0a44924892526d891025a003555555555eaeae2daca88aa5a7e44233213062204e63b90,0x2492595371b72524b6c92db95249557e57aea457d7d644333212032204d43e62,0x69b6dc6624dc2494926624924926dc2496db5555a955fbefa445e1725904333212043204cf9950,0x20000120830d269301209b0c26d400a65a0db6d40c26d40c26d42492490c26d44924920d26934924910a23aaaaaaaaaaaa0aee5555ffff0a2f0a2f5555aaaa5555aaa95555fdfde4e4f5e4da88f2f2cceaccda88332213081307ef0362,0x3ff3f63fd3d93641b6d992441b6c92492594406db6db6db6db64924991341b6da24925b6da922609249cdcdcccbca8826231232225a208233313063305bc6313,0x51a059a259a010021ab051201085555555555550512059a5555000021ab259a555521ab555521ab0000555555555555051a5555051a5555fdfde4e4f5e4da88caf2ecdaecda88222213081307f4bd10,0x124909224124809248249104904120904122094e09224124929224a492492481241049201249261b4249114924649009248d2491492452491249264120249264921249264922249252491249264820249273737332f2a2378d5378d5755ddb33d8a103333130614097af111,0x6db61b64824921b6c86d90092406d96092182482090c82196094e06d96092496d921b6c900001b6406db6db6582492492086db6d08a06db6492496db21b6da24925b6c92492492406db01b6da24925b15824925b6d92492492496db6092496db6492492492492496d8a09249cdcdcccbca88d6f88ea75be23a9e2376ddb54cca1033331306140cb9f111,0x558d49518c494505894d04d8c90558d49d18cd0cd0d10c49c50589dd06194a1555555554444444444ccccccccdd5555d554ccccccccc44444444548e0d49cc444444444cccccccc9555555550444444444cd0cd0d108c8888c89dd06194a0cccccccc555555554c444444444c8cccc8c4ccccccccd61d5d615c44444444762d5317e0b17d8b54cca102622f22ea26231229a208444414093307f4b990,0x1b91c95b71b6dc95b65b6db91244925b90927fff6936da4333312041203d7a819,0x137126d371371249372aabea556bd57fff6936da4332212041203f56819,0x1ad69adad55ad556801556957fff6936da4222212041203f46899,0x7eddae79da555da555da55555e7800bed5555555dacae2da88db6fa4222213051204e66a98,0x1ad6aad69ac016956a9556957fff6935da4222212041203ef406a,0x6b5aaf5a55aa5a6b00555a55fffda4555684222212042203f61c98,0x5a6b00556b005a5500ffffffda4965644222112042203d7a119,0x169ac0155ac01696801556957fff6936da4222212041203d7a318,0x5685a5ad080ad555556b0082b96b0f96955c3daa555553fd55d2e3e3ca88e2cae2da88222213051305f56318,0x5238a16a351a85a4924a169248a85a49249246351a492723849252491249dacae2da88db6fa4333313051204e56b18,0x238e38eb7092e348a4a38929236c92498e9276ea456975644333312032204ce117a,0x238e36e47124db48b8d251c249276ea4999a48333312032203d63478]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cs30_0 : Covered 3 0 (marked 3 s30_0) := byD (by decide) (by decide) s30_0 (by decide +kernel)
def s30_1 : List Nat := [0x2da6d168b2924dc5579e556aabed55557ff5555576955dacae2da8856575684322213052204cc197a,0x2fbefbeaaaf57ada46d2222212032102ee606a,0xffaafff5fa6d2222211022102f61598,0x169ac0155680169ac01556957fff6936da4222212041203d4ce98,0xfbeb9ec8a9eb55c8fbaa55005555ae55db6fa4db6fa4222212041204ec632a,0x3bbb8ed503b57856e576ea4765a44222212032203f4c19a,0x5238a26e351a89b4922a26d249289b723892492492491492449263519249dacae2da88db6fa4333313051204ee622a,0x144d471291c51331289a8d24a24a266292451a4924924922924928948e1249272bcb8b2bb36a236ea4333313071203e5682b,0x144d471291c50b31289a8d24a24a166292451a4924524924924928948e1249272bcbcb2bb36a236ea4333313071203e5612b,0x1ad692169ac01695403ffffff6936da4222112041203ef4151,0x1ad692169ac01695403ffffff6936da4222112041203ef4350,0xfb9e00659e00fb550055fe55db7fa455d644222212042203cfc151,0x1ad69adad55ad696803ffffff6936da4222112041203f4e8d0,0x1b71c48b4dc71d2532942dd6dc71b6db71c75b71c50b75b6da49249b71c249252714fff555555aab555d9d9e9d4d990e2cae2da88333213061305ee6151,0x1b71c48b4dc71d2532942dd6dc71b6db71c75b71c50b75b6db49249b71c249252714fff555555aab555d9d9e9d4d990e2cae2da88333213061305ee6350,0xae48ff082055552055558855dbfda4dbafa41122120412049de151,0xfcf49864946cfc55f4f855e8ff55aa5555ff55fc5555b855db7da45956d5896394908222212042306587363,0x8c9895fa9d211221102210298d1d3,0x20c3cffebae6411111102120399d1d1,0x8c9895fa9d21122110221029853d3,0xfcf49864946cfc55f4f855e8ff55aa5555ff55fc5555b855db7da45956d5896394908222212042306787362,0x5a6b0000555a00006b556b00555a5555fffda4effe64222212041204d5c1d1,0x5a6b0000555a00006b556b00555a5555fffda4effe64222212041204d5c3d0,0x30c3cffebae64111111021203d1d1d1,0x30c3cffebae64111111021203d1d3d0,0xeeeefb57be6da55b95d7a936ea4222212031203f4e423,0xeeeefb57beeea55b95d7a936ea4222212031203f4e622,0xeeeefb57bf55015b95d7a936ea4222212031203f4e0a3,0x3bbbbed5ed5b95d7a936ea4202212031203eec390,0x2fbefbeaaaf57ada47d2222212032102ec686a,0x2eeeeb95baee4057b575ea4665a44222212032203e468ea,0x2eeeeb95b95ed5d7a936ea4202212031203e6519a,0x177775cadd1970c695ed5d7a936ea4223212031203e4652b,0x177775cadd1c71c695ed5d7a936ea4223212031203e4672a,0x2eeeeb95bade4057b575ea4665a44222212032203e468ab,0x2eeeeb95b95ed5d7a936ea4202212031203e6c19a,0x925719959d595e5fa56d644332211022203d7a223,0x4dc49b4dc4dc4924dc55afa955af55fffda4566644332212042203f56223,0x2389b69861904b4a49238a38a08220bfbf80157fbfd5557fd57edbe91a358d6358908332212042305caf119,0x6e391b9258e3b134dc24925b6db8e3b124916db6db9256db69b6db2492492496e3909249e4e4daecda8857579644333313062204cf8951,0x2461b61b01820a62482462462402043f7fc0157fff95557f9577df691a358d63589083322120423057a7151,0x2461b61b01820a62482462462402043fffc0157fff95557f9577df691a358d63589083322120423057a7350,0x1ad69adad55ad696803ffffff6936da4222112041203f468d1,0x840950aa8995fa6959442222110222039857d1,0x680e2fbea57ada49d2212212032102d447d1,0x680e2fbea57ada49d2212212032102d4c7d0,0xccaa95fa9d2112211022102d057d1,0xccaa95fa9d2112211022102d0d7d0,0x3283f025815819559575da45f5d96441122120322049ab1d1,0x3283f025815819559575da45f5d9644112212032204ba31d1,0x59a9af5ab98c55559a5ab0005559af55598c55555559a555e4e4daecda88fb6fa4222213061204f5c191,0x59a99e5ab99e59a55555500055599e55599e5555555ab555e4e4daecda886e565e44222213062204e4599a,0x1b6e26e38aa56aa522e248b8924496e127aea46e567e44323312032204e6899a,0x49a6da66249b71a6a349248924949b71249249249a66224925a6a3aef555aa9555e4e4daecda887e566e44333213062204f591a2,0x152a161916156a555540192a6a156e156a556b1577df6914c6714c569082222120423057859d1,0x69b6626dc662492662492662a95555a94922496dc249fbefa46e567e44332312042204e5e82a,0xa2524ca4526ca49a70a25149349a6d96699669a6bd5556aaa95555966996ad5556aaa4a2524ca25148924924a49a70924927ffcb9fffcbb36a214a5915952a08322313082305f59832,0x69b6626dc6a34916624926a34922496dc492ff55a955fbefa47e566e44333212042204ee6a50,0x1349b71c8e4b5c929a8a25149c6e189249249c6e391c8e4b4924925b6db6d36e185c929a9c6e391c929a9249245349a6dc6e494924924924924924927f3cb93f3cbb36a224a9895a52b08333313082305e63c2a,0x1a822ad8a2d5402ad562d57cd5557cd55555431577dfa9162529a256908222212042305f4631a,0x4eac0ffc8855558855552055fb5fa4dbafa41122120412049ce153,0x55544aa55145555556aaa211555555aa955a8955002a955555e2e2cada88e2e2d2da88222213051305e1e362,0xaa688ffa91856a9aa7ffaa7e2aaaaafffcc856a9003fe55555e2e2cada88e2e2d2da88222213051305e23b91,0x6db4da6a49234594538db69249492424931a91b6d92499249239114e36da6db7248d2499249cae2daca88e2e2d2da88333313051305f03b91,0x6db6da6a49236516914db6d249492424932269b6d92499249238da4536da6db5248d2489249e2e2cada88e2e2d2da88333313051305f0bb90,0x29aaaedeabede55555b7955b795555555abea9556ab556aa5578b8b8b6a21626894a66908222213052305e66a1a,0x9209104909184984d02989224919106d89184917189239202494914916e0491924492249924249492249df7da4f6f6ecf6ecda88333312041307b97819,0x41869300b41b50eb3aea93aea90ceaaaa955ff42e0b955aa955e2e2cada88e2e2cada88322213051305ef032a,0x830da80168308067557fcaa8001b5036a24910da892442e0b955aa955e2e2cada88e2e2cada88323213051305f4cc1a,0x78003ac230bceb3aeaa3ac0055433aa6aaaa6aa0b9550b955e2e2cada88cadae2da88222213051305ef422a,0x6810268120615504955554002689a5549a001550695506955e2e2d2da88cadae2da88222213051305f4cc98,0x2371a90946292252c0204240900db6d924924c91294000012048024924b6db69b6db449249a050c36db6c9249249249add75924927d73333d7336a215a589e256908333313072305f56119,0x6db0db2249036506500db64924c9229220ca01b6d36da9246492644c36db24932491b6d9249cccccbca88e2e2d2da88333313051305bd6119,0xfd3fcf63602492db6a48832806db6db6c924c898557ffffd55cccccbca882689a33884233213053204bd6318,0x2371c90082092492c2610a44026db6da0000049249492493220136db6cb6db65b6db4db6daadd61b6db6db6db649249a0514124927d73333d7336a2162589e256908333313072305f46519,0xaa2a4ff290912a9557fefe244aaaaaffd55f82aa557ff00155cccccbca88e2e2d2da882222130513051d6b19,0xaa2a4ff290912a9557fefe244aaaaaffd55f82aa557ff00155cccccbca88e2e2d2da882222130513053d6b18,0x180031046a00e211a60311b6db6da2492924446a08d46db62351b6c80e201c44925b6d9249e2e2d2da88e2e2cada88333313051305f48d1a,0x6810268120615504955554002689a5549a001550695506955e2e2d2da88cadae2da88222213051305f4ad18,0x4926946a472469c2496dc6db6db6db2492496e46db492249249249724249fffee4cccccbca88333312041305d4387a,0x124924d26da6d37156aeaaa7fd5556beaaa9555557bd57aebe914c9324b52a08322212042305d6307a,0x124924d26da6d37156aeaaa7fd5556bea6a9555557bd57aebe914c9334b52a08322212042305d53878,0x4db72fa6af6a576da49d2322212032102cf832a,0x55150aa14445155556a9a811455555aa555a2155002aa55555cccccbca88e2e2d2da882222130513053d612b,0x6db0db42490368868a0db69248c92324932341b6c924992452461a2836db6db724912491249cccccbca88e2e2d2da88333313051305bc2999,0x55150aa14445155556a9a811455555aa955a2155002aa55555cccccbca88e2e2d2da882222130513051d632b,0x6db0db42490368868a0db6d249492424932341b6d124992472461a2836db6db724912491249cccccbca88e2e2d2da88333313051305bca998,0xaa2a0ff284852aaaabffaabc8aa6a9ffbf0852aa003ff55555cccccbca88e2e2d2da882222130513051ea999,0xaa2a0ff284852aaaabffaabc8aa6a9ffbf0852aa003ff55555cccccbca88e2e2d2da882222130513053ea998,0xa20aa8a4481c000aaa555f88555aaaaaa81caaaaaaf33555cdcddaccda88ebafa42222130612049cab98]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cs30_1 : Covered 3 0 (marked 3 s30_1) := byD (by decide) (by decide) s30_1 (by decide +kernel)
def s30_2 : List Nat := [0xc00038e40c31038250c39038e40e09492490e095b6da0e39124910c311b6db6db6c30e46db65b6dbfff555ffd555fff555eae4eae4da88eacceaccda88333213061306ef0951,0x92412422424425029c12492492490824935262492124924936a424924923b6a249264919249cccccbca88e4e4e3da8833331305130578f950,0xfcf8a8f0a0886cffaaf800f0aaccfffc55a9aaf0aafea955fc55a955df7da4f6f6eceeecda88222212041307b9f850,0x9248a24928e34d349a2d39244928a26db8e34926e39249242496db49171c491923491249923249491249fb6fa4f6f6ecdeecda88333312041307d1fa11,0x9248a24928e34d349a2d39244928a26db8e34926e39249242496db49271c492923491249923249491249fb6fa4f6f6ecdeecda88333312041307d1fa50,0xbbb2aa899d2f58fff6aa95556f584924924924924924d351349248a49245c71c449249cedacedaecda887a7a5e442233130722049c6751,0x2882aa869128500002aaa5556850aaaaaaaaaaaf88aaa6aa93cc1555daf5f5daccda88ebafa42222130712049ce750,0x6692aa822429405556aaa0002940aaaaaaa5554ce05556aa9bbe1555caf5caf5e3ca88ebafa42222130712049de350,0xa9e55aa4c91e2492492526da91105a4924c925224925b424555555003555eaeae2daca889a5a7e44233213062204e5e950,0xecace8b86c8da6986916d18d84994926996e34924d92497194d1249d77da4d1d2c9e390233312041305b97063,0xfcf8f4a4986cffaa55f4faecff55fdaa55aafefcfd55f955df7da4edddede1da88222212041306b9f062,0x551565696a2d8992134924982492e24124936e324924925b6d924924924925b889249cccccbca88cccccbda8823331305130558f163,0x6db16da2dac36e06e30e32094c36dbb6dadb6649636db2492db6edac5b6db6db6d65b7036db96204926db65b696db449264b01249cccccbca88e6edede6e3da88333313051307983bd1,0xaa2a0a12145b2aaaaaa055728aabf055555ffea955555f2155cccccbca88e4e4e3da8822221305130578f162,0x6db1248248c36c06c30c32094c36db9248db6648036db2492db6e48c492392452465b6036da8220492649149216db249264101249cccccbca88e6edede6e3da88333313051307b839d1,0x6cb24925b6db6cb24104b0c80c27652492d965b6db6db2410db6db0c37456db6db2db6d92496d964b0c924a02055555557fe5555500155e2e2cada88e5e6e5efe6e3d288333213051308d2b1d1,0x6cb24925b6db6cb24104b0c80c27652492d965b6db6db2410db6db0c37456db6db2db6d92496d964b0c924a02055555557fe5555500155e2e2cada88e5e6e5efe6e3d288333213051308d2b3d0,0x180031047100e411c4238847136db11c4924407200e46db4db6db6c80c46db64925b6d9249e2e2d2da88e2e2cada88333313051305e70b1a,0x80233b82f3b82f0beaaaa8003b8eeaa8eeaa423aa955aa955e2e2d2da88e2e2cada88222213051305e5cc2a,0x269a69ca95a55abf57b575e6455d644322212032203cc897a,0x124924d26da713715556aea6a556aaaabffc924924925a70927aebe914c5324b52908322312042305ce037a,0xa4626e2aafeafd4924c449db690968d884322312033203d4b83a,0x4000020830d30e00826c34d360269b0d34d86987034c38924920d34da4924434d3692491088eaaa08beaaaaaaaaa9aaa82ef0bbd5550bbd555aaa9555f2f2e4eae4da88f4f4caeccada88332213071307ef086a,0x2512514a471671d4522524ca67166a59b26d4c9249249723ce39114894932492492566c9b5324924925249249124944925249a4924e2ea2cd128a2896934d3489249249fa77e7989249249d5319ddb54e2354ddb54cca102624e232225a2083333140a3305f4e518,0x2a220a1912aaa8a707201bcaaaa80000aaaa95555806f000000012492494924924d84d04db5005012492494924924924924a4820821249249c6318d5332c5f36d53328419258992569082233140923055ceb18,0x180000c3104704a030e411c7200e39047146030c46db6d80c391b6db6db6db6db6d2492484704a238256db6d88e391b6db6238e46db6d00e390071c84924901c72124925b6db649249f2f2e4eae4da88f4f4caeccada88333313071307f51d18,0x26692224155526512d8415557bbe155555556d8415554000155555557ba22aaa95555555733815557df2bdf2bd78f2a2252789d2569082222130823055c632b,0x1b6db61b8e281b4d341b28c21a72981b6db6a471c6d24924492492644d541b6db6c924925b6db6d249249a72981b6db6d2492489249264b2bb09249273f3f6b3b6bb36a21e2549e2669083333130823059c2b99,0x112267811a22bc2ab2abc22a08aaaa95556aa95554000088955555555550eeeaaaaaa88af22bd55522bd5552679555f4f4caeccada88f2f2cceaccda88222213071307ec4a72,0xb68b60860920b089088504e0b6bb68249860922b08249a98b6d924b60924249249b50924b6c249249249b68249923249df7da4ffffdaccfeecda88333312041308787951,0xc6586a301842008830849a49a6cca40a8016b4242492492db6db64000001a69269b249249205ad091b6db6c800000224924929249248561d61bb9819d00000024924925b6db6d2492491d861868492492732c5b54ccb84ddb54cca10769aa589d256908333314092306ec6951,0x30002184114e20086904138c069a8124e30186192cb2c924924924901a6a36db6d2492419f067dfffaefbfff2aabfff04138c209c64924908271924924229c449249f4f4d2ecd2da88f2f2cceaccda88332313071307f59132,0xaf05a0a5a5f5fa56e644222211022203d5c07a,0x1b91c95b71b6dc95b69b91b91248925b90927fff6936da4333312041203d7a858,0x137126d371371249372bebea956bd57fff6936da4332212041203f4685a,0x169ac0169680155680155ad57fff6936da4222212041203cc533a,0x137126d371371249372bebea956bd57fff6936da4332212041203f56858,0x4db72faaafaf57ada4dd2322212032102cc1b3a,0x20c3cffebae641111110212039951d9,0x20c3cffebae641111110212039953d8,0x680e2fbef57ada49d2212212032102d443da,0x4dc252252000af5555004924dc24949b5555af55fffda465565e44323212042204d4c1da,0x34001c069a01a555eb693ae64212212031203d543d8,0x1b7236624536516912d14dc6dc84925b3136a32492d28fff556aa55955ffc924b6e4249249253521249dae2daca885956d5896394908332313052306ccf12a,0xccaaa5fa9d2112211022102d0d1da,0x95509550a95a55a5fa65555e44222211022204d053da,0x30c3cffebae64111111021203d153d8,0x137126db72bebea6beabfc925370927fff6936da4322312041203ec8972,0x4dc49b6e4afaaffafafa92494dc249fffda4565684322312042203f63232,0x137126d26ebebea6beaaa8925370927fff6936da4322312041203ee8872,0x49c45a45c6934dcebebebd7aabe567daaff24945c24949c249d7efa4ccccccda88322312041305ec1972,0x4dc49b6e4afaaffafafaa2494dc249fffda4565684322312042203f63072,0x8c9895fa9d2112211022102b843d3,0x8c9895fa9d2112211022102b8c1d3,0x126d370002aabc0126d37124956bd57fff6936da4323212041203d5ce50,0x20c3cffebae64111111021203b9c1d1,0x666659559ed5ed5b95dba936ea4222212031203e2635a,0x19fe667bfd5ed5ffe655fee576ea4dbafa4222212031204e0b9aa,0x4db72aa6af6f576da49d2322212032102cc8b3a,0xf0a0e9f5fa9d2222211022102d5c23a,0x20c3cffebae64111111021203b941d9,0x20c3cffebae64111111021203b943d8,0x95596659ae59555955a955bb5555ea55eb6fa47a665e44222212042204e0e95a,0x9209186d86c06082989209209189189008109246da6db0002496db6db9242492496db249df7da4e5ede3e3e2883333120413065a7159,0x2461b61b01820a62482462462402043fffc0157fffd5557fd577df691a358d63589083322120423055a7358,0x238db69861904b4a49238e38e08220bfff80157fbfd5557fd57edbe91a358d6358908332212042305caf318,0x59a5ab9af00055559a59a0005555555ab0005555559af555e4e4daecda88df7da4222213061204d53338,0x8c88a5fa9d21122110221029855d9,0x2102942222a97ebae6422221102120398d5d8,0x6e148017aa036db89bfef57ada4e55944323212032203d4c5d8,0xccaaa5fa9d2112211022102d0d5d8,0x840950aa8995fa695944222211022203b847d1,0x25148949329270000055555559a0002492494522927000005555555ab555ededdae2da88df7da4323213061204cccf50,0x6e496392d6e391b8e46e391b8e46db6db6da6db6db9256db6d24928e4b492498e4b49249e4e4daecda88dbeda4333313061204f5a870,0x8c88a5fa9d2112211022102b845d9,0x8c88a5fa9d2112211022102b8c5d8,0x5a1a4800565500009f8c5a8c6f556f55ebeda45f5d9644222212042204d623d8,0x5ab99e59a59a5555ab55500059a55599e00059a555555555e4e4daecda88dbdda4222213061204e43d2a,0x55a965956655aa55550095a9a955ea55aa55ba55dbeda4ccdbccda88222212041305c8d9d8,0x54a858645855a955550064aaa855b855a955ac55df7da4ccdbccda88222212041305784bd1,0x24324421428878824526421622492db6bfff924977be666622222310f10eeeec842c4db6c924ffffadd649276b8b2b6a215a5899256908434313052305e439aa,0x80100510a4b2d20341944200000924992cb60020651089249000024924249250118000009249924903683249278b3333b36a215a5899256908333313062305e56958,0x6804b80d2a971f6da46a5644212112032203e631aa,0xa0cca5fa9d2211211022102d4b13a,0x9aab9e0055559e0055ab5500fffffbefa457975644222112042204cfc350,0x4104511554184294000015555556288a50155500015555554b2000015555554c3055572b8fd72b8f2a215a58992669082222130723059d6358,0x2b0009e0481e2789e5549e001550eea90eea9aa822555555578b8b2b6a214a5696256a08222213052305e74a1a,0x166ab6a6be69de59669659a9a779659a5555669de000015555aa669a9af5555400006aaa966ab5555555555555742e0b62e0b74d8b54cca10cae2d9ca88222214091305e74558,0x481a268100489a2695526800069555541a001555555504955e2e2d2da88cae2daca88222213051305e74a98,0xa0cca5fadd2211211022102ccc17a]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cs30_2 : Covered 3 0 (marked 3 s30_2) := byD (by decide) (by decide) s30_2 (by decide +kernel)
def s30_3 : List Nat := [0xa0cca5fa9d2211211022102d632b8,0x9241242242442a8bbf1248e491c908249353c2492126124936a63ff3c9246da6492649e1249cccccbd288e4e4e3da88333313051305587959,0x92482430890922146897ee2492492492430824926a6b092490924924926d490fe79e4924492489249924909249cdcddaccda88e4e4e3da8833331306130558f958,0x9209104909184984d02989234919106d99184917189249202496d94926e0492924492249924249492249df7da4f6f6ecdeecda88333312041307b97858,0x92492184c30988a6627249249248612492ab4e49212492492aaaa491c924b55a49264921249cadae2da88e4e4e3da88333313051305c87b19,0x1db19a6b24b2c924d74965924b4edb0924926bad9a6db4924925baedb5db0926b26b26b6cd74926248924926db4924924924925d74927adbe9363d0f87d9364d9745cca10333312041409d033ea,0x9249228a489c461735d2492492491349235aaa49248a2924649276d349242492492769a1249e2e2cada88e4e4e3d288333313051305ca7159,0x6db6d965b24924924104b0c82ca7656db64924924b6592410db6c924b7456db4db6c924b6496c924b0c924a0a255555ffd5555555f3155e2e2cada88efe7feece4ebd288333213051308d0b1ea,0x55544545045ed5555551556085554455400fcd5555555f3155e2e2cada88e4e4e3d288222213051305c87959,0x7d97f555777755d7117b2492db6cb6516ca6db65964924a8106db4db6c92cb6db2492492400036eb6db6492492492496db64925bae9249e2e2cada88dafcfdfdf6ecda88233313051308c8f958,0x180031047100e411c4039007236db6db6924447108e26db62389b6c80c46db64925b6d9249e2e2d2da88e2e2cada88333313051305e58d2a,0x481a268100489a2695526800069555541a001555555504955e2e2d2da88cae2daca88222213051305e72b18,0xabedeaae9aa6adeaaadeb7800aa6af55555002ab556aa55555e2e2e2da88d3e3cbcb88222213051305e72958,0xfeeda9cc88a17afea9ed00cca9f2ffff55aaa9cca9ffaa55ff55aa55fb6fa4f6f6eceeecda88222212041307d17a19,0xeda9fe8ace29b6a9edfece02a93eff55ffaaaacfaaaa55ff55ffaa55dbeda4e4f5e4f5e4d388222212041307d17a58,0xb6db6bb2d34ba6935b8dc96db69adc249369a5b6e2d25b6db6db6db736db24937bf6db6924924924927fbf9249cadae2da88edededccda88333313051306d17159,0x90c523924ab44726db52390924c4722492db6c924dbdf2492db6ed759249e2e2cada885a6a5e44333313052204e4695a,0x90c4da6e4ab44722492da6c924c4726db49248924dbdf2492924ad759249e2e2cada889a6a5e44333313052204e6615a,0x68049a552e071f6da47a5644221112032203e66558,0x69a6da71d719a99a52293719a526aa49a71d249262c9b4924649a62492492496db6c92492492492499a2cc9249eadaeae2da88cccccbda88333313061305cc732a,0x4914a3b2d6a4b524d48ebb527256a1a894dc2492649249248db6dc6dc96492424925b6db6a1aa49248ecb5a86a249263aed9248e3ab32492649242492492499249092496e5b89249e2e2eadada88cff5cacff5ccda88333313061308d4a9d8,0xaa688a66918957aaa68855699aa73aaa955aa7cc556aaaaaaaaa955f8955e2e2cada88ededede4da88222213051306d1706b,0xa6555a2144aa5614a57a55555aa955aaa88aaaaa5569900288aa6a9aa63eaa955aa955aa955acd55e2e2cada88dbfedbfedbecda88222213051308ca99d8,0xbffbbbedadea7b6db8db6d32496996928db71c2492496da71c2494922496db2496e32496e3249eb6fa4ecdac9f6ecda88233312041307d1f06a,0x9248a28e36d349a51c92449192349191c4929244926e38e38a291c9249249246e3249249db6fa4ededede1da90333312041306ca1bd8,0xbcecacf8b8e86c6da8da6982496d06918d86e32492496db6e12494912496d9249719249719249d77da4ecdac9f6ecda88233312041307b97223,0xaa2a0a92848616caaaa0556a4aab2caa955aabf0556a9aa6a9aa555f2155cccccbca88ededede4da88222213051306b9f222,0x92571b95bd595e5fa56d644332211022203d7b222,0xa9154a8150aa1484a16c55555aa155aa6a0aa6a9556a4002a0aaaa8aaa3caa155aa155aa555a3155cccccbca88dbfedbfedbecda882222130513087a0bd1,0x2282441482462262481381c40a60924926c86490926492b8524924648092648256646258e4824465609264809264809264a8925ca49275df69371cdb38cdb71cdb54cca103333120414097a89d1,0xaa699ffa4a466aa557fffbd19aa6aaffd55e3ea9557fe00955cae2daca88e2e2d2da88222213051305e1e951,0x2492595371b72524b6c92d995245557e57aea457d7d644333212032204d4be22,0x200041049b012613702b0aeaa556a908955aaaaaff4af2bd552bd55e2e2d2da88e2e2cada88322213051305ec8b32,0x122bc2b23022556a9aa8000ec3baa955aa4af2bd552bd55e2e2cada88e2e2cada88222213051305f5c232,0x196ada6bdabbd966aebbd5556a66aa6bd5556aaa99aa99aaeaaa95556aaa5abbd96695555abbd55578bcb8bf3cbb36a214a5895952a08222213082305ee1a32,0x84118806a04a308955557ffaa408a01146db44925b6c846208c449242311249e2e2cada88e2e2cada88323313051305f58332,0x40122681a2ac1a06955554000495555555aa49a2695526955e2e2d2da88e2e2cada88222213051305ecca32,0x92571b95bf5a5e5fa56d644332211022203d7b062,0x6dc72a69271b5a5fa569684323211022203ce1f50,0x19a11228b11a2ab22255555522a555aaaaa9aaa555aaaaa900028b55528b55519a555eacceaccda88eacceaccda88222213061306f418f2,0x19a11228b11a2ab22255555522a555aaa28b55528b55519a555eacceaccda88eacceaccda88202213061306ee5072,0x6db8d989c6a38936d36db71248a4912492da89248a4926db64925b8e24924924db6dc49b8d424924925c499249e2e2cada88caeae2e3ca88333313051306ee1172,0x40122681a2601255555554000681a555550009a2695526955e2e2d2da88e2e2cada88222213051305f5c2b0,0x19a11228b11a2ab22255555522a555aaa28b55528b55519a555eacceaccda88eacceaccda88202213061306eec072,0x19a11228b11a2ab22255555522a555aaaaa9aa9555aa9aa900028b55528b55519a555eacceaccda88eacceaccda88222213061306f418b3,0x2a6bd9aadabbd966aeb319aaeaaaaaaa955540002a6695556a6bd5556aaa99aadabbd5555abbd55578bcb8bf3cbb36a215a5296352a08222213082305f5c470,0x6db6d966492368a6420db6c924c9249144c841b6cb6d992484926469b6d92493248db6d1249e2e2cada88e2e2d2da88333313051305f1e151,0x6db6d966492368a6420db6c924c9249144c841b6db6db92484926469b6da2493248db6d1249e2e2cada88e2e2d2da88333313051305f1e350,0x40122681a2601255555554000681a555550009a2695526955e2e2d2da88e2e2cada88222213051305f5a330,0x19a11228b11a2ab22255555522a555aaaffdaa9ffdaa9ffdffe28b55528b55519a555eacceaccda88eacceaccda88222213061306f41533,0x19a11228b11a2ab22255555522a555aaafffaa9fffaa9fffffe28b55528b55519a555eacceaccda88eacceaccda88222213061306f41732,0x124934db715ae9fd556fabfffaea457d7d684322112032204d63e50,0xfdf5df9b59ffb5dffb592492db6c924c8d36db649264511249e2e2cada88ebeea4223313051204e16959,0xb6db2c924b2486188a51bb6db6db24924b24249ad3b6d924b2cb2c249aaa923b6db6d249b6d249924249fb6fa4f6f6dcede4da88333312041307c8fb18,0x124929224924109249248a249209209241144951c9224924919224a492492491248249041249161a6a48a24924a482092491249249249249224926412424926492424926492424925249224926490424927abab8b2b6a2378d5378d5755ddb33d8a10333313061409ca7358,0x6db69b64924925b65924821b6086db2892c224904905921b28951b6db2892496d925b6596d82000006db69b6ca2492492416db6909136db6c92496d965b6db6d96492492492492086d861b6db24925b0eb24925b6db24924924924925b6db6db6c92492492492496dd149249eaeae2cada88d6f88ea75bea788e2367d9f54cca1033331306140cd17358,0x20830db0a00826c34d260165a0c30805dc17755521775552aaa8000199d55419fd5555552aaa00006d85036c28492490d34992492434d2649249f2f2cceaccda88f4f4caeccada88322313071307ecc172,0x400112262c11a266819a2620112555411a55555555554000066819a555419a5555555000098b262d55526695552669555f2f2e4eae4da88f4f4caeccada88222213071307f43332,0x4d349a6d36d26dc6cb69989351a4ab2d34e355371b4ec4924924924924926d369a6d34d38dd2492492524924924924924936d36dc2492492524924926d369a8db6db6da4d4692ad351a4ab4d4692ac92492494db49b909249249d1f82e5382d1f54d8b54cca10eaeae2ccda883333140a1306ec1b32,0x17a87ea2555895548576ea4dbafa4112212031204f0635a,0x2f53f108555215562576ea4dbafa4112212031204f16358,0xfef9f59965956efffe55f5f955eafea955a95555fe5555ff5555ba55e7de64e6e6f5e2e3ea88222212041307c8f12b,0x26666b95bbe56657b576ea4765a44222212032203f0b1aa,0x4555126005555a2a255552655550855db6fa4665a5e44222212042204f033aa,0x4aa5126a9aaa92600aa55a255aa0855db6fa4dbafa4222212041204ea6159,0x26666a699ae56e57b576ea4656944222212032203ea6358,0x217ca0020155550001555400215401548957adbe914a6895256908122212042305e8e958,0x3d43f019215226566576ea45f5d9644112212032204d2a3d8,0x55aa66596655aa55550059aaaa55ae55aa55bb55fb6fa4ccdbccda88222212041305c8cbd8,0xaaa88a46155eaaaaaa885572aaabcc55555ffaaa55555f8955e2e2cada88e4e4e3da88222213051305c8732b,0x6db52492471b6186d84c16496936da9248db6e41036da2492db6a471c9249249238db0c36db8144492649249246db649264821249e2e2cada88e6edede6e3da88333313051307d0abd8,0xa22a9a4604002a955604aa6a9aa7e2aaaaaf3155e2e2cada885a6a5e44222213052204f06559]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cs30_3 : Covered 3 0 (marked 3 s30_3) := byD (by decide) (by decide) s30_3 (by decide +kernel)
def s30_4 : List Nat := [0xaaabba76c4aabff556c449229245248b6a249249249b8e1249e2e2cada886f7f5b44223313052204f0e558,0xa66a962484556a900484aaaaa556ce556aafbd55cadae2da88ebafa4222213051204f16159,0x2490db61b6436582480486086027286d90db64924b6d92480db65b6036286cb0db69b6c12496cb04860924a10055555557ff5555500155cccccbca88e7e6e6f5e7e3d288333213051308ba21d9,0x2490db61b6436582480486086027286d90db68924b6d92480db65b6036286cb0db6db6c12496cb04860924a10055555557ff5555500155cccccbca88e7e6e6f5e7e3d288333213051308ba23d8,0xfeeddd99a57afea955ddedfaff55ffa955a9ffffff55ee55fb6fa4ededede1da88222212041306d1722b,0xfbbbeaae7b8db6d369269a8db4d34916d371c4914db2496e349a249eb6fa4d1d2c9e390233312041305d1f22a,0xa66aa62486aaaaa55486556aa006ce002aafbd55cadae2da88ebafa4222213051204e86959,0x6db6db6596da2a49246c94594086db6c92499228a49242492594086db6892496db6a492424926449a6db6db6db2492649249234c9249eaeae2cada88eaeae2d2da88333313061306f0e15a,0x3aa153153155738bfff6ea4ff5fa4122112031204d0bbc2,0x34415c15c1550c23fff5da4ff5fa4122112031204b8a9c3,0x3281553081531533fff5da4ff5fa4122112031204b97303,0x3d41554c215cd5cffff6ea4ff5fa4122112031204d1f342,0x3aa153153155738bfff6ea4ff5fa4122112031204d03bca,0x34415c15c1550c23fff5da4ff5fa4122112031204b829cb,0x3281553081531533fff5da4ff5fa4122112031204b9710b,0x3d41554c215cd5cffff6ea4ff5fa4122112031204d1f14a,0x136d48ea2da91dbdaa65e95555a84556988332222032203f5e811,0xeebffbbf55fbfba9bfbf55bfee55ee55eb5fa4eb6fa4222212041204f583a2,0x4144142414542514114151412152414414241457251411415171215265525566553367616716261853278772996644338944444444444444111111111111117477474747784711111111111111655255665533673633636383336387729966443389111111111111114444444444444411111111111111474474748444744444444343434411111111111111949949484a754944444444444443111111111111114444444444444311111111111111111111111111118488484848794711111111111111f3732c771dccbcdccbcbe8b98ddb54cca102ea27236a2624f229a4084444140e3307f5e310,0x226dc4a26e26d94626d3277b656c925ca8926676d6920e665884333322043203f46711,0x1c4d46e38da71881a4d46e324931881124c6d38da60001c8d14894da249264a6898a569086aa65e84333323052204eceb10,0x3bb80ed5015b80565575ea4559644222212032203d43f11,0x6a28d300068a8d30007222910002496a124996576e44a59644333322042203d7b111,0x75c7000d38e001d65900126324955aa44a5d644333322032203d7b310,0x1a89b0035116006af015b55556984559644332222032203d4bf10,0x80102414420080d02494522594428151180000002492490200202494522492498151180000002492496c36c324924924924992c8c4249249000000249249249249018118249249cecefaceceecda882a226a32229225a408333313083306ec6362,0x66330a6210c06e371c2602ca0e10ae249249aed75d6e371c2492490e10ae2492490000046db6db2492496a85536db6dc2492496db6dba2b145249249d1e3e9fee3e9e39025232231225a208333313083305ece162,0x49a6936e396ebaa49a2516e359ad55565a6e44566a84323222042203f59990,0x6e6e72c72cae6eff5b5796449e2232122042102e6b990,0x4dc2524dc4dc2494dcaa65aa559a55fbfda4965684332212042203f5e062,0xfff95f9e2ae2122121022102e2b991,0xbebffbbc55a9fb00afbf55bc5555ee55ebbfa466666e44222212042204f5c390,0x49a6d36a3a6fba94da2916a399ed55d77fa4566a84323212042203f58991,0x49a4d369271c2496d344971cbf6555a95555ee55eb5fa46a566e84332212042204f5e222,0x8a391c4e291c8a465b24900025191c48a91c2994514e2249555eaa446aa66e84333322042204eccb90,0xafefbbbafbbeefb556fb556eebbaa9afd55afd55e4d2ccda88eb6fa4222213051204f4e81a,0x69a6a34cdd4b4d131aee6575ea4665a84323212032203e589aa,0xafefbbbafbaaafb556fb556a9bb800afd55aa955e4d2ccda88eb6fa4222213051204f4e898,0xbeebebbebe556aabbc00aa6be556bebed55aa955e4ccdad288eb6fa4222213051204e5c1aa,0x2a4c69d22050a12814c093204c9d2814c8506944812a346813a1508530144813a14ab71a75a8142856853024c81327568532141a51205c8d1a04e8542158851204e85723c69d1a050a122158895205a9d2215485029448122346815a15c812a144816a14c9d2ad5a8982a54893a44a892af5e8d22549992244c942844a902a448912844a900a0c28102140810204081020408102040b96e65ab532b56b52aa4ab522d56b52aa42830a0408102040810204081020408102447a91a35e912235c8d4a35a8d223528d020408102040810204081020408102040993a55ab513054a912748951255ebd1a44a9f3254e9b2a4ca972a64c992a4ca951a04585022418102040810a1408102040812a7cc953a6ca942a5ca993264a942a5468116140890604081020428502040810205cc332e609b72b5c977265e9972b5c9562041810204081020408102040810204081328d899428cc9932e4cc53a84c99330488502040810204081020408102040810204e9d3064d953264c952a54b953264c942a1408102040810204081020408102040813a7589936e4c9932e4ab92ee4c9932b4a810204081020408102040810204081020609d2af4d9152a4c9172458917aa4c917204081020408102040810204081020408184391b9a4885a910e44c6911a514481112064429111ee44091218248491111144391120644291106240080426c201d0496c20190431c20150c008777745136307f4e11a,0x60868870b81a849556984ae2223322032102bc6519,0xa64dcb56e2ae2122221022102bce518,0x56a76a8aaae5aa26db56ab0924daa22492dc6eab6b75a56aa4925d6d9249dad2e1da885a665e44333313052204e46b1a,0x3c73411003df35d3083e77e31d33f57f57f575da4eddbecc9da88222212031306b97119,0x3c73411003ef35d3083f77f31d33f57f57f575da4eddbecc9da88222212031306b97318,0x44144406415545912d9000015550cc15555556d900001555a2215555556b88555400055555550b81555cacadeecd9ca885896a78952569082222130723065ce12b,0x6d465449b8186d425248b00025265448b8185a55af5555555e8466666e84333222042204f4c598,0x6a24e351c6a46d46626a24d24928d47234932492524916a48c92496a46d24926a24c924949248924951a909249e1dbeae2da88cae2cada88333313061305f4899a,0x2b8eb8936d46e042c8ea44a44940000a24b8db2892e04112912498dc849264a6894a56a08aa766e44333323052204f4a998,0x124e249b895a95a492e224b89556b579e645e965e84323212032204e60b9a,0x1329245a6926d988928a49a24a2d98afa695a5bea5695bab5554a689a2569085a665e84332223052204e5e12a,0x5182d09ab760d1d2d08ab249d5665e84ad23333220421021e2b99,0xadcb4656e2be21222210221023e2b98,0x71269a8a24e26a271269a48924800024929a8924d26a26926492624e1249c9e4d2da88eb6fa4333313051204e44b9a,0x1c50a68a08020001c70a68a68080061c51b6e51532e515b69268925b8c9255e5d6a129b5928956a08333322042305d1f151,0x2351169108020002391169168080062352372c15a2ec17fea957fd5659597a129b5928956a08333222042305d1f350,0x1186135154d05174005146104585504d02986136954d06974004d35d04176904500d75d24da4504d94004d25d045a5104502197145564d26d540455559455659451241145241149241041a6db59a6d659a6984114504114104104135146135186d34d141041041041041041865c51559349b5501d55565d55965d55534514934524934515d55565d55965d555241045241145241071a69571a55571a69041041041041041061659a6167576165914924114904114505975d559755559651149241149041145055659a55669a55565041041041041041055965455c51455b4d04104104104104107104d205d205e12a7104d205210a21197104d1051004042ec201d048ec1019041dc20150c0086666440b63079c6353,0x136d48ea2da91dbdaae5e95555a84656988332222032203f5e850,0x666111019b8c64cee69b3895f95a55dba915b9714956908222212032305d03bd1,0xeee2220165d6182c862bacb65b0d0449b6125b449dba915bd714956908233312032305d0bbd0,0x33d46bb8aaa153c259e6bb8249353c2161d5d5d9dd1d95d1d1f7d7124979c649258c64d8c969089eae6e843343230522049ce558,0x65b2cb6582c96592c865b2cd6582c9a592c891492291086e30a858d9376a9106dc6db6d924a249249aee75daea24a249249914922910513ca2511d9376a9101112111111113334333333321112111111113534535335333134131331311111111111116378363463536dc6dc6db24a24a2496dc6dc6db24a249249249249249aee75faec2492492495655415baaba5495655415875655415324102ea27236a2624b229a4083343240c33079d6159,0x72472495986186a92d8ebb73d2beb46e36e391b8db8a48e38eb90924924992c72495b8db6dc6db6e36db6db6db24924944924925124924926dd75d7e6db6db8d2492492cf4afad24b63aed249249249249249cf4afad092492495585545185545985545765546324105296a927e3529083333240a2306f43872,0xeeff959e2ae2112221022102f06751,0x1a21a21c8e4a955696849e2223222032102f0e750,0x3cd1c40403ed7ec35c3df1d70c23f57f57f575da4eddbecc9da88222212031306b829d9,0x3cd1c40403fd7fc35c3ef1d70c23f57f57f575da4eddbecc9da88222212031306b8a9d8,0xa2a22828a18a0861461051729425d937012492494924923249a48c924924cbb26e049249252492490924924d55355371dddc12492490924924a4924929a67a66492492754ccb54ce317cdb54cca102522a239a2524083333140933055c6b19,0x90c4dcc911d8d8991dc858505c955111515490c61d4a561990e694444444444ccccccccd9999a999955111515444444444561990e694cccccccc99999999944444444451111111120ce0d4e0d19d2e5d2d999999990444444444cccccccc911111110daa9a9a9a444444444732e1354ccb14ddb54cca1025a2aa3e229225a408444414093306ece950]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cs30_4 : Covered 3 0 (marked 3 s30_4) := byD (by decide) (by decide) s30_4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
def u30_0 : List Nat := [0xe4cc0d100d100208c0c08c880d1cc12880e8c124cd10c1211000d524009c15a880e415a815a8819cc0c081a40d1d02008201012901e888a888a888a888a01c1c641c64441c1c241c1c241c64286444281c64281c1c001c1c281c28441c24441c1c481c28682868441c1c281c1c004120824f4e710,0x1e1d558c1150000415d0158c1150000191498194cd080000021801d400d000001e1c1e1819dc00001e2419d8115c0001c21dc21d81d888888888888888881c1c481c1c641c48241c1c241c64281c64281c1c241c28001c1c641c1c681c68281c48681c68281c1c441c64244868004120c249c6559]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cu30_0 : Covered 3 0 (marked 3 u30_0) := byN (by decide) (by decide) u30_0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
def V30 : Nat := 0x200284000000008800000000008a813c8a85008a8502039601898300000000f858209a58049010000000008884208a48008884aaaaa6008884000000145558000000515510041095000000000000000000000000000000000000000000000000000000000000000201000000000000000000000000000810000201000000000000000000208004020202000000000000000000041080010101000000000000000000000204000000000205000200000204000204248a85000205000a84000200008a85000000008a8002030200098700020500fa50000205038211038201000a84208a44020a86000200008a85000204140599010105001285000200000000000810000000000000000000000000000810000810000000000000000000000000000201000000000000000000000000000000000000000000000000800820008004000000000000000000400410001080000000000000000004200000000004000000000004000004208884000004008884000004008884000000008884021296008884000004208208000004849859008004008880000000008884000000008880000004104108008004515594000004000000040000000000000000000000000000040000000000000000000080000000000000000000000000010101000000041040000000000000400810000000082040000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000248b87209a58000000000000000000248804000800000000000000200285000000240387000000000000000800209248000000000000000000208804082b82208086000000000000040080104417040080000000000000000000000201000800000000000000000000000000000000000000000000248b87000303000810000000000000209a58000201000800000000000000000000020302800810208004000000000000010103400800000000040080000000000a11000000200000000000000000000800000000208004000080000a01000000000303a20201050281000000000200000000a00810440800208004820b22b080002000002408840000000005134c0080241094000080000000000000000a11000800000000000000000000000a10000800000000000000000000000b03800800400010000000000000000000000000000000000800800c00a28b26000800000810000000400030041593000810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000810000000000000000001241295000201000000000000000c30000810049c7900000000000000800800800820c008000000000000041040041040043040000000000000000000000000000000000000000000000000000000000000000000000000000000000201000201000000000000000000000000000810000000000000000000000000208008208008000000000000000000041040000000041040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000001000000000000000000000000000201000810000000000000000000020001000000008008000000000000010201000000000000041040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000201000000000810000000000000000810000000000000000000000000208008000000000810000000000000041040000000000810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000211000000000000000001000000000a11000000000000000001000000000000000000000000000000000000000313000000020200010001000000e20215030200000000000201000001c51a91030001000201000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000201000201000000000000000000000000000201000000000000000000000000000000000000000000000000000201000000000000000000000000000201020201000000000000000000000201010201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000a11000000000000000000000000000001000000000000000000000000000000000000000000000000000000028009000000000000000000000000051241000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000810000000000000000000000000000810000000000000000000000000000000000810000000000000000000000000000000000000000000000000800810000820000000000000000000400810000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000008000000000000000000008000000000000000000000000000208008208008000000000000000000000000208008000000000000000000000000000000000000000000000000208008000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000040000000000000001000000000000000000000000000041040000000041040000000000000000000000000041040000000000000041040000000000040000000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem E30 : Covered 3 0 V30 := mergeCover (cover_or (cover_or cs30_4 (cover_or cs30_3 (cover_or cs30_2 (cover_or cs30_1 (cs30_0))))) (cu30_0)) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3000 : passes 3 0 V30 0 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3001 : passes 3 0 V30 0 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3002 : passes 3 0 V30 0 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3003 : passes 3 0 V30 0 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3004 : passes 3 0 V30 0 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3005 : passes 3 0 V30 0 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3006 : passes 3 0 V30 0 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3010 : passes 3 0 V30 1 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3011 : passes 3 0 V30 1 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3012 : passes 3 0 V30 1 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3013 : passes 3 0 V30 1 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3014 : passes 3 0 V30 1 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3015 : passes 3 0 V30 1 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3016 : passes 3 0 V30 1 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3020 : passes 3 0 V30 2 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3021 : passes 3 0 V30 2 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3022 : passes 3 0 V30 2 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3023 : passes 3 0 V30 2 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3024 : passes 3 0 V30 2 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3025 : passes 3 0 V30 2 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3026 : passes 3 0 V30 2 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3030 : passes 3 0 V30 3 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3031 : passes 3 0 V30 3 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3032 : passes 3 0 V30 3 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3033 : passes 3 0 V30 3 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3034 : passes 3 0 V30 3 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3035 : passes 3 0 V30 3 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3036 : passes 3 0 V30 3 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3040 : passes 3 0 V30 4 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3041 : passes 3 0 V30 4 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3042 : passes 3 0 V30 4 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3043 : passes 3 0 V30 4 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3044 : passes 3 0 V30 4 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3045 : passes 3 0 V30 4 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3046 : passes 3 0 V30 4 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3050 : passes 3 0 V30 5 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3051 : passes 3 0 V30 5 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3052 : passes 3 0 V30 5 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3053 : passes 3 0 V30 5 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3054 : passes 3 0 V30 5 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3055 : passes 3 0 V30 5 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3056 : passes 3 0 V30 5 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3060 : passes 3 0 V30 6 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3061 : passes 3 0 V30 6 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3062 : passes 3 0 V30 6 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3063 : passes 3 0 V30 6 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3064 : passes 3 0 V30 6 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3065 : passes 3 0 V30 6 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3066 : passes 3 0 V30 6 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3070 : passes 3 0 V30 7 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3071 : passes 3 0 V30 7 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3072 : passes 3 0 V30 7 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3073 : passes 3 0 V30 7 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3074 : passes 3 0 V30 7 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3075 : passes 3 0 V30 7 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3076 : passes 3 0 V30 7 6 := by decide +kernel
theorem d30 : Done 3 0 := assemble (by decide) E30 (by
  apply eight
  · apply seven
    · exact w3000
    · exact w3001
    · exact w3002
    · exact w3003
    · exact w3004
    · exact w3005
    · exact w3006
  · apply seven
    · exact w3010
    · exact w3011
    · exact w3012
    · exact w3013
    · exact w3014
    · exact w3015
    · exact w3016
  · apply seven
    · exact w3020
    · exact w3021
    · exact w3022
    · exact w3023
    · exact w3024
    · exact w3025
    · exact w3026
  · apply seven
    · exact w3030
    · exact w3031
    · exact w3032
    · exact w3033
    · exact w3034
    · exact w3035
    · exact w3036
  · apply seven
    · exact w3040
    · exact w3041
    · exact w3042
    · exact w3043
    · exact w3044
    · exact w3045
    · exact w3046
  · apply seven
    · exact w3050
    · exact w3051
    · exact w3052
    · exact w3053
    · exact w3054
    · exact w3055
    · exact w3056
  · apply seven
    · exact w3060
    · exact w3061
    · exact w3062
    · exact w3063
    · exact w3064
    · exact w3065
    · exact w3066
  · apply seven
    · exact w3070
    · exact w3071
    · exact w3072
    · exact w3073
    · exact w3074
    · exact w3075
    · exact w3076)
def s31_0 : List Nat := [0x169ac0155ac01556801695403fff6936da4222212041203d7888b,0x20c3cf3ebae64111111021203b9460f,0x1cd18900938d2ce15fd5a80f95a55035da4cbccc9da882222120313051a7a5a,0xdb0b28d88960b084e0d88d88db0d88ba8d50db6249db6b6d9246dbdb5b6c249923249923db7da4dddadddcda883333120413061a735a,0xb688e0b487188c84e0b48b48b68b48960b10b6d249b6d9246db6dbb6c9232496da249923db7da4dddadddcda883333120413061a774a,0x28110028a2882a54002a015035da4ffdfa42222120312045a7a0b,0x7ef9e722fb554005579e001fb555c8dacae2da88765a44222213052203f5c286,0x1b85229002f555015aaf0092dc24a6fada465965e44322312032204d5c287,0x5a6b0000555a00005a555a006b556b00fffda4efbe64222212041204d5c447,0x8a0c98fa9d212121102210278588f,0x624024ab856d039540d76935da42222120312033af81a,0x1cd18900938d2ce15fd5a80f95a55035da4cbccc9da882222120313053a7a1a,0x20c30f3ebae641111110212037aa10f,0x248d889289484e0d88d71d88922b90249db1924d706db249249ba8249923db7da425c39c31c25a20833331204330538795a,0x2ca3522582c213835236c3522ea3540926daedb6489b6edb092648492648f6df6915a6695c569083333120423053a715a,0xb688e0b487188c84e0b48b48b68b48960b10b6d249b6d9246db6dbb6c9232496da249923db7da4dddadddcda883333120413063a7742,0x20c30f3ebae64111111021203b828cf,0x680bc0e2fbfada49d2221212032102ccd887,0x34001c069a01a680eb693ae64212212031203d54647,0x20c30f3ebae64111111021203b8388f,0x8ca098fa9d21122110221029950cf,0xdb0b28d88960b084e0d88d88db0d88ba8d50db6249db6b6d9246dbdb6b6d249924249924db7da4dddadddcda883333120413061a7353,0xb688e0b487188c84e0b48b48b68b48960b10b6d249b6c9246da6dbb6d9242496db249924db7da4dddadddcda883333120413061a754b,0x1cd18900938d2ce15fd5a80fd5a95035da4cbccc9da882222120313051a7a53,0x3281951422581503f035da4ffdfa812211203120419786b,0x169ac0155680169ac01695403fff6936da4222212041203d4ce83,0x7eddae79c855555e7800bed5555400555da555c8dacae2da88db6fa4222213051204ecca16,0xdb0b28d88960b084e0d88d88db0d88ba8d50db6249db5b6d9236dbdb6b6d249924249924db7da4dddadddcda883333120413063a7153,0xb688e0b487188c84e0b48b48b68b48960b10b6d249b6c9246da6dbb6d9242496db249924db7da4dddadddcda883333120413063a7543,0x8c9098fa9d2112211022102b9c08f,0x3c91803ff3cb3e57803db15035da4ffdfa422221203120478f82a,0x28110028a2882a540029015035da4ffdfa42222120312047a7a0a,0x20c30f3ebae64111111021203b9a10f,0x20c3cf3ebae64111111021203b9c40f,0x8c9098fa9d211221102210299d08f,0x1ad692169540169ac01695403fff6936da4222212041203f61c83,0x28110028a2882a54002a015035da4ffdfa42222120312045a7a43,0x84181c04992490c0f1546661398d76935da43333120312039a91da,0x388860c703088704e0249924c71249db6924c70870db6c70934ab8db5388249923389798db7da4c9caddccda88333312041306981bda,0x20c3cf3ebae6411111102120399d40f,0x20c3cf3ebae6411111102120399560f,0x26fd9915fbb02efd5915555bb6ea4767a5e44222212032204e8cb83,0x7ef9e76800bed555540055555768005579e55400dacae2da88db7da4222213051204d41ea3,0x84181c04991c90c0f1546661398d76935da4333312031203ba11da,0x388860c703088704e0249924db6249cf0924c70c70db5c70923ab8db43883899a2249798db7da4dbdadddcda88333312041306b819da,0x7ef9e7680055555768005579e55400bed5555400dacae2da88db7da4222213051204c7c543,0x28110028a2882a540029015035da4ffdfa42222120312047a7a42,0x3281951422581503f035da4ffdfa812211203120439782b,0x1cd18900938d2ce15fd5a80fd5a95035da4cbccc9da882222120313053a7a13,0x169ac0155680169ac01695403fff6936da4222212041203d48ea3,0x169ac0169ac01556803fc3fff6936da4222112041203cfca0a,0xfb9e8c659e8cfb550055fe00db7fa4557948222212042203ee6a0a,0x2e466229b45a00045a6a46624e46a355ff55ab00fe55aa5500ebeda4cbccc9da88332212041305c6f81a,0xaf1a4800afafaf8caa550000a9005500ebeda4ffdfa4222212041204cef80a,0x5a1a48006f5a5a2f9f8f550056550200ebeda4ffdfa8222212041204c5fa22,0xaf1a4800afafaf8caa550000a9005500ebeda4ffdfa4222212041204cef842,0x169ac0155ac01696803fc3fff6936da4222112041203d798c2,0x2cbb6a7a966b61c9392ea7adb7fa9eaebfeabb24936db2db749226db76db4924c9222493248f6b8b6b2a215a6695c56908333313052305c6f11a,0xb6ed1cb6d3938ec8cd49c96d395a72b6ed69ca59b58b3b6da4926db6c9256db6db6edb649242492db68924c923dae2daca88dddadddcda88333313051306c6f702,0x169ac0155ac01696803fc3fff6936da4222112041203d79702,0x169ac0169680155ac01695403fff6936da4222212041203ce9f02,0x2ac3c5b0a50fa965644212211022203ccdf02,0x5a6b0000555a00005a6b5500555a5500fffda4fbeda4222212041204f63382,0x5a6b00005a5a0000556b0000555a5500fffda4fbeda4222212041204ee9982,0x1891856d039958555e35da47579442222120322037c598a,0x169ac0155ac01695401695403fff6936da4222212041203d7850b,0x21a8cb5c9493249a49ccb5efd5db3fe1b73ffafb6935da4333312041203d603d3,0x950950aa059afa695944222211022203d152c7,0x30c3cf3ebae64111111021203d15647,0x30c3236499248e199eaabccc2f3dba935da4333312031203d283d3,0x27190bd8e26198e51b249923db6249db6923d8e98edb6d8e924bd7db62712719242496f3db6fa4cbdaddccda88333312041306d08bd3,0x30c30f3ebae64111111021203d0aac7,0x3776664066e77bb95fd5a80fd5a95036ea4cbccc9da88222212031305c2f853,0x999019aae9bb02e640dba939da4222212031203c27a53,0x30c30f3ebae64111111021203d13347,0x5a6b00005a5a0000555a0000556b5500fffda4fbeda4222212041204ee8856,0x5dd80af605ca81f8d7a935da4222112031203d7b310,0x77701daa02b701f8d7a935da4222112031203d4bf10,0x77759daa02b759f8d7a935e68222112031203f59990,0x5ddf6af7ddca81f8d7a935e68222112031203f5e850,0x3bb8056e03b540d7a935da4202212031203c6ce13,0xeee02de4056e03b540d7a935da4222212031203c54e2b,0x3bb80e6d015b80ed5035ea4559644222212032203c62e2b,0x3bb80e6e015b80ed5035ea4559644222212032203c6ae23,0x395da79eed9d9ee97ec00005555795da55557a5fb0000155555555555556767800005555555557deed55550000344c5b54e0b54ddb54cca10cacccbca88222214091305d79883,0x20c38f3ebae64111111021203b943d8,0x30c3cf3ebae64111111021203d1d3d0,0x20c3cf3ebae64111111021203b9421f,0x34001c069a01a680eb693ae64212212031203d443d3,0xb482489289484e0b6d948948924b90928249924b746db249249b6b249923df7da434b24b32324a20833331204330518f95a]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cs31_0 : Covered 3 1 (marked 3 s31_0) := byD (by decide) (by decide) s31_0 (by decide +kernel)
def s31_1 : List Nat := [0x30415500238038e36da4ffefa412111203120418f8ea,0x3ca1803cf3cb3faab03ea95039e64ffefa42222120312041a7aca,0x2800402aa2a22a000029015036da4ffefa42222120312041af8ca,0x2d21b61b81c21382db6d22d21b6e542db1b6db6e4a1b6c925b6a48092648f7df691e358d635890833331204230519f94a,0x20c30f3ebae641111110212039aa0cf,0x20c30f3ebae6411111102120398235f,0x20c30f3ebae6411111102120358d11f,0x4909204884580009209249209246a04919232496d0000492924492249000df7da4dcdbdcda883333120413055af80b,0x20c30f3ebae6411111102120398a15f,0x20c30f3ebae6411111102120358531f,0x20c30f3ebae64111111021203583b0f,0x5a6b0000555a00005a5a5a006b556b00fffda4efbe64222212041204d5c217,0x5a6b0000555a00006b556b005a555a00fffda4efbe64222212041204d4c1d3,0x5a6b0000555a00006b5a6b005a555a00fffda4effe64222212041204d4c5c3,0x5a6b0000555a00005a5a5a006b556b00fffda4efbe64222212041204d5c057,0x20c3cf3ebae64111111021203b8445f,0x20c3cf3ebae64111111021203b84657,0x20c30f3ebae64111111021203b842d7,0x830f3ebae641011110212037a508f,0x20c38f3ebae64111111021203b941cb,0x20c38f3ebae64111111021203b941d9,0x20c38f3ebae64111111021203b943c3,0x20c3cf3ebae64111111021203b9405f,0x20c28f3ebae64111111021203b845cb,0x830f3ebae641011110212037ac08f,0x20c30f3ebae64111111021203b8429f,0x20c28f3ebae64111111021203b8c5c3,0x20c30f3ebae64111111021203b8231f,0x30415500238038e36da4ffefa41211120312043878ea,0x3452403cd3ce3f56a03fe36da4fa5e6e442221120322043a7ac2,0x2800402aa2a22a000029015036da4ffefa42222120312043af8c2,0x2d21b61b81c21382db6d22d21b6e542db1b6db6e4a1b6c925b6a48092648f7df691e358d635890833331204230539f942,0x20c30f3ebae64111111021203ba20cf,0x20c30f3ebae64111111021203785317,0x20c3cf3ebae6411111102120399505f,0x20c30f3ebae64111111021203983357,0x20c30f3ebae6411111102120399314f,0x9206d89086c06084e09089089239086da8109242499226db9006db9246db249000249924df7da4dddcdddcda8833331204130619794b,0x9206d89086c06084e09089089239086da8109242499226db9006db9246db249000249924df7da4dddcdddcda88333312041306397943,0x20c30f3ebae64111111021203b8a11f,0x20c38f3ebae64111111021203b843da,0x20c38f3ebae64111111021203b847ca,0x20c38f3ebae64111111021203b8c1da,0x20c38f3ebae64111111021203b9c1ca,0x66225245a0006e46626e46a3ff55aa00fff0fbeda4fa5e6e44332112042204c6f883,0x30415500238038e36da4ffefa412111203120418f8ab,0x2800402aa2a22900002a015036da4ffefa42222120312041af88b,0x20c30f3ebae641111110212039ab08f,0x20c30f3ebae6411111102120358435f,0x30415500238038e36da4ffefa41211120312043878ab,0x2800402aa2a22900002a015036da4ffefa42222120312043af883,0x20c30f3ebae64111111021203ba308f,0x20c30f3ebae64111111021203784357,0x1d55903f77fbbe56903fe36da4fa5e6e44222112032204c2f88b,0x30c30f3ebae64111111021203d0d09f,0x59a5ab9af00000055555559a00000055559a5ab0000009af59a5559af000e4e4daecda88d4d4e3d188222213061305cc4357,0x34001c069a01a680eb693ae64212212031203d543c3,0x20c28f3ebae641111110212039855cb,0x20c28f3ebae6411111102120398d5c3,0x4909204884580009209249209246a04929242496d0000492924492249000df7da4dcdbdcda883333120413055af843,0x20c38f3ebae641111110212039951cb,0x20c38f3ebae641111110212039953c3,0x20c30f3ebae6411111102120358c15f,0x1ca1803c73cb3faab015a95039e646e5e5e442222120322041a7a8b,0x20c38f3ebae6411111102120398d1da,0x20c38f3ebae6411111102120399d1ca,0x20c38f3ebae641111110212039853da,0x20c38f3ebae641111110212039857ca,0x20c3cf3ebae6411111102120399521f,0x3452403cd3ce3f56a03fe36da4fa5e6e442221120322043a7a83,0x20c30f3ebae64111111021203b8350f,0x20c30f3ebae64111111021203b9310f,0x20c30f3ebae64111111021203b83317,0x925b9249b48969171d00002492d925ba496e924b5a966924b5249224925b4a400001556aaaaad554003afaf8f8f2a21e358d6358908333213062305ce7a0a,0x66225245a0006e46626e46a3ff55aa00fff0fbeda4fa5e6e44332112042204c6f8c2,0x169ac0155ac01696803fc3fff6936da4222112041203d7870a,0x59a5ab9af0005555559af00055559a5ab00055559a555000e4e4daecda88df7da4222213061204cf8b0a,0x9a9eab8c559e558c5555ab00fff0fbefa45e566e44222112042204ec6b0a,0x169ac0169540155ac01695403fff6936da4222212041203cc1f2a,0x925adb92435362060c49c96435486a925b21a9b6dc0ab92484926496b6da905adb6e49236d924920010924c923e2e2daca88dddcdddcda88333313051306c5fb02,0x25148949329270000000001555555668000000924925148a49c0000000005555555ab555000ededdae2da88e2e2daca88323213061305ee1b82,0x30c30f3ebae64111111021203d2a2c7,0x30c30f3ebae64111111021203c8bb07,0x30c30f3ebae64111111021203cab307,0x30c30f3ebae64111111021203d0a15f,0x30c30f3ebae64111111021203d03357,0x28a12481144145845900002490492492488a2000035102493249124912494d400001248c9232492d3409248000cbcccbca88e3e4e5e3da8833331305130619f86a,0x10a8441800a8a9a8002c00aa55880055a9205500db7da4dadbdcda8822221204130578786a,0x4aa512600aaaaaa003b00aa55a20055aa085500db6fa4dadbdcda88222212041305c8fa23,0x3283f03543581d755335da4ffdda41122120312049ab1ca]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cs31_1 : Covered 3 1 (marked 3 s31_1) := byD (by decide) (by decide) s31_1 (by decide +kernel)
def s31_2 : List Nat := [0x3283f03543581d755335da4ffdda4112212031204ba31ca,0x5450104458550050548855545520005555885500db7da4e4e4e1da88222212041305b9f80a,0x3d43f01d11d237dd5cf6ea4ffdda4112212031204d2a3c3,0xff3f4fc18486060003fe554b0556c800000ffffcff4005572c003fd55555fc3f0fd4b0cacccbca88f6f6f6e9e3e288222213051307ba205f,0xfc7ca8b4682418ff55aaaa550003fcb4bcfcb4bc38ffffab55ab5503f7efa4f6e6dcdde4da882222120413079a85cb,0xfca8bc682418ffaaaa550003fcbcfcbcbc38ffab55ab5503f7efa4eddcdddcda882222120413069885eb,0xf454d4a49000ffff00d4f4fcd4f8e0ff5555aa5500df7da47915c575a456908212212042306ba05cb,0x3d152924003ffc03f3d3d3e3815556a954037df693e358ea358908212212042305b885e3,0x20c38e04e3fe36da4d7ed681111120312047859ca,0x3e2a2924002a6a9540003f3e3e3e38156aaa954037df692a358d63589082222120423059815eb,0xf4a8d8a4900055aaaa550000d8f8fcd8f8e0ffaa55aa5500df7da46915c57564569082222120423069a95c3,0xa854a4504000a8a4a8a4a080aa5555000000aa5555005500df7da4eddcdddcda882222120413065a714b,0xa854a4504000a8a4a8a4a080aa5555000000aa5555005500df7da4eddcdddcda882222120413065a7343,0x3d152924003ffc03f3d3d3e3815556a954037df693e358ea358908212212042305b815e3,0xf454d4a49000ffff00d4f4fcd4f8e0ff5555aa5500df7da47915c575a456908212212042306ba15c3,0xa854a4504000a8a4a8a4a080aa5555000000a95555005500df7da4eddcdddcda882222120413067a714a,0xa854a4504000a8a4a8a4a080aa5555000000a95555005500df7da4eddcdddcda882222120413067a7342,0x20c38e04e3fe36da4d7ed68111112031204784bca,0x59a5ab9af0005555ab59a0005555559af00055559a555000e4e4daecda88df7da4222213061204d63e0a,0xabd5aa794842000abe9eabe9ea3e0caa9555540200000aa5555540055400e2e2daca88eddcdddcda88222213051306cef10a,0xabd5aa794842000abe9eabe9ea3e0caa9555540200000aa5555540055400e2e2daca88eddcdddcda88222213051306cef302,0x59a5ab9af00059a5559af00055559a5ab00055559a555000e4e4daecda88df7da4222213061204cf9b02,0xaa5599444000aa99aa998880aa5555000000aa5555005500fb6fa4eddcdddcda88222212041306caf303,0x8a30596229028a08a10cb2228816506500000238d471892471c80924c5088a21144000044c071c24925450124971c0db6e492124951300000924b6db2493249092492492492db6c9248000cbcccbca88e5b54cdb53e1b98ddb54cca1033331305140ab97843,0x7f9fa2a95656968000db64924b6c98e30492000038806db6db64924a49249251c4000036da24924925248b8e0249200032f332f2a21765996cab15b58908233313052307b878ca,0x8a30596229028a08a10cb2228816506500000238cc71892451c80924c5088a21144000044c071c24925450124971c0db6a491924951300000924b6db2493249092492492492db6c9248000cbcccbca88e5b54cdb53e1b98ddb54cca1033331305140ab9780b,0x84c20c32032180c87886480c73097ee21921f279e130c249249249f279f3db024924c861924927f3e92491ecf0ffffcc87824924c32124924c878249255978ccdddaccda88ecdae6deecda8833331306130758895f,0xcea40005554502054555588005555205500db7da4dbdbe1da88122212041305b8f81a,0xa0a0ccfa9d2221111022102c78aa3,0x4d26dc4d269b4da6e44db8620000000010420000004da6e44db8624d269b4924924db8620000000020834924924924924d269b4da6e40000000100000000004d269b4924924d26dc249249000080249249000000fcf2e4fcf2ecda88dddde6ecdada88333313081307c47aa3,0x552a8a9150a814444000556aa55400a815500000556a9aa15555400a2000a92a9556a4556a055620cccccbca88eff6f6eff6ecda88222213051308b9111f,0x1a038680e3ada49d2212112032102d59e22,0x556aaa6544a215141000556aa55400a215500000556aaaa95555400a8800a66aa556995568855608e2e2cada88eff6f6eff6ecda88222213051308d18357,0xb76ab347296e472ab3b6f6bb65665556222284885555222111115558dbeda4df7ea4334412041204c4795a,0xfbff97e7af5696edb5db4249b6bb6c7627666676276666863772721111666611119494fb6fa4dcdadcda88334412041305d605cb,0x34718900ff4d25e3e555b0057de15035da4e3ccc9e28822221203130539f82a,0x3c91803ff3fb3e57803db15035da4ffdfa42222120312047af80a,0xab05b0f3cfa56d644221111022203d7b80a,0x3f66603ffffbbfed503f56e036ea4ffdfa8222212031204c17a63,0x31c3622da31a2d22941ca36c4926db2da8927642db36c71c29436c31a2daf2609276dadb4926db49264937df691756314c5d54c56908333312042307b909cb,0x31c3622da31a2d22941ca36c4926db6dac927642db76cb1c29436c31a2db32609276dadb4926db49264937df691756314c5d54c56908333312042307b919c3,0x11211a19a28b00000028b19a55555528b00055555555522a222000fffffffc0eacceaccda88caeae3e3ca88222113061306ef1950,0x11219a11a28b00000028b55519a55528b00055555555522a222000fffffffc0eacceaccda88d1e3d5e3d188222113061306ccfb10,0x10420514810520d05000000c30c92492492492490c36c51450d050341424924145224924461deacceaccda88cdcddaccda88303313061306cec217,0x10420514810520d05000000c30c92492492492490c36c5145b6da6db6a6db6adb6bb6db000000d050341424924145224924461deacceaccda88cdcddaccda88333313061306d4889f,0x49a71248a4e20148de2492494516e39400006db70924a00001caed24925248a2492548dee9d1e3e9e398268ba33884333313063204ec4a56,0x54855a50840800255500000055555aa8f40855555a555a0feaeae2daca885a5a6e44222213062204f54383,0x6700401515515054023ff3181ff8be0cccccbca88d9dcdada8812111305130519f32a,0x6700401515515054023ff3181ff8be0cccccbca88d9dcdada8812111305130518f72a,0x28000a402024000a4292aa290000e12488090492402412490020aa408556a955400cccccbca88dadcdddcda8822321305130618fb1a,0x2a4aa29c9d0004920924924824926a20924924912496d40000155aa7f855400cccccbca88dbdbdcda882332130513051af85a,0x2a4aa29c9c000556aafe00000124924922492da80000249049229240924b500cccccbca88dbdbdcda882233130513059aa05f,0x9248209009208281015728249240000249252410b6da1555555140002c809249249240000249260900e5cae5e3ca88e4e4e3da883323130613059903eb,0xa0a0ccfadd2221111022102c7ca83,0x29aaaedaa7ac8556ab555550015555555ab80055555b6955b238b8b8b6a21626894a56908222213052305f5c216,0x6db0db01b0c30c84e50db6db6db6dbb680db6db6db6d86c30db6e08836da6d80db68924da28cccccbca88e4e4e3d288333313051305383be2,0x16da2da85aa8aa912ee15554d55555555548888a22142da85b6db5556db73c85b6cb6a36db0924ff38cccccbca88dcdcdbd288343313051305398be2,0x2da436d8b4a14a0000036db6db6492764c00002492db6f6c800000000db61b6cb6d82493930333332f2a23db56d5c56908333313052305781b17,0x73e6305555552a000003f030555555555280caececcbca885a5a6e441212130622045c4b8b,0x5515656968000924924924926e20000124936e324920000000249149229260924b880cccccbca88e4e4e3da8823331305130558585f,0x181a0006e0080e001feaaa067feaaffe0006580cb01961b6d86580000028034ff834554005540ccccccbca88dcdedcdddcda88223213051307988bda,0x301c2203e2ffc0015054554540002055414554145540ccccccbca88dadcdddcda881122130513069a87ca,0x301c2203e2ffc0015054554540002055414554145540ccccccbca88dadcdddcda88112213051306998bca,0x4515444180555558a00020955002205555555580dcc9dcda885a5a6e442222130522045cca1e,0xa00c30a50fa6a5644211211022203f5c446,0x154542848400055555aabc800155fc155000005555554155c8333332f2a2164592a356908222213052305785857,0xa92a8a424000155aa800f8000aabfa55400002a8aa6a855780cccccbca88dbdbdcda88222213051305b83857,0x1fa551e868000249249244926440000024932448000000000009241248a4902493100333332f2a229b56d5c56908233313052305781957,0xdb61b1c33c46d88c731b1631784bb86666611111666646666611111111118883166666c5e18bc0924e7886db78e636db75386636033332111116616011111666651111188350cccccbca88cfecc9cfceecda88343413051308781be2,0xaa2a0a2220b62aaaa28800440aaaa0aa801e6124924924924924c900cccccbca88e4e4e3d2882223130513057af302,0x90910c82484426090c10c01cb8426092490c80924c26092495500924c924909124924918000d9e1248e484c9222493248c924ffe0cccccbca88ecdaeddeecda8833331305130778fb02,0xaa2a0a928484000aaaa0556a400320aaaaa556aaf2000aa6a9557f055400cccccbca88ededdde4da88222213051306b8f8c2,0xaa2a4a4240002aaa964000380aaaaa557e0002a9557f855400cccccbca88e4e4dbca88222213051305b9f842,0x29e39c00073f7bf700ffffce280fffffffc0cdcddaccda88d1e3d5e3d18811111306130658794b,0x29e39c00073f7bf700ffffce280fffffffc0cdcddaccda88d1e3d5e3d18811111306130658f943,0xaa8a20a4481c000aaa000555f8800049249249248200000060281249224924000024926d145cdcddaccda88e4e4e3da88223313061305991bc3,0x658a602c80588d86dbb6d249004924a60ae9a60ae80a0308249759249758fbdfa4dadadcda883333120413059991ea]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cs31_2 : Covered 3 1 (marked 3 s31_2) := byD (by decide) (by decide) s31_2 (by decide +kernel)
def s31_3 : List Nat := [0x24904980c24130830b05380924c92424c24925b7849243090498649218489248aa8098493092493248c924b798cccccbca88dddddae4da883333130513069817ea,0xd920924365865904901b20120820b09ca3fdfd3fdfd7f4ff155fc3cc24924925b6d924900000000924b6dbb6da4925b2436496cb0d920924b6402492828333332f2a2365e1f65e1b87d9784cca103233130514095a0a5f,0x6d90db61b20322800004925b6d8000b6b00001b6c36db24920002d6036c96db2db60924c430cccccbca88dbdbe4da88333313051305993a0f,0x24f079209241e78279049a0f34134834b09ca3fff92792493fff8924db6db6d84925b7c5b6d2791fffc9f47fff24924f27fff9249b6dadf609a412493c904924f3c1348249279a4924aca0cccccbca88e1f65e1f65ca787d9724cca1033331305140a991a1f,0x91c9259a6ab487299a8e5b9b6cb6d92492db6ad7d80006db76db6df792496db76db666a4cd424933558924df1de2e2cada88cdcdcaccda88333313051306ccca17,0x6586682c86404e06dbb6d249000924668ae9668ae88802c8249759249758db7da4dadadcda88333312041305b991e2,0x920124824104100a70000024924925b60492455555550008815555400557cccccccbca88dbdbe4da88332213051305b817e2,0xf731002aa802a000400aaaaa00001e0124924920000924c900cccccbca88e4e4cbda88122313051305b9f302,0xdb61b3636cc6cc8cce12ee333836dbd9b1b3276db78b8666306666666632666663333388530666611111166665333321111199960cccccbca88cdd3cde3d288334413051306b8f702,0xd920924365865904901b20120820b09ca3fdfd3fdfd7f4ff155fc3cc24924925b6d924900000000924b6dbb6da4925b2436496cb0d920924b6402492828333332f2a2365e1f65e1b87d9784cca103233130514097a0a57,0x9241242243043189771249249012499249b3c249212499249b663fffc92192412480924d560cccccbca88e4e4e3e288333313051305788957,0x29aaae9eb680055555556da00155556ae55400556ab555550038b8b8b6a214c9314b52908222213052305c7c153,0x7b98801555555000200554000028000155556a055400cccccbca88e4e4e3da8812221305130578f942,0x7e1fe7898c000db61b6db6d86db7026000036db2493204000012496db524009248000cccccbca88dbdbdcda882333130513057af842,0x9241242242042204e51249249212490001ff82492490990812492a1449239213248c924ecc0cccccbca88e4e4dbd288333313051305788be2,0xdc4938d269849125c6494c370929149801556a540eba91ca5696256908333212032305ecea22,0x44945254d55649bda54eb4f449bda5249249b6db6d49bda57df7df49bda52492492492496eb6ebb6db6c73c73d249249249249492491249249b6db6dfeecdaecfeecda8826232228a35a208333313083305f5e10a,0x5515c5c1c0557ff5c1c024924925b6ca50024924924924b6e8cccccbca885d6d7944223313052204bde10a,0x44945254d55649bda54eb4f449bda5249249b6db6d49bda57df7df49bda52492492492496eb6ebb6db6d73c73d249249249249492491249249b6db6dfeecdaecfeecda8826232228a35a208333313083305f5e302,0xe7b1007c10555550028055555557f0cccccbca88ebafa4112213051204bde302,0x5515c5f170701555557cff1c02492db6db6c80004a00492492492492492dba333332f2a2162789da569082233130523057c6b0a,0x137114998924d061248925988925061b7092492524c0015556a95403efbe91ca5696256908333212042305eceb02,0xe7b10ffc10001550028055555557f0cccccbca88ebafa41122130512047ceb02,0xd7f10001550028055555003ccffff0e2e2cada88ebafa4122113051204f1115e,0xd7f10555550028000155a2000ffff0e2e2cada88ebafa4122113051204e81b1e,0xd7f10555550028000155003ccffff0e2e2cada88ebafa4122113051204e8195e,0x11211a19a18b10010018b19a55555518b00055555555511a112000fffffffc0eae4eae4da88caeae3e3ca88222113061306ef1942,0x1a038680e3ada4dd2212112032102d59f02,0x112459a051a458b00000000458b5555459a5555458b0000555555555555051a01120000ffffffffff00f2f2faecf2ecda88d1e3d5e3d188222113081306cc7b0a,0x112459a051a458b00000000458b5555459a5555458b0000555555555555051a01120000ffffffffff00f2f2faecf2ecda88d1e3d5e3d188222113081306ccfb02,0xe7b1007c0055555a81005555555680cccccbca885a6a6e441122130522049d91aa,0xe7b1007c0055555a81005555555680cccccbca885a6a6e44112213052204bd91a2,0xe7b1007c0055555a81005555555680cccccbca885a5a6e441122130522049dd18a,0x24924c3093092e33238492649212496db694b092492499249248dbcf124924924984924991ce2e2cada8826226231a25a208333313053305f19156,0x15694215ad0200ac92492492522520000a402455500156b00302b55555595a555c0fcaebe3e3ca88e2e2e2da88232213061305ec19aa,0x154562a85818055555aa6ac00155aa2a90018055555aa555ac333332f2a216258992569082222130523057c19aa,0x24949b6e424041b7252004000932492646e424925b6db6c06c000024925b6db00009b7250000000932492492492492636e424925801bcaebe3e3ca885a9a25a96256908333313062306ecd982,0x1128a4b65974aff72914f52bfdc222222222222224444444cccccca932929249249db6db257fba4924895fee11111111111111666666511111113663686f5ccccf5ccda8826226234a25a208343413073305ec1ba2,0xe7b1055555a800007c105555555680cccccbca88ebafa41212130512047c1ba2,0x10420514810520d05000000c30c92492492492490c36c51456db689249db6cdb6dadb6d36db50d050341424924145224924461deacceaccda88cdcddaccda88333313061306d4851f,0xaaa99aad8921000aaaaaaa955b3800aa955fbc0100000aaeaa556ab554c8cadae2da88edddedecda88222213051306c88b1f,0x904124924824020a8d800024924925b0c492355555554008215555400557f3e2e2cada88dbdbe4da88332213051305d085eb,0x2493098642c930c8e170b8e5fb12499246492492492499249b678924924924932492491ecf3fffc4924924c26124924c30924d52ce2e2cada88f6daf1f6ecda88333313051307c81b1f,0x799fffa393000db6db6db6db6db5034c00036db2493220800012496db720809248000e2e2cada88dbdbdcda88233313051305ca7a0b,0xa66aa6208612d55aa800b3803aa7ef5540000eaaaaaaa554cbcadae2da88dbdbdcda88222213051305d0aa1f,0xaaa88a4604002aaaa6a9f8800aabcc55400002aaaaa8855708e2e2cada88e4e4e3da88222213051305c8ca1f,0x7f588015555544002005540000280001555568855400e2e2cada88e4e4e3da88122213051305c87b0b,0x2db6daaab4a36d56a34cbf7555555555555553111112222188585a8d351a5248da51b6d99acadaadaaa24936db4924ffe7e2e2cada88cdcdccccda88343313051306c119eb,0x10420514810520d05000000c30c92492492492490c36c51456db689249db6d9b6dadb6db6db50d050341424924145224924461deacceaccda88cdcddaccda88333313061306d48717,0xd7f1055555003cc07c105555555680e2e2cada88ebafa4121213051204e819ab,0x55544aa54040155556aaa200055400aa40040155556aa55680e2e2cada88e2e2d2da88222213051305e8d983,0xd7f1007c10555550028055555557cce2e2cada88ebafa4112213051204f1614b,0x55576d24c4557fe004c464b24926b75c42224925b2c924bb5ddacae2da885e7e7a44223313052204f16343,0x74da592eba58249514b6cbdfb6da59eeba58249b7d249534eb6fa4268c627884333312043204e81ba3,0x8802a0a9809900002a400440040000aaa6aa9aaa5555022026455540880000a902a42aaa2a60a90aaa8a90000002002a2aaa5556aaa02a1555000155500033b3b376b736a2334ce365cdf34d9734cca10222213071409990bcb,0x24d06da09241b48b6904da2d24125836b04b62d6416d86d909ca0924db6d24924926db51249a6d24926db692492492db6ebb4b6dbb4916d22d245b48b6d96d20924da48b490db22d74dac86db52440db45b6b369049249249b6824925b62dac9b582492db64924bb68c9cccbca88def98def78e737de6b7be6376dd714cca1033331305140e3839ea,0x31d86d88d8e1b1824906c409201b12240440604e51b1c36246db59247b1800006c402493b122491d0a8db11b6d36d9edb0db1124876c46db29245b60360c6db6db6c492492492492493249092480002493249333332f2a2388e2b39ce736ce776ce754cca1033331305140bb8750b,0x31d86d88d8e1b1824906c409201b12240440604e51b1c36246db69249b1800006c402493b12249250a8db11b6d76da6db0db11248b6c46db39247b60360c6db6db6c492492492492493249092480002493249333332f2a2388e2b39ce736ce776ce754cca1033331305140bb8f503,0xcc03f0ff00000ffc0ff00443dd00100400000fffffff03f00ccfff7fff555555500000cc0000ff03ff3fff3fc3fff3ff0100fffcf7400002000ff03fc55543fc5557ffe0ff1555000155500c33b3b376b336a2387e2b65e1f65da787d9714cca1022221307140b983bca,0x24921965865921b24824901b2c86590092086c820905820b0139706d921b64924925b6c96d921b6d924925b6406db0092496d861b0e824925b6db24924924900000924900000924924925b6db000036db66c921b2c86cb2092496c921b2496cb21b24824925b208249250500cdcdcccbca88e2f86e1b69e2f6ae1b87d9784cca1033331306140c5a035f,0x924865961b2c865921b25824901b2f06590092086c8c0905820bc1397024925b6db2492492496db6c0000db6d80000249276db66db6f6db6db6d9b6486d925b65824925b6c96d921b6d924925b6406db0092496d861b0e86c961b2f06c961b2f024925b25824925b2f06c96092496c8c09249414e33737332f2a238ce2b8be2b69e336be2b87d9784cca1033331306140d9ab40f]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cs31_3 : Covered 3 1 (marked 3 s31_3) := byD (by decide) (by decide) s31_3 (by decide +kernel)
def s31_4 : List Nat := [0x4924228a08a24244884920245108a20124109102120a041421cbb89122245109144124929122244929144244884924a44084924987509224248914924649119224249214924648809240124919208241304924a492449248924900001249200001249224926492424927ffffcdcdcccbca88e2f86e1b69e2f6ae1b87d9784cca1033331306140c1af50b,0x49242492092421248092121240049021201040220a7289212248489242648889248e48484924524089200180d09244249219249249112492524800000249004924a40204924a492424924000024924000024925249224926db6dcdcdcccbca88d6758d6359ddf56c5b54cca1033331306140a197b0b,0x1269b6e26da6e449a4d36d36618800000000010420000000d366189a6cc3134d98624924922d36618924924900020834924924db69a6d249248a6da6e40000000000000000000036db6db69a6db8924924892492480000002492492000000372e0b62e0b74d8b54cca10dcdedcdddada88333314091307c67a83,0x65ab69af659a6aef0000000066aa66ab5555aaaa000000005555a99a5555a9af000000006aef6aef6aef55556aef0000e2f2e2fcf2ecda88d3d5d3d4d188222213081306d63287,0x65ab69af6aef659a000000005555a99aa9af55550000000066aa66abaaaa5555000000006aef659a55556aef6aef0000e2f2e2fcf2ecda88daddd4dad988222213081306ccc157,0x3f8e783683483c8a68358728ffcfffb6a2493c9b6d7d8b6dffe3c8b6c368ffb3c8b6c5a0249ffd249e78e79b6b249ef8db7da4defbdadadeecda88333312041308b839ca,0x24921965865921b24824901b2c86590092086c820905820b0139706d921b64924925b6c96d921b6d924925b6406db0092496d861b0e824925b6db24924924900000924900000924924925b6db000036db66c921b2c86cb2092496c921b2496cb21b24824925b208249250500cdcdcccbca88e2f86e1b69e2f6ae1b87d9784cca1033331306140c7a0357,0x924865961b2c865921b25824901b2f06590092086c8c0905820bc1397024925b6db2492492496db680000db6cc0000249276db46db6f6db5db6d9b6486d925b65824925b6c96d921b6d924925b6406db0092496d861b0e86c961b2f06c961b2f024925b25824925b2f06c96092496c8c09249414e33737332f2a238ce2b8be2b69e336be2b87d9784cca1033331306140dba340f,0x4924228a08a24244884920245108a20124109102120a041421cbb89122245109144124929122244929144244884924a44084924987509224248914924649119224249214924648809240124919208241304924a492449248924900001249200001249224926492424927ffffcdcdcccbca88e2f86e1b69e2f6ae1b87d9784cca1033331306140c3af503,0x49242492092421248092121240049021201040220a7289212248489242648889248e48484924524089200180d09244249219249249112492524800000249004924a40204924a492424924000024924000024925249224926db6dcdcdcccbca88d6758d6359ddf56c5b54cca1033331306140a397b03,0x111a0a1aa01111011a101a1a017410a1a707417041740234501aa11aaaa71aa11aaaa81111147442a7aa1111117aa714a740a1aa0aaaaa11a1111111a1aa01111077777a1a7044744528501111111111aa1a1aa1a1aaaa9aa1a011111744731111196390cacccbca88d9f85d9f89ddb11e1774cca1044441305140a7a0bca,0x4924dc924b6490d49241892135248061240b49009b0822d22e5ba484d52426a924354911aa4925b2426a4924924816a4805a186a392456c924b64925b248ad24924a4906c000092482d492494804b524929249242492480000c924920000424924a49244924936db6deaeaf2e2daca88d6758d6359ddf56c5b54cca1033331307140ac5f942,0x1b2cb2492596ca64965964924821b39e6582092416ce1890ca20e7939ad6db6c92496db689249249240000db6d80000249276db66db6b6db6db6d5b6596d92492496db2db6496d925b6db24925b6086d86092496db0db15d6cb2db2cb6ce79b2cb6ce79b2cb24925b39e6cb2c92496ce1892494179fabab8b2b6a2368f2fc9f33c9f2f6af27c7d97c4cca1033331306140dd2a647,0x3ff279fce36d269b4c2eb764fff279ffeb6d249b6c6fbb6cffffff279b6d36d279b6d534249fcffff249fcfb6d249fdfdb6fa4f5f5fef2f2e3f288333312041308d0abc3,0x7eddae79c855555e7800bed5555400555da555c8dacae2da88db6fa4222213051204ec8b16,0x5a485a00f05a48fbeda46d2221212042102ec8956,0x28030a50a50fa6a5644212211022203f63216,0x741821544518878441521574833445111114444688778111167777744446188781887877777188784887826859777777718711111774877718766376cacae2da88d9dadddcda88444413051306d489d3,0x169ac0155ac01695401695403fff6936da4222212041203d7a10b,0x3bb80a55015b80ed5036ea4d55644222212032203c42f2b,0x169ac0155ac01696801695403fff6936da4222212041203d7a303,0x169ac0155ac01696801695403fff6936da4222212041203d78313,0x2e466229b45a00045a6a46624e46a355ff55ab00ff55aa5500ebeda4cbccc9da88332212041305c6f813,0x1a69a6a003b57f0122496a0015b95036ea4db7da4323212031204d51e23,0x3bb80ed503b54056e036ea4d95a48222212032203d61e13,0x169ac0155ac01696801695403fff6936da4222212041203d78853,0x1ad692169540155ac01695403fff6935da4222212041203f63c42,0x2944402aa6a22954002a015036ea4ffdfa4222212031204caf80b,0xb6ed1cb6d3938ec8cd49c96d395a72b6ed69ca59b58b3b6da4926db649256db4db6edb6c9242492db6c924c924dae2daca88dddadddcda88333313051306c6f503,0xdb7f65db63d4b35b0e49c9763d6c7adb7fb1eaebfeabbdb6c49276dadb6e9246db6f6db5b6d24932490924c924dae2daca88dddadddcda88333313051306c6f113,0x3676564066e77bb95fd5a80f95a55036ea4cbccc9da88222212031305c2f85a,0x3d42655589921503f036ea4ffdfa8122112031204c1fa62,0xdb596cc71b23869712c71c71db6c71d6eab2db5249db6b6d9246dadb5b6c249923249922dbefa4dddadddcda88333312041306c2f31a,0xb6c723a698da661712a69a69b6da69b258aab6c249b6d9246db6dab6c9232496da249922dbefa4dddadddcda88333312041306c2f70a,0x9efb009e650055fb00fe5500db7fa4d95a48222212042203cfc14a,0xacc02b501c0a95ef6da49a9a44221212032203d0ba87,0xa50a50aa05aafa695944222211022203d1d287,0x2a44402aaaa22a54002a015036ea4ffdfa4222212031204caf843,0x3f66603ffffeff56e03fed5036ea4ffdfa4222212031204c87a63,0x30c30f3ebae64111111021203ca3347,0xdb6b65c7192ca6151cc71c71db6c71b75caadb5249db6b6c9246dadb6b6d249924249924db6fa4dddadddcda88333312041306c2f313,0xbb6924c7196586951cc71c71db6c71924ab2db5249db6923dae6dadb6924249b75249924db6fa46695c5755c56908333312042306c0fb13,0x30c3cf3ebae64111111021203d1d447,0x169ac0155ac01556801695403fff6936da4222212041203d7a80b,0xd7edd9e0001555ff7800055d5d9e00035fb5554000caf2e2caecda88d55644222213072203c50f2b,0x1ad69adad55ad556801695403fff6936da4222212041203f5680b,0x7ef9e7680055555768005579e55400bed5555400dacae2da88db7da4222213051204c7a943,0x169ac0155ac01696801695403fff6936da4222212041203d7a843,0x680e1a01a03ada49d2212212032102d4ae23,0xeee02eec056e03b540d7a935da4222212031203c55e23,0x3bb8056e03b540d7a935da4202212031203c65e13,0x5ddf6af7ddca81f8d7a935e68222112031203f5e811,0x77759daa02b759f8d7a935e68222112031203f58991,0x77701daa02b701f8d7a935da4222112031203d43f11,0x5a6b0000555a0000555a00006b556b00fffda4efbe64222212041204d5a307,0x5a6b0000555a0000555a00006b556b00fffda4effe64222212041204d4a11f,0x59a5ab99e00000055559a5550000005555555ab00000099e5ab55599e000e4e4daecda88d4d4dbd188222213061305d53307,0x669aba780000155a695500000555556ac000029e66955a7800d2dae2da88d4d4e3d188222213051305d43317,0x5a6b00005a5a0000555a00006b556b00fffda4effe64222212041204cc5317,0x5a6b00ff0556b005a5500fffda4965644212212042203cc8f2a,0x30c30f3ebae64111111021203c8d11f,0x452bafa7a72551725172444362831111444268683333249db6249924fb6fa425dc725884344312043204c47b13,0x3ea5903ffbfbbfaa903ea55036da4ffefa4222212031204c2f8ca,0x38a155408b8038e36da4ffefa4121112031204c0fae2,0x29011029a698aa000029015036da4ffefa4222212031204c27aca,0x9236d986161864151a8618619248616db8829232499246da8206da9236d9249000249922fb6fa4dddcdddcda88333312041306c1fb0a,0x59a5ab99e00055555599e0005555ab55500059a555555000e4e4daecda88df7da4222213061204cf894a,0xab05b0f3cfa569644221111022203d788ca,0x5a0012005a5a00235a000000f0f0fbeda4ffefa4222112041204c47ae2,0xaf001200afafaa23af000000aa005500fbeda4ffefa4222212041204c67ac2,0x925b9249b48969171d00002492d925ba496e924b5a966924b5249224925b4a400001556aaaaad554003afaf8f8f2a21e358d6358908333213062305ce7a42,0x34001c068001a680eb693ae64212212031203d622c7,0xc30f3ebae64110111021203d0d687,0x38a155408b8038e36da4ffefa4121112031204c0faa3,0x2a01102aaa98aa00002a015036da4ffefa4222212031204c27a8b,0x30c30f3ebae64111111021203d2b287,0x30c30f3ebae64111111021203c8c15f,0x30c3cf3ebae64111111021203d1d1d1,0xc30f3ebae64101111021203ca52c7,0x30c30f3ebae64111111021203d0d0d7,0x30c30f3ebae64111111021203d0b157,0x30c3cf3ebae64111111021203d0d617,0x29a5b6dc71985472db29a69a5b662aadb5b65b66595b68925b6e490926493edbe91e358d6358908333312042305c17b0b,0x30c3cf3ebae64111111021203d1d217,0x30c3cf3ebae64111111021203d053d3,0x30c3cf3ebae64111111021203d0d1d3,0x30c3cf3ebae64111111021203d0d5c3,0x30c3cf3ebae64111111021203d153c3,0x30c3cf3ebae64111111021203d1d057,0x59a5ab9af00000055559a59a0000005555555ab0000005555559af555000e4e4daecda88e2e2daca88222213061305f5a846]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cs31_4 : Covered 3 1 (marked 3 s31_4) := byD (by decide) (by decide) s31_4 (by decide +kernel)
def s31_5 : List Nat := [0x34000d000701a680eb693ae64221212031203ccd117,0x554404516655004455a255555508005555a25500db6fa4e4e4e1da88222212041305d17a43,0x5a1a4800575700006642106644182e42e42520e4ebeda4ffdda4223312041204d623c3,0xf77ff647cc8984800155ffd55232e200000fffff003ff5573b00155fffcc557ccf748ccae2cada88ededf1eddcda88222213051307d2b217,0x59a5ab99e00055559a99e0005555555ab00055559a555000e4e4daecda88df7da4222213061204c7ab03,0x366224a4916910c0000fffe0036e46cc4d989b52342055555aad550038b8b6b2a23e358ea358908313213052305d417e2,0x1b31125264c4916910c0000fffff00193136646dc8c989b523420ffd57556ab55400e2e2daca887915c575a456908313213052306d617c2,0x3a03f03843fe36da4fffe64111112031204c8d9c3,0xa95599444000aa99aa998880a95555000000aa5555005500fb6fa4eddcdddcda88222212041306caf10b,0x59a5ab99e00055559a99e0005555555ab00055559a555000e4e4daecda88df7da4222213061204c7aa23,0x59a5ab99e00059a55555500055555599e0005555ab555000e4e4daecda8897575644222213062204c68f13,0x2aaee03fe1556e015ad503aea457975644212212032204c45f13,0x14115564141152144115214144551414859414445514437584567778515115541444558484488414115511111111111111848448863666771515555111111411111114444444484888844444473636677777777711111111411556111111114415561111111141485911111112554869eaf3eae3e3ca88fefcdafefeecda88444413071308cc1b17,0x30996ac5131d58a25349c329a72309962a8ca59c9148b2d4321a6a2896e2a8b859a80000004321a6a86434d48b859aa492491c329a7224924928ca59ca49659ac321a6a4924926d4aa2cc924924924924924924932492db8924924984cb2d49249292492490924924a69496600000012492cb6190d36a4924922492493249249092492492492492492492d36a2909249248000000ddf84ddf77d9332d533284353d5354ceb73ce718ddb54cca1033331409140bc57a23,0xafd200055554408555555a2005555085500db6fa4dbdbe1da88122212041305d07a53,0x89c65b2e292291488c2c966251168a64200002371c6e392491c90924c4618945128800044187238492548a12497238db66492124951a60000924b6d92493248c92492492492db689248000dae2cada88e5b54cdb53e1b98ddb54cca1033331305140ad1fa0a,0x89c65b2e292291488c2c966251168a64200002371c6e392491c90924c4618945128800044187238492548a12497238db6e492124951a60000924b6da2493248c92492492492db689248000dae2cada88e5b54cdb53e1b98ddb54cca1033331305140ad1fa42,0xa00c30a50fa6a5644211211022203f59816,0x9aab9e8c55559e8c55ab5500fff0fbefa45d6d5948222112042204ee6a42,0x28949328945229149b29269c000000000000659a5555659a69af0000000055555555659a65ab0000000028949329269c28945224924929269c000000fff2e7fff2ecda88d4d4ede3d188322313081306d4b117,0xfbff97e7af15bb7db6db4249923db67272666311116665949474251111762711118536fb6fa4ccdaccda88334412041305d5085f,0x1ddd9980dfedfeed5fd5b80fd5ed5036ea4cbdcc9da88222212031305ca7a43,0x2aaafbebfb156aeaaa8015556a6bc015557bd57b3aebe91626894a56908222212042305f5a306,0x5515cff17073092492496db6db6d28012496db6db6c00036e855555ff55573333332f2a2162589d2569082332130523055c8b1e,0xe7b10555550028000155003f0ffff0cccccbca88ebafa41221130512047c8b16,0x24904980c50131031404924924924992489560924c923924892a649212492492628092498a0cccccbca8826226230a25a2083333130533055c895e,0xe7b10555550028000155a8000ffff0cccccbca88ebafa41221130512047c8956,0x26180924825440ca902492492499248cca909249092494aaa92758249249249249264924cdcddaccda883289a378843333130632045c6b0b,0x26180924825440ca9024924924992490ca909249092494aaa92758249249249249264924cdcddaccda883289a378843333130632045ceb03,0x451491556471495472474553725111111555555111111111111444848444444474551556b6db11c52b6db5af5e262162262162111111555555111111484384eadaeae2da88cdcddae4da88343413061306d485e3,0x2372c6ca8db90b0203b800092384925b6e0004db3c0019b6dc71c8e3a4924002e786111114334543345433341111150278e1d1e1d9a0ebebebecda88333413051306d5a847,0x5985545206c8aa9555000a30555555aee0005555555556c8cdcddaccda886a5a5e442222130622049d035e,0x994554118da0555555ee8000aa855500022c555555555da0e9dce9dcda885a5a7e442222130622045cd81e,0x15694215ad0200ad5540095ac0080ad55555656800f03c9249249252252249264024caebe3e3ca88e2e2e2da88222313061305f5610b,0xe7b1000155a81005555500280fffe0cccccbca885a5a6e44122113052204bd610b,0xd7f1055555a200007c105555555680e2e2cada88ebafa4121213051204e889ab,0xd7f1000155003ccffc105555555680e2e2cada88ebafa4121213051204f111ab,0xd7f10ffc10001550028055555557cce2e2cada88ebafa4112213051204e8694b,0x29aaaedaa7ac8556ab555550015555555ab80055555b6955b238b8b8b6a21626894a56908222213052305f58316,0xe7b10001550028055555003f0ffff0cccccbca88ebafa4122113051204bd8316,0x45154441802099600220556698a0005555555580dcc9dcda88ebafa42222130512049d8356,0xa00c30a50fa7a5644211211022203ee1a16,0x24a292892ae18a2ad2b5c10214202d4c924929249292491b4ad700000480b5324924badbac92492aa6ab9e49e0c18cc924924924924924d76d7492493e7fe7ecdaecceecda885a9da7a96276908333313072306f56303,0xe7b1000155a81005555500280fffe0cccccbca885a5a6e44122113052204bd6303,0x15559aaa5218055555aaabb00155aaaaa0018055555aa955a338b8b2b6a21625899256908222213052305e88ba3,0xd7f1007c0055555a21005555555680e2e2cada885a5a6e44112213052204f15383,0xaaaedffe926312492492db6eb75860a2492db69b6d800188444924924b6db2492ed776b2b8b6a21625895276908233313052305e8e943,0x65c8cd98b3132204e4adb76db6924b000124999b3577666cd5dda21416642492ebd8924baf6dae2daca88dadadcda88333313051305d503e3,0xa9e99a9da9aba8c555555555aab0009ab9da5559da000555555a9e555000eaeaeae2da88cadae1da88222213061305f51c23,0x11211a19a28b00000028b19a55555528b00055555555522a222000fffffffc0eacceaccda88caeae3e3ca88222113061306ef0951,0x15549962aa811816805555555aaa7bac0001555aaa2aa900016805555555aaa955522c32bd72bd78f2a216258992569082222130723055c19ab,0x658554460684555555bad000aa9555000684555555555abacdcacde3ca886a5a7e442222130622045c598b,0x84c3012492112a204c89092492124926a55544c890249249249264924ad276b2492492492492493a4d26caf5f5cadcda883289a378843333130732049d614b,0x26190124920c452052908924919249252aad2529082492492492649248ab4ea2492492492492493a4d26ced3e5cee5d5883289a378843333130732049d6343,0x91a9118a4ab4472000111ca259446249255aec924b6da24936f7c00036db24936bac9248000e2e2cada88cbcccbda88333313051305c67a13,0x73e6305555552a000003f030555555555280caececcbca88ebafa41212130612045c1ba3,0xdb6bb36b6796c59cf1b2fdb3c6b6dad9b5b1676daf9d6663636666566363666663333288353666661111166666333331111199696e2e2cada88cdd3cde3d288334413051306d0754b,0x9247218640443034ec9249249212490001fcf2491c8619011248eaa2492490c32490924ec18e2e2cada88e4e4dbd288333313051305c819eb,0xfeb1002aa8028800400aaaaa00001e0124924920000924c820e2e2cada88e4e4cbda88122313051305d1714b,0xd924924b6ca64b24821b04124121949d8ffff77fff77ddffd55f33f324924925b6d124900000000924b6dab6d64925b24b6496d94d924924b6082492844f8b8b2b6a2365e1f65e1b87d9784cca10323313051409ca981f,0x74c6ca25960851bb6c6da249000923b5d74c74cb5d8102492596eb2496ebdb6fa4e2e2e3e288333312041305d103eb,0x10420514810520d05000000c30c92492492492490c36c5145b6db6db6d6db6adb6db6db000000d050341424924145224924461deacceaccda88cdcddaccda88333313061306d488d7,0x10420514810520d05000000c30c92492492492490c36c51450d050341424924145224924461deacceaccda88cdcddaccda88303313061306ce5217,0x91c9218a27a495688600001b6d92496db56bac00000006db6db6e4cb1249b7be000227a44f4249313d0924d638e2e2cada88dddddadcda88333313051306d63217,0x45149452d454554a6a513b13a624dc953a62529a93a62924914a6a92489ccab24926492324926492492485e7356db6c924992492492424925b79e249264924eadaeae2da88ceccceddccda88333313061307c57b03,0x11219a11a28b00000028b55519a55528b00055555555522a222000fffffffc0eacceaccda88d1e3d5e3d188222113061306cc7b11,0x1b2626cb90b6622494892106c880905204b51a96e6db91b6e424949b6646d991b6e424925b6246c390924b6db6c92492492400000000c92496db6edb6d2492492526cb91b2622494892496c8809249094778b8bab6b2a2376ddb57e1785ddb54cca10333313061409ce9817,0x4208e40558218000001044924924db6d000005140189801899555504444555550021202390472249211c89248638e2e2cada88dddddadcda88334313051306d43857,0x11a01219a10808000008148924908148924924924000010080008224924924924924000000000014519a19a19a55519a5550c0eadaeae2da88dedcdedddcda88233213061307ce1157,0x1082df81970afc00000411249db6bb6dadb60145007270072766666111116666600949025760267711111026771111103687e2e2cada88cdcddadcda88334413051306d63057,0x414800000524c0042040400546000009249002092491249240000b6db001452492420522492420522492400001008014930524c92490524c0546249240787eadaeae2da88e3e5e6e5e3ca88333313061307d63447]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cs31_5 : Covered 3 1 (marked 3 s31_5) := byD (by decide) (by decide) s31_5 (by decide +kernel)
def s31_6 : List Nat := [0x11a01219a10808000008148924908148924924924000010080008224924924924924000000000014519a19a19a55519a5550c0eadaeae2da88dedcdedddcda88233213061307cc1957,0x41ca00004081c9e20041498149da00000000082ffffc9249ffffedb6dffffc0145020728111111020728777776111111555554040748072788072788072788111111072788111111063879eadaeae2da88dedcdedddcda88434413061307d53847,0x46919a0000012000119a555519a46680235555555046811a000155555540125554000eaeaf2eae2da88d9dcdada88222213071305c57163,0x83033e19e8000018b9018b9018b911111021418039b8039b9111133332804ac80c34925b6d89248186e2e2cada88cccccbca88344313051305c67153,0x46919a0000012000119a555519a46680235555555046811a000155555540125554000eaeaf2eae2da88d9dcdada88222213071305c47563,0x8bc000b7808c830348000265a09968924909968064249248088324924309b49248309b492480000140a124920030c9249492480000249240186eadaeae2da88e3e5e6e5e3ca88233313061307c67543,0x8be2de000002308780004132d24924904cb48265a0000000c28d24924924910104d80826d2492400105aaa9555008eaaa5554000eaeaf2eae2da88e2e5e3e3e288233213071306c47953,0x104b40105129a840ab0a96800000a9682a5a0a9692491129aa49240f28c50ab49248512d9248e492449248713d000505444444444444111111222222111111000808eadaeae2da88cecccecdccda88333413061307c57943,0x55a50856b40802ba5a555555f0f00355500256b00202b55555595a555c0fcaebe3e3ca88e2e2e2da88222213061305ec89aa,0x2490498098c18c02492492649236f02493248db6c18c024924924924a560cccccbca88278ce2e8843333130532047c89aa,0x44a29225189369a8929134021024240092492db6db24924924925daeba0000024924924925b6db69291300000242400924924924924924b6db6892492c0628f5ccccf5ccda885a95a5a9e256908333313072306ec8ba2,0xe7b1055555003f007c105555555680cccccbca88ebafa41212130512047c8ba2,0x2490498098c18d824932491b6db6f02492492649218d824924924924a560cccccbca8827c9f32c843333130532049d83aa,0xe7b1000155003f0ffc105555555680cccccbca88ebafa4121213051204bd83a2,0x11211a19a18b10010018b19a55555518b00055555555511a112000fffffffc0eae4eae4da88caeae3e3ca88222113061306ef094a,0xe7b1055555a800007c105555555680cccccbca885a5a6e441212130522047c4b8a,0x155564514945354d3515dae410812900249249249baeb892499248dd75d00002db6d2492649246db6d5dae000012900249249249249249249b6dd492496dba3b333b3336a21ea5a9f26a96266908333313062307eccb82,0xaf9aab8caa55ab00af55558cfff0fbefa4775b5b44222112042204f5c18a,0xe7b1007c0055555a81005555555680cccccbca885a5a6e44112213052204bdc18a,0xaf9aab8caa55ab00af55558cfff0fbefa4775b5b44222112042204f5c382,0x2ababb15b95b1556b03fe3aea45e666e44222112032204ec6a62,0x84848898989c9dcd208c8dd0a1cd244444444444449dcd21999990a1cd2444444599998cd0d1d0e0e0e0d4d6149249249276db4249276db5eacceaccda8826226224a31a208444313063305ec694a,0x44a2926d391169a89c8a54c21021631892492db6db6db6da8d39000000e862824924a5145092492db6db6ebae800000924924924924924a7229492492858c6f2daecf2ecda88eadaeae2da88333313071306f59116,0x84848898989c9dc9208c8dd0a1cd244444444444449dc921999998a1cd244444459999949091d0e0e0e0d4d6149249249276db4249276db5eacceaccda8826226224a35a208444313063305ece942,0x555375c11c17c05557fff00017c024924924925b6db01050024924924924924935d6e8caf5caf5e3ca885e7e7a442233130722049de14a,0x73e63003f0305555550002805555555553f0caececcbca88ebafa41122130612049de342,0xaaa88a8a08bdaaaaaaa200410aaa88aa801f9924924924924924c820e2e2cada88e4e4e3d288222313051305ca714b,0x90930c92430c30b92190881cd7430b92490c90924c30b924750a0924c9249093248e4920000db3d2492430c92424932490924ff3ce2e2cada88ecdaeddeecda88333313051307c8794b,0x6db6d861b61b0594ecadb6db6d36d9b450db69b6db6db6d86db6605136db6c30db6c924db45e2e2cada88e4e4e3d288333313051305c0a9eb,0x2d34b6dbb515484000036da6db6492766980002492db6f65900000000db6db6db6db249390638b8b2b6a23db56d5c56908333313052305c8895f,0x24904980984131831c0492649192496db0958092492496db32491b78124924924c2092498e0cccccbca882622a231a25a208333313053305bd031e,0x92912102526404006a2ea194b40161f4d2abeef9e01924924924a4c92480d4cae2dbca88e2e2e2da88322313051305f5111e,0x48a4904247224004000aa801ff80000124924932391b0c200055555ffd55f038b8b2b6a21625899256908323213052305f503a3,0x24924430c2249240e32c86e424124924924932492492491679e68924932492192491b6db65b90904924924924c92490924932c512f5e3f5d1f5d18826226231225a2083333130733055c89ab,0x73e6305555550003f003f030555555555280caececcbca88ebafa41212130612045c8ba3,0x122925975f4e93f17d3888888888888890b333319ac288888b33333333299c1c3333292492492be9c924afa7e2e2cada8826226238a25a208344313053305ec1b16,0xabeefaaedea6a88aa6abaa95555400bbeaab7aa9b7800556aa556af55400e2e2e2da88daeccaecca88222213051306f51d03,0xfeb1055544a21005555500280fffe0e2e2cada886e5e6a44122113052204f1e14a,0xfeb1055544a21005555500280fffe0e2e2cada886e5e6a44122113052204f1e342,0x155512a95010055400aa40000155556aaa210055555aa955a038b8b2b6a21625899256908222213052305f103ab,0x151a4656681159a000001185ab0044480040800000155555555555555550044481159a55555402223000001185ab5555551959a4616ad555554616ac000000020315555555555555555005469555550054695555500000396e5ba6e5b54e1354ddb54cca10daf5dfdcf5dcda882222140b1308d591e2,0x1041060009209b41345349808145968000000008260a6d4000208210000200400000000155555555555555552aaaaa011118433bcaaaaa80444600000209829b5104c14da89249249141345349a09829b51249249248260a6d40000000000004006002a2faaaaa955555aaaaa402a2f5555540000055555400000e5b96e9b96d5384d5376d533284334ce365cdf34d9734cca103232140b1409d599c2,0x11a19a1aa911111111a11aa1917141a17a67471641473235441a1a1aaaaa1a1a1aaaaa1111147444a7aaa111117a7a74a474a1aa9aaaa9111a111111a1aa91111177776a17a644473525841111111111aaa1aaaa1aaaaaaaaa1a11111747471111196939cae2cada88d9f85d9f89ddb11e1774cca1044441305140aca99c3,0x2492596ca6592492086c96596086c92492416c90490ca2086139ad6d925b64924925b6496db6c92496d965b6086d86092496db0db15d24925b6da24924000024924000024924924924925b6da000036db56c925b2596c965b2496c925b25924925b24924925b241249250420eaeae2cada88d6f57d5f5bdeb57de758ddb54cca1033331306140cca911f,0x4108020a41147202aab0413d000000030db0186d924926db6d649249b6db60145b4061864924924924924926db6da077df030c30413d0209e8104f4249248451c8924921873df4f4caeccada88cececddaccda88333313071307ce0357,0x30c40006c391871b82500000001871b8e40186e390000104261c6618800080100080100000000006db6db6db6db6db0006c39000030c46db6db6db6db6da2492492492492490000000000030c400000001871b82561c6e391b6db6db61c6e095b6db6db61c6e39002004006db6db6d87198620000000004006000186e390061b8e424924924061b8e424924925b6db6db0186e39092492490000000092492490006008382e0b92e0b72d5362d533284387e2b65e1f65da787d9714cca103333140a140bd4a9c3,0x14689a2c0000166804489668102002000000924924048248008208924924924924924924000000010410000000966955549a2c96689a2d5554966800000300045148924924045148924924045148924924000000924924080083ebeb6bb3cbb36a2374cd776ce376cd714cca10232313081409d4a1e3,0x40040801c49ca0081c8a0c00440488085c86080184989c08188dd00000000000c00c0c44444445dddddddc01c89ca044444444444444459999999801ccdce00180181806c36c048248924927fffff8924927fffffc9249276db6d40b45b408188dd008188dd0085c860844444444081c8a0c44444444085c8608444444440c1cd217f7f78b6bd78b6a2318c6354cdb17cdb54cca10443413081409d4b817,0x180829082129023000010102082189829010812192000160627082169627010612172062147125111232334000020202888888888000280829111141414888888888111111111666666666666666666111111111111481849333363636020812192020812192888888887020612172888888888111111111020812192888888888111111111666666665040834394082129023062147125111111111082129023111111111082189829062147125111111111082169627111111111073258236e0b62e0b72d5362d53328438ae1f65e2b65c6787d9714cca1044441409140bd58857,0x20202802022a82a2a12800a8a902ba814000000000aaa80555402aaa924911249264924604f3c00707074444444444444444444441111111007077700909090575028057502805454251111111054542511111110686039f2f2cceaccda88cececddadcda88434413071307ce1a17,0x4924629138a24644514904244a18a041248191105211341185cbf69114644a19128524919114644919128644514924644414924586aa9224a48924924a48a29224a49244924a48109208124929241241a649246492349244924900001249100001249124926492324927fffeeaeae2cada88e2f86e1b69e2f6ae1b87d9784cca1033331306140cc2774a]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cs31_6 : Covered 3 1 (marked 3 s31_6) := byD (by decide) (by decide) s31_6 (by decide +kernel)
def s31_7 : List Nat := [0x49246492392185241092125240049105208140144a76492126484992186485192492484949249244192001809a9228a49249249248a224925241000002482049246410449246492324924000024924000024925249124926db6ceaeae2cada88d6758d6359ddf56c5b54cca1033331306140ac1f94a,0x2222233244245524422534422152222203044242532442050222023344201522202435022415243567789123548a2ae4515692492912354892aa451572246a49248c881a9249241bab392256c912b524925248ad92256c924fd249252442d9241fa4924a4827f209bf4924a4924992492849249000022492500000c9249124924c9249892493fffffeaeaf2e2daca88e2f86e1b69e2f6ae1b87d9784cca1043331307140cc67742,0x36da4924d269b4d2412687180c20c95cb76db4d269249349a48242493a1c6492856edb6db4db6db4924da6db6da4926c36c1edb6d64929249db6b248c92480052493249b2b8b6b2a2388d9f65e2367d9744cca10333313051409d0774a,0xdb6db4324926c71d8112083624c84182189d976db4924da19b1240006c082493b1264925155db6db6db638c9249249b1c76db4924d861b30f6da92492493b6d4924c92324920000924c923e2e2cada88e6736cdf99cdb87cdb54cca1033331305140ad0f742,0xd92e42492932cb9192cc4cb26224908365e9d96440490526c8d3920b5082f4e9cbb76db6e12492db6dba4924b2492580000f6db660000524924edb6d1b6dbbb6db5db6db36d991b64c8492496d97236c991b64c8db6f624924b6c891b6c6c492496d87b361dd8cc44d10cc44d10cc4d91ccc44d10cc4d91ccc44d104444444cc4d91ccc44d104444444cc4191c44444448091d63cbcbab8b6b2a2368f2fc9f33c9f2f6af27c7d97c4cca1033341307140dd62647,0xb6dadb6dbaeda696dd6e9653b2db6d24924924924b6dab7dedb6adb6ba5974b36db6d34b6db99456db5b75db6d2492db6c924db7de2e2cada88f6cdcdeeccda88333313051307c0abe3,0x2492932cb91964c4492106cb3132c881b24c4490526c831120b5082c409cbb76d93236c99092492db2646db7b124925b6cc8db2246db1b124925b61ecd877624925b6db74924960000324925800014924924924924924b6db7400001b6db66c931365989b2cc4d92626c93136598892492d926224924b641889249282828f2f2eae2daca88d6f57d5f5bdeb57de758ddb54cca1033331307140cce9117,0x169ac0155680169ac01695403fff6936da4222212041203d58e62,0x5a6b0000555a00005a5a5500556b5500fffda4fbeda4222212041204f63056,0x169ac0169ac01556803fc3fff6936da4222112041203cfca42,0x169ac0155680169ac01695403fff6936da4222212041203d5ce42,0xb6d91ca696e385951ca69a69b6da6992caa2b6c249b6b9236d96dab6d9242496db249924db6fa4dddadddcda88333312041306c2f50b,0x5a6b0000555a00005a6b0000555a5500fffda4fbeda4222212041204f61583,0x6b5a6b6b556b555a005a5500fffda4665644222212042203f56843,0xbbb015f4057b02e540d7a935da4222212031203ce0e6a,0xbbb015fc057b02e540d7a935da4222212031203ce8e62,0x177607e15ec0b95035ea4d55644212212032203cc4e6a,0x2eec057b02e540d7a935da4202212031203cece42,0x177607e15ec0b95035ea4d55644212212032203cc5e62,0x2eec057b02e540d7a935da4202212031203ce5e42,0x5dd80af605ca81f8d7a935da4222112031203d7b111,0x1a000e034d01f8eb693ae64212112031203d447ca,0x1a000e034d01f8eb693ae64212112031203d4c7c2,0x5a6b0000555a00006b556b005a555a00fffda4effe64222212041204d5c1ca,0x5a6b0000555a00006b5a6b005a555a00fffda4efbe64222212041204d5c3c2,0x30c3cf3ebae64111111021203d1d1ca,0x30c3cf3ebae64111111021203d1d3c2,0x30c3cf3ebae64111111021203d057ca,0x30c3cf3ebae64111111021203d0d7c2,0x2ac3c5b0a50fa965644212211022203cccf42,0x30c3cf3ebae64111111021203d0d41f,0x366224a4916910c0000fffe0036e46cc4d989b52342055555aad550038b8b6b2a23e358ea358908313213052305d487e2,0x6cc44949931245a4430000155559555540000193136646dc8c989b523420ffd57556ab55400e2e2daca887915c575a456908323213052306d607ca,0x37556661003ffc03ff7777bb215556a55403edbe93e358ea358908212212042305d017ea,0xdd55d5998400ffff00d5ddffd5eec8fe5555a95500fb6fa47915c575a456908212212042306d297c2,0x3a03f03843fe36da4fffe64111112031204c8cbc3,0x59a5ab99e00055555599e0005555ab55500059a555555000e4e4daecda8897575644222213062204cf8362,0xffa9ee994800ffa9aa550000ffeeffeeef8cfea955aa5500dbeda4eddcdddcda88222212041306d087ea,0xffdda96e994800ff55a9aa550000ff6eefff6eef8cfefeaa55aa5500dbeda4f6e6dcdde4da88222212041307d287ca,0x92492289a4d26d368b2992494549246935228a471a6492492e24a49249244922d265248c6a200012490924a6d34924e4709248000dae2cada88f6f6ebecdbca88333313051307d0fa83,0x9aab9e0055559e0055ab5500aa555500fbefa497575644222212042204cfc342,0x9aab9e00fff055559e0055ab5500fbefa457975644212212042204c42f63,0x363b1c6db75369a6a29d976d8926db6db49272cadb76db63aa2b6db536db734c9276d6db0926db092648fedbe91756314c5d54c56908333312042307d19bc2,0xdb4d8ec71b6bd4da69a8a763db4db6249b6bd75249cb2b6bd4ddb6d8ed4ddb6d4db6dcd3db5249db5b6c249b6c249923fb6fa4dff5cfdcf5ccda88333312041308d18bca,0x4937120184926d025a0447400006926c00034924892498129000064924924dc49371249b0001421662492524926d26c0004249276036caeae3e3ca88ebebebecda88333313061306d589ca,0xaa688a669181000aa6885569900308aaaaa556a9f8800aaaaa557cc55400e2e2cada88ededdde4da88222213051306d07a8b,0xaa6996248511aa9a6485004caaaaaa556ce002aa557ef55400cadae2da88e4e4dbca88222213051305d17a0b,0xdb6bb637338ec71c5e5b32b1cecbf66666511111666666666511111111118838366665c73b8e74924e6716db58bcb6daf5e66663633333111116661611111666661111188535e2e2cada88cfecc9cfceecda88343413051308c889eb,0x5186ab00721a2a0000018195555555550444451110c024246ab0d56b6da355adb68f5e002620026211111555551111100484e2e2cada88dddddadcda88343413051306d415e3,0x11a000119a0048108000155500495555554000000119a46695554668000083092492010522492480414892492000c4eaeaf2eae2da88dadcdddcda88222313071306d615c3,0x105162a01a85080000005054444444444111110000000808162a2c564918b159246306005500aa24932490924813ce2e2cada88dddddadcda88343313051306d511e3,0x202800a902c148000000282a222208888c44438040402c1482c1482c14a22218349d00aa01552490924813ce2e2cada88cccccbca88444313051305d611d3,0x11a000119a0048108000155500495555554000000119a46695554668000083092492010522492480414892492000c4eaeaf2eae2da88dadcdddcda88222313071306d519c3,0x6200c18800000c18d40002100435000000db6db24924800311b6db4492496db6d800001831a8c18d460c6a36db6d831a8000000108e80c189b6db6030622492480000092492000c4eaeaf2eae2da88dcdedcdddcda88333313071307d419d3,0x4a2a91492142b052492492649236309246492400049e724929148924ab05e2e2cada88268da33884333313053204ec1956,0x2514994d425040b6e42100004c4555fdf555ffffcf00024b29b6da0030996dc00001861824924924924924b6e42492404c4daeadae5da88eaeaeae2da88323313061306ec5856,0x122925975d5694f579688888b33321111122222224a492492492baaf6daaf2d1111111111666661111133686e2e2cada8826226234a25a208343413053305f511a3,0x3aa153153155738bfe36ea4ff5fa4122112031204d0bbd0,0x34415c15c1550c23fe35da4ff5fa4122112031204b8a9d8,0x3281553081531533fe35da4ff5fa4122112031204b97318,0x3d41554c215cd5cffe36ea4ff5fa4122112031204d1f350,0x124dc710015a6a0092927100092dc24803aea457a79644323312032204c44f53,0xb2596d90cb6592582c965944164b35b2092492490cd6592582c9669a41c4c29d2304c504c00020828024924924b6db6db68924924904924924926924924d76badbb492492492492492495d2a9cc800000000db6db6db2492492496db6db6dbadd76d709249a4924924924975bafdaf45a28928000000000000000032c96594412492492092492492592cb2882492492492492492092492492592cd34824924924f0e0c12a343dab42d0f61d0f98d9f65d0e20d6379d5758d5776d5754cca103333140b140a581b1f,0x3443dffefd550c215c15c35da4ff5fa41222120312043a31ea,0x3443fffffd550c215c15c35da4ff5fa41222120312043ab1e2,0x3443faaa01550c215c15c35da4ff5fa412221203120439d1e2,0x3441550c215c15c35da4ff5fa41022120312043a51da,0xeca020fff000555400440008f0fcf0df7da4ededecdada881121120413063859da,0x482482cea66ca0008248008048208060248249208008048208249010248200208240808200240249208249240249200600040240048300040249240249048249249040249100d77da4d238ddb38bd2b19e1366d9f61c5743c4a8013331204140e38772a,0x2608488403082201080003089e18483093081e015026126126093c838512630f23849f008494a1849f00d77da485d25b24925e26c25a208333312043307387b1a,0x668d8a15e01e2c18b078068cd1b142021416244080668c1a346019a3628408082c48816201a33460d180668c1a3260099b46ad98080fd78f5e020c07ebc78064c5081420018202040814c95223462e1416244080890e141620d2a4468d1938b121b32602243664d98062840a122016ac58b162482c48b128028c14246080488d1a3466d8a10285080040408102061b3260d980488d1a3466ddab16acd80492492492041041041861861861041041041041041041c71c71c710410410418e38e38e30410410418e38e38e3893620d883220b882a0084221d1132428651834420c9a887c20d90a54520c9001077764306540aba21cb,0xdad6d2cecac600d6d2cecac6b80100fceec0d0c000d6d2cec092a000fceec0d0c0c800dad6d2cec09200fceec0d0c0d600d2cec092a07a00d6d2cec092a200d6d2cec0920200eee0b2c09a2800dad6c89aaa72010b06f8ca3a0200d6b27a0a7a7a00d6c89aaa72020106f8ca3a02ac00daa2b27a0a7a00d6b27a0a7a420026425e7a96b2010702f4c6d6c600fcf8eabccab800c4c0c0c0c0c0a4e0dccea0b0a000fefaf6e8d8c888dad6c092a2920100fcf8f4e6d6007e7a7a7a7a7a5efaf6e8bac8a2010b06f8ca3a0200fcf8f4e6b82800d2ceaa7202720006020202020202827e7a7a7a7a430904f6c838020115110d08e4ac267e7a7a7a7a7a5f17130eeab24201130eeab242b20106f8cadacad200f4e6b8c8b8c0010cfed0e0d0e600d6b27a0a7a7a00c0c0c0c0c0c0c100f2c4d2c0c80002020202020202dccea0b0a0b600cec092a2929a00c4b688988890009a9a9a9a9a9a9afef0c2d0aa38013f3102723ae4007a7a7a7a7a7a7aceaa7202727200020202020202030cfed04008b2007a7a7a7a7a7a7af2ce9626965e019f3e7cf9f3e7c183060c183060c183060c182ddbb76eddbb60408102040819b366cd9b3668102040810205ebd7af5ebd7b72e5cb972e5cad5ab56ad5ab0102040810205cb972e5cb972040810204081020408102040d5ab56ad5ab54081020408102f5ebd7af5ebd020408102040bd7af5ebd7af5d039ce39ce35ce31ce2dce29c021541d23ce748e95ca38e735639d03927456399038e2bce39cd5ce434e798b3920a8ea9c938e18963907a8e198e48a444e188e0020888753076513ba23c3,0x344079e0f921ffe35da4e4d2e3d188111112031305b829cb,0x34415c15c1550c23fe35da4ff5fa4122112031204b829d9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cs31_7 : Covered 3 1 (marked 3 s31_7) := byD (by decide) (by decide) s31_7 (by decide +kernel)
def s31_8 : List Nat := [0x344079e0f921ffe35da4e4d2e3d188111112031305b8a9c3,0xeeeeee0eeeee8088888215554e21bb48e202222221554e281b48e22154e28e14e28e208acf120a528e4200210842101084210818420d3a80108421084210842109ce739ce55294a51c0108421085ad6b544035ad510e051c243840a38487080842108421ce739c809c14d39c010842108421084210042108421834ea2100739ce739d681150202947090e0210842100108421084210842100421084210842108430834ea200210842109ce739ce6084210842c624664833b3b37332f2a2091a246a4559064c542556187e4d895484c881045551307340b3a0bda,0xe4820249100249040100249248008020010249200800249600d77da4e4c9e3ca881333120413053a89da,0x58b18980c0800007905555442165420790211074437650c070702054306631ac0042116800314972588424949b31c65a2083444320433053989ea,0xeca020fff000555400440008f0fcf0df7da4ededecdada88112112041306384bda,0x3441550c215c15c35da4ff5fa41022120312043ac1da,0x3443fa6a01550c215c15c35da4ff5fa412221203120439c1ea,0x6626498180003b999400ec000666ee554000019999664556c0cbcccbca88dbe4e4da88222213051305b8285f,0x3d415f7e01554c215cd5cf6ea4ff5fa4122212031204c843eb,0x48a28224a21144911d2c848b2c48d361125908b04000000249248924924924924924b6d34db714249249000000000009249249249492495b2684924924924924924b69440000011d2c8b3288474b24924931d2c824924c8d36092492d4080cececddaccda88556558957f3255676655453241033331307240999115f,0x55144940101000055420555550800055555a200000000555545565055480cacae3ca88eddaedecda8822221305130658195f,0x24e25e23200b80665a44ad2223222032102b8788b,0x4858d0a06d2ad2222221022102b8f883,0x3282444991c915530815315335da4ff5fa41322120312047a11ea,0x32824849924915530815315335da4ff5fa41322120312047a91e2,0x32815fff015530815315335da4ff5fa412221203120478d1e2,0x32815530815315335da4ff5fa41022120312047a51ca,0x1e5dd4c2b2aa2022a220422a21901a1990422a220022a22101a1990811910041a1990009080400480400000000004444444544c446b6ae1c199999984444446b2aa186b2aa18444444440000001151111044444466a601400000002261dcc33b332044c44446b2aa900444444400000022a21909e5dd8811910446b6ae001a1990000000000d00c0005048446b2aa1844444446b2aa204444444444444444444446f2ea5822a21905a19904400000004444445a58140123563923543122d22902358599a7acb91a536c4aef26b8aa5273519524448c901044443307340d7819ea,0x34d64110041c1077c034d6412801c71c71c041c10d34034d34d64034d35904010410410034d64134041c110a0020c4146000410410401c71c71c704104104041c1077c034d34d34d41c10d340665359c40104104104041041040410410410520214b001041041014d34d37c028a28a2864107041c034d34d34165994d64004104104010410410134d34d34971c71ca0061890c60041041040004104104128a28a2814d34df1c004104104104104104034d34d34510410410165965964004104104171c72840090d90d90c90b90a8087464473aa434449747384a3744654433d4144732401066663306440b78f12a,0xf1b305493d1800d982a49e8c0600f1b310c9090c00f1b305490f1800f1b305490f52012213c6cc152400f1b305490f74013a4427891264015274884f122401221986c90f2400d982a4878c1200f1b305492c080109e3660a920c00f1b305493d02013a442789122a00d982a4878c40013239c489845800d982a496040200d982a49e810400e195b2023e5a00daf941a02a2000f1b30549268200c1524b02015801323412c79002014bdb05273d4400f9c325954502013237a5493d7a012a29a449038e00e192caa28176011bd2a49ebd0200d98591c1bd4e00c2c8e0dea73c0018c2a793b072011bd2a49ebd020109e366060c5800c15243c6090201221986c90f24012213c6c78f24015274884c1530012213c6c78f24000810204081020509e3660a920c0078f1e3c78f1e3d09e926078c1e00eb1982212c24013a442789122a491bd2a49ebd02009122448912244909e366060c1e00081020408102053239c489845800d98861c4017a009ad0a096ad020152a54a952a54a8bab8c09e26180080d141c2010200f9c32589900801ebd7af5ebd7af58c5c072b4554011bd2a49ebd0200081020408102051a0963c8018a01ebd7af5ebd7af51bd2a49ebd02013a74e9d3a74e9d0b5a0323304e012213c6cc0c1800a921e3048606004860c183060c052213d24c0f1800e9a5d242bf52015274884f1524251a074487ba74016aa4e9109e6400a922448912242582d549ddd6240109e3660a8912014a647389130800c15243c6090c04f1b310c38802016294c8d04b2a04a114b000b64001ab25eb162c58449901a283840200a111c2c405040182d5ab56ad5a915274885d93200182d8370c528200a9258100ac5800101020408102055a84a89122441d323412c790020203d7af5ebd7ad213f78e5b338e05221764c83b7600486060408102055274e9d3a74e79e396cce3e23c016aa7d64acf7200c15243c6090c00303020408102055274884f329a012213c6e31518014a6468258f20015274884f1b24052213c6e01512000810204081020582d549d22196040810204081020501d34d21897200b13203450708006090c183060c04b9422385880a00081020408102056aa4eeeb12980008102040810204c1524b0201580008102040810204f1b30549122404081020408102052a23e7238b180192f58b162c586a1c07ae9bb46214081020408102053a442ec99076006090c0c08102040810204081020582d54a952a546008102040810205fbc72d99c7c40008102040810205cb6671f11eb00270f993e64e993664c992e64a90212c49a4a43812f65f4b12752f4967b126d2f4964a5462b54944c9479295dd4b12718951b4b1269295184b17592c5095a4c55290d34b10112c0c24bd2452940f6dc539390cd4b4c2d3a50a4ad426292074a43192b1444a4309200407777430856217af10a,0x108248840220000920249248838428248249f00924cc01e02499232491e0d77da424925b85c25a20833331204330578732a,0xae62c4802082492482002492408004002492492490482401000400c0249249048020249008249020d77da4f3f6ffc9f5ccda88133312041308787b0a,0x32807d20eba1ffe35da4e4d2e3d188111112031305b9710b,0x3281553081531533fe35da4ff5fa4122112031204b97119,0x32807d20eba1ffe35da4e4d2e3d188111112031305b97303,0x6990a261a701710253053214acbae08e22a560924c92424931ca400038da2892eb84924800052d8c52d4a4224b6324b96908333323052305b8785a,0x3082603008488080600003099e49c03093096e39c026026126093a8481380a8f21849308849e20849c18d77da426d86b24926e26c25a208333312043307b889da,0xea6c8240249249249240800249200800249248048249240040100080249208249249008020249018d77da4fffcfeedc9e3ca88133312041308b989ca,0x4cd029c986e2ed2223221022102784a57,0x3aa3ea69015573895315336ea4ff5fa4122212031204c143eb,0x10092480092010002418082080014000000000092492492000008208892494104000000014092490020402482492490600040c0098249249249249244004249242002249244004dacddadcda88daf6dacff6ecda883333130613089911eb,0x1454544054545c0545454145c4dc14545c41ce4d540545c4c0545440145c4c014544040444444054404c14404d408d159c092493fffffb6db6fffffc924936db6d6db6d800000000004924924924b6db6edb6dbfffff7393550111111011111107373730517137073739301111110111111073737305171300111111111111107373030620246011111101517130373935011111111111110111111137373701517130111111111111101111111373730011111113730350cdcecdcccbca8853b58d58d53753c7375a958d53753653355453241043441307240e98b1ea,0x1553fd3f50711c731c0001b6486d921d6e9b6ba03a186d92028106db21bad92492687406db22db58a1d01555555555557ffc0000032f37332f2a2166f996558763d691823321306230719732b,0xfbaedb00fba6590059a6db0059ae5500d75fa496579644222212042204d61e83,0x1d4c4025d4c414c4041d4c440c404c0404d40d159c0000024924924924925b6dbb6db7ffff975310b97531975300975311753110753030202460b97531b975319753101111119753001111115303507354d5314b5290866dadd26e25d67425a208434423063307b8b1e2,0x6b5ad6c0e06b5b03b4e06b60769ce06c0ed39ce06c0ed39d4039ce739ce039ce73a8206b5ad81da039ce739d409d9b3835406b5b03b5406b6076a8e06c0ed51da04254b635c039ce739ce76b5ad6c0e06c0ed39ce039ce739ce75294a5294a6c0ed39ce03a827084209d9b36b5a06c0ed39d405294a5294a9d9b3835406c0ed39ce06b5ad6b5ad7450e5a1c06b5ad6b6026b60769ce05294a529496b5ad81da46b5ad81da06b60769ce06b60769ce09cecd9c20039d413842184210842606b60769ce06b5ad6b5ac842109aa007be497b12008421084215294a529486b5ad6c0e3084210842108421084216b5b03b4e16b5b03b5406b5b03b4e06b5b03b4e108421084216b5ad6b5ab8421084d40084210842184213541a0cfcfcecdcccbca883e961a627709ab26ac9a82654fa726a0fa2e698943268881055551308340eb8f11a,0x17815a13c11e1001140ba00017815a13c11e1320d80ec00015a13c11e1001140ba0d800015a13c11e1320d80ec4020001a017848e1141140ba1140001aa18c16e1501321140ba00013c11e1001140ba0d837b00016e15016410a11e4340ba00016e1501321140f60d80ec00018c1323f30f603d43403d00011e1001140ba0d837b01a00015016410a11e4340ba0ba0001eb4701730ba4b10ba43400016e1501321140ba37b3d500016410a11e4340ba0ba06000037b32a37b5910016f52c20001af1911731193da43400100017815a13c1500f61140ce0001be1964ac1321320d80ba0001501321140f60d80ba09c00018c16e1501321140ba37b00041643464a0ba7ae37b1910001911731193da43400124a0001a018219613c15a1140d80001501321140f60d80ba06900016e1501321140f60d80ba0001aa18c16e1500f63b70ba00018c16e1500f63b70ba0010001911373f845201f26800100022c4b150b0d83210ba0ba0001321140f60d80ba0690ba0001c81aa18c1323f30f603d00016e1500f63b70ba00133f00028650b56513237b11437b0001140f60d80ba0690ba2d000013c11e1001140ba0d809c0001aa18c1323f30f603d43400018c1323f30f603d37b0010003b739937b32a37b59100100013c11e1320d80f60ba0ba00039937b32a37b5910016f50001eb4701730ba4b10ba37b00037b32a37b5910016f52170004c14df6f516585937b4df0001652172c937b42d4df59100018216417811e13c0f60ba0001b41961aa15016e1280ec0001a018219613c15a1140d80001b943e14108847f0884020001141141141141141141141141be1964ac1321320d80ba0001eb4701730ba4b10ba37b00013c11e1320d80f60ba0ba0001781504660ec0ec0920ec0000bf0a10b505b07903d03d00001a01a01a01a01a01a01a01a1be1a01b415a17841b0ba00043443443443443443443443418c41111405b45205b3d50000e20c40d807e09c0600600001323b70ba0013f80012c200018c1323f30f603d37b0010001501321460ec10a0ce0ce0000ba0ba0ba0ba0ba0ba0ba0ba1a017848e1141140ba09c00028650b56513237b11437b0001911911911911911911911914cf4ed70317386743424a0000d80d80d80d80d80d80d80d81311131270cd0eb0a50690001be1964ac13213c0f60ba00013c11e1320d80f60ba0ba00018c1323f30f603d37b00100008306507901f03d0010010000ba0ba0ba0ba0ba0ba0ba0ba22c4b150b0d83210ba0ba0001c816e42f1320793b703d0001af43413707e47507e33f00037b37b37b37b37b37b37b37b1db4604ba0872d00692d000011e1001140ba0d809c09c0001eb4701730ba4b10ba43400000100100100100100100100118c1323f30f603d37b0010000ba0ba0ba0ba0ba0ba0ba0ba6d76f590b37ba6f5916f500037b37b37b37b37b37b37b37b08730c00f00134d0012170004df4df4df4df4df4df4df4df5735917a721790b42d5910001be1a018219613c15a1140001d71b943e14108847f0880002091eb4701730ba4b10ba00012810a0ec1000a60c40880002452272091eb4701730ba0002a428650b56513237b11400003801a01a01a01a01a01a0011dc1be1a01b415a17841b00017815a13c1500f61140ce0003d53b73b73b73b73b73b730518c16e1501321140f637b0001000e20c40d807e09c06000016e1501321140f60d80ba00114b12d0d339409700131c0000d80ba0ba0ba0ba0ba0ba0080f60d80d80d80d80d80d80264ed4cf4ed7031738674340000b009209209209209209200126824a22c20e4934ed0ba00016414611e4340ba0cd0870001aa18c41111409c45207e00031c2fe2e02c22a42862a400008306504705b00101f0010001dc1be1a018215a47011400024a22c4b150b0d83210ba0001be1a017848e11411e0d80001aa18c1323f30f603d37b0001cd1af43413707e47507e0002862682682682682682681b647045243441643464a0ba0001f91db4604ba0872d00690002091eb4701730ba4b10ba0000010010010010010010010014ca4ac48e47048e6a41140000010010011320010010ba0000ba09c09c09c09c09c09c0010dd0bf0a10b505b07903d0003d53b739937b37b37b37b1656f56d76f590b37ba6f5910001190fb0dd0bf0ba0ba0ba0011501323b70ba0013f800100001f00100100100100100100139937b37b37b37b37b37b2c97317136f56d76f590b37b0006436256438592c99bd4df0002272091eb4701730ba4b100014612810a0ec1000a60c40000d80ba09c09c09c09c09c0011c81aa18c16e1821281460000010010010010010010010011c81aa18c41111409c4520001aa18c16e1501321140f600011e1000e20c40d807e09c0001b419617815a16e11413200010f0f10d30b509707905b0010010010010010010010010010f60d80ba0ba0ba0ba0ba0010010010010010010010010014ac48e47048e6a411480800020e1f01d21b419641b4750002812632452272091eb1cd0000a108306504705b00101f0001b419617815a13c11442a00000100100100100100100100124a22c20e4934ed0ba30300018c16e1500f63b70ba00100000100100100100100100100128626824a24a24a24a24a0e60010010010010010010010012171f91db4604ba0872d00001be1a018215a4700f61000001eb1cd1af43413707e47500001f0010010010010010010013d53b739937b35d37b59100000100100100100100100100101f0010010011320010010000fb0dd0bf0a10b505b0790003b739937b35d33f33f33f07700100100100100100100100145243441643464a0ba7ae0001190fb0dd0bf0a109c09c0013f33d53b73b73b73b73b725300100100100100100100100116e1501323b70ba0013f80000010010010010010010010013b739937b37b37b37b37b2170010010010010010010010015eb5cd5af5915735917a70000010010010010010010010017136f56d76f590b37ba6f000b2d03ecac8fb2b23acac8db2b232cac8bb2b22ac80082c8daa242c8d056c2c8b216c318b256b2c90c15e4312a6992c8b256a2c8e48292c8d05532c8b28082c8b20e62c8b21652c92f1632c8b22d8548b28a178cb28042c91181f2c8ee56a2c92a15e2c8b26932c8b26a72c96b0dd2c8b21dc430f815b2c8d06992c8d05532c8ee2d82c8b2152624d05d62c96b15010cb25542c8ee1522c8b21d1431c51502c8b23ce340b216a3b8b21cd2c8ee0ccb23732ca2c8d01492c8b21c62c92f163b20b20442ca160c22c800040cccc8308a62db9f10a,0x8e240040249248100080248249020008018800249200249800d77da4c9dbccda88133312041305b8731a,0x65404050051084000000774276503210ea009500666643200b7087660a608554a0b065425431a0b031497258844a4249463322208444432043305b8770a,0x19ce7025ad3812d3b40301c20184010240d38000380030002001c20001a7c800700000004001840700c000800100000004000041f0000000071c71c71c71c71cf34d3410410410410410411c71c71c00000000410410400000006c00190000000000000000091c71c10410410400000000000000210007c0000000012d69c03284214b4e70a5ad3800d3800328421481a7001a7000673842969ce101c2000ce70840000000064000342000ca1084000000007c0024d1cd00f4cd4c00410410430401c00c70470554c04c00c10070030401c024d1d900104104100d1d90091c03400410410430401c00c7047040640000041041040400b807c4a7ccc7bcb7bca78083cf7c4f55f154f7c0f55ed3cf7a4f6ded5552a8f55e33cf2ba13dac3cf2acf3caa3cf424f3d0754f298f3ca49cf188f0020565653056512b9380f,0x3281557001554c315415835da4ffdda4122212031204b9181f,0x681a069de0a01c0035a03bce06b400ab4e0680e001d603ac005802000000ab4e0ab4e09d2a0a01c079c20ab4e0bd6a9ab4e0a816001d603ade068060a50003bce0000006d5a0ac5e1a55a09d5ab8d400884e1a9d60000005bc00ddddffff1111dddd7777000077777777bbbb000011110000285227226204225642552936225b225a2298285722562254c2132232201055544204440c39712b,0x9c4804006a14580000189d008c004596a0249000595b6948ef9f5e8423232204220478794a,0x4e6a2c802492492492202202492080202402492482482488408404001082491082480482492490c0d77da4f3f6f4d2d1f5d7881333120413087889ea,0x808248060300000e20249249924e202482499209c05409202491382490f0d77da424925b25c85a2083333120433057a89ca,0x32815fbf015530815315335da4ff5fa412221203120478c1ea,0x32815530815315335da4ff5fa41022120312047ac1ca]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cs31_8 : Covered 3 1 (marked 3 s31_8) := byD (by decide) (by decide) s31_8 (by decide +kernel)
def s31_9 : List Nat := [0x17ef6797ed7ed5557ed5576780017555540034b9327b36a236ea4222213061203f5e80a,0x1270025c01683cfa96a644332111022203d7b842,0x17ef6780017ed5540015576780017555540034b9327b36a235da4222213061203d43f0a,0x36797ec0015557ec0036795540015557540034b9327b36a235da4222213061203d7b10a,0x4e351c00025151c0004e328900069be005f675a4495d644333222042203d7b302,0x16ee5b80016ed5980015665b80015655540036f93b32f4a235da4222213061203d4bf02,0x5eb99e0000005eb59600000055999e000000555559555000549645296c66908ebeda4222223061204f59982,0x114514a38e18a386168b62129884b7212d88000000238616914514aece5bb6cf5b9da3372386169482a4e38e18e5bb3949249273768ce38e18f5db3d73768cc924928924924924924924929b6db7000000800000f6b2bebcbab8b6a2166f997558763d6918333313082307c5f162,0xeefbbf00bf55bf0055fbfb00eeee5500eb5fa4d77da4222212041204cf9162,0xafafbbbc00aa955bbc00556fbaa800afaa955400e4ccdad288d77da4222213051204cf9942,0x712712713510000712649253490000249292693510000692712709248000c9e4d2da88d77da4333313051204c60f53,0xe08a2eccaca04030eaca0a0800b29208000a840200040caa0a80202040000002003616000008888320cec444430eaca000018121200000644a2000010eaca222220000000001c1616000010eacb06a4a0e0c130cecec8a8822220c0a00e0c0a846400000001200e040822220000000160a49c0608421098a50152831cc7318a608421080a9224c5190673100308421098a501483188604800008421080d004214a558954a556940868b765bb58d376bb555ea57e575655da555c56ba559875765554c532501044454305440fd1aa47,0x285285afd77ad004124904104924110c249249241041049241249082249200241208841200208249241249208249200600008208049220008249208249049249249008249020eb6fa4d238ddb38bd2b19e1366d9f61c5743c4a8013331204140ec0f563,0x30c84980826130406100026193c84926126113c0aa30c30c30c9e79c74a1786f24849e20849514849e20eb6fa485d25b24925e26c25a208333312043307c0f953,0x3d41554c015573cd5115236ea4ffdda4122212031204d18a57,0xea8440008db651000400ea00c8006928db2490009e965e84ef9f9a44232322042204c8fb03,0xf2850249020249008020249249041104082249200800249600eb6fa4e4c9e3ca88133312041305c21bd3,0xeeeeeeeeeee8e8888828355542e3bb482e22222223554e829b48e22354e2e8f4e282e28acf312a528e4210210842109084210848420d51d4108421084210842109ce739ce75294a3a8e108421085ad6b48a235ad51c8751c2409c2a38481384842108419ce7390e49c14d39ce10842108421084210842108421834ea2108739ce739968114481294709c87210842108108421084210842108421084210842108430834e4510210842109ce739ce7084210842c62469327cbcbab8b2b6a2091a246a4559064c542556187e4d895484c881045551307340bc299d3,0xcbae3830c4100009795555424264540979211174447565c707720253436363a0c041216080868962788424949b31c65a208344432043305c11be3,0xfad050fff000555500510022f0faf0fb6fa4ededecdada88112112041306c0d9d3,0x3aa15573895315336ea4ff5fa4102212031204c253d3,0x3aa3faaa015573895315336ea4ff5fa4122212031204c153e3,0x24350925224a4c825204040801000001569969568c3d96883c0033fd5566a9554008000000924924a4c924924a4c90d4249250018e3eae3e3ca88e5e5e5f2e3f288322313061307cc8b17,0x3eec057b015a40a9503aea4559684222212032203d79813,0x71a8d369a00071a2492890009599ee0068a8d3249000965f5a44a5579644332322042204c50f63,0x192119d1945250dc91098850505098d0989105044584cc44ccc4d4c4cd4d444ccc515050d8d99a2215ea159dde9d655e0dd08e8d184cc5444c4c4cd4d199210585c58a4d92119c5884644d0c544cc4c4454ccd92119c1804240c044ccc555454dcdccd554cdd0c54d544cc5444c544c9ccc544d40c041c0c0000000000000001111151191111958448444444448c44444444444444444cd4cccd0ccd54d1118d10d4d0d951559de16261a1ea28cccd0cd4cccd51444c44448444cc48448444444448c444444844c4444c8c44c44448444cc4800000000000000155cd54d8d4dd55444ccc555454dcdc448444444448c44000000000000000000000000000000444444444444c44448444444448c451151911111159904484c4444448cc4444444444444444444444444444c45da561d1d1d25a584484c4444448cc51151911111159915dd6549ca09d290cd0d4cccccd154d9211991911219984484c4444448cc4444444444444444000000000000000d54dccd4dcd565400000000000000044444444444444592119d1945250dc44444444444444592119c5884644d14dcd58548460490444444444444444444444444444445d655e0dd08e8d199a221dea15a5de844444444444444592119c5884644d0444444444444445d655e01c082810044444444444444555ddd56594dd5dc4444444444444454dcd5c140c241412b84ba13764b512c24ae12544a992544a612544dda45448c901048e84ced4a0f48e648e658ce6d6848ed754c49684949496848e650e668a4886240204444340f3511d58317,0xebaeba005555ba0055ae5500eb555500d7fe642561785884222212043204c78953,0xbeeefaf800aa555af800556efaa800beeaa55400e4ccdad288d77da4222213051204c78563,0x14d228e7218e739ce7398e739cea3a4e739ce1505084216811dd1439654110842c45410421084210508589022850b120a811c64298e9420e739ce73994d3a8e73994d228ea2242108421085084210841ca5294a5291d14396541042108421044210842105084210841d2c1a4c91a14a529aa3a94a69d4739c2108421084e739ce739dce8a1c85a16b5ad6e5b84210842108421084210908421084216b5adcb2ad4a6914439021084210854a534e751ce739ce739dad6c0ea6a842108421082108421085084210842042108421096b5ad6571421084210856b5b8a85a3ebebcbab8b2b6a20b3226a71396460a373ccb93624cc95424c881055551308340bd07353,0x3d415fff01554c215cd5cf6ea4ff5fa4122212031204c853e3,0x3d41554c215cd5cf6ea4ff5fa4102212031204ca53c3,0x8f5200082492490200102492491040410c3800249200249800eb6fa4c9dbccda88133312041305d0f153,0x45056454015180400000756574743121e0a090504232666607b7867606a6ab0b855564545343ab0b868962788424949b45c31a208444432043305d0f543,0x5c8aa1362303e85a10e1685c8aa1362304b0730d21cc5509b1181f4438690b41a45509b118258349fe0e67f8668b948821c438870b421c690c31682944b03c10e0f04d88c0fa21c2d1be0d26f85a0a515e2084605a42e1685a0a512c21c3c0730d21cc528a03b81e00f81f42e07c618b414a258439be0786f84607d10e1683480a37c028528af1042310b85a0b41686da17166169292170b485c5a0a512c21c1e1eb37c7ac5788211885c2d02d0b40b45a0a512c21c3c0640d2190df1a037cb24009656f6594688c21661a0f500142e0046a8c149823c478530c414c5289610e1e03484b0b412c640b915426c4606910e1a45289610e1e0349a00c868104217644169ea0c937c324610b30d07a90b9220024885509b1181f43703c0d20f04f08f1001c4310350a60d45a0a512c21c3c05a0d21685a0a512c21c4105a37c1685289610e208df0010b40046c08d41e8f01301028e04089a5950c1c0c885a0b41684b0870f01a42d05a078168618b414a280ee01f0f007c4b0871046f82d1a0002680a0286566274df1be10e6f8438780d21681e1650b45944d88c0fa21c2d04b0d212c5a0a51407703c21703e85c528a03b81e00f80137c004ee1cd37c680df0015920044d88c12c1a43c05a0b4168e69be3406f964b7b002dec6da17166169291be0b46f8df1a037cb240090c6f643130a706f62ce16a7037c9c05990c2ca6f90bac94e0b245c8aa1362303e85a0f0168690c31682944b0731221cc640b915426c4606910e1a4611fe1341051c9fe0827f84388710e21c4388710e21c5509b1181f43703c0d20f06da17166169291be0b46f84d88c12c1a43c05a0b41685c8a54601cc3987308c1cc300510b60b81e81f03e07ca0286566274df1be10e6f80500a0140280500a0140286e0cd1ae2a85c85a41c1690ba1742e85d0ba1742e85c579eb10e0b9131eb05c7ac3705f0d20f02582d05a0b45509b1401f4410640d2190411be0b4004fc965002594528a03b81e00f80137c004298530a614c298530a614c668b948821c4384b0d212c348690d21a4348690d21a49126852a1fcd01a00d2680648c9192324648c919232530a706f62ce1692242e4881e03c0780f01e03c0780f05189410a1d8338350c40d46e0c84a62584b05a0f01684d88c12c1a43c05a0b4168528a03b81e00f80137c0042884209807c170100200402d05a0b41682d05a0b416889a5950c1c0c885a0b4168618be3f42581e81f3b807c5e9f912a0f11a1a0078680df1be37c6f8df1be37c6f873a2d4b4110b296505c5944607d10e1683484b09612c6da17166169292170b485c0080100200400801002004528a03b81e00f80137c0042d05a0b41682d05a0b4169b637b90c6fa9c37b592decdf1be37c6f8df1be37c6f814965002004d010c002431382704e09c1382704e09c15d2c97a8432432c942eb246b8c81722a84d887118380688c23fc26820841472268750db42e2cc2d05a4a42cc488820e61f4280410be268840f91d436d0b85a1662cca794050cacc4e88737c3800c80a0140280500a01418c758dc19a35c5520e17299c5a0a512c21c3c0640d22f4f59dc3b8770ee1dc3b88d45f0af3d621c1702e44c21c618b414a258439be0f085c3e86e0be1a41e02d0962185a0a512c21c3c05a0d22cc440790e86c0261920027ac3485a0b41682d05a0b42cc989224d0a543f8693403083f8700e01c0380700e0325382614e0dec59a1785a9c09511b2183f52185a4e02cc5509b1182083705a0c82cc758dc19a2f85508746a3804607d0dc1e02583c0b4254c597c2da578a794f2806a01d82c03a09c008010121105a0a512c21c4105a37c2cc8d90c4a49fc348533142b06e0cd1729104386910e3085a0a51407703c1be03e85c660bd3f22541e03c468254ab14728e51ca394728e6811aa2642e8210b85a6442cc7b0e745a9682202e2ca21c750db42e2cc2d05a4a42cc00801002004008010020f1312534888d52208769e380008010021e00085a0022cc2d04b09612c2584b096290378600a216c1701f07a1e0f59dc39a6f8df1be37c85dbdb6c6f7218df2c9a70c884607d0dc17c2d05a0b42cc4888237c168008013f21680800100200400801002168e69be37c6f8df1be37c85dccb8a6f6db1bd9be90c85d913136450b4b2a709beb247c8ea1b685c59a520b4aac500911041cc3e85f0a02e03485a09612c2584b096290708d21862d05f0a01223e40080100200400801002004668be15e7ac43a2605c9fc690c31682944b07810e3444607d0dc17c3484b078290690c31682944b07810e344440790d416c2602e07a21c4b8880f21d0d800109816800801002004008010020043c0690b41682d05a0b42cc008010020040080100200529a4446a911a7c0110f168820f51cc35c6423b41ca506b8c81722a84da1210e9aca0932246450828e71ec5002503b058074138090021880080100200400801002004911132089293b9820c276c00801002004008010020045289610e208df0010b41680080100200400801002004a0131244488911222445ec00801002004008010020047f0ef1c08992995e07a6dc6e0cd17c2a91a8780f03446d8cc17a7e44aa34078a340800100200400801002168fd1eb3b8734df2d839acc40080100200400801002004080010020043c0010021683f06f0c01442d83d05c258ee1cd37c6bcd01a03407e400801002004008010020051321741085d913d40b50b44607d0dc17c2804b096290fd1eb3b8770ee1dc3b88d40080100200400801002004500911046f82d1f90029480080100200400801002004ee1cd37c6f8df1be37c85c00801002004008010020057b2e75b0b255d3d45930b40080100200400801002005c537b6d8dee4353837d645a167a5959e9656725959a9656625959296565ab20020b26daa62c9a19b8b25916e319659b4b28615f46a55b68b25966c2c9ca1acb2686532c966120b2595692c9643a0b2591672ca50594b2592e454966388b27765a7a966110b2858602ca3857cc0596d3431f0578b25955e2cac8374b2591dc2c978578b2616da2c9a194cb2772d82c964549ae7e5d62ca8c540b2605542d1dc548b2591d143340540b2593ce341645b0ee591cd2c9dc332c9bd2ca2c9a0524b2591c62ca50596c8590442cc2c308b200040bbbb8308962fd17343,0x2f7d5a80249249249304304249241104208249249249249808808400061249061249049249249018eb6fa4f3f6f4d2d1f5d788133312041308c81be3,0x84124910c220000f04249249924f042492499248384289242491e724919eeb6fa424925b25c85a208333312043305ca1bc3,0x3d41554c215cd5cffe36ea4ff5fa4122112031204d1f151,0x194626a30194625de9d2a5a944333221022203c8d81f,0x753010531101975131310312303756567987000000111111111111333332777776999997975131975030b97353753111975505404867b97353975131b97353975030111111750757da96a5894a56908d6d5df6f6c76908444423062306d023eb,0x5104905149504514504948c45d4584a08d11d5190a1451c49051495c451450494911d1511095460c4985d49cc0dd4184a01418c401080044444444445111111111112108989d4a060c8989d4a044444444445d11dd1d11d04444444444444444444444a50cdce18e540154d401411111111111044444444444444444444451111111110d1dd11d1dd1c444444444451e51211dd220d198d8cd8c0c00000cc0019801819818d11d5190a14c45d4584a084444444444444444444444d11d5190a14c45d4584a084444444444511d1511095444444444445012181c8e4338c57a9ca328d0f28dd765ca210de369ccb32de365de774cca104444140b140acc8957,0x1111112233511162333517683335116211111324537157883351718255733586333351623517158633351060537150803351016235101364530135662345677824924b24924dffffff24924d6db6dbffffff249249b6db6f249249b6db6f0000000000072492496db6dfb6db6fffffff3351116233335166335111623351116222411154757575885371578853537188557335863351116233511162757575885371508033511162757503886402467733351166111111113537158833333566333511661111111133351166111111113335116657575788353715881111111133351166575750881111111157503588f2faf2eae2daca885ef5ec587db75ef5e65ed7ecbeb5a95875e65e55435e2410434413082410d423e3,0xa6a265a6430212410a029111b22309090a432c0291111899aa1323a9c2800003203a36dc24940000924800456a4a58a5a8225ba6e4c66908344323052305c1f362]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cs31_9 : Covered 3 1 (marked 3 s31_9) := byD (by decide) (by decide) s31_9 (by decide +kernel)
def s31_10 : List Nat := [0x18198c001588018140154000181409140001000141418c04c0140801580d01818000194c1401c10195c81e180c0141810191c4c1c0001a11855c018015c0010194050199cd9d8c04180404180d85a60180d8000000040400180d981d901a15c9e219cd0194099dd5850180c1dd940900180c0001811dc1401c11c41d5004000984018001594805d80180140001019404c00000000404000000180404000404140944000544000405594805418c0621d999418c040005448109441804040004059dd58820160800054621d9990191c41409450194041c11c4cc8444c14d8621d998000000180406265e11418c0400000000040621d80c1c11c6665e1d9dd58910c8899dd5859dd589dd94080004050191c4000000140944000000000985dd9556ae9c18000404cc8445419404000000001011101515019414c01414d981015c01815c0180c01415d40000c1c00080000141d818c01415981d9cc15011d8018141d81a6a1c1cc00001e219da2a59d95c018029c00141d81a1c01c21c01c1e219d9e219d9e60182180000c000022a59d9981d9e2ade5c8180001e5a18810c0e2e8200c00001001819e61596269e1dea8202661818c000001401c1e219d9dc0180030000c000002c00024000036db3b6da8000000002db6a00000000024926db6adb6cc0000db6cc0000b6dab6db3000009249000024921000000000249276db32492492496db640000000009249db6cffffcb6dab6db3b6da8924900002db6adb6cc0000000009249924849249000009249000000000249240000249240000ad2aea8e26ca6da60834491336cd335b1132b0338a13422f335ae3375f331ad33aec336b233aea34229436d4358a8336a74339413066344a5432a43422343385336d44488b338a134491352a03329e3374233ac23448e3489c54492336c543492336994349833ad73359533293454915540f3338d3304c3388b35289332078318513044330c230040444333064633c0f762,0x5fbd9e0000005fb555000000555d9e0000005555d5555000d2e4c9ecda88ebeda4222213061204f5898a,0x5f5ff0909e2ae2222221022102d07aca,0xa4d429391c800a80569684ae2333222032102d0fac2,0x3d407e90f7d1ffe36ea4e4d2e3d188111112031305d1f14a,0x3d407e90f7d1ffe36ea4e4d2e3d188111112031305d1f342,0x49a6938dc44a6938dcae590055a90055596e44656988332222042203f5e842,0x3d4242499148d554c215cd5cf6ea4ff5fa4132212031204ca03eb,0x3aa15573895315336ea4ff5fa4102212031204c2c3d3,0xfad050fff000555500510022f0faf0fb6fa4ededecdada88112112041306c0cbd3,0x3aa153153155738bfe36ea4ff5fa4122112031204d03bd1,0x612498083040009242492499c7545249249e20924c1813c24992424913ceb6fa424925b85c25a208333312043305c8f163,0x447111471717111111111414444171447414471a4a2346561114141111114717171114147a4d7d111414444443582b5b111111444747447111447414111111444444777a7a6696364444441111114441711111114444447777771111117774a4eaeae2cada8824b26727526592484b262208444413063308c87363,0x9917e2428b0a3c68b12143851e345896a1da917e245ba0ae89c1163448712345890e0c283223c68b162458f1a2c4816e04bad7e2523648345890e6c29b1c3053802080911e345831a0c68b12dc18106ba00a6e112841e34589627d8982d107371adc9911e44087023c6bb0a0438126447a502dc09688386b76edc6bb0a1db816e447a56eb80ae88386b702dc08f4adc0a55c9574014dce2e38711285ce9a3a2644791021c09382347890e2478d1624487120408102040810e1c3870e1c0917e245870a1c88f1a3c489071228f7825b89863463602d808d16243870a1c0af0205581563c68b1a041811aec2876e05ba54a952a54a7d43a08c409f024c88f22043810e1c3870e1c093223c8810e05bc927012b74b1070d6e05b810204081020408d76143b702ddbb76eddbb762ec2845c057015cb972e5cb94348c41ea268883850a142850a4c8bf1614685890a18d6ae9ac48501f3a78ea24280f84bf12345890e0c2832a4c88f16f458f1aec2810e0532448912244899236026d69b121c2830214085060c183060c88f1a2c18d0705fbd761028466c618d62e98c688386b76edc3850604081020c08102040811e35d85021c0b96eddbb76ede0bf7aedbb96ef5d8508b972e060408102040a74a952a54a963448500e5238f1d4c2cea1ba8d121407af9e93223deb916e478d16e42830a040810204081020408102040c280f9fb612d82830204081024c88f1a3458d8501f3c08e82315eb5fb612d9e3a70095815614181020408102040810204081020408102045890ed408102edcb76eddbb7020408102040c382fdeb976e5fbd76157045c141810204081020408102040a94e952a54a94081020408102fdebb7325bc9020408102040c4850294939261b266c99aa668998a666980853acd3227832a74319393213931ab8429383227733ac4322b461d92321333187231c7132a70348af3292e528ad3318b3192a319287982731866318a433c623002077774307551aca7343,0xfd742400924820024924820400040024924924000002000100060924c10424924104924c104cae2cada88edc9edccda88133313051306c8f943,0x3aa3ffbff95573895315336ea4ff5fa4122212031204c2a3e3,0x69a5992180003ae96400e300069afb55400001a696659556c0dae2cada88dbe4e4da88222213051305d0ba17,0x26130c22084984110c00026193c83826126171c83830c30c30c9e78491e7155f24849261849f04849cc3eb6fa426d86b24926e26c25a208333312043307d01bd3,0x800130932031004204124c00180b000282001800c0834e908200060351b89b6e371308b4031008286e26db81840a4c00180a800269b6e26dba8312bb02a286004008002c20d26d44c148ba8300434200040351b818a2c9530514010808280e082085a000224ae40a800261801001408360454100080061004200020000003000033423344534401000034023302400003500003500001000033423323413203500045034434023340433434023344534404600033423303404033423302000003500034020333423333423344630403400003404004600034023340033423413234023355740503500044534400505055645512312123012204600004600022311201300044534402000000000004600033423355645500000000606022311200800006000060454010d80060940825020000892b91b89b49840010d12bb100cc40021b89b24925811500021b8186e26d249124821801012bb092490e3924ae4924904aec00001b8186045492492022e4ae40000000cc40021b6db92880808b800603820924903820600424b6692b91249205042015e00020808b00003002800000001094311265240109b89b49949b89b4010a8b252810530427020c804149949b89b24925264a7020f0d6e82370924961a4db89b7020c92496e26d204224926dd2d2492500424c108924949949204224925c08361a4c9249b749586937020edd2d92b91b8934112a4ae47020c92492810500424994a50c42492400002492600c492a6ad894a56a082cd1c929e245dc9045255d890f52d2d0b4b3241c892b128ac0a4af255b8a75f46a28976d285b0b0eb28aa91a4a245a0906725298934c28a94a28d6a444c4a324518a0e225d85181f24a78975c85b08949a24565960a5055c929629550b0d345244b1502433d228a24d38934c2832d228944518a20768518b144643088040343323063638d295c3,0xfe915100924800010004924100080024924924904000800400040924924920830410924b0c3cae2cada88ededc9e3ca88133313051306d11bc3,0x51c6eb8db00071c2924d300024969a8e300029a72c2510005a559e4455a79644333322042204d51f03,0x4d44dc89c28b89b9140000124927227092495126400008e44c924949245b9140000092494924a24e2249240000d3cdcbe3d288cacccbca88333313061305d41f13,0x26da80044b50017b4022da800555a84559644332322032203c7a163,0x9252649156008081249480252608010201290043500000089492a05b6800010924924925200001924925009360000525129128948021a8492930180d804a4c922ac0502d0108e9249249249251252289291249245005a1801c249248a00b78fcbaf8f8f2a2385e1772e1772c5b43dca10333313071409d583e2,0xad62a2a9ee6ad8b6b5ad6b5cd62d6bddd65815ef7adebb5a4130631885a1b48d10c6316a429ac4a96a52b6c5f15a94a529ee6ad8bce28d435cd62d6bbdaa5896937acab10421086f6904c1c5ed1ac5494a529deb29aa759ac5318302b0adee6b18cac4a96a56b5ad658421083356511e4d59552d6b13a5a908421086d2344316b5ad6a6f33adeb5294a5116b5ad694a52949c210842108421084e739ce508421086318c62f08421085294a52308421085ad6b5abeaaaaa8a8aa6a081684438a2219328a283b241917843476623522146632201055552306440cd2b1ca,0xad62a2a9ee6ad8b6b5ad6b5cd62d6bddd65815ef7adebb5a4130631885a1b48d10c6316a429ac4a96a52b6c5f162d4a529ee6ad8bce28d435cd62d6bbdaa5896937acab18821086f6904c1c5ed1ac56a4a529deb29aa759ac5318302b0adee6b18cac4a96a58b5ad6b8c21084356511e4d59552d6b13a5a910421086d234431735ad6b6f33adeb5294a5216b5ad694a52949c210842108421084e739ce508421086318c62f08421085294a52708421085ad6b5abeaaaaa8a8aa6a081684438a2219328a283b241917843476623522146632201055552306440cd2b3c2,0x3aa075d0fed1ffe36ea4e4d2e3d188111112031305d03bca,0x3aa075d0fed1ffe36ea4e4d2e3d188111112031305d0bbc2,0x3d41554c215cd5cf6ea4ff5fa4102212031204cac3c3,0x3d4248499248d554c215cd5cf6ea4ff5fa4132212031204ca83e3,0x126e149169a2cb51a8d16a14a26e35116a391249b8c000924926c75a2c00259597a129966aa156908333322042305d0fa13,0x2524dc00065aa002494dc0009a5500fbfda4566644323212042203cc8f62,0xaeeabb0051c28a2d300044968a8d30004596a22510005a556e4455975644233322042204cc1f62,0xaebaeb00ae55990055a6eb0065ba5500d7fe6495979644222212042204ce1f42,0x3bb80ed5015b80a55036ea4d55644222212032203d63e42,0xafeeebec00aa955bec00556eeaa400afeaa55400e4d2ccda88d77da4222213051204d79503,0x3aa3dfbdf95573895315336ea4ff5fa4122212031204c223eb,0xafeeebec00bed55bec00556eebb800afebf55400e4d2ccda88d77da4222213051204d79113]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cs31_10 : Covered 3 1 (marked 3 s31_10) := byD (by decide) (by decide) s31_10 (by decide +kernel)
def s31_11 : List Nat := [0x5b3d3d6a002e00014c2e1f003d0100015b2e006a2e1f00105b003d5b4c1f0001001f014c1f000000005b5b00000000006a2e3d6a002e00005b3d0000001f001f5b4c3d005b2e00015b0000003d5b00015b2e006a3d1f00010000003d5b0000105b003d6a4c2e00000000017900000010004c3d795b0000005b00795b001f000000013d000000001f00005b00970000004c1f1f5b00100001005b01001f0000003d5b00000097001f005b5b0079000000003d0097000000105b3d3d004c2e0000971f005b001f00015b000000971f00005b3d0079003d00005b005b00005b00015b3d006a4c2e005b5b003d005b2e0001000000971f00000000005b00000000015b003d005b5b0001003d00005b0000014c001f5b3d100001001f005b2e00000000005b3d00000000003d000000000001001f005b5b00000079000097005b0010003d3d794c0000005b003d6a002e0000005b0100000000005b000000005b00005b003d97005b000100003d005b000001005b01005b000010004c3d005b0000005b010000005b00005b3d007900000001000000005b000001001f3d005b000000001f005b000000007901007900010000970079b50001001f1f003d5b5b0100005b2e006a001f003d5b000000b597003d97007900000100000000005b000000003d3d0079007900005b003d00005b001f005b5b00015b000100795bb55b00001f5b5b3d5b5b1f005b5b007997971f00105b003d004c1f0001000000b5970000005b3d0000000000000001005b005b000000003d00000000015b003d00975b0001001f00005b000000795b003d79010000975b79790001001f975b3d975b1f0001005b3d971f000001001f004c1f00000000005b970000001f790000000001000079007900d3010000001f00000000001f009779d31f00001f795b5b973d000001001f00975b0000003d0000790079001f5b5b1f000197001f5b1f3d5b1f1f0000975b795b005b003d97797979000100004c001f4c00010001001f005b3d0000005b000000001f0000975b791f0001005bb5979797000100001f003d5b005b000100003d0097000001791f003db501005b979779979701005b97973d00975b001f009779d31f6a001f004c3d004c0000005b3d0000007900005b003d79003d0001000000001f000001005b01005b5b0001005b3d0097000000001f00970000001f975b3d970100001f971f00975b5b0000f1b5d379c40100005b2e005b005b00013d00000079010001001f1f003d0000000000001f00000000971f0097970100005b1f0097005b00005b3d0079006a00001f003d00003d005b975b795b000100979700b5d3d31f00014c001f00790100001f01003d001f00000001000000790000000001000000001f795b5b973d7900011f003d005b3d004ca6008800d3010001003d00005b00001f009779d31f00002e005b00d35b00003d97007900b50100001f00000097010000005b0000000000015b3d3d795b3d005bb5979797d3010001007900b5970000005b000079005b0000d397b55b000100005b00795b005b00005b3d00790000000097000000001f003d977979b5973d000079005b97005b000100001f005b000001005b01005b00005bb50097000001001f000000001f00003d977979b55b5b00000001005b00000000b53d00b5000100000000007900000097f1d3d3d3d30100005b3d007900010000790079000001000000001f000000003d970079005b01000000010000000000001f0000000001000000000000000000003894cc4352d402000f9e4005b00298020017220d46a3529802000034d2eb52d8000200081a8984c262200200001e400790034c3e0017220d46a35298020017220006a002d40200001a8006a0031002000007c000000000020017220d46a352980200002d4f2971e800020017220d46a3500002001ea5cf2793c8000200003c56ad33cb1002000034d2eb52d80002000000400000016c02002dad400970000002000f9e4b65b2da5c0200081a8004c0025c0200001e400790034c02002dad400970034c3e001ea5cf2793cad4020017220006a002d402000f9e4b65b2da5c02002dad400970000002001ea5cf2793cad402000007c0000000000200003894cc4352d40200001e400790000002000025c3e004b8000200001e400790000002000007c0000000000200081a8004c0025c02000f9e4b65b2d80002000f9e4b65b2da5c0200002d4f2971e800020017220006a002d402000f9e4b65b2da5c02002dad52e974b80002001ea5cf2793cad4020017220d46a3500002002629800880034c02000007c00000000002002dad52e974b80002000007c00000000002000f9e4005b000f40200001a8006a003100200000040000000f402001ea5cf2793c9e40200001e40079000000200000040000001e402000f9e4b65b2da5c0200008040201008040201001e402003c80002000096c7a3d1e800020017220d46a352980200001e400790000002000000000000000000000f9e4b65b2d80002001ea5cf2793cad402002dad400970000002000f9e4005b000f402003cb4d6ab55aad402000f9e4b65b2da5c02002dad52e974b80002002dad400970000002003cb4d6ab55a8003e000096c003d0007c02000f9e4b65b2d96c02000007c00000000002002dad40097000000200000040000001e40200008040201008040201002d52e003cad47a002dad52e974bb4c02000f9e4b65b2da5c02000031110a62625c02000025c3e004b8000200000000000000000000000000000000000000000f4003d0025c02004bbc5a6d369b4c02002dad52e974ba5c02000025c3e004ba5c02001ea5cf2793c80002000f9e4005b000f402000f9e4b65b2da5c02000f9e4b65b2da5c0200008040201008040201081a8984c2600002000f9e4b65b2da5c02002dad400970000002000f87c3e1f0f87c3e1f4ba5d2e974ba5d2e970f9e4b65b2d80002002dad400970000002000080402010080402012db4cf2004bc3cb6002629800880034c02001ea5cf2793c9e402001ea5c00790031002001ea5c00790016c0200000f402001e80002000007c00000000002000096c003d0007c02002629800880034c02000025c3e004ba5c02002dad52e974ba5c02000fa5cb65b4ba5c02003c9e4f2793c9e4f2790034d2eb52da9802000000000000000000000f96c00000025c3e000025cb6790f80002004ba5d2e974ba5d2e970025c3e004ba5c020017220d46a351a802001ea5c007900000020000804020100804020169c3da6f169800f2000096c003d0000002000096c7a3d1e8f402000f9e4005b000f40200008f4001f0000002001ea5cf2793c9e402000f9e4003d00000020000000000000000000017220006a002d402004bbc5a6d369b4c02004bbc5a6d369b4c02000000000000000000000000000000000000000000400000016c02001ea5cf2793cad402004ba5d2e974ba5d2e973cb4d6ab55abc43e00001e402003c80002002d96cb65b2d96cb65b0034d2eb52d8007a000f9e4b65b2d96c0200005a4016900001e2003cb4d6ab55abc43e000025c3e004b80002002dad40097000003e00008f4001f0000402000000000000000000000096c003d0000002000f9e4b65b2d96c02000f9e4b65b2d96c02005aad56ab55aad56ab5001e402003c800020069b4da6d369b4da6d31ea5cf2793c9e402000000000000000000000070c01c30000296000000000000000000000f9e4005b000f40200000000000000000000002ac0000000011a00000881a8002980025c000f47916c5b25c3d1e4000b800298883882e00000130881a86a2984c2200007c5b0f43d1e41f16c00000b525c0034c002d400000000f40025c0025c000000000400000000000016c971e4792d45b25c000f4002d4973c43d000000f47916c5b25c3d0000016c971e4792d45b0000013000310a64004c25c000000000400000000f40016c971e4792d45b25c00000881a8002980025c00000000f40025c0025c001e4b525c9734c792d4000006a13000220001e40007c5b0f43d1e41f16c00000d32d4003c400000001e4b525c9734c792d4000000000400000000000013000310a64004c25c00000000f40025c000000025c0025c3d000970000000000004000000000000000881a8002980025c00130881a86a2984c0000016c971e4792d45b25c0007c0025c7934c1f00000000a622000310002d40016c971e4792d45b25c0016c971e4792d45b000000f47916c5b25c3d1e4000b86a1304c2202e00000000a622000310002d4000000000400000000000016c971e4792d45b000000000007c00000000000013000310a64004c25c00000000f40025c0025c000000000400000000f400000001e40034c00000000000000400000001e40016c971e4792d45b25c000045b004010f4010040116c971e4792d45b25c000000007c001e400000000000000000000000000016c971e4792d45b0000016c971e4792d45b25c00000971e4002d400000000000034c004b40000000000971e4002d4000f40016c971e4792d45b16c00000a62200031000000002d4f134cd343cb500000000f12d4d31e4001e40000000004000000000000000b525c0034c00000000000000400000001e4000045b004010f4010040116c0025c970005b25c0016c971e4792d45b25c0016c971e4792d45b25c0013000310a64004c25c0025c0025c3d00097000000000000000000000000000000000000000000000000000f40025c0025c0025c0025c3d0009725c0016c971e4792d45b000001e40034c000007900000000971e4002d4000f40016c971e4792d45b25c0007c5b0f43d1e41f16c0007c5b0f43d1e41f000000000016c002d4002d400000000007925c000000034d4b25c0043cd334c00000971e4002d4000000007c9707c3d1e41f07c010f4b50f45b25c3d0f40116c971e4792d45b00000000b525c0034c00000000045b004010f4010040107c5b16c3d1e41f25c00000881a8002980025c00000c4220a613000130000006a13000220001e400004000040100001000000000007c000000000000000d325c0034c0016c000014b000f143c0034c00000881a8002980025c0025c0025c3d0009725c002d40000079000b50000025cd32d4b53c49725c0025c9725c792d49725c0007c9707c3d1e41f07c0113000310a64004c25c00000000000000000000000009716c000000025c0007c0025c7934c1f0000016cd316c792d45b16c0125c0025c3d0009725c00000b525c0034c00000000043d0040107c010040116cd325c7934c5b000003113c22000400c4310000005b0f4001e400000001e4001e45b00079000000f47916c5b25c3d0f4000003d004000f4000000025c0034c0034c9700000000971e40025c000000000000000000000000000000881a8002980025c00000f1000f1000001e40034d0f3c4f14b4d334c001e4b525c9734c791e4000000000000000000000000000000000000000000000000040000000004000f4b50f45b25c3d0f40116c971e4792d45b25c0034d2d388e23c4d32d40016c0016c010005b0000007c9707c3d1e41f07c0116c0034cb543c5b000002d4f1000d3000b51e40025c0043c0043c9700000000004b40061c000000016c971e4792d45b25c0034d4b34cf143cd334c0025c0025c3d0009700000000d32d4003c4000000000187000004b40043c00000971e4002d4000f400000000000000000000000007916c0025c000000025cd32d4b53c49725c00000b525c0034c002d40016c971e4792d45b16c0016cd316c792d45b16c010014b000f143c0034c0007c0007c010001f0000016cd316c792d45b16c010000000000000000000000000000001e400000000000070c00874000000034d2d34cf134cd32d401000000000000000000000014b34c0052c0034c00000971e4002d4000f4000c4791243718431004010000000000000000000000000000008ec0000000000004dc000000000000220a61a86a298880b8002d479000972d4b5004001e49716c5b25c7907c001e49716c5b25c7907c0013000000100004c00000000000001f0000000000220a61a86a298880b80034c97000b534cd307c00220a61a86a298880b8002d4d325c9734cb516c0034c97000b534cd307c0000000000010000000000220a61a86a298880b8001e4000003d0007900000220001a86a00088000001e49716c5b25c7907c002d40025c97000b500000000000001f000000000031088000a6310c40400016c000001f0005b000000010f000b525c0025c00000000001f0000000000220001a86a0008800000220a61a86a298880b8001e49716c5b25c7907c0034c97000b534cd307c0025cb51e4792d4970f4002d4d325c9734cb516c00220a61a86a298880b800220a61a86a298880b8002980022088000a600000000000001f00000000002d4d325c9734cb516c000000000001000000000031088000a6310c40400016c000001f0005b00000000000000100000000002d40000079000b500000000000000100000000002d4d325c9734cb516c00220001a86a0008800000220a61a86a298880b8001e4000003d00079000002d4d325c9734cb516c002d4d325c9734cb516c002d40025c97000b50000043c00000d30010f000002d40025c97000b5000002d4d325c9734cb516c0007c0025c7934c1f00000000000001f00000000002d40025c97000b50000000000000010000000000004010040100401004010f47916c1f16c3d00401000790005b25c000040034c97000b534cd307c000010f000b525c0025c000040100401004010040116c000001f0005b00000000f1000971e4001e4002d4d325c9734cb516c00000d3000d30000016c0025c001e47900097000001e49716c5b25c7907c001e49716c5b25c7907c001e49716c5b25c7907c002d40000079000b50000016c000000025c5b0000025cd334c3d0009716c002d40025c97000b5000002d4d325c9734cb516c002d40025c97000b500000004010040100401004010f47916c1f16c3d004011e49716c7925c7907c001a8001304c0006a0000016c000f43d0005b000002d40025c97000b50000000401004010040100401004010040100401004010000000001000000000034c0034cb5000d3000002d4003c46a3c4b5000002980022088000a600000000f1000971e4001e4000010f000002d40025c001e49716c5b25c7907c001e4d316c7925c7916c00004010040100401004012d479000972d4b5004000000016c3d000000000034c97000b534cd307c000040100401004010040100401004010040100401000d30007916c0016c0034c002d4b5000d3000000040100401004010040107c790f41f16c1f0040134cd334cb534cd316c00298e23884c000a61a8001a8001304c0006a00000000f1000972d4001e40025cb51e4792d4970f4000f4000f41f0003d0000025cd3000b50009716c0025c0025c9700097000002980022088000a600000000002d40043c00000002d4d325c9734cb516c00004010040100401004012d4d325c9734cb516c00004010040100401004010000000000000000000000000000010000000000004010040100401004012d4d325c9734cb516c00220e23109734c881a800000b50005b0f4000f400004010040100401004011e49725c3d25c7907c012d479000972d4b5004000009716c0025c0007c003c4f10010f000f11e40043c00000d30010f000002d4f13c4973c4b51e400000b50005b16c000f4000040100401004010040134c002d4b5000d3000003c40052c00000f1000002d40025c97000b500000004010040100401004010040100401004010040116c000f43d0005b0000025cb51e4792d4970f4000040100401004010040134c002d4b5000d3000002d4d325c9734cb516c00004010040100401004012d4d334c7934cb516c0125c0034c0034c9700000000970003d16c0007c0025cb52d45b2d4970f4012d4d325c9734cb516c000000000000000000000007c00000000001f000000040100401004010040170c0000187001c30000016cd32d47934c5b16c0134c0034c79000d300000004010040100401004012d40025c97000b5000000040100401004010040101c4f07c0d0dc070040100401004010040100401000000000000000000000040100401004010040187400000000021d000000040100401004010040100000001e1000000000046230b46410f46230e462a8d46398c46230b46230a460008462a861dd189b319f462e4827918b9189d46230567118aa09514635c626d188c4f9a462e4626518aa20984626d3e5d188c0196462e4625518aa1594462e5064d188c181d462a9064918c8091646230c645188c1590463206e3d18aa091046230363918c8188d463208231188c4f8b46230822918aa1889462a8822118c8188746230361918c80908462a86215188c01844626cc60d188c0582462a82605188c05804623005fd18c8207e4632105f518c8187c462a855ed18aa207a4632061e5188c417846230545118b941764623081d5188c208a4623005d1188c41734623005c918aa0371462a81c5d188c2c324626d3dc118e61b6f463981db9188c056d462a86db118c8186b46231a9a518e6416846320612118c81832462e4619d188c0566462313e69548c650f46321059118aa186346230358918aa0361462a81d8118c8185f462310579188c0d5d55231057118c8035b464101d69188c015946231049d548c181146230356118aa1b57642315955188c185446320614d18c8074c462e4c549188c5021463213d39188c074d463981d31188c2c4b462a9052918aa0349464101d2118c8184773231189d18d74145552306e6918c8184446230350d908c4214463210501188c0d3f73230f8f5188c203c463981ced189b203a462300ce4288c09384623004dd18c803364623080d5188c208a46230b0d118c80733464101cc918aa313055230bcb9548c05044632054b5548c181146230b0ad18f5072a462a834a6088c282746398349919220725462a80c9119040d23462a8606518e6072246398348518aa201f643201c79188c071d55230722918c81b1a463981c65548c1817192302459188c1514464101c4ef88c0512462a81c45188c0d0f463980c3918e60d0c464101c2d248c038a464101c28288c0908463981c1bac8c0504462a80c091800010089aa930898a039f12a,0x90c82192012100c90890882486084482432032122484022420824800c02192090980484004900024032422132090880920830022486092180990824922112024120900890c80c84824920890804800824886482426024920484020100180004900020006000c90824982426090880006020120920804000120092122130884c82112080180024024120800880180c84826420c84022420030004920824800100030032180484824020124084c00020000900c00820120920800120100084c82006024120800880120990804800924000100804806000900800800806030020100080100800800100000086482132006000c84886482192084c82132032120030032120c84804002192084c80180004800100032122192084c80924832122492184c80c84824926192032120c84886480924924924c8480480092489248a192132124120012100120004800100006000924990982192086482422024120c84804800180026424990984c82492284480120024924c84892484c84932120124024924120024820924904000180090980920824120180000c0012000600090482492092482482018009248a132024920904826424924904000124004800c84904000924906002426024924100000c00924906000400024982484892482486024980c86080122132032182492492100924024902484884c80c86024920924032182130884c82130800182492492180c84824922004820120004884c82486084c24c84084c20924032122132024926486000002484884c20924012122486024924926084c80000020100924880120124892490924984c20804820102130020120004000102492492122492492102130024926130020100124092492492420120924924926130004900806080100924800000004824926004080120804000002484824920924980100004032122004804900000080180804800002004000100008032420c90824920990830022426032420c90890980924926420924832420990890982426090982426032420990830020900824020924990980c90890984990824920900826422426024924c90820022426032420924924926426024924800824920c00824022492324926426024020924990980900820020900824924924932420c9089098082489098090082492492492642092499248c890824924924990980990824924924930020924924924800824920c00820920c00824924900832424824824920c00824926492330020924920920924930020800824020924920020c008249248008249258018cacdcccbca88863d025ce726f25258e6863e52686425ce324fe2258a724fba247e124791240a9249e024fdf26f5d2465c2408a258da249d924fd8263d7258be2683a24fd525854263c1249d325852258452684f2544e263cd247cc246562454b249c9268482584725346247882465b246442408124da425443260c7863a82684025f8224aca2583d2463c24dac2683a249c225cb8249b725b5125fb5263b4247b3254852588e2582f2540e2452e25fad246222452b240aa241922540e25325251b224da2249c225fa12419724f3b2451d2639c25f8224d9a249c2243182639624a94254852639324e19263c725f902478824e202638d2418b245082540924e0724305245042418220080333313063768ba07ca]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cs31_11 : Covered 3 1 (marked 3 s31_11) := byD (by decide) (by decide) s31_11 (by decide +kernel)
def s31_12 : List Nat := [0xf1c4d0c7c3441fc0d0d107f034044cfc4d001341d431cfc4f1c40c4d0750c70c7c35c034344d441cc1fccd0d700d0d1051cfdc7307f034c5cc34044c474cc4fc4d307343dcd0071c1341d475cfdc30431c4cccd4f7040cc74750c107fcd74dfcc7033435cdcc0341dcd4404c5145dc1cccd0d7073c77051c130454050f7c774ff473034c5cccf4dc41144744c0154140dfcdd4d54d3073471c30411455050075c55c4cccd4c74754410cc4450544404d745743341dc57404431c1445140145dc5d4770110510454050774754dc4d14440444154140554dd4d5445c5d410411455050055455c1744505444040105d0144444014040744510004100444400004000cc4774fdc014034334fc4774014454cf4fc4304334004ffffc4444474554fdccd411430431cfdc034334ff4fdc034cc4544ff474447401457431c754755cf4ffffc4744334cc4444004134554fff000304474dfcfdc744fdc754cc4774fdcff4cd430431cff4004034dd4014744574334cf4dd4744754744004554114fdc754fff44431c774fffcf400055547431c014fffdfcfdccc4544744004304554544754554774fffcd4555444fff554754444dd475400433455501400031c544104774574454004544755014555754fffdc4454754114114755fffdd4554774004104754444555754114754555544004574114555004014555744004004555444000008ff440440c7f05dc40451473c7f04c07f051051c554ff4d307344c0cc4ff440c4ccff440c7305505d051c40455ccc45d45d5ff473cffe7f05d073040074c4c073051cf7cff45d0ff45dc5d4ff4d75d307344c0cc47fc40040c774404ffe55c5dc4cc73c7745d0dcc5d45d04005545d4510cc45dcffe73c55551ccc4404ffef7cffeffe7305505cc5d0d55dcc4005545505dc5d45545dcffe7347305545d45107745d4400d444ccff5404d00cc45504405dc55cffd514fdd400d745505d54045555d4ffe5145d4d44444ffe7745105544004405d45105555555d44445555105d4555550fd555555c444fd04004045555d0f40d44400f70555d005104c0400300c00fff000fff555fff000000000000fff555000555555fff555ffffff000000000ffffff555555555ffffff000000000000ffffff000000ffffff000fff555555555000555fff000fff555555fff555555ffffff555000fff555000000fff555fff000555ffffff555fff555fff555ffffff000000fff000fff000555000fff555555000ffffff555555555555000555000555555555000555fff555555000000fffffffff555555555000555000555555555555555fff555555555555555555fff555000000000555000555555555555000555555000555555555fff555555555000000555fff555000555555000000555555555000555000555000555000555000c9cdcccbca88555805057a539aa524a9577a850566509a7566a6533a5580a4524a3509a2526a151c4ed1c3958287551a05809f5449e5339d5059c59b9ad1c3d50a9954e9851c975779653d955053354f945449352f9257791d1c55566905338f5558e5778d5668c5398b50f8a5078854e875098653185d1c5152f84d1c2253b8353b82d1c1b531555824d551815807f5077e5337d5397c50a7b57a79505445556b51378577575767554e7454a7357772507715777053b6f5396e51c0f5776c53d6a5446952f68555675666551b6450963507625050955589531615246d533605515f51b5e5075d53b5c5130a5075b5055a51c5954f5853b5753b5651c3b52f53524525515054e4d51c0352f4c5094b54a49577485394750f4650745524185051750a545444351c4250f4153b405133f5243e53d3c53b1250a3a5313951c3853b3750a3651b3553b34533325093052f2e50f2d5172c5242b5312a5262951c075052850f2753b265092551c1351c2453b235222151c315262053b1f54f1e54f1d53b1c51b1a513195171653b1550a145050554f1153b1050f0650f0e5050d5310c54f0b50a0250908507065050450302401002222130628ab18f52b]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cs31_12 : Covered 3 1 (marked 3 s31_12) := byD (by decide) (by decide) s31_12 (by decide +kernel)
def s31_13 : List Nat := [0xf1c4d0c7c3441fc0d0d107f034044cfc4d001341d431cfc4f1c40c4d0750c70c7c35c034344d441cc1fccd0d700d0d1051cfdc7307f034c5cc34044c474cc4fc4d307343dcd0071c1341d475cfdc30431c4cccd4f7040cc74750c107fcd74dfcc7033435cdcc0341dcd4404c5145dc1cccd0d7073c77051c130454050f7c774ff473034c5cccf4dc41144744c0154140dfcdd4d54d3073471c30411455050075c55c4cccd4c74754410cc4450544404d745743341dc57404431c1445140145dc5d4770110510454050774754dc4d14440444154140554dd4d5445c5d410411455050055455c1744505444040105d0144444014040744510004100444400004000cc4774fdc014034334fc4774014454cf4fc4304334004ffefc4444474554fdccd411430431cfdc034334ff4fdc034cc4544ff474447401457431c754755cf4ffefc4744334cc4444004134554ffe000304474dfcfdc744fdc754cc4774fdcff4cd430431cff4004034dd4014744574334cf4dd4744754744004554114fdc754ffe44431c774ffecf400055547431c014ffedfcfdccc4544744004304554544754554774ffecd4555444ffe554754444dd475400433455501400031c544104774574454004544755014555754ffedc4454754114114755ffedd4554774004104754444555754114754555544004574114555004014555744004004555444000008ff440440c7f05dc40451473c7f04c07f051051c554ff4d307344c0cc4ff440c4ccff440c7305505d051c40455ccc45d45d5ff473cffd7f05d073040074c4c073051cf7cff45d0ff45dc5d4ff4d75d307344c0cc47fc40040c774404ffd55c5dc4cc73c7745d0dcc5d45d04005545d4510cc45dcffd73c55551ccc4404ffdf7cffdffd7305505cc5d0d55dcc4005545505dc5d45545dcffd7347305545d45107745d4400d444ccff5404d00cc45504405dc55cffd514fdd400d745505d54045555d4ffd5145d4d44444ffd7745105544004405d45105555555d44445555105d4555550fd555555c444fd04004045555d0f40d44400f70555d005104c0400300c00fff000fff555fff000000000000fff555000555555fff555ffffff000000000ffffff555555555ffffff000000000000ffffff000000ffffff000fff555555555000555fff000fff555555fff555555ffffff555000fff555000000fff555fff000555ffffff555fff555fff555ffffff000000fff000fff000555000fff555555000ffffff555555555555000555000555555555000555fff555555000000fffffffff555555555000555000555555555555555fff555555555555555555fff555000000000555000555555555555000555555000555555555fff555555555000000555fff555000555555000000555555555000555000555000555000555000c9cdcccbca88555805057a539aa524a9577a850566509a7566a6533a5580a4524a3509a2526a151c4ed1c3958287551a05809f5449e5339d5059c59b9ad1c3d50a9954e9851c975779653d955053354f945449352f9257791d1c55566905338f5558e5778d5668c5398b50f8a5078854e875098653185d1c5152f84d1c2253b8353b82d1c1b531555824d551815807f5077e5337d5397c50a7b57a79505445556b51378577575767554e7454a7357772507715777053b6f5396e51c0f5776c53d6a5446952f68555675666551b6450963507625050955589531615246d533605515f51b5e5075d53b5c5130a5075b5055a51c5954f5853b5753b5651c3b52f53524525515054e4d51c0352f4c5094b54a49577485394750f4650745524185051750a545444351c4250f4153b405133f5243e53d3c53b1250a3a5313951c3853b3750a3651b3553b34533325093052f2e50f2d5172c5242b5312a5262951c075052850f2753b265092551c1351c2453b235222151c315262053b1f54f1e54f1d53b1c51b1a513195171653b1550a145050554f1153b1050f0650f0e5050d5310c54f0b50a0250908507065050450302401002222130628ab38752b]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cs31_13 : Covered 3 1 (marked 3 s31_13) := byD (by decide) (by decide) s31_13 (by decide +kernel)
def s31_14 : List Nat := [0x48800489227b8001d000001b26c9fa6c874001d0068003f9640000000000741d0861d000074501d0000502d800004ea002464896a48800500fe1d25a00104411d041074001d07e9b2001d06c8748f1d0741d0a71d0000747b9d0488005012296800248002780000164000007e800489ee488007b85c1d1b8000b6261d02d874001d0000002d8007e8000000074104001d0410743b1d0741b2ba9d0000748f1d0621d062000620f836a540008c001d000074001d0488007b9227b800500004123c488008f0e01d23c0000000164000000000074140001d0000746b1d0861d0001d0740747b9d00040048800000001d000001401d14050074001d0740b6001d02d874489d024800488006b0001d000000002d80000000000000009200000249400029c74104741d0000746c9d0488008f1228f000638000009200000001400029c3f86e489b20015b006b700146001d051874001d000188621d062001000014880000122000009f80015922488006c87a1d1d6001d02d9d0740010015d488006b122000003f800004000000000000500000012825c004a1d20032e48808489220000000400000001d0009f800000001e87a0010a1e862201be740b6741d0001042be60741d0741d0740bc48a18000fe1d0003f8fe0025a000000000050000000007413f001d000001ca001004d735c0035c010000100001001d000074001d0488006c922758006e0005927e9f8009f80198001741d0741d0740015a80174146001d0000749f9d000000001220000000000741d0741d074001cb0010012825c004a0000000065c3b0017f0016d6d6c90040071c000000046400001ac471d0980010015d741d0741d074074489d0741d0741d07400048800000001d0000000000000741d0741d0740004880026000488009f8001d00000400344006d4005b4000011900000465010025d741d0741d074074489d0741d0741d0740010000100074001d01d074001d00005000000000fe0025a001d07421874074001d0741d0741d074001000010008c001e823074001d000000090005a144002a00003e0012262000000004880000122000006e0001b9226c8003f80182401741d0741d074074489d0741d0861d000074489d048800489225a8011d122488009f922000007400000400000000000046400488006c9220009a411f6488009f922000006e0000008c001d00000196801000001d0006e000000004892248922489d01d32c621d06200062074369d00027e9fac69f80182c01001ee248007b9220027e00000000004640000000001b84a0006e00153801001d01d0006e1400029c000010010a00074001d0861d0001d0740745a9d074074001d0000746c9d00012825c004a138002940000000400000fa0025600000000da0000000000488010010a00001500b82d91c00067000017f8010040040400000004640048800489225a8001d00000400488006c8001d0009c1df0027000001cb8010009200000000018e401000006c8000000000000004004040079400298000009200000561400029c0018800218620bc00218001d00000000074001d00013d00221640c50022103000000d2000005a000368005a8da000002f0007413f001d000001000014880000000000001d0003c80075945000004a00000000090005a000000000021260800849400029c000000000057400000009fa7e9fa7e9f9227427e0015d330005757b002d70008c001d0000010000100000000af00000000007413f001d000001a70010000000400000000000000092000000000100001000000000000000000003dc7b8f71ee3dc248a01ee3646c8d91b2364158821b2000230001d00000052d001000230001d00000052d0011780ac000bc000004c4001280500a014028000449140208410821042080042b1043646c8d91b236400400001000248000000000051c8010009692d2a24b4004f38013a04fc001d0000004000013dc7b8f71ee3dc248a01ee16c2d85b0b616c004040b63f47e8fd1fa3f4278a61fa20841082104208004000013a04fc001d00000054e001310620c41883100b06d18800024800000000004000010006e094000370004a70010008f11e284478004e4801000230001d000000400001000230001d0000004000011b86c8d9000364370000dc364484001b20000053f001280500a01402800044914016c2d85b0b616c004000013586b0d61ac3581407f1ac28c2d4001460000050900112424849092124004000013a04fc001d00000054e0014788f11e23c478380c723c000248000000000040000124424400122000004f700128c518a314628c00400001310620c4188310620c418800024800000000004000010006c891000364004a4001000740e82183a0124ae849000230001d00000052d001000230001d0000004000012504a0941282500043d1282da3700016d0000051c8014fc9f93f27e4fc488e827e0f41e83d07a0f4004000010e800400074000004a00013a0740e81d03a01d0911d01fc3f87f0fe1fc004280fe280500a014028000400001000000000000000000000000200400801002004008012562680012b000004000013ac758eb1d63ac1e8941d60e81d03a0740e81d03a07400200400801002004008013a04fc001d00000040000100024800000000004000010e81d03a0740e81d03a0742504a0941282500043d128000230001d000000400001000248000000000051c801000980e80004c02a4fb0a93a0740e81d03a01d0911d03a0740e81d03a01d0911d000000800146000004e80013a0740e81d03a01d0911d00009f93f2c64fc0050580136a6d4da9b536a004000012324648c919232004000013a0740e81d03a01d0911d000200400801002004008010e81d03a0740e80040000136a490001b5000004000013a0740e81d03a0410911d03a0740e81d03a0740e81d01182304608c118004000012d05a0b41682d00305d1680006207c0003102d8002123a04fc001d0000004000010020040080100200400801238741300003a02bd5b8af2d43640016a0000051b0010e81d03a0740e800400874364484001b20000053f001000248000000000040000123822c0011c000004f40013a04fc001d00000054e00100000000000000000000000006e094000370004a7001244488911222440043a122310620c41883100b06d18824448891122244488911220007b8f72363dc004bd8010004648c961232004000013706e0dc1b83706e0dc1b80006e094000370004e20012562680012b000004000013a0740e81d03a0004000013a04fc001d000000400001110220440881100040088812200400091000004ae8010940040004a000004000012562680012b000004000010000000000000000000000322400001910000052e8012d45a8b516a2d40385e16a3646c8d91b2364158821b20000000000000000000000000000000000000000000000000400000000004b68013ca794f29e53ca2249b9e5000560640002b0218001e2000620c41d03100b000188000a58003da00082c0020b0003141a80018a0040014f45a6700022d0001780005e0f40040007a000004a300100000000000000000000001ce158000e7000004000014e077c00270000055970152d05a0b41682d00305d1684248490921242484909212000574668002ba22c001e74fc9f93f27e4fc9f9ed27e2ba574ae95d2ba0045795d0000000000000000000000000dfc004c3000bd0002f4000000000000000000000012200400091000004ae80100000000000000000000000007b8000000005740015d244488911222440043a12200000037000364638002ea0005a86c8002d4620002e43dc7b8f71ee3dc248a01ee0000000000000000000000244488911222440003a000000000008000002fc0021b5d4001752ea6647251e325538a714e29c538500f729c280500a014028000449140550aa1542a8550530fd2a8244488911222440003a0000002d81280016c350002300000005e00000000000000334000cd10a000208761de5d4001752ea6647251e3252d4250b516a0000005e000000980e78004c09f8003da3dc7b8f71ee3dc248a01ee244488911222440003a0000007d0b18003e88480036e4b49692d25a4b43f8d625a538a714e29c538500f729c244488911222440003a00000050057800280578002ba3a0740e81d03a01d0911d0244488911222440003a0000000005b0000000000000000000001000000000000004c0001301d0000520d92a44780011e23c50846cc72770000009d0004fc0000000000200400801002004008af000000580003e87400032c000e480000049c8d800392658cb19632c6587413f32c244488911222440003a00000086cc50004368e4003953586b0d61ac3581407f1ac3dc7b8f71ee3dc000a000000000000000000000000000981302604c098004008fa000764a40003b20000000025c4b89712e25c0044012e002004008010020040087400200400801002004008af0003f8368001fc0000000000000058000000000000007acd50003d66a87e19435400000000000002000000000000004d800000650002f04cc001331d6000538dc2aa61c0013f27e58c00130000430980001d03a0410b52606580019632c6e882d3f367000000580003e87400032c7b4a9000365000521962a400000000000000000000004c698d31a634c6000da80038e71ce39c738e0008c8000007409f8003a07b80034a3a0740e81d03a01d0911d000200400801002004008af000764a40003b2000000003a0740e81d03a04889127e244488911222440003a0004360010d98b000000b680000071c9b00038e000000003a07410c26000082491365000740e82184c01d0001d0000410398002084880027e0000009280000000000000000f69520006ca9f8003da000d94003da548824003650004e854800274560002b40000000000000000000000000000580003e87400032c4cc001331d6000538dc2aa56e001961f6000001048003a0740e81d03a01d0911d03a0740e81d03a01d0911d000200400801002004008744fc0013f27e58c574e82b938e000e39c741e0008c8003646c8d91b2364410822604cc001331d6000710dc320610dd9840006ec8692d376000764a40003b2000000000020040080100200400874310620c41883100006d0004fcb19870004fc5a8e82c60007b8ae8003dc0000000000022420000112000000003f80015e800664000a7000000764a400041200000000000668848003346e0003144308610c2184302f0b52184c0981302604c0410d92600000000000000000000000000000000000000000000000000000800000004001433dc7b8f71ee3dc248a01ee558001972ac65c000ff00038e000e39370000008c800244488911222441d03a1d0244000911222d40003a0007b8d69ee35a0007f99735a5ce001bb8006ee0011c8000000013c000778000000001120004480100000000800000acd110005660000000000060878800304680002fc0006548200032a00000000000aed15000576b2c0042742c8590b21642c2e8b42162d45a8b516a2d42f05e218000f41a73d069c9d0003d0244000910920000003a0003ac758eb1d63ac1e8941d60000000000000000000000000000670004300000000000000216800ae2000000004fc9f93f27e4fccb0e84880000000000000000000000000f69820007289f8003da0004fc5780027e574002b9694d29a534a6947b94e34a000000000000000000000000000000000d6000000000000001fc000000000000000000000001f000000000003a0740e81d03a01d0911d000000000000000000000003a0740e81d03a01d0911d0590918002c848c3a90d2465449680025a4b43f8fa25a3a0740e81d03a01d0911d03a0740e81d03a01d0911d03a0740e81d03a01d0911d0280000a00af000000490000000000016a000000000000006e0001b8250170001b8430740001d03a01d0b51d0514001451f9000000ee0003a0740e81d03a01d0911d03a0740e81d03a01d0911d04a89512a2544a83e0d32543a0740e81d03a01d0911d03dc000f715d000000a00004788f11e23c478380c723c00000000164000000000003a0740e81d03a01d0911d03a0740e81d03a01d0911d00000000009200000000000000740001d02801d0001d0430740001d03a01d0b51d03a00000008c000000910005440000015e000000fa000538a714e29c538500f729c3a0740e81d03a01d0911d050e001439f6000000ec800538a714e29c538500f729c000adc0032c3ec56c002b73a0740e81d03a01d0911d0002004008010020040080150e001439f6000000ec8003ac758eb1d63ac1e8941d61f43e87d0fa1f40042615d358000d611b0000007f0000000000015e00000000000558cb95600065c748ff32e098000000000000000080000000000149000000000000006f8001be25c188001be430980001d03a0410b52603a0861300003a02f0912185449680025a4b43f8fa25a424000000ce000000b2000002004008010020040080100200400801002004008013a0740e81d03a01d0911d03ac000eb14500000094000002004008010020040080100200400801002004008013a0740e81d03a01d0911d050e001439f6000000ec800002004008010020040080154c001942a6650000fc000000b24002c94725b4002c94ea0013a9e4000000e380015e2bc578af15e0040095d000740e82184c01d0001d04c0000e81d0430000d90000000000014900000000000548001b28007b4000fb0003a0000e813f0000009100050e00000143000000ec8000009740025d39a4040025d3a0740e81d03a01d0911d00020040080100200400801430740001d03a01d0b51d05449680025a4b43f8fa25a3a0740e81d03a01d0911d00020040080100200400801000740001d02801d0001d061ca81872a0000511302a031c000c70fd0000007000050e001439f6000000ec80000200400801002004008013a0740e81d03a01d0911d03a0740e81d03a01d0911d0244488b51b20000043a1224fc0013f1ed000000e800026e0009b8ee000000448006587d8002b70002693f1f656e001439f6000001048000020040080100200400801490001241b7000000cd000000cb0fb00056e7400032c3a0740e81d03a01d0911d000200400801002004008014fc9f93f27e4fc488e827e00000000040000000000000020040080100200400801538a714e29c538500f729c000740001d02801d0001d03a0740e81d03a01d0911d0430740001d03a01d0b51d0000a51092944244e0002945cc958002e60003e91c2565c8000001a00000011b00000024800092014004000b80020040080100200400801644001912910000013a00056e001961f6000001048002380008e08b00000037000002004008010020040080100200400801002004008012ee000bb8e6000000648004fe0013f9ee000000e8800538a714e29c538500f729c4308610c2184302f0b5218000740001d02801d0001d044288510a21442314b9a2100000000000000000000002e000000026000000610000020040080100200400801a6c000003f2000002440000000000000000000000000658001b929c0000013f000538a714e29c538500f729c3da000f695d0000009f8004fc9f93f27e4fc488e827e5aeb5d6bad75ae5ed14ad7002004008010020040080100000000000000000000000020040080100200400801c3e00000000000002b8800002004008010020040080100000000602000000000008295c6a0a573a8295cca0a572a8295c895c570a5715c6ab8000846e57141acae29a07192b879824d4ae22807802b8570adfcae15c2b7e2b87b01e04ae29a077c2b8b581decae17a387a2b8858244cae15c16792b86009de0ae15c0d772b87b01dd8ae32407752b87080cc4ae1e007742b88a0e1ccae15c03722b88442420ae1c807092b89481dc4ae15c01702b857091bcae19e276e2b857015b0ae15c056d2b85e80da8ae29a07692b89d8e1a0ae1e603664085709114ae22e07672b89c01c64ae29a38652b85700d90ae19e07632b8798e180ae15c01622b85705c2cd215c5f5c2b85700578ae162245d2b88289d710515c3d072b8570ad6cae15c055a2b8ac81d64ae1bf03582b85701d5cae2b238562b8ae00d54ae20a07542b8b701d4cae1ec38522b8ae01ca4ae15c510b2b8744588cae2010d4f2b88101d38ae20a4d32414571301cae15c014a414571241cae15c0d4b2b8570151cae15c16462b88281d10ae20a07432b85709d00ae1e62b422b8ae01c64ae20a07412b85d09100ae15c0d0f2b85dce0fcae213383e2b88280d84ae20a073d2b88281ce4ae15c3c212b8ae0e0ecae1770d3a2b8690e448ae2a038372b89c81cd8ae15c0d34414570ccc8ae1c203312b8d981cc0ae17a032f2b857004b8ae210032d2b85700cb0ae15c242a2b89481ca0ae1ec27262e05706c2cae15c05042b872d7c94ae15c24232b89c00df4ae2010d222b8570e084ae15c0d202b8d481c7cae29b031e2b8b883474ae2010d1c2b866c0c68d227007182b88a05854d6a460714008610244c4815c5f122b8ac81d21b315c05110e46fc2440dc95c0d0f2b8ac80c38ae2450d0c4148281c1ccb991030b2b89c81c285395c09082b89f41c1a2795c05042b8a6c0c08ae0000100abbba308b882c17363]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cs31_14 : Covered 3 1 (marked 3 s31_14) := byD (by decide) (by decide) s31_14 (by decide +kernel)
def s31_15 : List Nat := [0x6c17210c88182dc81906205b7200c881904405b6200c810104391b60c4c80200433102c988305c8db0626c172100390864405922060b10305b90325c8006620c831324188161c80b6e46191032588006440c822024172161880b6c40190e425872064080821c8416626d972105989860c4db0622c33106cb9190040582e464310021988164c4db2e20c031060b90861c8c32626cb1010039182cc4592206011032db90b25c8c16200c331064b91961c80066205972324188021c85b6e464b3102c39186440c96202c372165880905c80862020929004840965c8db6622c310060b88321c84b0e461b3132c188104a4416622181002494812020d96e42cb31324989860c4c86202c331160b90300c4082522490812004196dc4cb2622497210c391864c4c166220108104840920a4400522c97212598830cc40b2e400829024148904a40025264b3112c988b2c404825204108120840824a40121025972164988924a4cb06264131104040820a40925204808165989964c4c92622097212c988100a40825224929124840900205926224972025988924a44105220908124148800a40021024b3112c880120a44105200129004040b20c44821000029020040820a44001000029000001860c4596626d97100094800cc4186626d831165988004a44125261b3136c188300c4186620002936db69b60c44105220b31124949b65c4c326204129060188305c4db2e200331061989b6cc4db2e20033130c188920a45906220b3100094892cc4182e22c931164989b6cc44924961b3136db88b20c41866261831104149b60c4000520433136db68000021806220b3132db89b65c4590626d971164989860c4db6622492930c988300c4182e26db3100014800cc4cb26200129165989b65c41866261b3132c988b20c4592622c831000148924a40825224b3136db88820a4000010c171165989b6dc4c36620000112494882cc4182e20012936cb88b24c4db2e26db7130c188920a45906200029060188924a4490526db6d32db88924a4596626db7130c988820a4492522c931104148b24c45926200029061988004a4182e224829020149964c44966220929164188000a4490522c931000948b2cc4592622492536db89960c4412522c931020948104a4492526db7132c988924a45966200029020148924a45926220829124948b24c4082522c931124948b24c44925224829000148924a44966204129124928000a40025224929164188000a40005224929104148000060009b6db32100148801c85b62425972100148904a4586e42db1210c090b6c484821224172124949b6cc8c86242c33210c091860c8db6642007210c391b6cc8400e42c31212484896448482e420029124b91860c84b26425932161b91b6dc85b6242591216189080024410e46db3206439086048586246cb7236d99096448db6642417212cb90964c8c96646431216199086048c30642db72100048801c8596642002912cb91b6cc8430e42c37216599096448cb0e42593212c89080024db6e424972120849860c84b2e46db72161b90924a4482e465832100148964c8db6e46db72325990b0c48492122587212c891924c8cb0e42000912494892424db6e46cb72124949900484b2e46db72161990b0c484925225932120848965c84b26425932100049920c8430e42002930c19092424410122cb32124b91b6dc84825220009124848964c8400522597212c991b6dc8492522412912c990820a44105224929165991b24c84821224929100048820244b2642410936db90924a44b26420829124948904244b2642d93212494892424db66424929124b90924a4000002082936c89080024400526d97212494896448d902464832100049b2c48492526401212084886048400120c012300091b6db6000036db6d924925b6db6000030000180000c00002db6db2492580000c924964924b6db6d924925b6db6db6db0000180000400006db6db6db6d92492c924964924b6db6db6db6c000060000300001800005b6db60000300001b6db6db6db6000036db6d92492db6db6492492492592492c92496db6db00000b6db6c00006492492492592492492492db6db6db6d92492c00006db6db2492580000c00002db6db6db6d80000492496db6db6db6d924925b6db6492496db6db6db6c92496db6db00001800005b6db6000036db6d80000492492000016db6d92492c00006492496db6db6db6c924964924b24924924924000064924b00000b6db6c924964924b2492580000492496db6db2492492492c00002000012492492492db6db6db6db24925924924000020000124925924925b6db64924b24924b6db6c924924924b24924924924924924924b0000092492c000020000124925800005b6db64924b2492492492c924920000124925924924000024924924925924925b6db64924b24924924924924960000300000924925b6db6492492492592492c00006492492492580000492492000032492492492492492000012492480000c92492000012492480000c9249200004d2f2eae2daca88d6a0b057cd2eb720acdeaaf056ac26ab6aa9cdea382a7c829b09a5d76931352d692f848bd568f82a2d1e8737a0c167f9e9dd68ff0a9cd4a6f139adea673f98c14df5397d1e5b5895dea536a93cde4b5a91dea436a8fd2e3b108dd696b105fc1e33528bc36275a55d62235a26c262b1687c5a1b0d5ae11475583e09f70781cde034b7fc29fb7c7bc151f7a4ed687f7978d49df4376de9d70774de9cf1672d2dc75a70c9dbf3f6ed1db7586cd69af6a69c7da30967c1cbb0509de9972066cdd930d4bd558f1f62c1d871660c9c4b075fc157b135dd4d735a85c356f1316c29675857c815b5554d49471303d6143094fc593b164dde9334b4ac41270748c146f4746c4d171044d0d0b2741c81033f3ec28f7133cc58ef0a3ac58e71638cdcdb1310c24d75834c40cf1b32c7cc70d30c64675d2fc4c1f052dc40b3162bc24ab2029c4c831628c9897130dd74931623c584f5322d4c87201cc7c7b271dc4c670a06c6c6b1618c285f0505c58575314c58471006c403f050ec3433530bc280b0908c1c1b0504c0c0a01003333130718aec47762,0x248045a6d3a9a6dd69a4ab493552490a9a69d49b4ea49a710412a9a4954926aa69355a4928824854924a2080430433090484482006410c52cb3293599492cc2086630590a9a4b448208a4904120861960116964a6c12152c82182010c820000000124924924936d26a24924db6db4924856d24a249249249289249249249b6db75b6db49249200000b692512492492492000002492136db6eda494492492492512492400000db6dbb692512492ada4b449249249248000009249449249b6b62000000904114934eb6db752492a924944924ab6db7534d3adb69d4924aa493512492a924d54924aa49255b692a924114b2cca492100000090400db6dca59665b6b32925994924aa493512080292410000002410c52492a924856da18a59040000022080169208b6db7124926db6dd69a4a24924da492ad269c4924a248045a4928924936924ab6d3512412ad249400000248045a4928924936924a24924da4d389249200000248665a492ad24944924a24924da4822db5d96964a24924800000924936b0185c9725a9625295a823556d963723d96389ec823561d583557df4b561de7379dd96b449d55f7d2df13264c8533d3d517560d55f7d2d1433ced56f555cd3354bd92b1c6d5177c4c30a040333323071625c88be3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cs31_15 : Covered 3 1 (marked 3 s31_15) := byD (by decide) (by decide) s31_15 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
def u31_0 : List Nat := [0x808100c00c040c04100810041408040501004040c0c0c0c008080808100408041c1c441c1c641c1c641c1c481c1c441c1c201c1c641c1c001c1c2c1c1c281c1c241c1c004220822584a5f,0xc100c1080810100101410141418040501004040c0c0c0c0080808081014080c1c1c641c1c441c1c481c1c641c1c641c1c001c1c4c1c1c201c1c2c1c1c281c1c241c1c004220822ccd817]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cu31_0 : Covered 3 1 (marked 3 u31_0) := byN (by decide) (by decide) u31_0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
def V31 : Nat := 0x1001480000000044000000000045423c454a00454a01036902464300040000f4a41065a408602600040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054a0000000000040000010000000005a400010a00040000001800004000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000800000018400000000000054000000000400000000000400001030000000b00000000f00000000003410003400200054054458001054000010000454a00000828002602400a00214a00000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040040040001500000040000042000000090002400a0000004a400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018474b1065a455555908206a00000018444810050010444808204010454a00000018474b59010292454a100500106184000000406420900504104408041751104059000000555419080040208a2b28024008206800000000000000054210050010400008004000000000000000000000000000000018474b00474b1005a4104008282a401065a400054210050010400028024055555901474950058455501908204008206a02064390050010000808004010004018656a18004010444810000010004018644818004010444810004018454a00000010430b5501022a414a180040106184180040586460980400104448451751744448104448184448100040208a2bac04401820681000400005000005201865a61005840005000005000005201065a000050000050000052000052018474b5804208005a0000000000000000000000000000000100584500d945557591005841005a40005008009b008226b0004260005000000400040081000401045cc00004000004000444810004010454800004000444800400810440818010220404810004010418c100040006420300440004408041011045459000000455419000040208a083004400820ea0000400000400020400800400000400820ee00004000004008004000004008002a00204000204008204004204018454a0800400020800800400c20401065840000400400400c204000004055555900000000000000000000000000000000000000000000000000000000000000000000202200042600400408200000202218216a00012a012022020002080cb60804a6086cb640049680082000400400501410c015104584004004aaaa80aa22008ab880082080aaaaa600000000000000000000000000000000000000000000000000000000000000000200016a0001420000020001400000000000800004a600000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202200000600400408200000000000000000000000000000000000000000202200000600501408200000000000216a0804a610501908204000000001202200000600400400208000000002044200018010400408208000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016a0000020004a0000004000a800004a6000040000000000000000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002218212a00012200002200002200002218656a00012200002200206a00000000000000000000000000000000012218236b00012201012902022a000022d9012203012a00002200012a00206ada656a03652200454a00206a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014001214000000000014a00000200002a0200020001020000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000860060000000000020000000000001865a60000000800860000000000000860860000000000060000000000000000000000000000000000040000060150020000040000060800861801021aa1861001840800860000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000804804800004800000800004a40000208000200000260004200000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040040040000040045800000040000040040041000041045cc00000400400400400400400404119510c00410000410400810000404545920800400000000000000000000000000000000000410c0040080045555950000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000800000000020260000000020000800800000000820ee0020000020000020800030000000860800800820400800800410800020680000000030000010800000000820a6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem E31 : Covered 3 1 V31 := mergeCover (cover_or (cover_or cs31_15 (cover_or cs31_14 (cover_or cs31_13 (cover_or cs31_12 (cover_or cs31_11 (cover_or cs31_10 (cover_or cs31_9 (cover_or cs31_8 (cover_or cs31_7 (cover_or cs31_6 (cover_or cs31_5 (cover_or cs31_4 (cover_or cs31_3 (cover_or cs31_2 (cover_or cs31_1 (cs31_0)))))))))))))))) (cu31_0)) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3100 : passes 3 1 V31 0 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3101 : passes 3 1 V31 0 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3102 : passes 3 1 V31 0 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3103 : passes 3 1 V31 0 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3104 : passes 3 1 V31 0 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3105 : passes 3 1 V31 0 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3106 : passes 3 1 V31 0 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3110 : passes 3 1 V31 1 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3111 : passes 3 1 V31 1 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3112 : passes 3 1 V31 1 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3113 : passes 3 1 V31 1 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3114 : passes 3 1 V31 1 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3115 : passes 3 1 V31 1 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3116 : passes 3 1 V31 1 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3120 : passes 3 1 V31 2 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3121 : passes 3 1 V31 2 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3122 : passes 3 1 V31 2 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3123 : passes 3 1 V31 2 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3124 : passes 3 1 V31 2 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3125 : passes 3 1 V31 2 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3126 : passes 3 1 V31 2 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3130 : passes 3 1 V31 3 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3131 : passes 3 1 V31 3 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3132 : passes 3 1 V31 3 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3133 : passes 3 1 V31 3 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3134 : passes 3 1 V31 3 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3135 : passes 3 1 V31 3 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3136 : passes 3 1 V31 3 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3140 : passes 3 1 V31 4 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3141 : passes 3 1 V31 4 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3142 : passes 3 1 V31 4 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3143 : passes 3 1 V31 4 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3144 : passes 3 1 V31 4 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3145 : passes 3 1 V31 4 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3146 : passes 3 1 V31 4 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3150 : passes 3 1 V31 5 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3151 : passes 3 1 V31 5 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3152 : passes 3 1 V31 5 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3153 : passes 3 1 V31 5 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3154 : passes 3 1 V31 5 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3155 : passes 3 1 V31 5 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3156 : passes 3 1 V31 5 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3160 : passes 3 1 V31 6 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3161 : passes 3 1 V31 6 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3162 : passes 3 1 V31 6 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3163 : passes 3 1 V31 6 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3164 : passes 3 1 V31 6 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3165 : passes 3 1 V31 6 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3166 : passes 3 1 V31 6 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3170 : passes 3 1 V31 7 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3171 : passes 3 1 V31 7 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3172 : passes 3 1 V31 7 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3173 : passes 3 1 V31 7 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3174 : passes 3 1 V31 7 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3175 : passes 3 1 V31 7 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w3176 : passes 3 1 V31 7 6 := by decide +kernel
theorem d31 : Done 3 1 := assemble (by decide) E31 (by
  apply eight
  · apply seven
    · exact w3100
    · exact w3101
    · exact w3102
    · exact w3103
    · exact w3104
    · exact w3105
    · exact w3106
  · apply seven
    · exact w3110
    · exact w3111
    · exact w3112
    · exact w3113
    · exact w3114
    · exact w3115
    · exact w3116
  · apply seven
    · exact w3120
    · exact w3121
    · exact w3122
    · exact w3123
    · exact w3124
    · exact w3125
    · exact w3126
  · apply seven
    · exact w3130
    · exact w3131
    · exact w3132
    · exact w3133
    · exact w3134
    · exact w3135
    · exact w3136
  · apply seven
    · exact w3140
    · exact w3141
    · exact w3142
    · exact w3143
    · exact w3144
    · exact w3145
    · exact w3146
  · apply seven
    · exact w3150
    · exact w3151
    · exact w3152
    · exact w3153
    · exact w3154
    · exact w3155
    · exact w3156
  · apply seven
    · exact w3160
    · exact w3161
    · exact w3162
    · exact w3163
    · exact w3164
    · exact w3165
    · exact w3166
  · apply seven
    · exact w3170
    · exact w3171
    · exact w3172
    · exact w3173
    · exact w3174
    · exact w3175
    · exact w3176)
def V40 : Nat := 0
theorem E40 : Covered 4 0 V40 := cover_zero _ _
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4000 : passes 4 0 V40 0 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4001 : passes 4 0 V40 0 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4002 : passes 4 0 V40 0 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4003 : passes 4 0 V40 0 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4004 : passes 4 0 V40 0 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4005 : passes 4 0 V40 0 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4006 : passes 4 0 V40 0 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4010 : passes 4 0 V40 1 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4011 : passes 4 0 V40 1 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4012 : passes 4 0 V40 1 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4013 : passes 4 0 V40 1 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4014 : passes 4 0 V40 1 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4015 : passes 4 0 V40 1 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4016 : passes 4 0 V40 1 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4020 : passes 4 0 V40 2 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4021 : passes 4 0 V40 2 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4022 : passes 4 0 V40 2 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4023 : passes 4 0 V40 2 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4024 : passes 4 0 V40 2 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4025 : passes 4 0 V40 2 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4026 : passes 4 0 V40 2 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4030 : passes 4 0 V40 3 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4031 : passes 4 0 V40 3 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4032 : passes 4 0 V40 3 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4033 : passes 4 0 V40 3 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4034 : passes 4 0 V40 3 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4035 : passes 4 0 V40 3 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4036 : passes 4 0 V40 3 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4040 : passes 4 0 V40 4 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4041 : passes 4 0 V40 4 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4042 : passes 4 0 V40 4 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4043 : passes 4 0 V40 4 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4044 : passes 4 0 V40 4 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4045 : passes 4 0 V40 4 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4046 : passes 4 0 V40 4 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4050 : passes 4 0 V40 5 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4051 : passes 4 0 V40 5 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4052 : passes 4 0 V40 5 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4053 : passes 4 0 V40 5 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4054 : passes 4 0 V40 5 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4055 : passes 4 0 V40 5 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4056 : passes 4 0 V40 5 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4060 : passes 4 0 V40 6 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4061 : passes 4 0 V40 6 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4062 : passes 4 0 V40 6 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4063 : passes 4 0 V40 6 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4064 : passes 4 0 V40 6 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4065 : passes 4 0 V40 6 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4066 : passes 4 0 V40 6 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4070 : passes 4 0 V40 7 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4071 : passes 4 0 V40 7 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4072 : passes 4 0 V40 7 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4073 : passes 4 0 V40 7 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4074 : passes 4 0 V40 7 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4075 : passes 4 0 V40 7 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4076 : passes 4 0 V40 7 6 := by decide +kernel
theorem d40 : Done 4 0 := assemble (by decide) E40 (by
  apply eight
  · apply seven
    · exact w4000
    · exact w4001
    · exact w4002
    · exact w4003
    · exact w4004
    · exact w4005
    · exact w4006
  · apply seven
    · exact w4010
    · exact w4011
    · exact w4012
    · exact w4013
    · exact w4014
    · exact w4015
    · exact w4016
  · apply seven
    · exact w4020
    · exact w4021
    · exact w4022
    · exact w4023
    · exact w4024
    · exact w4025
    · exact w4026
  · apply seven
    · exact w4030
    · exact w4031
    · exact w4032
    · exact w4033
    · exact w4034
    · exact w4035
    · exact w4036
  · apply seven
    · exact w4040
    · exact w4041
    · exact w4042
    · exact w4043
    · exact w4044
    · exact w4045
    · exact w4046
  · apply seven
    · exact w4050
    · exact w4051
    · exact w4052
    · exact w4053
    · exact w4054
    · exact w4055
    · exact w4056
  · apply seven
    · exact w4060
    · exact w4061
    · exact w4062
    · exact w4063
    · exact w4064
    · exact w4065
    · exact w4066
  · apply seven
    · exact w4070
    · exact w4071
    · exact w4072
    · exact w4073
    · exact w4074
    · exact w4075
    · exact w4076)
def V41 : Nat := 0
theorem E41 : Covered 4 1 V41 := cover_zero _ _
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4100 : passes 4 1 V41 0 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4101 : passes 4 1 V41 0 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4102 : passes 4 1 V41 0 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4103 : passes 4 1 V41 0 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4104 : passes 4 1 V41 0 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4105 : passes 4 1 V41 0 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4106 : passes 4 1 V41 0 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4110 : passes 4 1 V41 1 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4111 : passes 4 1 V41 1 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4112 : passes 4 1 V41 1 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4113 : passes 4 1 V41 1 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4114 : passes 4 1 V41 1 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4115 : passes 4 1 V41 1 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4116 : passes 4 1 V41 1 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4120 : passes 4 1 V41 2 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4121 : passes 4 1 V41 2 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4122 : passes 4 1 V41 2 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4123 : passes 4 1 V41 2 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4124 : passes 4 1 V41 2 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4125 : passes 4 1 V41 2 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4126 : passes 4 1 V41 2 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4130 : passes 4 1 V41 3 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4131 : passes 4 1 V41 3 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4132 : passes 4 1 V41 3 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4133 : passes 4 1 V41 3 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4134 : passes 4 1 V41 3 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4135 : passes 4 1 V41 3 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4136 : passes 4 1 V41 3 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4140 : passes 4 1 V41 4 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4141 : passes 4 1 V41 4 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4142 : passes 4 1 V41 4 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4143 : passes 4 1 V41 4 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4144 : passes 4 1 V41 4 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4145 : passes 4 1 V41 4 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4146 : passes 4 1 V41 4 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4150 : passes 4 1 V41 5 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4151 : passes 4 1 V41 5 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4152 : passes 4 1 V41 5 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4153 : passes 4 1 V41 5 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4154 : passes 4 1 V41 5 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4155 : passes 4 1 V41 5 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4156 : passes 4 1 V41 5 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4160 : passes 4 1 V41 6 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4161 : passes 4 1 V41 6 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4162 : passes 4 1 V41 6 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4163 : passes 4 1 V41 6 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4164 : passes 4 1 V41 6 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4165 : passes 4 1 V41 6 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4166 : passes 4 1 V41 6 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4170 : passes 4 1 V41 7 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4171 : passes 4 1 V41 7 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4172 : passes 4 1 V41 7 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4173 : passes 4 1 V41 7 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4174 : passes 4 1 V41 7 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4175 : passes 4 1 V41 7 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem w4176 : passes 4 1 V41 7 6 := by decide +kernel
theorem d41 : Done 4 1 := assemble (by decide) E41 (by
  apply eight
  · apply seven
    · exact w4100
    · exact w4101
    · exact w4102
    · exact w4103
    · exact w4104
    · exact w4105
    · exact w4106
  · apply seven
    · exact w4110
    · exact w4111
    · exact w4112
    · exact w4113
    · exact w4114
    · exact w4115
    · exact w4116
  · apply seven
    · exact w4120
    · exact w4121
    · exact w4122
    · exact w4123
    · exact w4124
    · exact w4125
    · exact w4126
  · apply seven
    · exact w4130
    · exact w4131
    · exact w4132
    · exact w4133
    · exact w4134
    · exact w4135
    · exact w4136
  · apply seven
    · exact w4140
    · exact w4141
    · exact w4142
    · exact w4143
    · exact w4144
    · exact w4145
    · exact w4146
  · apply seven
    · exact w4150
    · exact w4151
    · exact w4152
    · exact w4153
    · exact w4154
    · exact w4155
    · exact w4156
  · apply seven
    · exact w4160
    · exact w4161
    · exact w4162
    · exact w4163
    · exact w4164
    · exact w4165
    · exact w4166
  · apply seven
    · exact w4170
    · exact w4171
    · exact w4172
    · exact w4173
    · exact w4174
    · exact w4175
    · exact w4176)
theorem verified : Verified := by
  intro d u v h w
  interval_cases d <;> interval_cases h
  · exact d10
  · exact d11
  · exact d20
  · exact d21
  · exact d30
  · exact d31
  · exact d40
  · exact d41
end R42

theorem OMA.disproof : ¬ (type_of% @OMA.S_reversible_4_states_2_symbols.main) :=
  R42.conclude R42.verified
