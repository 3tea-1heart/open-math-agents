import OMAReductions.R_oeis_a230107_R3

/-
本文件改编自 Woohyuk Cho 的 Exactly three digital rivers in base ten
https://doi.org/10.5281/zenodo.25549638 ，DigitalRivers-Companion 中的 Lean 证明。
仅保留本分支所需的模块，展开局部记号并适配 Mathlib。
MIT License

Copyright (c) 2026 Woohyuk Cho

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

-- ZeroCycle.Short.Core
-- 分开处理低位数字与高位前缀。后面用十进制数字和的递推式把迭代转回上游的 step。
namespace ZeroCycle.Short

structure Radix where
  b : Nat
  D : Nat
  minD : 5 ≤ D
  maxD : D≤15
  base : b = D+1

namespace Radix
variable (R : Radix)

def startup (_ : Radix) : Nat := 0

theorem low : 5 ≤ R.D := R.minD
theorem large : 6 ≤ R.b := by rw [R.base];have := R.low;omega
theorem pos : 0 < R.b := Nat.lt_of_lt_of_le (by decide : 0<6) R.large
theorem nontriv : 1 < R.b := Nat.lt_of_lt_of_le (by decide : 1<6) R.large
theorem dPos : 0 < R.D := Nat.lt_of_lt_of_le (by decide : 0<5) R.low

theorem exponentBound : 2*R.startup+5 ≤ R.D := by
  unfold startup;have := R.low;omega

theorem pow_pos (k : Nat) : 0 < R.b^k := Nat.pow_pos R.pos
theorem pow_mono {i j : Nat} (h : i ≤ j) : R.b^i ≤ R.b^j := Nat.pow_le_pow_right R.pos h
theorem grows (n : Nat) : n < R.b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := Nat.mul_le_mul_left (R.b^n) R.large
    rw [Nat.pow_succ]
    omega

def s (x : Nat) : Nat :=
  if x=0 then 0 else x%R.b + s (x/R.b)
termination_by x
decreasing_by exact Nat.div_lt_self (by omega) R.nontriv

def F (x : Nat) := x+R.s x
def T (d x : Nat) := R.F x+d

def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => iter f n (f x)

def Meet (e x y : Nat) := ∃ i j, iter (R.T e) i x = iter (R.T e) j y

theorem s_zero : R.s 0=0 := by rw [s]; simp
theorem s_div (x : Nat) : R.s x = R.s (x/R.b)+x%R.b := by
  by_cases h : x=0
  · subst x; simp [R.s_zero]
  rw [s, if_neg h, Nat.add_comm]

theorem digit (p i : Nat) (hi : i < R.b) : R.s (R.b*p+i) = R.s p + i := by
  rw [R.s_div (R.b*p+i),Nat.mul_add_div R.pos,Nat.mul_add_mod,Nat.mod_eq_of_lt hi,
      Nat.div_eq_of_lt hi,Nat.add_zero]

theorem small (x : Nat) (h : x < R.b) : R.s x = x := by
  simpa [R.s_zero] using R.digit 0 x h

theorem s_pos (x : Nat) (hx : 0 < x) : 0 < R.s x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x < R.b
    · rwa [R.small x h]
    have t := ih (x/R.b) (Nat.div_lt_self hx R.nontriv)
      ((Nat.le_div_iff_mul_le R.pos).mpr (by rw [Nat.one_mul];omega))
    rw [R.s_div x];omega

theorem s_self (x : Nat) : R.s x ≤ x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x = 0
    · subst x;rw [R.s_zero]
    have t := ih (x/R.b) (Nat.div_lt_self (by omega) R.nontriv)
    have := Nat.div_add_mod x R.b
    have := Nat.le_mul_of_pos_left (x/R.b) R.pos
    rw [R.s_div x];omega

theorem lowDigits (m x : Nat) (hx : x < R.b^m) : R.s x ≤ R.D*m := by
  induction m generalizing x with
  | zero => rw [Nat.pow_zero] at hx;rw [show x=0 by omega,R.s_zero];omega
  | succ m ih =>
    rw [Nat.pow_succ] at hx
    have := ih (x/R.b) ((Nat.div_lt_iff_lt_mul R.pos).mpr hx)
    have := Nat.mod_lt x R.pos
    have := R.base
    rw [R.s_div x,Nat.mul_succ];omega

theorem prefixSum (q m x : Nat) (hx : x < R.b^m) :
    R.s (q*R.b^m+x) = R.s q+R.s x := by
  induction m generalizing x with
  | zero =>
    rw [Nat.pow_zero] at hx
    simp [show x=0 by omega,R.s_zero]
  | succ m ih =>
    rw [Nat.pow_succ] at hx
    have e : q*R.b^(m+1)+x = R.b*(q*R.b^m+x/R.b)+x%R.b := by
      rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_add, Nat.mul_comm R.b (q*R.b^m),Nat.add_assoc,Nat.div_add_mod]
    rw [e,R.digit _ _ (Nat.mod_lt _ R.pos),ih (x/R.b) ((Nat.div_lt_iff_lt_mul R.pos).mpr hx),
      R.s_div x,Nat.add_assoc]

theorem powSum (p : Nat) : R.s (R.b^p) = 1 := by
  simpa [R.small 1 R.nontriv,R.s_zero] using R.prefixSum 1 p 0 (R.pow_pos _)

theorem complement (m x : Nat) (hx : x < R.b^m) :
    R.s (R.b^m-1-x)+R.s x = R.D*m := by
  induction m generalizing x with
  | zero =>
    rw [Nat.pow_zero] at hx
    simp [show x=0 by omega,R.s_zero]
  | succ m ih =>
    rw [Nat.pow_succ] at hx ⊢
    have hdiv := (Nat.div_lt_iff_lt_mul R.pos).mpr hx
    have hmod := Nat.mod_lt x R.pos
    have ha := R.base
    have hd := Nat.div_add_mod x R.b
    have l := Nat.mul_le_mul_left R.b hdiv
    rw [Nat.mul_succ] at l
    have e : R.b^m*R.b-1-x = R.b*(R.b^m-1-x/R.b)+(R.D-x%R.b) := by
      rw [Nat.mul_comm (R.b^m) R.b,Nat.mul_sub,Nat.mul_sub,Nat.mul_one]
      omega
    rw [e,R.digit _ _ (by omega),R.s_div x,Nat.mul_succ]
    have := ih _ hdiv
    omega

end Radix
end ZeroCycle.Short

-- ZeroCycle.Short.Digits
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem congrS (x : Nat) : ∃ j : Nat, x = R.s x+R.D*j := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x=0
    · exact ⟨0,by simp [h,R.s_zero]⟩
    obtain ⟨j,e⟩ := ih (x/R.b) (Nat.div_lt_self (by omega) R.nontriv)
    refine ⟨x/R.b+j,?_⟩
    have hd := Nat.div_add_mod x R.b
    have hm : R.b*(x/R.b) = R.D*(x/R.b)+x/R.b := by
      generalize x/R.b = y
      rw [R.base,Nat.succ_mul]
    rw [R.s_div x,Nat.mul_add]
    omega

theorem nextDigit (x : Nat) : R.s (x+1) ≤ R.s x+1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    have h := Nat.mod_lt x R.pos
    have d := Nat.div_add_mod x R.b
    rw [R.s_div x]
    by_cases r : x%R.b+1 < R.b
    · rw [show x+1 = R.b*(x/R.b)+(x%R.b+1) by omega,R.digit _ _ r,Nat.add_assoc]
    have := R.large
    have t := ih (x/R.b) (Nat.div_lt_self (by omega) R.nontriv)
    rw [show x+1 = R.b*(x/R.b+1)+0 by rw [Nat.mul_succ];omega,R.digit _ _ R.pos]
    omega

theorem addSmall (x y : Nat) : R.s (x+y) ≤ R.s x+y := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [← Nat.add_assoc]
    have := R.nextDigit (x+y)
    omega

theorem subadd (x y : Nat) : R.s (x+y) ≤ R.s x+R.s y := by
  induction x using Nat.strongRecOn generalizing y with
  | ind x ih =>
    by_cases h : x=0
    · simp [h,R.s_zero]
    have a := ih (x/R.b) (Nat.div_lt_self (by omega) R.nontriv) (y/R.b)
    have t := Nat.div_add_mod x R.b
    have u := Nat.div_add_mod y R.b
    have p := Nat.mod_lt x R.pos
    have q := Nat.mod_lt y R.pos
    have l := R.large
    by_cases e : x%R.b+y%R.b < R.b
    · rw [show x+y = R.b*(x/R.b+y/R.b)+(x%R.b+y%R.b) by rw [Nat.mul_add];omega,
        R.digit _ _ e,R.s_div x,R.s_div y]
      omega
    have m := R.nextDigit (x/R.b+y/R.b)
    rw [show x+y = R.b*(x/R.b+y/R.b+1)+(x%R.b+y%R.b-R.b) by rw [Nat.mul_succ,Nat.mul_add];omega,
        R.digit _ _ (by omega),R.s_div x,R.s_div y]
    omega

theorem twoDigitNext {x : Nat} (h : x+1 < R.b^2) :
    R.s x+1 ≤ R.s (x+1)+R.D := by
  have r := Nat.mod_lt x R.pos
  have d := Nat.div_add_mod x R.b
  have t := R.base
  rw [Nat.pow_two] at h
  by_cases a : x%R.b+1 < R.b
  · rw [show x+1 = R.b*(x/R.b)+(x%R.b+1) by omega,R.digit _ _ a,R.s_div x]
    omega
  have l : x/R.b+1 < R.b := by
    apply Nat.lt_of_mul_lt_mul_left (a := R.b)
    rw [Nat.mul_succ]
    omega
  rw [show x+1 = R.b*(x/R.b+1)+0 by rw [Nat.mul_succ];omega,
    R.digit _ _ R.pos,R.s_div x,R.small (x/R.b+1) l,R.small (x/R.b) (by omega)]
  omega

theorem monotoneOne {x : Nat} (h : x+R.D < R.b^3) : R.F x ≤ R.F (x+R.D) := by
  have p := Nat.div_add_mod x R.b
  have q := Nat.mod_lt x R.pos
  have a := R.base
  unfold F
  rw [R.s_div x]
  by_cases r : x%R.b=0
  · rw [show x+R.D = R.b*(x/R.b)+R.D by omega,R.digit _ _ (by omega)]
    omega
  have l : x/R.b+1 < R.b^2 := by
    have t : R.b*(x/R.b+1) < R.b*R.b^2 := by
      rw [Nat.mul_succ,Nat.mul_comm R.b (R.b^2),← Nat.pow_succ,show Nat.succ 2=3 by rfl]
      omega
    exact Nat.lt_of_mul_lt_mul_left t
  have t := R.twoDigitNext l
  rw [show x+R.D = R.b*(x/R.b+1)+(x%R.b-1) by rw [Nat.mul_succ];omega,R.digit _ _ (by omega),Nat.mul_succ]
  omega

theorem monotoneMany (x j : Nat) (h : x+R.D*j < R.b^3) : R.F x ≤ R.F (x+R.D*j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,← Nat.add_assoc] at h ⊢
    exact Nat.le_trans (ih (by omega)) (R.monotoneOne h)

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Phase
namespace ZeroCycle.Short.Radix
variable (R : Radix)

def EqD (x y : Int) := ∃ n : Int, x = y+(R.D:Int)*n

variable {R}
theorem EqD.refl (x : Int) : R.EqD x x := ⟨0,by simp⟩
theorem EqD.symm {x y : Int} (h : R.EqD x y) : R.EqD y x := by
  obtain ⟨n,rfl⟩ := h
  exact ⟨-n,by rw [Int.mul_neg];omega⟩
theorem EqD.trans {x y z : Int} (a : R.EqD x y) (c : R.EqD y z) : R.EqD x z := by
  obtain ⟨n,rfl⟩ := a
  obtain ⟨m,rfl⟩ := c
  exact ⟨m+n,by rw [Int.mul_add];omega⟩
theorem EqD.add {x y z w : Int} (a : R.EqD x y) (c : R.EqD z w) :
    R.EqD (x+z) (y+w) := by
  obtain ⟨n,rfl⟩ := a
  obtain ⟨m,rfl⟩ := c
  exact ⟨n+m,by rw [Int.mul_add];omega⟩
theorem EqD.sub {x y z w : Int} (a : R.EqD x y) (c : R.EqD z w) :
    R.EqD (x-z) (y-w) := by
  obtain ⟨n,rfl⟩ := a
  obtain ⟨m,rfl⟩ := c
  exact ⟨n-m,by rw [Int.mul_sub];omega⟩
theorem EqD.offset {x y : Int} (a : R.EqD x y) (z : Int) : R.EqD (x+z) (y+z) :=
  a.add (.refl z)
theorem EqD.step {x y : Int} (a : R.EqD x y) (l : y < x) : y+(R.D:Int) ≤ x := by
  obtain ⟨n,rfl⟩ := a
  have p : 0<(R.D:Int) := by have := R.dPos;omega
  have hn : 1 ≤ n := by
    by_cases h : n≤0
    · have := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt p);rw [Int.mul_zero] at this;omega
    omega
  have := Int.mul_le_mul_of_nonneg_left hn (Int.le_of_lt p)
  rw [Int.mul_one] at this
  omega

theorem EqD.small {x y : Int} (a : R.EqD x y) (l : 0 ≤ x) (u : x < R.D)
    (l' : 0 ≤ y) (u' : y < R.D) : x = y := by
  by_cases h : y < x
  · have := a.step h;omega
  by_cases g : x < y
  · have := a.symm.step g;omega
  omega

variable (R)

theorem digitPhase (x : Nat) : R.EqD x (R.s x) := by
  obtain ⟨j,e⟩ := R.congrS x
  exact ⟨j,by omega⟩

theorem powPhase (m : Nat) : R.EqD (R.b^m:Nat) 1 := by
  have := R.digitPhase (R.b^m)
  rw [R.powSum] at this
  exact this

theorem monotone {x y : Nat} (a : R.EqD x y) (le : x ≤ y) (h : y < R.b^3) : R.F x ≤ R.F y := by
  obtain ⟨n,e⟩ := a.symm
  have nn : 0 ≤ n := by
    by_cases l : n ≤ -1
    · have p := R.dPos
      have := Int.mul_le_mul_of_nonneg_left l (by omega : (0:Int) ≤ R.D)
      rw [Int.mul_neg,Int.mul_one] at this
      omega
    omega
  have z : y = x+R.D*n.toNat := by
    have hn : (n.toNat:Int) = n := by omega
    have d : ((R.D*n.toNat:Nat):Int)=(R.D:Int)*n := by rw [Int.natCast_mul,hn]
    omega
  rw [z] at h ⊢
  exact R.monotoneMany _ _ h

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Signed
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem sDiff (x : Nat) : ∃ m : Int, (R.s x:Int) = x+R.D*m := by
  obtain ⟨m,h⟩ := (R.digitPhase x).symm
  exact ⟨m,h⟩

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.SeedCost
namespace ZeroCycle.Short.Radix
variable (R : Radix)

def M := R.b^2
def B := R.b^3

theorem square : R.M = R.D*R.D + 2*R.D+1 := by
  unfold M
  rw [Nat.pow_two,R.base]
  ring

theorem squareLarge : 7*R.D+1 ≤ R.M := by
  have := Nat.mul_le_mul_left R.D R.low
  rw [R.square]
  omega

theorem Bmul : R.B = R.b*R.M := by rw [B,M,Nat.pow_succ,Nat.mul_comm]
theorem Blarge : 6*R.M ≤ R.B := by rw [R.Bmul];exact Nat.mul_le_mul_right _ R.large
end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Power
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem lowInclusive {x u : Nat} (hu : 1 ≤ u) (hx : x ≤ R.b^u) : R.s x ≤ R.D*u := by
  by_cases h : x = R.b^u
  · rw [h,R.powSum]
    exact Nat.mul_pos R.dPos hu
  exact R.lowDigits _ _ (by omega)

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.FwdBounds
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem powStrict {i j : Nat} (h : i < j) : R.b^i < R.b^j := by
  have p := R.pow_mono h
  have t := Nat.mul_le_mul_left (R.b^i) R.large
  have := R.pow_pos i
  rw [Nat.pow_succ] at p
  omega

theorem double {i j : Nat} (h : i < j) : 2*R.b^i < R.b^j := by
  have p := R.pow_mono h
  have t := Nat.mul_le_mul_left (R.b^i) R.large
  have := R.pow_pos i
  rw [Nat.pow_succ] at p
  omega

theorem linearGrowth (n : Nat) (hn : 3 ≤ n) : 16*n+16 < R.b^n := by
  induction hn with
  | refl => change _ < R.B;have := R.Blarge;have := R.squareLarge;have := R.low;omega
  | @step n _ ih =>
    have := Nat.mul_le_mul_left (R.b^n) R.large
    rw [Nat.pow_succ];omega

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Reverse
namespace ZeroCycle.Short.Radix
variable (R : Radix)

def Rev (C : Int) (H U : Nat) (aligned : Bool) :=
  ∀ c : Int, c ≤ C → ∃ f : Nat → Nat, ∀ i,
    H ≤ f i ∧ f i ≤ U ∧ ∀ x ≤ f (i+1),
      (aligned = true → R.EqD x ((i:Int)-c-1)) →
      (R.F x:Int)+c ≤ (f i:Int)+R.s i

theorem revMono {C C' : Int} {H H' U U' : Nat} {flag : Bool} (r : R.Rev C H U flag)
    (c : C' ≤ C) (l : H' ≤ H) (u : U ≤ U') : R.Rev C' H' U' flag := by
  intro j hj
  obtain ⟨f,hf⟩ := r j (by omega)
  exact ⟨f,fun i => ⟨Nat.le_trans l (hf i).1,Nat.le_trans (hf i).2.1 u,(hf i).2.2⟩⟩

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Boost
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem splitDigit (i p : Nat) : R.s i = R.s (i/R.b^p)+R.s (i%R.b^p) := by
  have t := R.prefixSum (i/R.b^p) p (i%R.b^p) (Nat.mod_lt _ (R.pow_pos p))
  rw [Nat.mul_comm,Nat.div_add_mod] at t
  exact t

theorem splitPhase (i p : Nat) : R.EqD i ((R.s (i/R.b^p):Int)+↑(i%R.b^p)) := by
  have a := R.digitPhase i
  rw [R.splitDigit i p, Int.natCast_add] at a
  exact a.trans ((EqD.refl _).add (R.digitPhase _).symm)

theorem costMod {p i : Nat} (hi : R.b^p ≤ i) : 1+R.s (i%R.b^p) ≤ R.s i := by
  have a := R.s_pos (i/R.b^p) ((Nat.le_div_iff_mul_le (R.pow_pos p)).mpr (by simpa using hi))
  rw [R.splitDigit i p]
  omega

theorem resetCost {u j : Nat} {c : Int} (hu : 1 ≤ u)
    (h : 2*((R.D*u:Nat):Int)+c+1 ≤ (R.D*j:Nat))
    {i x : Nat} (q : x ≤ R.b^u) (l : R.b^j ≤ i) (r : R.b^j-1-i%R.b^j ≤ R.b^u) :
    (R.F x:Int)+c+1 ≤ x+R.s i := by
  have a := R.costMod l
  have e := R.complement j _ (Nat.mod_lt i (R.pow_pos j))
  have f := R.lowInclusive hu q
  have g := R.lowInclusive hu r
  unfold F
  omega

theorem boost {C : Int} {H u j v : Nat} {flag : Bool}
    (hu : 1 ≤ u) (hj : u ≤ j) (hv : j ≤ v) (h : 2*((R.D*u:Nat):Int)+C+1 ≤ (R.D*j:Nat))
    (size : R.D*v+C.toNat+2 < R.b^(v-j))
    (r : R.Rev (C-1) H (R.b^u) flag) : R.Rev C H (R.b^v) flag := by
  intro c hc
  let Q := R.b^u
  let N := R.b^j
  let L := R.D*v+C.toNat
  have pos : 0 < N := R.pow_pos j
  have fit := R.pow_mono hj
  have r' (a : Nat) := r (c-(a+1:Nat)) (by omega)
  let f (a : Nat) := Classical.choose (r' a)
  have hf (a i : Nat) := Classical.choose_spec (r' a) i
  let k := fun i => R.s (i/N)-1
  let w := fun t => Q+t+1-N
  let g := fun i => if i < N then Q+(N-i)*L else max (f (k i) (i%N)) (w (i%N))
  have m (i : Nat) : i%N < N := Nat.mod_lt _ pos
  have top (i : Nat) : g i ≤ Q+(N-i)*L := by
    have h := (hf (k i) (i%N)).2.1
    change f (k i) (i%N) ≤ Q at h
    have := m i
    unfold g w
    split <;> omega
  have bound (i : Nat) : g i ≤ R.b^v := by
    have d := Nat.mul_le_mul_left N (Nat.le_of_lt size)
    rw [show R.D*v+C.toNat+2 = L+2 by rfl,Nat.mul_add,Nat.mul_comm N L] at d
    have e : N*R.b^(v-j) = R.b^v := by unfold N;rw [← Nat.pow_add,Nat.add_sub_of_le hv]
    rw [e] at d
    have l := Nat.mul_le_mul_right L (Nat.sub_le N i)
    rw [Nat.mul_comm N L] at l
    have := top i
    change Q ≤ N at fit
    omega
  refine ⟨g,fun i => ⟨?_,bound i,?_⟩⟩
  · have a := hf (k i) (i%N)
    have t : H ≤ f (k i) (i%N) := a.1
    have y : H ≤ Q := Nat.le_trans a.1 a.2.1
    unfold g
    split <;> omega
  intro x hx ph
  by_cases early : i < N
  · have a := top (i+1)
    have l := R.lowInclusive (by omega : 1 ≤ v) (Nat.le_trans hx (bound _))
    unfold g
    rw [if_pos early,show N-i = N-(i+1)+1 by omega,Nat.succ_mul]
    unfold L F at *
    omega
  have xq : x ≤ Q := by
    have := top (i+1)
    rw [Nat.sub_eq_zero_of_le (by omega : N ≤ i+1),Nat.zero_mul] at this
    omega
  have small (t : Nat) (ht : i%N+t+1 = N) (xt : x ≤ w (i%N)+1) (l : t ≤ Q) :
      (R.F x:Int)+c ≤ (g i:Int)+R.s i := by
    have a := R.resetCost (c:= C) hu h xq (by omega : R.b^j ≤ i)
      (by change N-1-i%N ≤ Q;omega)
    unfold g
    rw [if_neg early]
    omega
  by_cases last : i%N+1 = N
  · have q : w (i%N) = Q := by unfold w;omega
    exact small 0 (by omega) (by omega) (Nat.zero_le _)
  have dv : (i+1)/N = i/N := by
    have e := Nat.div_add_mod i N
    have := m i
    apply Nat.le_antisymm _ ((Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.mul_comm];omega))
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [Nat.succ_mul,Nat.mul_comm (i/N)]
    omega
  have rem : (i+1)%N = i%N+1 := by
    have := m i
    rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt (by omega : i%N+1 < N)]
  have a : k (i+1) = k i := by unfold k;rw [dv]
  unfold g at hx
  rw [if_neg (by omega : ¬i+1 < N),rem,a] at hx
  by_cases sm : x ≤ f (k i) (i%N+1)
  · have e := R.s_pos (i/N) ((Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.one_mul];omega))
    have d : k i+1 = R.s (i/N) := by unfold k;omega
    have ready : flag = true → R.EqD x (((i%N:Nat):Int)- (c-((k i+1:Nat):Int))-1) := by
      intro fl
      obtain ⟨n,w⟩ := ph fl
      obtain ⟨a,z⟩ := R.splitPhase i j
      change (i:Int)=(R.s (i/N):Int)+((i%N:Nat):Int)+R.D*a at z
      exact ⟨a+n,by rw [Int.mul_add];omega⟩
    have q := (hf (k i) (i%N)).2.2 _ sm ready
    change (R.F x:Int)+(c-((k i+1:Nat):Int)) ≤ (f (k i) (i%N):Int)+R.s (i%N) at q
    have eq := R.splitDigit i j
    change R.s i = R.s (i/N)+R.s (i%N) at eq
    unfold g
    rw [if_neg early]
    omega
  have := m i
  unfold w at hx
  apply small (N-1-i%N) (by omega) (by unfold w;omega)
  omega

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Coefficients
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem pivotRev {C : Int} {flag : Bool} {P H L U : Nat} (start : H ≤ P+L)
    (bound : ∀ x < P, (R.F x:Int)+C ≤ (P:Int)+L)
    (r : R.Rev (C+R.s P) L U flag) : R.Rev C H (P+U) flag := by
  intro c hc
  obtain ⟨f,h⟩ := r (c+R.s P) (by omega)
  refine ⟨fun i => P+f i,?_⟩
  intro i
  have a := h i
  dsimp only
  refine ⟨by omega,by omega,?_⟩
  intro x hx ph
  by_cases low : x < P
  · have := bound x low;omega
  let z := x-P
  have eq : P+z = x := by unfold z;omega
  have t := R.subadd P z
  rw [eq] at t
  have ready : flag = true → R.EqD z ((i:Int)-(c+R.s P)-1) := by
    intro fl
    obtain ⟨m,hx⟩ := ph fl
    obtain ⟨n,w⟩ := R.digitPhase P
    exact ⟨m-n,by rw [Int.mul_sub];omega⟩
  have w := a.2.2 z (by omega) ready
  unfold F at *
  omega

theorem powPivot {C : Int} {flag : Bool} {H L U : Nat} (a : Nat)
    (start : H ≤ R.b^a+L) (cap : ((R.D*a:Nat):Int)+C ≤ L)
    (r : R.Rev (C+1) L U flag) : R.Rev C H (R.b^a+U) flag := by
  apply R.pivotRev start _ (by rw [R.powSum];exact r)
  intro x hx
  have := R.lowDigits a x hx
  unfold F
  omega

theorem scaledGrowth {n j : Nat} (hj : 0 < j) (h : n < R.b^j) :
    R.D*n+R.D+4 < R.b^(j+1) := by
  have t := Nat.mul_le_mul_left R.D h
  rw [Nat.mul_succ] at t
  have hp : 4 < R.b^j := by
    have := R.pow_mono hj
    rw [Nat.pow_one] at this
    have := R.large;omega
  have eq : R.b^j*R.b = R.D*R.b^j+R.b^j := by
    conv => lhs;rw [Nat.mul_comm];arg 1;rw [R.base]
    rw [Nat.succ_mul]
  rw [Nat.pow_succ]
  omega

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Unaligned
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem ilog (x : Nat) (h : 0 < x) : ∃ m, R.b^m ≤ x ∧ x < R.b^(m+1) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases l : x < R.b
    · exact ⟨0,by simpa,by simpa⟩
    obtain ⟨m,a,u⟩ := ih (x/R.b) (Nat.div_lt_self h R.nontriv)
      ((Nat.le_div_iff_mul_le R.pos).mpr (by rw [Nat.one_mul];omega))
    refine ⟨m+1,?_,?_⟩
    · rw [Nat.pow_succ]
      exact (Nat.le_div_iff_mul_le R.pos).mp a
    rw [Nat.pow_succ R.b (m+1)]
    exact (Nat.div_lt_iff_lt_mul R.pos).mp u

theorem boostFour {H u : Nat} {c : Int} (hu : 4 ≤ u) (hc : c≤2*R.D+1)
    (h : R.Rev (c-1) H (R.b^u) false) : R.Rev c H (R.b^(4*u)) false := by
  have d := R.low
  apply R.boost (u:= u) (j:=2*u+3) (by omega) (by omega) (by omega) _ _ h
  · rw [Nat.mul_add R.D,Nat.mul_left_comm R.D 2]
    omega
  have a := R.linearGrowth u (by omega)
  have p := R.scaledGrowth (by omega : 0 < u) (by omega : 4*u+3 < R.b^u)
  have q := R.pow_mono (by omega : u+1 ≤ 4*u-(2*u+3))
  rw [Nat.mul_add R.D] at p
  omega

theorem coarse {H n : Nat} (hn : 4 ≤ n) (hh : H ≤ R.b^n) (j : Nat)
    (hj : j ≤ R.D*n+2*R.D+1) :
    R.Rev ((j:Int)-(R.D*n:Nat)) H (R.b^(4^j*n)) false := by
  induction j with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul]
    intro c hc
    refine ⟨fun _ => H,?_⟩
    intro i
    dsimp only
    refine ⟨by omega,hh,?_⟩
    intro x hx _
    have := R.lowInclusive (by omega : 1 ≤ n) (Nat.le_trans hx hh)
    unfold F
    omega
  | succ j ih =>
    have w := Nat.le_mul_of_pos_left n (Nat.pow_pos (by decide : 0<4) (n := j))
    rw [Nat.pow_succ 4,Nat.mul_comm (4^j),Nat.mul_assoc]
    apply R.boostFour (by omega) (by omega)
    rw [show (j.succ:Int)-(R.D*n:Nat)-1=(j:Int)-(R.D*n:Nat) by omega]
    exact ih (by omega)

theorem largeLength {m : Nat} (hm : R.B ≤ m) :
    let n := m/(4*R.D)
    4 ≤ n ∧ R.D*(m+3) ≤ R.b^n ∧ R.D*n+2*R.D+1+n+4 ≤ m ∧ 8 ≤ m := by
  let n := m/(4*R.D)
  have d := R.low
  have l := R.base
  have big := R.Blarge
  have sm := R.squareLarge
  have p : 0<4*R.D := by omega
  have h : 5 ≤ n := (Nat.le_div_iff_mul_le p).mpr (by omega)
  have a : m < (n+1)*(4*R.D) := (Nat.div_lt_iff_lt_mul p).mp
    (by change n < n+1;omega)
  have c := Nat.mul_le_mul_left n d
  have e : n*(4*R.D) ≤ m := (Nat.le_div_iff_mul_le p).mp (Nat.le_refl _)
  have f : m+3 ≤ R.b*(4*n+7) := by
    rw [l]
    calc
      m+3 ≤ (n+1)*(4*R.D)+3 := by omega
      _ ≤ (R.D+1)*(4*n+7) := by ring_nf; omega
  have g : 4*n+7 < R.b^(n-2) := by
    have := R.linearGrowth (n-2) (by omega)
    omega
  have w := Nat.mul_le_mul_left R.b (Nat.le_of_lt g)
  have z := Nat.mul_le_mul (by omega : R.D ≤ R.b) (Nat.le_trans f w)
  rw [← Nat.mul_assoc,← Nat.pow_two,← Nat.pow_add,show 2+(n-2) = n by omega] at z
  refine ⟨by omega,z,?_,by omega⟩
  change R.D*n+2*R.D+1+n+4 ≤ m
  rw [Nat.mul_left_comm n 4,Nat.mul_comm n R.D] at e
  rw [Nat.mul_comm n R.D] at c
  omega

theorem unalignedLarge {X : Nat} (hx : R.b^R.B ≤ X) :
    ∃ L, 20*R.D*L ≤ X ∧ R.Rev (2*R.D) X (R.b^L) false := by
  obtain ⟨m,a,u⟩ := R.ilog X (Nat.lt_of_lt_of_le (R.pow_pos _) hx)
  have hm : R.B ≤ m := by
    by_cases h : R.B ≤ m
    · exact h
    have := R.pow_mono (by omega : m+1 ≤ R.B)
    omega
  let n := m/(4*R.D)
  obtain ⟨hn,g,t,l⟩ := R.largeLength hm
  let j := R.D*n+2*R.D+1
  have e : j+n+4 ≤ m := t
  change R.D*(m+3) ≤ R.b^n at g
  have w := R.coarse (n:= n) hn g j (Nat.le_refl _)
  change R.Rev ((j:Int)-(R.D*n:Nat)) _ _ false at w
  rw [show (j:Int)-(R.D*n:Nat)=2*R.D+1 by unfold j;omega] at w
  have r := R.powPivot (C:=2*R.D) (H:= X) (m+1)
    (by omega : X ≤ R.b^(m+1)+R.D*(m+3)) (by rw [Nat.mul_add,Nat.mul_add R.D m];omega) w
  have d := R.low
  have big := R.Blarge
  have sm := R.squareLarge
  refine ⟨R.b^(m-3),?_,?_⟩
  · have d' : 20*R.D ≤ R.b^3 := by change _ ≤ R.B;omega
    have q := Nat.mul_le_mul_right (R.b^(m-3)) d'
    rw [← Nat.pow_add,show 3+(m-3) = m by omega] at q
    omega
  have l1 := R.linearGrowth (m-3) (by omega)
  have p := Nat.pow_le_pow_left (by have := R.large;omega : 4 ≤ R.b) j
  have k := Nat.mul_le_mul p (Nat.le_of_lt (R.grows n))
  rw [← Nat.pow_add] at k
  have z := R.powStrict (by omega : j+n < m-3)
  have m1 := R.double (by omega : m+1 < R.b^(m-3))
  have m2 := R.double (by omega : 4^j*n < R.b^(m-3))
  exact R.revMono r (by omega) (by omega) (by omega)
end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Tower
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem unphasedExp (a : Nat) (ha : R.b^R.B ≤ a) :
    ∃ V, 2*V ≤ R.b^a ∧ R.Rev (2*R.D) (R.D*a+2*R.D) V false := by
  have d := R.low
  have g := Nat.le_mul_of_pos_left a R.dPos
  obtain ⟨j,l,h⟩ := R.unalignedLarge (by omega : R.b^R.B ≤ R.D*a+2*R.D)
  rw [Nat.mul_assoc,show 2*R.D = R.D*2 by omega,← Nat.mul_add] at l
  have z : R.D*(20*j) ≤ R.D*(a+2) := by rw [Nat.mul_left_comm]; exact l
  have t := Nat.le_of_mul_le_mul_left z R.dPos
  have p := R.pow_pos R.B
  exact ⟨_,Nat.le_of_lt (R.double (by omega)),h⟩

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Geometry
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem iter_add (f : Nat → Nat) (m n x : Nat) :
    iter f (m+n) x = iter f n (iter f m x) := by
  induction m generalizing x with
  | zero => simp [iter]
  | succ m ih =>
    rw [Nat.add_right_comm m 1 n]
    simp only [iter]
    exact ih _

def Reaches (d x v : Nat) := ∃ i, iter (R.T d) i x = v

theorem reachRefl (d x : Nat) : R.Reaches d x x := ⟨0,rfl⟩
theorem reachStep (d x : Nat) : R.Reaches d x (R.T d x) := ⟨1,rfl⟩

theorem reachTrans {d x y z : Nat} (a : R.Reaches d x y) (g : R.Reaches d y z) :
    R.Reaches d x z := by
  obtain ⟨i,e⟩ := a
  obtain ⟨j,l⟩ := g
  exact ⟨i+j,by rw [iter_add,e,l]⟩

theorem entry {d N B x : Nat} (hp : 0 < d ∨ 0 < x) (hx : x ≤ N)
    (hb : ∀ i < N, R.s i + d ≤ B+1) : ∃ y ≤ B, R.Reaches d x (N+y) := by
  by_cases h : x = N
  · subst x;exact ⟨0,Nat.zero_le _,R.reachRefl _ _⟩
  have step : x < R.T d x := by
    unfold T F
    rcases hp with h'|h'
    · omega
    have := R.s_pos x h'
    omega
  by_cases hs : R.T d x ≤ N
  · obtain ⟨y,l,e⟩ := entry (x:= R.T d x) (by omega) hs hb
    exact ⟨y,l,R.reachTrans (R.reachStep _ _) e⟩
  have := hb x (by omega)
  refine ⟨R.T d x-N,?_,?_⟩
  · unfold T F at *;omega
  rw [Nat.add_sub_of_le (by omega : N ≤ R.T d x)]
  exact R.reachStep _ _
termination_by N-x
decreasing_by omega

theorem byPower (x h : Nat) : R.EqD (x*R.b^h:Nat) x := by
  obtain ⟨m,e⟩ := R.powPhase h
  have := congrArg (fun y : Int => (x:Int)*y) e
  refine ⟨(x:Int)*m,?_⟩

  rw [Int.mul_add,Int.mul_one,Int.mul_left_comm (x:Int) R.D] at this
  rw [Int.natCast_mul]
  exact this

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Prefix
-- 在共同的高位前缀下提升低位的迭代，再为任意有界的起点集构造一个公共值。
namespace ZeroCycle.Short.Radix
variable (R : Radix)

def ones : Nat → Nat
  | 0 => 0
  | n+1 => R.b*ones n+1

theorem onesSpec (n : Nat) : R.s (R.ones n) = n ∧ R.ones n < R.b^n ∧ n ≤ R.ones n := by
  induction n with
  | zero => simp [ones,R.s_zero]
  | succ n ih =>
    have a := Nat.mul_le_mul_left R.b ih.2.1
    rw [Nat.mul_succ] at a
    have := Nat.le_mul_of_pos_left (R.ones n) R.pos
    have := R.large
    rw [ones,R.digit _ _ R.nontriv,Nat.pow_succ,Nat.mul_comm (R.b^n)]
    omega

theorem iterLower (e x n : Nat) : x ≤ iter (R.T e) n x := by
  induction n generalizing x with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [iter]
    exact Nat.le_trans (by unfold T F;omega : x ≤ R.T e x) (ih _)

theorem prefixStep (e P L x : Nat) (hx : x < R.b^L) :
    R.T e (P*R.b^L+x) = P*R.b^L+R.T (e+R.s P) x := by
  unfold T F
  rw [R.prefixSum _ _ _ hx]
  omega

theorem prefixReach {e P L x z : Nat} (h : R.Reaches (e+R.s P) x z) (hz : z < R.b^L) :
    R.Reaches e (P*R.b^L+x) (P*R.b^L+z) := by
  obtain ⟨n,eq⟩ := h
  refine ⟨n,?_⟩
  induction n generalizing x with
  | zero =>
    change x = z at eq
    rw [eq]
    rfl
  | succ n ih =>
    have := R.iterLower (e+R.s P) x (n+1)
    rw [iter,R.prefixStep _ _ _ _ (by omega)]
    exact ih eq

end ZeroCycle.Short.Radix

-- ZeroCycle.Short
namespace ZeroCycle.Short
namespace Radix
variable (R : Radix)

theorem doublePhase (e x i : Nat) :
    R.EqD ((iter (R.T e) i x:Int)+e) ((2^i*(x+e):Nat):Int) := by
  induction i with
  | zero => simp only [iter,Nat.pow_zero,Nat.one_mul,Int.natCast_add];exact .refl _
  | succ i ih =>
    rw [iter_add _ i 1,Nat.pow_succ,Nat.mul_comm (2^i),Nat.mul_assoc]
    let y := iter (R.T e) i x
    obtain ⟨m,f⟩ := ih
    obtain ⟨n,g⟩ := R.sDiff y
    change (y:Int)+e=_ at f
    change R.EqD ((R.T e y:Int)+e) _
    unfold T F
    exact ⟨m+m+n,by rw [Int.mul_add,Int.mul_add];omega⟩

end Radix

def radix (b : Nat) (hb : 6 ≤ b) (ub : b≤16) : Radix := ⟨b,b-1,by omega,by omega,by omega⟩

end ZeroCycle.Short

-- Classification.Statement
namespace Classification

def digits (b n : Nat) : Nat :=
  if _h : 2 ≤ b ∧ 0 < n then digits b (n/b) + n%b else 0
decreasing_by exact Nat.div_lt_self _h.2 _h.1

def step (b d x : Nat) := x+digits b x+d

def term (b d x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => step b d (term b d x n)

def Permitted (d x : Nat) := 0 < d ∨ 0 < x
def Meet (b d x y : Nat) := ∃ i j, term b d x i = term b d y j
def Universal (b d : Nat) := ∀ x y, Permitted d x → Permitted d y → Meet b d x y

def Statement := ∀ b≥2, ∀ d, Universal b d ↔ ∃ a : Nat, b=2^a+1

end Classification

-- Classification.Core
namespace Classification

theorem digits_zero (b : Nat) : digits b 0=0 := by rw [digits,dif_neg (by omega)]

theorem digits_eq {b : Nat} (hb : 2 ≤ b) (x : Nat) :
    digits b x = digits b (x/b)+x%b := by
  by_cases e : x=0
  · simp [e,digits_zero]
  rw [digits,dif_pos (by omega)]

theorem digits_unique {b : Nat} (hb : 2 ≤ b) {s : Nat → Nat}
    (zero : s 0=0) (div : ∀ x, s x = s (x/b)+x%b) : digits b = s := by
  funext x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases e : x=0
    · rw [e,digits_zero,zero]
    rw [digits_eq hb,ih (x/b) (Nat.div_lt_self (by omega) hb),← div]

theorem term_eq {b : Nat} (hb : 2 ≤ b) {s : Nat → Nat} {d : Nat}
    (zero : s 0=0) (div : ∀ x, s x = s (x/b)+x%b)
    {f : Nat → Nat} (fn : ∀ x, f x = x+s x+d)
    {it : Nat → Nat → Nat} (ini : ∀ x, it 0 x = x)
    (next : ∀ n x, it (n+1) x = f (it n x)) (x n : Nat) :
    term b d x n = it n x := by
  induction n with
  | zero => exact (ini x).symm
  | succ n ih => rw [term,step,ih,next,fn,digits_unique hb zero div]

theorem digits_mod {b : Nat} (hb : 2 ≤ b) (x : Nat) : digits b x%(b-1) = x%(b-1) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases e : x=0
    · simp [e,digits_zero]
    rw [digits_eq hb,← Nat.mod_add_mod,ih _ (Nat.div_lt_self (by omega) hb),Nat.mod_add_mod]
    have h : x=(b-1)*(x/b)+(x/b+x%b) := by
      have := Nat.div_add_mod x b
      rw [← Nat.add_assoc,← Nat.succ_mul,show (b-1).succ = b by omega]
      exact this.symm
    conv => rhs; arg 1; rw [h]
    rw [Nat.add_mod ((b-1)*(x/b)),Nat.mul_mod_right,Nat.zero_add,Nat.mod_mod]

theorem shifted {b : Nat} (hb : 2 ≤ b) (d x n : Nat) :
    (term b d x n+d)%(b-1)=(2^n*(x+d))%(b-1) := by
  induction n with
  | zero => simp [term]
  | succ n ih =>
    rw [term,step,Nat.pow_succ,Nat.mul_comm (2^n),Nat.mul_assoc,← Nat.mul_mod_mod,← ih,Nat.mul_mod_mod]
    let y := term b d x n
    have e : (y+digits b y)%(b-1)=(y+y)%(b-1) := by
      rw [← Nat.add_mod_mod,digits_mod hb,Nat.add_mod_mod]
    rw [show 2*(term b d x n+d) = y+y+d+d by unfold y;omega,
      Nat.add_assoc _ d d,Nat.add_assoc (y+y) d d,← Nat.mod_add_mod,e,Nat.mod_add_mod]

end Classification

-- Classification.Cycles
namespace Classification

def SameCycle (m u v : Nat) := ∃ i j : Nat, (2^i*u)%m=(2^j*v)%m

def ExactCycles (b m d : Nat) := ∀ x y, Permitted d x → Permitted d y →
  (Meet b d x y ↔ SameCycle m (x+d) (y+d))

def EqualResidue (b d : Nat) := ∀ x y, Permitted d x → Permitted d y →
  (x+d)%(b-1)=(y+d)%(b-1) → (x+d)%(b-1)≠0 → Meet b d x y

variable {b m a d x y : Nat}

theorem term_add (b d x n k : Nat) :
    term b d x (n+k) = term b d (term b d x n) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc,term,term,ih]

theorem permittedTerm (hp : Permitted d x) (b i : Nat) : Permitted d (term b d x i) := by
  induction i with
  | zero => exact hp
  | succ i ih => unfold Permitted at *; rw [term,step]; omega

theorem Meet.lift {i j : Nat} (h : Meet b d (term b d x i) (term b d y j)) :
    Meet b d x y := by
  obtain ⟨k,l,e⟩ := h
  exact ⟨i+k,j+l,by rw [term_add,term_add b d y,e]⟩

theorem Meet.cycle (h : Meet b d x y) (hb : 2 ≤ b) (hm : m ∣ b-1) :
    SameCycle m (x+d) (y+d) := by
  obtain ⟨i,j,e⟩ := h
  refine ⟨i,j,?_⟩
  rw [← Nat.mod_mod_of_dvd _ hm,← shifted hb,e,shifted hb,Nat.mod_mod_of_dvd _ hm]

end Classification

-- Classification.Labels
namespace Classification

structure CycleTable (m : Nat) (label : Nat → Nat) (period : Nat) : Prop where
  stable : ∀ u : Fin m, label ((2*u.val)%m) = label u.val
  covers : ∀ u v : Fin m, label u.val = label v.val →
    ¬ ∀ i : Fin period, (2^i.val*u.val)%m ≠ v.val

variable {m p b d x y : Nat} {l : Nat → Nat}

theorem CycleTable.power (t : CycleTable m l p) (hm : 0 < m) (x i : Nat) :
    l ((2^i*x)%m) = l (x%m) := by
  induction i with
  | zero => rw [Nat.pow_zero,Nat.one_mul]
  | succ i ih =>
    rw [Nat.pow_succ,Nat.mul_comm (2^i),Nat.mul_assoc,← Nat.mul_mod_mod]
    exact (t.stable ⟨_,Nat.mod_lt _ hm⟩).trans ih

theorem CycleTable.cycle (t : CycleTable m l p) (hm : 0 < m) (x y : Nat) :
    SameCycle m x y ↔ l (x%m) = l (y%m) := by
  constructor
  · rintro ⟨i,j,e⟩
    rw [← t.power hm x i,e,t.power hm]
  intro eq
  apply Classical.byContradiction
  intro hcycle
  apply t.covers ⟨x%m,Nat.mod_lt _ hm⟩ ⟨y%m,Nat.mod_lt _ hm⟩ eq
  intro i h
  apply hcycle
  refine ⟨i.val,0,?_⟩
  rw [Nat.pow_zero,Nat.one_mul,← Nat.mul_mod_mod]
  exact h

theorem CycleTable.invariant (t : CycleTable m l p) (hb : 2 ≤ b) (hm : 0 < m)
    (dvd : m ∣ b-1) (d x i : Nat) :
    l ((term b d x i+d)%m) = l ((x+d)%m) := by
  rw [← Nat.mod_mod_of_dvd _ dvd,shifted hb,Nat.mod_mod_of_dvd _ dvd,t.power hm]

def unitLabel (r : Nat) := if r=0 then 0 else 1
def octLabel (r : Nat) :=
  if r=0 then 0 else if r=1 ∨ r=2 ∨ r=4 then 1 else 3
def decLabel (r : Nat) := Nat.gcd 9 r

theorem table6 : CycleTable 5 unitLabel 4 := by constructor <;> decide
theorem table7 : CycleTable 3 unitLabel 2 := by constructor <;> decide
theorem table8 : CycleTable 7 octLabel 3 := by constructor <;> decide
theorem table10 : CycleTable 9 decLabel 6 := by constructor <;> decide

theorem decimalLabel (v : Nat) : decLabel (v%9) = Nat.gcd v 9 := by
  unfold decLabel
  rw [Nat.gcd_comm v 9,Nat.gcd_rec 9 v,Nat.gcd_comm]

theorem labelWitness (d r : Nat) (hr : r < m) : ∃ x, 0 < x ∧ (x+d)%m = r := by
  have := Nat.le_mul_of_pos_left (d+1) (by omega : 0 < m)
  refine ⟨m*(d+1)+r-d,by omega,?_⟩
  rw [Nat.sub_add_cancel (by omega),Nat.mul_add_mod,Nat.mod_eq_of_lt hr]

theorem Meet.label (h : Meet b d x y) (hb : 2 ≤ b) (hm : 0 < m) (dvd : m ∣ b-1)
    (t : CycleTable m l p) : l ((x+d)%m) = l ((y+d)%m) :=
  (t.cycle hm _ _).mp (h.cycle hb dvd)

theorem octalNecessary (h : Meet 8 d x y) :
    octLabel ((x+d)%7) = octLabel ((y+d)%7) :=
  h.label (by decide) (by decide) (by decide) table8

theorem decimalNecessary (h : Meet 10 d x y) :
    Nat.gcd (x+d) 9 = Nat.gcd (y+d) 9 := by
  rw [← decimalLabel,← decimalLabel]
  exact h.label (by decide) (by decide) (by decide) table10

end Classification

-- Classification.Gate
-- 先进入固定前缀的区间，再把后缀轨迹的交点提升为原轨迹的交点。
namespace Classification

def OneLabel (b d m : Nat) (l : Nat → Nat) (c : Nat) : Prop :=
  ∀ x y, Permitted d x → Permitted d y →
    l ((x+d)%m) = c → l ((y+d)%m) = c → Meet b d x y

namespace Gate
open ZeroCycle.Short
variable (R : Radix)

variable {e x y n q k w m p c : Nat} {l : Nat → Nat}

theorem termIter (d x n : Nat) :
    term R.b d x n = Radix.iter (R.T d) n x := by
  apply term_eq R.nontriv R.s_zero R.s_div (f:= R.T d)
    (fun _ => rfl) (fun _ => rfl)
  intro i z
  rw [Radix.iter_add _ i 1]
  rfl

theorem labelPrefix (hm : m ∣ R.b-1) (e q k u : Nat) :
    (q*R.b^k+u+e)%m=(u+(e+R.s q))%m := by
  have a := digits_mod R.nontriv (q*R.b^k)
  rw [digits_unique R.nontriv R.s_zero R.s_div] at a
  have g : R.s (q*R.b^k) = R.s q := by
    simpa only [Nat.add_zero,R.s_zero] using R.prefixSum q k 0 (R.pow_pos _)
  rw [g] at a
  have h : R.s q%m=(q*R.b^k)%m := by
    rw [← Nat.mod_mod_of_dvd _ hm,a,Nat.mod_mod_of_dvd _ hm]
  rw [Nat.add_assoc,← Nat.mod_add_mod,← h,Nat.mod_add_mod,
    show R.s q+(u+e) = u+(e+R.s q) by omega]

theorem exitLift (e q k u v : Nat) (hu : u < R.b^k)
    (hit : R.Reaches (e+R.s q) u v) (hv : R.b^k ≤ v) :
    ∃ z, R.b^k ≤ z ∧ z ≤ v ∧ R.Reaches e (q*R.b^k+u) (q*R.b^k+z) ∧
      R.Reaches (e+R.s q) z v := by
  obtain ⟨i,h⟩ := hit
  induction i generalizing u with
  | zero => change u = v at h; omega
  | succ i ih =>
    rw [Radix.iter] at h
    let t := R.T (e+R.s q) u
    have s : R.Reaches e (q*R.b^k+u) (q*R.b^k+t) := ⟨1,R.prefixStep e q k u hu⟩
    by_cases ht : t < R.b^k
    · obtain ⟨z,a,f,g,r⟩ := ih t ht h
      exact ⟨z,a,f,R.reachTrans s g,r⟩
    have a := R.iterLower (e+R.s q) t i
    change Radix.iter _ i t = v at h
    rw [h] at a
    exact ⟨t,by omega,a,s,i,h⟩

theorem arrival (hx : Permitted e x) (hcut : x < q*R.b^k)
    (outer : ∀ i < q*R.b^k, R.s i+e ≤ R.b^k)
    (inner : e+R.s q+R.D*k ≤ w+1) :
    ∃ u ≤ w, R.Reaches e x ((q+1)*R.b^k+u) := by
  have pos := R.pow_pos k
  obtain ⟨v,hv,g⟩ := R.entry (B:= R.b^k-1) hx (Nat.le_of_lt hcut)
    (fun i hi => by have := outer i hi;omega)
  have a : 0 < e+R.s q ∨ 0 < v := by
    have hq : 0 < q := by
      by_cases z : q=0
      · rw [z,Nat.zero_mul] at hcut;omega
      omega
    have := R.s_pos _ hq
    omega
  obtain ⟨u,hu,t⟩ := R.entry (d:= e+R.s q) (N:= R.b^k) (B:= w) a (by omega)
    (fun i hi => by have := R.lowDigits _ _ hi;omega)
  obtain ⟨z,hz,zu,reach,_⟩ := exitLift R _ q k v _ (by omega) t (by omega)
  refine ⟨z-R.b^k,by omega,?_⟩
  rw [Nat.succ_mul,Nat.add_assoc,Nat.add_sub_of_le hz]
  exact R.reachTrans g reach

structure Band (e n q k w : Nat) : Prop where
  cutoff : n < q*R.b^k
  outer : ∀ i < q*R.b^k, R.s i+e ≤ R.b^k
  inner : e+R.s q+R.D*k ≤ w+1

theorem enter (table : CycleTable m l p) (hm : 0 < m) (dvd : m ∣ R.b-1)
    (h : Band R e n q k w) (hx : Permitted e x) (hxn : x ≤ n)
    (lab : l ((x+e)%m) = c) :
    ∃ u ≤ w, R.Reaches e x ((q+1)*R.b^k+u) ∧ l ((u+(e+R.s (q+1)))%m) = c ∧
      ∃ i : Nat, 0 < i ∧ ((q+1)*R.b^k+u+e)%(R.b-1)=(2^i*(x+e))%(R.b-1) := by
  obtain ⟨u,hu,i,r⟩ := arrival R hx (Nat.lt_of_le_of_lt hxn h.cutoff) h.outer h.inner
  refine ⟨u,hu,⟨i,r⟩,?_,i,?_,?_⟩
  · rw [← labelPrefix R dvd,← r,← termIter,table.invariant R.nontriv hm dvd,lab]
  · by_cases hi : i=0
    · subst i
      change x=(q+1)*R.b^k+u at r
      rw [Nat.succ_mul] at r
      have := h.cutoff
      omega
    omega
  rw [← r,← termIter,shifted R.nontriv]

def Doubled (base u : Nat) := ∃ z : Nat, u%(base-1)=2*z%(base-1)

theorem sevenEntry {u : Nat} (h : Doubled 7 u) (l : unitLabel (u%3)=1) :
    u%6=2 ∨ u%6=4 := by
  obtain ⟨z,e⟩ := h
  unfold unitLabel at l
  split at l <;> omega

theorem fromBands (table : CycleTable m l p) (hm : 0 < m) (dvd : m ∣ R.b-1)
    (bands : ∀ n : Nat, ∃ q k w J, Band R e n q k w ∧
      ∀ u ≤ w, l ((u+(e+R.s (q+1)))%m) = c → Doubled R.b (u+(e+R.s (q+1))) →
        R.Reaches e ((q+1)*R.b^k+u) J) :
    OneLabel R.b e m l c := by
  intro x y hx hy lx ly
  obtain ⟨q,k,w,J,h,hit⟩ := bands (x+y)
  have both (z : Nat) (hz : Permitted e z) (zn : z ≤ x+y) (lz : l ((z+e)%m) = c) :
      ∃ i, term R.b e z i = J := by
    obtain ⟨u,hu,r,a,i,hi,g⟩ := enter R table hm dvd h hz zn lz
    have even : Doubled R.b (u+(e+R.s (q+1))) := by
      refine ⟨2^(i-1)*(z+e),?_⟩
      rw [← labelPrefix R (Nat.dvd_refl (R.b-1)),g,← Nat.mul_assoc,← Nat.pow_succ',
        show (i-1).succ = i by omega]
    obtain ⟨i,g⟩ := R.reachTrans r (hit u hu a even)
    exact ⟨i,(termIter R _ _ _).trans g⟩
  obtain ⟨i,a⟩ := both x hx (by omega) lx
  obtain ⟨j,g⟩ := both y hy (by omega) ly
  exact ⟨i,j,a.trans g.symm⟩

end Gate
end Classification

-- Classification.Carry
namespace Classification.Gate

open ZeroCycle.Short
variable (R : Radix)

structure Placement (e h a d τ : Nat) : Prop where
  large : 61 ≤ R.b^h
  lower : e < d
  tail : 0<τ
  balance : d+R.D*τ+R.D*h+a = R.b^h+1

theorem before (r τ j : Nat) (ht : 0<τ) (hj : j≤4) :
    R.s (R.ones (r+1)*R.b^τ-1-j)+j = r+R.D*τ := by
  have small : j < R.b := by have := R.large;omega
  have big : j < R.b^τ := Nat.lt_of_lt_of_le small (by
    simpa only [Nat.pow_one] using R.pow_mono (show 1≤τ from ht))
  have id : R.ones (r+1)*R.b^τ-1-j=(R.b*R.ones r)*R.b^τ+(R.b^τ-1-j) := by
    rw [Radix.ones,Nat.succ_mul];omega
  have w := R.complement τ j big
  rw [R.small j small] at w
  have f : R.s (R.b*R.ones r) = r := by
    simpa only [Nat.add_zero,(R.onesSpec r).1] using R.digit (R.ones r) 0 R.pos
  rw [id,R.prefixSum _ _ _ (by omega),f]
  omega

theorem place {n e h a d τ : Nat} (hn : n ≤ h) (spec : Placement R e h a d τ) :
    ∃ M, 5 ≤ M ∧ Band R e n (M-4) (h+h) (R.b^h+R.D*h) ∧
      e+R.s (M+1) = d ∧
      ∀ j≤4, e+R.s (M-j)+R.D*h+(a+j) = R.b^h := by
  obtain ⟨large,lower,tail,bal⟩ := spec
  let r := d-e-1
  let N := R.ones (r+1)
  let M := N*R.b^τ-1
  obtain ⟨weight,sm,lo⟩ := R.onesSpec (r+1)
  have nb : 0 < N := by unfold N;omega
  have bt : R.b ≤ R.b^τ := by simpa only [Nat.pow_one] using R.pow_mono (show 1≤τ from tail)
  have one := Nat.le_mul_of_pos_left (R.b^τ) nb
  have mb : 5 ≤ M := by have := R.large;unfold M;omega
  have coeff (j : Nat) (hj : j≤4) : e+R.s (M-j)+R.D*h+(a+j) = R.b^h := by
    have eq : R.s (M-j)+j = r+R.D*τ := before R r τ j tail hj
    unfold r at *;omega
  refine ⟨M,mb,⟨?_,?_,?_⟩,?_,coeff⟩
  · have := R.grows (h+h)
    have := Nat.le_mul_of_pos_left (R.b^(h+h)) (show 0 < M-4 by omega)
    omega
  · intro i hi
    have lim : M-4 ≤ R.b^(r+1+τ) := by
      rw [Nat.pow_add]
      have := Nat.mul_le_mul_right (R.b^τ) (show N ≤ R.b^(r+1) from Nat.le_of_lt sm)
      unfold M;omega
    have small := Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_right _ lim)
    rw [← Nat.pow_add] at small
    have u := R.lowDigits _ i small
    have bound : r+1+τ+(h+h)≤4*R.b^h := by
      have := Nat.le_mul_of_pos_left τ R.dPos
      have := R.grows h
      unfold r;omega
    have t := Nat.mul_le_mul R.maxD bound
    have sq := Nat.mul_le_mul_right (R.b^h) large
    rw [Nat.pow_add]
    omega
  · have := coeff 4 (by decide)
    rw [Nat.mul_add];omega
  · rw [show M+1 = N*R.b^τ by unfold M;omega]
    have dig : R.s (N*R.b^τ) = R.s N := by
      simpa only [Nat.add_zero,R.s_zero] using R.prefixSum N τ 0 (R.pow_pos _)
    rw [dig,show R.s N = r+1 from weight];unfold r;omega

end Classification.Gate

-- Classification.Chain
namespace Classification.Gate

open ZeroCycle.Short
variable (R : Radix)

def Cross (k d u v : Nat) : Prop :=
  ∃ t, R.Reaches d u t ∧ t < R.b^k ∧ R.T d t = R.b^k+v

theorem crossLift {k e q u v : Nat} (h : Cross R k (e+R.s q) u v) :
    R.Reaches e (q*R.b^k+u) ((q+1)*R.b^k+v) := by
  obtain ⟨t,r,lt,eq⟩ := h
  apply R.reachTrans (R.prefixReach r lt)
  refine ⟨1,?_⟩
  change R.T e _=_
  rw [R.prefixStep _ _ _ _ lt,eq,Nat.succ_mul,Nat.add_assoc]

def Chain (h a d : Nat) : Nat → Nat → Nat → Prop
  | 0,u,J => R.Reaches d u J ∧ J < R.b^(h+h)
  | j+1,u,J => ∃ v, Cross R (h+h) (R.b^h-R.D*h-(a+j)) u v ∧ Chain h a d j v J

theorem chainLift {e M h a d j u J : Nat}
    (large : 5 ≤ M) (post : e+R.s (M+1) = d)
    (coeff : ∀ i≤4, e+R.s (M-i)+R.D*h+(a+i) = R.b^h)
    (hj : j≤4) (path : Chain R h a d j u J) :
    R.Reaches e ((M+1-j)*R.b^(h+h)+u) ((M+1)*R.b^(h+h)+J) := by
  induction j generalizing u with
  | zero =>
    rw [Chain,← post] at path
    exact R.prefixReach path.1 path.2
  | succ j ih =>
    rw [Chain] at path
    obtain ⟨v,t,r⟩ := path
    have loc : R.b^h-R.D*h-(a+j) = e+R.s (M-j) := by have := coeff j (by omega);omega
    rw [loc] at t
    rw [show M+1-(j+1) = M-j by omega]
    apply R.reachTrans (crossLift R t)
    rw [show M-j+1 = M+1-j by omega]
    exact ih (by omega) r

def FourBlocks (e a m : Nat) (l : Nat → Nat) (c : Nat) : Prop :=
  ∀ n : Nat, ∃ h d τ J, n ≤ h ∧ Placement R e h a d τ ∧
    ∀ u ≤ R.b^h+R.D*h, l ((u+(R.b^h-R.D*h-(a+3)))%m) = c →
      Doubled R.b (u+(R.b^h-R.D*h-(a+3))) → Chain R h a d 4 u J

theorem fromChains {m p e a c : Nat} {l : Nat → Nat} (t : CycleTable m l p)
    (hm : 0 < m) (dvd : m ∣ R.b-1) (run : FourBlocks R e a m l c) :
    OneLabel R.b e m l c := by
  apply fromBands R t hm dvd
  intro n
  obtain ⟨h,d,τ,J,hn,spec,localRun⟩ := run n
  obtain ⟨M,large,band,post,coeff⟩ := place R hn spec
  refine ⟨M-4,h+h,R.b^h+R.D*h,(M+1)*R.b^(h+h)+J,band,?_⟩
  have init : e+R.s (M-4+1) = R.b^h-R.D*h-(a+3) := by
    rw [show M-4+1 = M-3 by omega]
    have := coeff 3 (by decide)
    omega
  intro u hu label db
  rw [init] at label db
  rw [show M-4+1 = M+1-4 by omega]
  exact chainLift R large post coeff (by decide : 4≤4) (localRun u hu label db)

end Classification.Gate

-- Classification.Clock
namespace Classification.Clock

open ZeroCycle.Short
variable (R : Radix)

def pos (h i : Nat) (w : Int) : Nat := (((i+1)*R.b^h:Nat)-1-w : Int).toNat

def Valid (h : Nat) (w : Int) : Prop := -(R.b^h:Nat) ≤ w ∧ w < (R.b^h:Nat)

def drift (h a : Nat) := R.b^h-R.D*h-a

def trial (h a i : Nat) (w : Int) : Int :=
  if 0 ≤ w then w+R.s w.toNat+a-R.s i
  else w+(R.D*h:Nat)+a-R.s (-1-w).toNat-R.s (i+1)

variable {h a i j : Nat} {w z : Int}

theorem posEq (i : Nat) (hw : w<(R.b^h:Nat)) :
    (pos R h i w : Int)=((i+1)*R.b^h:Nat)-1-w := by
  have := Nat.le_mul_of_pos_left (R.b^h) (by omega : 0 < i+1)
  unfold pos;omega

theorem reset (h i : Nat) (z : Int) :
    pos R h i (z-(R.b^h:Nat)) = pos R h (i+1) z := by
  unfold pos
  rw [Nat.succ_mul (i+1)]
  congr 1;omega

theorem start (h u : Nat) : pos R h 0 ((R.b^h:Nat)-1-(u:Int)) = u := by
  unfold pos
  rw [Nat.one_mul]
  omega

theorem step (fit : R.D*h+a ≤ R.b^h) (ok : Valid R h w) (i : Nat) :
    R.T (drift R h a) (pos R h i w) = pos R h (i+1) (trial R h a i w) := by
  obtain ⟨low,high⟩ := ok
  have eq := posEq R i high
  unfold Radix.T Radix.F drift trial
  split
  · have hu : w.toNat < R.b^h := by omega
    have t := R.complement h w.toNat hu
    have id : pos R h i w = i*R.b^h+(R.b^h-1-w.toNat) := by
      rw [Nat.succ_mul] at eq
      omega
    rw [id,R.prefixSum _ _ _ (by omega)]
    unfold pos
    rw [Nat.succ_mul (i+1),Nat.succ_mul i]
    omega
  · have hu : (-1-w).toNat < R.b^h := by omega
    have id : pos R h i w=(i+1)*R.b^h+(-1-w).toNat := by omega
    rw [id,R.prefixSum _ _ _ hu]
    unfold pos
    rw [Nat.succ_mul (i+1)]
    omega

theorem repeatSmall (fit : R.D*h+a ≤ R.b^h) (ok : Valid R h w)
    (big : (R.b^h:Nat) ≤ trial R h a i w) :
    0 ≤ w ∧ 0 ≤ trial R h a i w-(R.b^h:Nat) ∧
    trial R h a i w-(R.b^h:Nat)<(R.D*h+a:Nat) ∧
    Valid R h (trial R h a i w-(R.b^h:Nat)) := by
  obtain ⟨low,high⟩ := ok
  have := R.lowDigits h w.toNat (by omega)
  unfold Valid trial at *
  split at big <;> rename_i g
  · rw [if_pos g];omega
  omega

inductive Move (h a i : Nat) (w : Int) : Nat → Int → Prop
  | advance (ok : Valid R h w) (small : trial R h a i w<(R.b^h:Nat)) :
      Move h a i w (i+1) (trial R h a i w)
  | repeatRow (ok : Valid R h w) (big : (R.b^h:Nat) ≤ trial R h a i w) :
      Move h a i w i (trial R h a i w-(R.b^h:Nat))

theorem moveStep (fit : R.D*h+a ≤ R.b^h) (u : Move R h a i w j z) :
    R.T (drift R h a) (pos R h i w) = pos R h j z := by
  cases u with
  | advance ok _ => exact step R fit ok _
  | repeatRow ok _ => rw [step R fit ok,reset]

end Classification.Clock

-- Classification.Run
namespace Classification.Clock
open ZeroCycle.Short
variable (R : Radix)

inductive Run (h a u : Nat) : Nat → Nat → Int → Prop
  | init : Run h a u 0 0 ((R.b^h:Nat)-1-(u:Int))
  | advance {i r w} (past : Run h a u i r w) (ok : Valid R h w)
      (small : trial R h a i w<(R.b^h:Nat)) :
      Run h a u (i+1) r (trial R h a i w)
  | repeatRow {i r w} (past : Run h a u i r w) (ok : Valid R h w)
      (big : (R.b^h:Nat) ≤ trial R h a i w) :
      Run h a u i (r+1) (trial R h a i w-(R.b^h:Nat))

variable {h a i r u : Nat} {w : Int}

theorem runTime (fit : R.D*h+a ≤ R.b^h) (p : Run R h a u i r w) :
    Radix.iter (R.T (drift R h a)) (i+r) u = pos R h i w := by
  induction p with
  | init => exact (start R _ _).symm
  | @advance i r w _ ok _ ih =>
    rw [Nat.add_right_comm,Radix.iter_add _ (i+r) 1,ih]
    exact step R fit ok _
  | @repeatRow i r w _ ok _ ih =>
    rw [← Nat.add_assoc,Radix.iter_add _ (i+r) 1,ih,reset]
    exact step R fit ok _

theorem runHigh (fit : R.D*h+a ≤ R.b^h) (p : Run R h a u i r w) :
    w<(R.b^h:Nat) := by
  cases p with
  | init => omega
  | advance _ _ small => exact small
  | repeatRow _ ok big => exact (repeatSmall R fit ok big).2.2.2.2

theorem phase (fit : R.D*h+a ≤ R.b^h) (p : Run R h a u i r w) :
    R.EqD (w-i+a-1) (-((2^(i+r)*(u+drift R h a):Nat):Int)) := by
  have doubled := R.doublePhase (drift R h a) u (i+r)
  rw [runTime R fit p] at doubled
  obtain ⟨j,e⟩ := doubled
  obtain ⟨k,f⟩ := R.byPower (i+1) h
  obtain ⟨l,g⟩ := R.powPhase h
  have z := posEq R i (runHigh R fit p)
  have d : drift R h a+R.D*h+a = R.b^h := by unfold drift;omega
  refine ⟨k+l-h-j,?_⟩
  rw [Int.mul_sub,Int.mul_sub,Int.mul_add]
  omega

theorem cross (fit : R.D*h+a ≤ R.b^h) (p : Run R h a u i r w)
    (ok : Valid R h w) (lt : pos R h i w < R.b^(h+h))
    {v : Nat} (out : pos R h (i+1) (trial R h a i w) = R.b^(h+h)+v) :
    Gate.Cross R (h+h) (drift R h a) u v :=
  ⟨_,⟨i+r,runTime R fit p⟩,lt,(step R fit ok i).trans out⟩

theorem earlyCross (fit : R.D*h+a ≤ R.b^h) (p : Run R h a u i r w)
    (ok : Valid R h w) (last : i+2 = R.b^h) (out : trial R h a i w<0) :
    Gate.Cross R (h+h) (drift R h a) u (-1-trial R h a i w).toNat := by
  apply cross R fit p ok
  · have t := posEq R i ok.2
    have eq := Nat.succ_mul (i+1) (R.b^h)
    rw [show (i+1).succ = R.b^h from last] at eq
    rw [Nat.pow_add]
    have := ok.1
    omega
  unfold pos
  rw [show i+1+1 = R.b^h from last,Nat.pow_add]
  omega

theorem lateCross (fit : R.D*h+a ≤ R.b^h) (p : Run R h a u i r w)
    (ok : Valid R h w) (last : i+1 = R.b^h) (nonneg : 0 ≤ w)
    (out : trial R h a i w<(R.b^h:Nat)) :
    Gate.Cross R (h+h) (drift R h a) u ((R.b^h:Nat)-1-trial R h a i w).toNat := by
  apply cross R fit p ok
  · have t := posEq R i ok.2
    rw [last] at t
    rw [Nat.pow_add];omega
  unfold pos
  rw [Nat.succ_mul (i+1),last,Nat.pow_add]
  omega

end Classification.Clock

-- Classification.Safe
namespace Classification.Clock
open ZeroCycle.Short
variable (R : Radix)

variable {h a u i r V : Nat} {w : Int}

theorem below (fit : R.D*h+a ≤ R.b^h) (init : u ≤ R.b^h+R.D*h)
    (bound : R.Rev (2*R.D) (R.D*h) V false)
    (p : Run R h a u i r w) (hi : i < R.b^h) : -1-w≤(V:Int) := by
  obtain ⟨f,hf⟩ := bound (-(a:Int)) (by omega)
  suffices t : -1-w≤(f (R.b^h-1-i):Int) by
    have := (hf (R.b^h-1-i)).2.1
    omega
  induction p with
  | init =>
    have := (hf (R.b^h-1-0)).1
    omega
  | @repeatRow i r w _ ok big _ =>
    have := (repeatSmall R fit ok big).2.1
    omega
  | @advance i r w _ _ _ ih =>
    have past := ih (by omega)
    let t := R.b^h-1-(i+1)
    have eq : R.b^h-1-i = t+1 := by unfold t;omega
    rw [eq] at past
    have dig := R.complement h (i+1) hi
    change R.s t+_ = R.D*h at dig
    change -1-trial R h a i w≤(f t:Int)
    unfold trial
    split
    · have := R.lowDigits h i (by omega)
      have := (hf t).1
      omega
    have g := (hf t).2.2 (-1-w).toNat (by omega) (by intro e;contradiction)
    unfold Radix.F at g
    omega

theorem safe (large : R.b^R.B ≤ h) (fit : R.D*h+a ≤ R.b^h) (init : u ≤ R.b^h+R.D*h)
    (p : Run R h a u i r w) (hi : i < R.b^h) :
    Valid R h w ∧ 2*(-1-w)≤(R.b^h:Nat) := by
  obtain ⟨V,lim,t⟩ := R.unphasedExp h large
  have := below R fit init (R.revMono t (by omega) (by omega) (Nat.le_refl _)) p hi
  have := runHigh R fit p
  have := R.pow_pos h
  unfold Valid;omega

theorem inside (hi : i < R.b^h) (ok : Valid R h w) :
    pos R h i w < R.b^(h+h) ↔ i+1 < R.b^h ∨ 0 ≤ w := by
  have p := posEq R i ok.2
  rw [Nat.pow_add]
  by_cases t : i+1 < R.b^h
  · have := Nat.mul_le_mul_right (R.b^h) t
    rw [Nat.succ_mul (i+1)] at this
    have := ok.1
    omega
  rw [show i+1 = R.b^h by omega] at p
  omega

theorem repeatInside (hi : i < R.b^h) (fit : R.D*h+a ≤ R.b^h) (ok : Valid R h w)
    (big : (R.b^h:Nat) ≤ trial R h a i w) :
    pos R h (i+1) (trial R h a i w) < R.b^(h+h) := by
  obtain ⟨_,g,_,o⟩ := repeatSmall R fit ok big
  rw [← reset]
  exact (inside R hi o).mpr (.inr g)

end Classification.Clock

-- Classification.Passage
namespace Classification.Clock
open ZeroCycle.Short
variable (R : Radix)

variable {h a u i r : Nat} {w : Int}

structure Setup (h a u : Nat) : Prop where
  large : R.b^R.B ≤ h
  coeff : a≤2*R.D
  init : u ≤ R.b^h+R.D*h

theorem twice (s : Setup R h a u) : 2*(R.D*h+a) ≤ R.b^h := by
  obtain ⟨V,lim,t⟩ := R.unphasedExp h s.large
  obtain ⟨f,g⟩ := t 0 (by omega)
  have := g 0
  have := s.coeff
  omega

theorem fits (s : Setup R h a u) : R.D*h+a ≤ R.b^h := by have := twice R s;omega

theorem ready (s : Setup R h a u) (hi : i < R.b^h) (p : Run R h a u i r w) :
    ∃ r' z, r ≤ r' ∧ r' ≤ r+1 ∧ Run R h a u i r' z ∧
      trial R h a i z<(R.b^h:Nat) := by
  by_cases small : trial R h a i w<(R.b^h:Nat)
  · exact ⟨r,w,Nat.le_refl _,by omega,p,small⟩
  have ok := (safe R s.large (fits R s) s.init p hi).1
  have big := Int.le_of_not_gt small
  let z := trial R h a i w-(R.b^h:Nat)
  refine ⟨r+1,z,by omega,Nat.le_refl _,.repeatRow p ok big,?_⟩
  obtain ⟨_,low,ub,val⟩ := repeatSmall R (fits R s) ok big
  change 0 ≤ z at low
  change z<(R.D*h+a:Nat) at ub
  have g : z<(R.b^h:Nat) := val.2
  have := R.lowDigits h z.toNat (by omega)
  have := twice R s
  rw [trial,if_pos low]
  omega

theorem visit (s : Setup R h a u) (hi : i < R.b^h) :
    ∃ r ≤ i, ∃ w, Run R h a u i r w := by
  induction i with
  | zero => exact ⟨0,Nat.le_refl _,_,.init⟩
  | succ i ih =>
    obtain ⟨r,hr,w,p⟩ := ih (by omega)
    obtain ⟨r',z,_,lim,t,small⟩ := ready R s (by omega) p
    have ok := (safe R s.large (fits R s) s.init t (by omega)).1
    exact ⟨r',by omega,_,.advance t ok small⟩

def Exit (h a u n v : Nat) :=
  Gate.Cross R (h+h) (drift R h a) u v ∧
  Radix.iter (R.T (drift R h a)) n u = R.b^(h+h)+v

theorem lastNegative (s : Setup R h a u) (last : i+1 = R.b^h)
    (p : Run R h a u i r w) (neg : w<0) :
    Exit R h a u (i+r) (-1-w).toNat := by
  constructor
  · cases p with
    | init => have := R.pow_pos R.B; have := s.large;have := R.grows h;omega
    | advance past ok _ => exact earlyCross R (fits R s) past ok last neg
    | repeatRow _ ok big => have := (repeatSmall R (fits R s) ok big).2.1;omega
  rw [runTime R (fits R s) p,pos,last,Nat.pow_add];omega

theorem lastPositive (s : Setup R h a u) (last : i+1 = R.b^h)
    (p : Run R h a u i r w) (posw : 0 ≤ w) (small : trial R h a i w<(R.b^h:Nat)) :
    Exit R h a u (i+r+1) ((R.b^h:Nat)-1-trial R h a i w).toNat := by
  have ok := (safe R s.large (fits R s) s.init p (by omega)).1
  refine ⟨lateCross R (fits R s) p ok last posw small,?_⟩
  rw [Radix.iter_add _ (i+r) 1,runTime R (fits R s) p]
  change R.T _ _=_
  rw [step R (fits R s) ok,pos,Nat.succ_mul (i+1),last,Nat.pow_add]
  omega

theorem passage (s : Setup R h a u) :
    ∃ n v, R.b^h-1 ≤ n ∧ n≤2*R.b^h ∧ v ≤ R.b^h+R.D*h ∧ Exit R h a u n v := by
  let i := R.b^h-1
  have hi : i < R.b^h := by have := R.pow_pos h;unfold i;omega
  have last : i+1 = R.b^h := by unfold i at *;omega
  obtain ⟨r,hr,w,p⟩ := visit R s hi
  obtain ⟨k,z,_,hk,t,small⟩ := ready R s hi p
  by_cases neg : z<0
  · have := (safe R s.large (fits R s) s.init t hi).2
    exact ⟨_,_,by omega,by omega,by omega,lastNegative R s last t neg⟩
  have nonneg : 0 ≤ z := by omega
  refine ⟨i+k+1,_,by omega,by omega,?_,lastPositive R s last t nonneg small⟩
  have := R.lowDigits h i hi
  rw [trial,if_pos nonneg]
  omega

end Classification.Clock

-- Classification.Transport
namespace Classification.Clock
open ZeroCycle.Short
variable (R : Radix)

variable {h a u v n m p c j d τ e J : Nat} {l : Nat → Nat}

theorem blockResidue (k v d : Nat) :
    (R.b^k+v+d)%(R.b-1)=(v+(d+1))%(R.b-1) := by
  have eq := digits_mod R.nontriv (R.b^k)
  rw [digits_unique R.nontriv R.s_zero R.s_div,R.powSum] at eq
  rw [Nat.add_assoc,← Nat.mod_add_mod,← eq,Nat.mod_add_mod,
      show 1+(v+d) = v+(d+1) by omega]

def Admits (m : Nat) (l : Nat → Nat) (c h a u : Nat) : Prop :=
  u ≤ R.b^h+R.D*h ∧ l ((u+drift R h a)%m) = c ∧ Gate.Doubled R.b (u+drift R h a)

theorem transport (t : CycleTable m l p) (hm : 0 < m) (dvd : m ∣ R.b-1)
    (s : Setup R h (a+1) u) (input : Admits R m l c h (a+1) u)
    (hn : 0 < n) (hv : v ≤ R.b^h+R.D*h) (out : Exit R h (a+1) u n v) :
    Admits R m l c h a v := by
  have inc : drift R h a = drift R h (a+1)+1 := by
    have := fits R s
    unfold drift;omega
  have eq : term R.b (drift R h (a+1)) u n = R.b^(h+h)+v :=
    (Gate.termIter R _ _ _).trans out.2
  refine ⟨hv,?_,?_⟩
  · rw [inc,← Nat.mod_mod_of_dvd _ dvd,← blockResidue R (h+h),Nat.mod_mod_of_dvd _ dvd,
      ← eq,t.invariant R.nontriv hm dvd,input.2.1]
  refine ⟨2^(n-1)*(u+drift R h (a+1)),?_⟩
  rw [inc,← blockResidue R (h+h),← eq,shifted R.nontriv,
    ← Nat.mul_assoc,← Nat.pow_succ',show (n-1).succ = n by omega]

def Passes (h a u n v : Nat) : Prop :=
  R.b^h-1 ≤ n ∧ n≤2*R.b^h ∧ v ≤ R.b^h+R.D*h ∧ Exit R h a u n v

theorem next (t : CycleTable m l p) (hm : 0 < m) (dvd : m ∣ R.b-1)
    (large : R.b^R.B ≤ h) (coeff : a+1≤2*R.D)
    (input : Admits R m l c h (a+1) u) :
    ∃ n v, Passes R h (a+1) u n v ∧ Admits R m l c h a v := by
  have s : Setup R h (a+1) u := ⟨large,coeff,input.1⟩
  obtain ⟨n,v,hn,lim,hv,g⟩ := passage R s
  have := R.pow_pos R.B
  have := R.grows h
  exact ⟨n,v,⟨hn,lim,hv,g⟩,transport R t hm dvd s input (by omega) hv g⟩

structure Stages (m : Nat) (l : Nat → Nat) (c h a d J : Nat)
    (I : Nat → Nat → Prop) : Prop where
  initial : ∀ u, Admits R m l c h (a+3) u → I 3 u
  transfer : ∀ j<3, ∀ u n v, Admits R m l c h (a+(j+1)) u → I (j+1) u →
    Passes R h (a+(j+1)) u n v → Admits R m l c h (a+j) v → I j v
  terminal : ∀ u, Admits R m l c h a u → I 0 u → Gate.Chain R h a d 1 u J

theorem through {I : Nat → Nat → Prop} (t : CycleTable m l p) (hm : 0 < m)
    (dvd : m ∣ R.b-1) (large : R.b^R.B ≤ h) (coeff : a+3≤2*R.D)
    (f : Stages R m l c h a d J I) (hj : j≤3)
    (input : Admits R m l c h (a+j) u) (ok : I j u) :
    Gate.Chain R h a d (j+1) u J := by
  induction j generalizing u with
  | zero => exact f.terminal _ input ok
  | succ j ih =>
    obtain ⟨n,v,hit,admitted⟩ := next R (a:= a+j) t hm dvd large (by omega) input
    have hv := f.transfer j hj u n v input ok hit admitted
    rw [Gate.Chain]
    exact ⟨v,hit.2.2.2.1,ih (by omega) admitted hv⟩

theorem blocks (t : CycleTable m l p) (hm : 0 < m) (dvd : m ∣ R.b-1)
    (coeff : a+3≤2*R.D)
    (runs : ∀ K, ∃ h d τ J I, K ≤ h ∧ Gate.Placement R e h a d τ ∧
      Stages R m l c h a d J I) :
    Gate.FourBlocks R e a m l c := by
  intro n
  obtain ⟨h,d,τ,J,I,hn,spec,f⟩ := runs (n+R.b^R.B)
  refine ⟨h,d,τ,J,by omega,spec,?_⟩
  intro u hu lz db
  have input : Admits R m l c h (a+3) u := ⟨hu,lz,db⟩
  exact through R t hm dvd (by omega) coeff f (by decide : 3≤3) input (f.initial _ input)

end Classification.Clock

-- Classification.LastRow
namespace Classification.Clock
open ZeroCycle.Short
variable (R : Radix)

variable {k d u x y h a i r n : Nat} {w : Int}

theorem crossUnique (g : Gate.Cross R k d u x) (f : Gate.Cross R k d u y) : x = y := by
  obtain ⟨t,⟨i,rfl⟩,ht,et⟩ := g
  obtain ⟨s,⟨j,rfl⟩,hs,es⟩ := f
  have bound (m n v : Nat)
      (out : R.T d (Radix.iter (R.T d) m u) = R.b^k+v)
      (lt : Radix.iter (R.T d) n u < R.b^k) : n ≤ m := by
    by_cases le : n ≤ m
    · exact le
    have eq : n = m+1+(n-(m+1)) := by omega
    have low := R.iterLower d (R.b^k+v) (n-(m+1))
    rw [eq,Radix.iter_add,Radix.iter_add _ m 1] at lt
    change Radix.iter (R.T d) (n-(m+1)) (R.T d (Radix.iter (R.T d) m u)) < R.b^k at lt
    rw [out] at lt
    omega
  have := bound i j x et hs
  have := bound j i y es ht
  rw [show i = j by omega] at et
  omega

def output (h a : Nat) (w : Int) : Nat :=
  if w<0 then (-1-w).toNat else ((R.b^h:Nat)-1-w-R.s w.toNat-a+(R.D*h:Nat) : Int).toNat

theorem endFormula (s : Setup R h a u) (last : i+1 = R.b^h)
    (p : Run R h a u i r w) (small : trial R h a i w<(R.b^h:Nat)) :
    Gate.Cross R (h+h) (drift R h a) u (output R h a w) := by
  unfold output
  split
  next neg => exact (lastNegative R s last p neg).1
  next nonneg =>
    have g : 0 ≤ w := by omega
    have dig := R.complement h 0 (R.pow_pos _)
    rw [R.s_zero,Nat.add_zero,Nat.sub_zero,show R.b^h-1 = i by omega] at dig
    have t := (lastPositive R s last p g small).1
    rw [trial,if_pos g,dig] at t
    rw [show ((R.b^h:Nat)-1-w-R.s w.toNat-a+(R.D*h:Nat) : Int)=
      (R.b^h:Nat)-1-(w+R.s w.toNat+a-(R.D*h:Nat)) by omega]
    exact t

theorem identify (s : Setup R h a u) (last : i+1 = R.b^h)
    (p : Run R h a u i r w) (small : trial R h a i w<(R.b^h:Nat))
    (hit : Passes R h a u n x) : x = output R h a w :=
  crossUnique R hit.2.2.2.1 (endFormula R s last p small)

theorem recover (s : Setup R h a u) (hit : Passes R h a u n x) :
    ∃ r ≤ R.b^h, ∃ w, Run R h a u (R.b^h-1) r w ∧ trial R h a (R.b^h-1) w<(R.b^h:Nat) ∧
      x = output R h a w := by
  have := R.pow_pos h
  have hi : R.b^h-1 < R.b^h := by omega
  obtain ⟨j,lim,z,t⟩ := visit R s hi
  obtain ⟨r,w,_,upper,p,small⟩ := ready R s hi t
  exact ⟨r,by omega,w,p,small,identify R s (by omega) p small hit⟩

end Classification.Clock

-- Classification.Reverse
namespace Classification.Reverse
open ZeroCycle.Short
variable (R : Radix)

theorem growth (t : Nat) (ht : 5 ≤ t) : 300*t+600 < R.b^t := by
  have g := R.linearGrowth (t-2) (by omega)
  have m := Nat.mul_le_mul (show 6 ≤ R.b from R.large) R.large
  rw [← Nat.pow_two R.b] at m
  have w := Nat.mul_le_mul m (Nat.le_of_lt g)
  rw [← Nat.pow_add,show 2+(t-2) = t by omega] at w
  omega

theorem raise {u H C : Nat} (hu : 5 ≤ u) (hc : C+2 ≤ u)
    (r : R.Rev C H (R.b^u) false) : R.Rev (C+1:Nat) H (R.b^(4*u)) false := by
  apply R.boost (u:= u) (j:=3*u) (by omega) (by omega) (by omega)
  · rw [Nat.mul_left_comm R.D 3]
    have := Nat.le_mul_of_pos_left u R.dPos
    omega
  · rw [show 4*u-3*u = u by omega]
    have := growth R u hu
    have := Nat.mul_le_mul_right (4*u) R.maxD
    omega
  rw [show ((C+1:Nat):Int)-1=(C:Int) by omega]
  exact r

theorem powerBound (C : Nat) : ∃ T, ∀ t ≥ T, R.Rev C (R.b^t) (R.b^(t+1)) false := by
  induction C with
  | zero =>
    refine ⟨R.b^R.B,?_⟩
    intro t ht
    obtain ⟨V,lim,g⟩ := R.unphasedExp t ht
    have := R.low
    have := R.double (by omega : t < t+1)
    have pivot := R.powPivot (C:=0) (H:= R.b^t) (L:= R.D*t+2*R.D) (U:= V) t
      (by omega) (by omega) (R.revMono g (by omega) (by omega) (by omega))
    exact R.revMono pivot (by omega) (by omega) (by omega)
  | succ C ih =>
    obtain ⟨T,hT⟩ := ih
    refine ⟨16*(T+C+8),?_⟩
    intro t ht
    let s := t/16-1
    have l : T+C+7 ≤ s := by unfold s;omega
    have u : 16*(s+1) ≤ t ∧ t<16*(s+2) := by unfold s;omega
    have small : R.D*t+(C+1) ≤ R.b^s := by
      have := growth R s (by omega)
      have := Nat.mul_le_mul_right t R.maxD
      omega
    have r := raise R (by omega) (by omega) (hT s (by omega))
    have rr := raise R (by omega) (by omega) r
    have lim : R.b^(4*(4*(s+1))) ≤ R.b^t := R.pow_mono (by omega)
    have cap : R.Rev (((C+1:Nat):Int)+1) (R.b^s) (R.b^t) false :=
      R.revMono rr (by omega) (by omega) lim
    have pivot := R.powPivot (C:=(C+1:Nat)) (H:= R.b^t) t (by omega) (by omega) cap
    have := R.double (by omega : t < t+1)
    exact R.revMono pivot (by omega) (by omega) (by omega)

end Classification.Reverse

-- Classification.Sharp
namespace Classification.Reverse
open ZeroCycle.Short
variable (R : Radix)

theorem truncate {H C t r : Nat} (size : H < R.b^(t+r))
    (room : R.D*(t+r)+C ≤ R.b^t) (bound : R.Rev ((C+R.D*r:Nat):Int) (R.b^t) (R.b^(t+1)) false) :
    R.Rev C H (H+R.b^(t+1)) false := by
  let q := H/R.b^t
  let K := q*R.b^t
  have qsmall : q < R.b^r := by
    apply (Nat.div_lt_iff_lt_mul (R.pow_pos _)).mpr
    rw [← Nat.pow_add,Nat.add_comm r];exact size
  have g : R.s K ≤ R.D*r := by
    have e : R.s K = R.s q := by
      simpa only [Nat.add_zero,R.s_zero] using R.prefixSum q t 0 (R.pow_pos _)
    rw [e];exact R.lowDigits _ _ qsmall
  have sum : K+H%R.b^t = H := by
    unfold K q
    rw [Nat.mul_comm,Nat.div_add_mod]
  have below : K ≤ H := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq sum)
  have := Nat.mod_lt H (R.pow_pos t)
  have cap : R.Rev ((C:Int)+R.s K) (R.b^t) (R.b^(t+1)) false :=
    R.revMono bound (by omega) (by omega) (by omega)
  have cover : ∀ x < K, (R.F x:Int)+C≤(K:Int)+(R.b^t:Nat) := by
    intro x hx
    have := R.lowDigits (t+r) x (by omega)
    unfold Radix.F;omega
  have pivot := R.pivotRev (H:= H) (by omega) cover cap
  exact R.revMono pivot (by omega) (by omega) (by omega)

theorem sharp (C q : Nat) :
    ∃ H₀, ∀ H ≥ H₀, ∃ E, R.b^q*E ≤ H ∧ R.Rev C H (H+E) false := by
  let r := q+2
  obtain ⟨T,power⟩ := powerBound R (C+R.D*r)
  refine ⟨R.b^(T+C+2*r+6),?_⟩
  intro H hH
  obtain ⟨m,lo,hi⟩ := R.ilog H (Nat.lt_of_lt_of_le (R.pow_pos _) hH)
  have long : T+C+2*r+6 ≤ m := by
    by_cases small : m < T+C+2*r+6
    · have := R.pow_mono (show m+1 ≤ T+C+2*r+6 from small);omega
    omega
  let t := m+1-r
  have big : T+C+r+6 ≤ t := by unfold t;omega
  have eq : t+r = m+1 := by unfold t;omega
  have room : R.D*(t+r)+C ≤ R.b^t := by
    have := growth R t (by omega)
    have := Nat.mul_le_mul_right (t+r) R.maxD
    omega
  refine ⟨R.b^(t+1),?_,truncate R (r:= r) (by rw [eq];exact hi) room (power t (by omega))⟩
  rw [← Nat.pow_add,show q+(t+1) = m by unfold r at eq;omega]
  exact lo

theorem signed (q : Nat) : ∃ h₀, ∀ h ≥ h₀, ∃ E, R.b^q*E ≤ R.D*h ∧
    ∀ a u i r w, R.D*h+a ≤ R.b^h → u ≤ R.b^h+R.D*h → i < R.b^h →
    Clock.Run R h a u i r w → -1-w≤(R.D*h+E:Nat) := by
  obtain ⟨T,g⟩ := sharp R (2*R.D) q
  refine ⟨T,?_⟩
  intro h ht
  obtain ⟨E,lim,rev⟩ := g (R.D*h) (Nat.le_trans ht (Nat.le_mul_of_pos_left _ R.dPos))
  exact ⟨E,lim,fun _ _ _ _ _ fit init hi p =>
    Clock.below R fit init (R.revMono rev (by omega) (by omega) (Nat.le_refl _)) p hi⟩

end Classification.Reverse

-- Classification.Recovery
namespace Classification.Clock
open ZeroCycle.Short
variable (R : Radix)

theorem smallDigits (h y : Nat) (hh : 40 ≤ h) (hy : y≤2*(R.D*h)) :
    8*R.s y ≤ R.D*h := by
  have g := Reverse.growth R (h/8) (by omega)
  have := Nat.mul_le_mul_right h R.maxD
  have e := Nat.mul_le_mul_left 8 (R.lowDigits (h/8) y (by omega))
  rw [Nat.mul_left_comm 8 R.D] at e
  exact Nat.le_trans e (Nat.mul_le_mul_left R.D (by omega))

theorem negAdvance {h a u i r : Nat} {w : Int}
    (s : Setup R h a u) (hi : i < R.b^h) (p : Run R h a u i r w) (neg : w<0) :
    Run R h a u (i+1) r (trial R h a i w) := by
  apply Run.advance p (safe R s.large (fits R s) s.init p hi).1
  have := fits R s
  rw [trial,if_neg (by omega)]
  omega

theorem recoverTwo : ∃ T, ∀ h ≥ T, ∀ a u i r w, Setup R h a u → i+1 < R.b^h →
    Run R h a u i r w → w<0 →
    8*(R.s (i+1)+R.s (i+2)+2) ≤ R.D*h →
    (∃ z, Run R h a u (i+1) r z ∧ 0 ≤ z) ∨
    (∃ z, Run R h a u (i+2) r z ∧ (R.D*h:Nat)≤4*z) := by
  obtain ⟨T,g⟩ := Reverse.signed R 1
  refine ⟨T+40,?_⟩
  intro h hh a u i r w s hi path neg costs
  obtain ⟨E,lim,m⟩ := g h (by omega)
  rw [Nat.pow_one] at lim
  have := Nat.mul_le_mul_right E R.large
  have low := m a u i r w (fits R s) s.init (by omega) path
  have t := smallDigits R h (-1-w).toNat (by omega) (by omega)
  let z := trial R h a i w
  have zrun : Run R h a u (i+1) r z := negAdvance R s (by omega) path neg
  by_cases pos : 0 ≤ z
  · exact .inl ⟨z,zrun,pos⟩
  have eq : z = w+(R.D*h:Nat)+a-R.s (-1-w).toNat-R.s (i+1) := by
    unfold z;rw [trial,if_neg (by omega)]
  have t' := smallDigits R h (-1-z).toNat (by omega) (by omega)
  refine .inr ⟨_,negAdvance R s hi zrun (by omega),?_⟩
  rw [trial,if_neg pos,show i+1+1 = i+2 from rfl]
  omega

end Classification.Clock

-- Classification.Terminal
namespace Classification.Terminal
open ZeroCycle.Short
variable (R : Radix)

def Tail (h a d J : Nat) : Nat → Nat → Prop
  | 0,y => y < R.b^h ∧ R.Reaches d y J ∧ J < R.b^(h+h)
  | m+1,y => y < R.b^h ∧ ∃ z, y+R.s y = z+a+R.s m ∧ Tail h a d J m z

def row (h m y : Nat) := (R.b^h-m)*R.b^h+y

def mark (h t w : Nat) := (R.b^h-t)*R.b^h-1-w

variable {h a d u J m y z t w : Nat}

theorem before (left : m+1 ≤ R.b^h) (small : y < R.b^h) :
    row R h (m+1) y < R.b^(h+h) := by
  have g := Nat.mul_le_mul_right (R.b^h) (show R.b^h-(m+1)+1 ≤ R.b^h by omega)
  rw [Nat.succ_mul] at g
  rw [row,Nat.pow_add];omega

theorem rowStep (fit : R.D*h+a ≤ R.b^h) (left : m+1 ≤ R.b^h) (small : y < R.b^h)
    (eq : y+R.s y = z+a+R.s m) :
    R.T (Clock.drift R h a) (row R h (m+1) y) = row R h m z := by
  have comp := R.complement h m left
  unfold row Radix.T Radix.F Clock.drift
  rw [R.prefixSum _ _ _ small,show R.b^h-(m+1) = R.b^h-1-m by omega,
    show R.b^h-m = R.b^h-1-m+1 by omega,Nat.succ_mul]
  omega

theorem lift (fit : R.D*h+a ≤ R.b^h) (left : m+1 ≤ R.b^h)
    (reach : R.Reaches (Clock.drift R h a) u (row R h (m+1) y))
    (p : Tail R h a d J (m+1) y) : Gate.Chain R h a d 1 u J := by
  induction m generalizing y with
  | zero =>
    rw [Tail] at p
    obtain ⟨small,z,eq,t⟩ := p
    rw [Tail] at t
    rw [Gate.Chain]
    refine ⟨z,⟨_,reach,before R left small,?_⟩,?_⟩
    · have g := rowStep R fit left small eq
      rw [show row R h 0 z = R.b^(h+h)+z by rw [row,Nat.sub_zero,← Nat.pow_add]] at g
      exact g
    rw [Gate.Chain];exact t.2
  | succ m ih =>
    rw [Tail] at p
    obtain ⟨small,z,eq,t⟩ := p
    apply ih (by omega) (y:= z) _ t
    exact R.reachTrans reach ⟨1,rowStep R fit left small eq⟩

theorem resetStep (fit : R.D*h+a ≤ R.b^h) (early : t < R.b^h) (small : w < R.b^h)
    (eq : y+a+1+w+R.s w+R.s t = R.D*h) (pos : 1 ≤ t) :
    R.T (Clock.drift R h a) (mark R h t w) = row R h (t-1) y := by
  have c := R.complement h t early
  have f := R.complement h w small
  have g : R.b^h-t = R.b^h-1-t+1 := by omega
  have id : mark R h t w=(R.b^h-1-t)*R.b^h+(R.b^h-1-w) := by
    rw [mark,g,Nat.succ_mul];omega
  unfold Radix.T Radix.F Clock.drift row
  rw [id,R.prefixSum _ _ _ (by omega),show R.b^h-(t-1) = R.b^h-t+1 by omega,
    Nat.succ_mul,g,Nat.succ_mul]
  omega

theorem fromMark (fit : R.D*h+a ≤ R.b^h) (early : t < R.b^h) (remaining : 2 ≤ t)
    (small : w < R.b^h) (eq : y+a+1+w+R.s w+R.s t = R.D*h)
    (hit : R.Reaches (Clock.drift R h a) u (mark R h t w))
    (tail : Tail R h a d J (t-1) y) : Gate.Chain R h a d 1 u J := by
  have step : R.Reaches (Clock.drift R h a) u (row R h (t-1) y) :=
    R.reachTrans hit ⟨1,resetStep R fit early small eq (by omega)⟩
  rw [show t-1 = t-2+1 by omega] at step tail
  exact lift R fit (by omega) step tail

end Classification.Terminal

-- Classification.Decimal.Scale
namespace Classification.Decimal

abbrev D := ZeroCycle.Short.radix 10 (by decide) (by decide)

def dig (x : Nat) := x%10+x/10%10+x/100%10+x/1000%10+x/10000%10

theorem digEq (y : Nat) (hy : y<100000) : D.s y = dig y := by
  have f (x : Nat) : D.s x = D.s (x/10)+x%10 := D.s_div x
  rw [f y,f (y/10),f (y/10/10),f (y/10/10/10),f (y/10/10/10/10)]
  rw [show y/10/10/10/10/10=0 by omega,D.s_zero]
  unfold dig;omega

structure Scale where
  l : Nat
  n : Nat
  b : Nat
  a : Nat
  h : Nat
  W : Nat
  d : Nat
  C : Nat
  wide : W=9*10^l
  height : 9*h=10^a+206
  first : 9*a=2*10^b+160
  second : 9*b=4*10^n+68
  third : 9*n = C*10^(l+5)+378
  cost : D.s C+9 = W
  change : d+45=2*W
  low : 5 ≤ l
  room : C*10^(l+5)+2000*W+100000<10^n
  gap : n+1 < b
  gap' : b+1 < a
  fit : a+1 < h
  large : 9*h+2≤10^h

namespace Scale

def X (s : Scale) := 10^s.a
def Y (s : Scale) := s.X+2*10^s.b
def Z (s : Scale) := s.Y+4*10^s.n
def A (s : Scale) := s.Z+s.C*10^(s.l+5)
def val (s : Scale) (i z : Nat) := s.A+i*s.W+z
def target (s : Scale) := s.val 1559 8893

end Scale
end Classification.Decimal

-- Classification.Decimal.Path
namespace Classification.Decimal

theorem residue (v : Nat) : v%9 = D.s v%9 := by
  obtain ⟨k,g⟩ := D.congrS v
  change v = D.s v+9*k at g
  omega

theorem power (h : Nat) : 10^h%9=1 := by
  rw [residue,show D.s (10^h)=1 from D.powSum h]

namespace Ascend

def allowed (c i x : Nat) := decide ((i+1+8*(x+c))%3≠0)

def sum (x : Nat) := x%10+x/10

theorem digit {x : Nat} (small : x<100) : D.s x = sum x := by
  have e : D.s x = D.s (x/10)+x%10 := D.s_div _
  rw [e,D.small (x/10) (by change _<10;omega),sum,Nat.add_comm]

inductive Path (c : Nat) : Nat → Nat → Nat → Nat → Prop
  | refl (i x) : Path c i x i x
  | step {i x y j z : Nat} (eq : y+D.s i = x+D.s x+c) (rest : Path c (i+1) y j z) :
      Path c i x j z

variable {c C i x j y : Nat}

def Reaches100 (c C i x : Nat) :=
  ∃ j y, j ≤ C+100 ∧ C+100 ≤ y ∧ Path c (C+i) (C+x) j y

def Return (C c limit i x : Nat) :=
  ∃ j y, i < j ∧ j ≤ C+limit ∧ C ≤ y ∧ Path c i x j y

theorem Path.order (p : Path c i x j y) : i ≤ j := by
  induction p with
  | refl => omega
  | step => omega

theorem Path.trans {k z : Nat} (p : Path c i x j y) (q : Path c j y k z) :
    Path c i x k z := by
  induction p with
  | refl => exact q
  | step e _ ih => exact .step e (ih q)

theorem Path.strict (p : Path c i x j y) (chg : x < y) : i < j := by
  cases p with
  | refl => omega
  | step _ rest => exact rest.order

theorem nextPhase (ph : allowed c i x = true) (eq : y+D.s i = x+D.s x+c) :
    allowed c (i+1) y = true := by
  have := residue x
  have := residue i
  simp only [allowed,decide_eq_true_eq] at *
  omega

theorem Path.phase (p : Path c i x j y) (ph : allowed c i x = true) :
    allowed c j y = true := by
  induction p with
  | refl => exact ph
  | step eq _ ih => exact ih (nextPhase ph eq)

end Ascend
end Classification.Decimal

-- Classification.Decimal.Track
namespace Classification.Decimal.Envelope

def phase (c d i x : Nat) := (i+1+d+8*(x+c))%9
def Tagged (c d i x : Nat) := (phase c d i x)%3≠0

inductive Track (c d i x : Nat) : Nat → Nat → Prop
  | start : Track c d i x i x
  | step {j y z} (past : Track c d i x j y)
      (le : z+D.s j+d ≤ y+D.s y+c)
      (update : phase c d (j+1) z=2*phase c d j y%9) :
      Track c d i x (j+1) z

variable {c d i j k x y z : Nat}

theorem Track.time (p : Track c d i x j y) : i ≤ j := by
  induction p with
  | start => omega
  | step => omega

theorem Track.tagged (p : Track c d i x j y) (tag : Tagged c d i x) :
    Tagged c d j y := by
  induction p with
  | start => exact tag
  | @step k v w _ _ e ih =>
    unfold Tagged at ih ⊢
    rw [e]
    have bound : phase c d k v<9 := Nat.mod_lt _ (by decide)
    omega

theorem phases (tag : Tagged c d i x) : phase c d i x∈[1,2,4,5,7,8] := by
  have bound : phase c d i x<9 := Nat.mod_lt _ (by decide)
  unfold Tagged at tag
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem Track.same (p : Track c d i x j y) (e : j = i) : y = x := by
  cases p with
  | start => rfl
  | step t _ _ => have := t.time;omega

theorem Track.append (p : Track c d i x j y) (q : Track c d j y k z) :
    Track c d i x k z := by
  induction q with
  | start => exact p
  | step _ le e ih => exact .step ih le e

theorem Track.cutAt (p : Track c d i x j y) (lo : i ≤ k) (hi : k ≤ j) :
    ∃ v, Track c d i x k v ∧ Track c d k v j y := by
  induction p with
  | start =>
    rw [show k = i by omega];exact ⟨_,.start,.start⟩
  | @step t v w past le e ih =>
    by_cases g : k ≤ t
    · obtain ⟨z,q,r⟩ := ih g
      exact ⟨z,q,.step r le e⟩
    rw [show k = t+1 by omega];exact ⟨_,.step past le e,.start⟩

theorem fromPath (p : Ascend.Path c i x j y) : Track c 0 i x j y := by
  induction p with
  | refl => exact .start
  | @step i x y j z e _ ih =>
    apply Track.append (j:= i+1) (y:= y) _ ih
    apply Track.step .start (by omega)
    have := residue x
    have := residue i
    unfold phase;omega

def Bound (c d N H V W : Nat) :=
  ∀ {i j x y}, j ≤ N → x ≤ H → Tagged c d i x → Track c d i x j y →
    y ≤ V ∧ (j = N → y ≤ W)

theorem previous {n : Nat} (p : Track c d i x n y) (eq : n = j+1) (lt : i < n) :
    ∃ z, Track c d i x j z ∧ y+D.s j+d ≤ z+D.s z+c ∧
      phase c d (j+1) y=2*phase c d j z%9 := by
  cases p with
  | start => omega
  | step t h q =>
    cases Nat.succ.inj eq
    exact ⟨_,t,h,q⟩

theorem originPhase (Q n d c i x : Nat) :
    phase c d (Q*10^n+i) x = phase c (d+D.s Q) i x := by
  have r := Nat.mul_mod Q (10^n) 9
  rw [power n,Nat.mul_one,Nat.mod_mod] at r
  have := residue Q
  unfold phase;omega

theorem removeClock {Q n : Nat}
    (p : Track c d (Q*10^n+i) x (Q*10^n+j) y) (lim : j≤10^n) :
    Track c (d+D.s Q) i x j y := by
  induction j generalizing y with
  | zero =>
    have := p.time
    have t : i=0 := by omega
    subst i
    rw [p.same rfl]
    exact .start
  | succ j ih =>
    by_cases eq : i = j+1
    · subst i;rw [p.same rfl];exact .start
    rw [← Nat.add_assoc] at p
    have := p.time
    obtain ⟨v,past,le,e⟩ := previous p rfl (by omega)
    have g : D.s (Q*10^n+j) = D.s Q+D.s j := D.prefixSum Q n j lim
    rw [g] at le
    rw [Nat.add_assoc (Q*10^n) j 1,originPhase,originPhase] at e
    exact .step (ih past (by omega)) (by omega) e

variable {c' d' B H V W n Q J L R : Nat}

def Block (c d J L B H V W : Nat) :=
  ∀ ⦃i j x y⦄, J ≤ i → j ≤ J+L → x ≤ B+H → Tagged c d i x → Track c d i x j y →
    y ≤ B+V ∧ (j = J+L → y ≤ B+W)

theorem excessPhase (balance : c'+d = c+D.s B+d') (le : B ≤ x) :
    phase c d i x = phase c' d' i (x-B) := by
  have := residue B
  unfold phase;omega

theorem excess (balance : c'+d = c+D.s B+d')
    (inject : ∀ z < B, z+D.s z+c ≤ B+H+d)
    (small : x ≤ B+H) (tag : Tagged c d i x)
    (p : Track c d i x j y) (top : B ≤ y) :
    ∃ k v, v ≤ H ∧ Tagged c' d' k v ∧ Track c' d' k v j (y-B) := by
  induction p with
  | start =>
    unfold Tagged at tag
    rw [excessPhase balance top] at tag
    exact ⟨i,x-B,by omega,tag,.start⟩
  | @step t v w past step e ih =>
    by_cases before : v < B
    · have b := inject v before
      have g := (Track.step past step e).tagged tag
      unfold Tagged at g
      rw [excessPhase balance top] at g
      exact ⟨t+1,w-B,by omega,g,.start⟩
    have low : B ≤ v := by omega
    obtain ⟨k,z,sz,h,r⟩ := ih low
    have b := D.subadd B (v-B)
    rw [Nat.add_sub_of_le low] at b
    rw [excessPhase balance top,excessPhase balance low] at e
    exact ⟨k,z,sz,h,.step r (by omega) e⟩

theorem translate (balance : c'+(d+D.s Q) = c+D.s B+d')
    (inject : ∀ z < B, z+D.s z+c ≤ B+H+(d+D.s Q))
    (g : Bound c' d' (10^n) H V W) :
    Block c d (Q*10^n) (10^n) B H V W := by
  intro i j x y hi hj small tag p
  by_cases top : B ≤ y
  · have lo := p.time
    have hp : Track c d (Q*10^n+(i-Q*10^n)) x (Q*10^n+(j-Q*10^n)) y := by
      rw [Nat.add_sub_of_le hi,Nat.add_sub_of_le (by omega)]
      exact p
    have tagged : Tagged c (d+D.s Q) (i-Q*10^n) x := by
      unfold Tagged
      rw [← originPhase,Nat.add_sub_of_le hi];exact tag
    obtain ⟨k,z,sz,t,r⟩ := excess balance inject small tagged (removeClock hp (by omega)) top
    have b := g (by omega) sz t r
    exact ⟨by omega,fun e => by have := b.2 (by omega);omega⟩
  omega

theorem concat (step : W ≤ R+H)
    (blocks : ∀ t ≤ n, Block c d (J+t*L) L (B+t*R) H V W) :
    Block c d J ((n+1)*L) B H (n*R+V) (n*R+W) := by
  induction n with
  | zero =>
    simpa only [Nat.zero_mul,Nat.add_zero,Nat.zero_add,Nat.one_mul] using
      blocks 0 (Nat.le_refl _)
  | succ n ih =>
    have left := ih (fun t ht => blocks t (by omega))
    have right := blocks (n+1) (by omega)
    intro i j x y hi hj hx tag p
    rw [Nat.succ_mul (n+1),← Nat.add_assoc J] at hj ⊢
    by_cases late : J+(n+1)*L ≤ i
    · have u := right late hj (by omega) tag p
      rw [Nat.add_assoc B,Nat.add_assoc B] at u
      exact u
    by_cases early : j < J+(n+1)*L
    · have b := left hi (by omega) hx tag p
      rw [Nat.succ_mul n R]
      omega
    obtain ⟨z,l,r⟩ := p.cutAt (by omega : i ≤ J+(n+1)*L) (by omega)
    have lim := (left hi (Nat.le_refl _) hx tag l).2 rfl
    have u := right (Nat.le_refl _) hj (by rw [Nat.succ_mul n R];omega) (l.tagged tag) r
    rw [Nat.add_assoc B,Nat.add_assoc B] at u
    exact u

theorem extendPower {m : Nat} (hm : n ≤ m)
    (localRule : ∀ b, Bound c b (10^n) H V H) :
    Bound c d (10^m) H V H := by
  let t := 10^(m-n)-1
  have size : (t+1)*10^n=10^m := by
    unfold t
    rw [Nat.sub_add_cancel (Nat.pow_pos (by decide : 0<10)),← Nat.pow_add,
      Nat.sub_add_cancel hm]
  have blocks (q : Nat) (_ : q ≤ t) :
      Block c d (0+q*10^n) (10^n) (0+q*0) H V H := by
    rw [Nat.zero_add,Nat.mul_zero,Nat.zero_add]
    apply translate (c':= c) (d':= d+D.s q) _ _ (localRule _)
    · rw [D.s_zero];omega
    intro;omega
  have g := concat (R:=0) (by omega) blocks
  rw [size,Nat.mul_zero,Nat.zero_add,Nat.zero_add] at g
  intro i j x y time hx tag path
  have e := g (Nat.zero_le i) (by omega) (by omega) tag path
  simpa only [Nat.zero_add] using e

end Classification.Decimal.Envelope

-- Classification.Decimal.ScanData
namespace Classification.Decimal.Envelope

def prior (z : Nat) := z-9*((z%1000)/9+1)
def score (z : Nat) := max (z+dig z) (prior z+dig (prior z))

def cut (v c i q : Nat) := v-(v+c+q+8*(i+1))%9
def boundStep (c H i q y : Nat) := score (cut (max H y) c i q)+c-dig i

end Classification.Decimal.Envelope

-- Classification.Decimal.Scan
namespace Classification.Decimal.Envelope

variable {x y z i v q c H d j k : Nat}

theorem sameBlock (le : x ≤ z) (same : x%9 = z%9) (hi : x/1000 = z/1000) :
    x+D.s x ≤ z+D.s z := by
  have ph : D.EqD (x%1000:Nat) (z%1000:Nat) := by
    refine ⟨((x/9:Nat):Int)-((z/9:Nat):Int),?_⟩
    change ((_ : Nat):Int)=_+9*_
    omega
  have localBound : x%1000+D.s (x%1000) ≤ z%1000+D.s (z%1000) :=
    D.monotone ph (by omega) (by change _<1000;omega)
  have eq (w : Nat) : D.s w = D.s (w/1000)+D.s (w%1000) := D.splitDigit w 3
  rw [eq x,eq z,hi]
  omega

theorem dominates (le : x ≤ z) (same : x%9 = z%9) (small : z<20000) :
    x+D.s x ≤ score z := by
  have low : prior z ≤ z := Nat.sub_le _ _
  rw [score,← digEq z (by omega),← digEq (prior z) (by omega)]
  by_cases h : x/1000 = z/1000
  · exact Nat.le_trans (sameBlock le same h) (Nat.le_max_left _ _)
  by_cases t : x/1000+1 = z/1000
  · apply Nat.le_trans _ (Nat.le_max_right _ _)
    have prev : prior z=1000*(z/1000)-9+(z%1000)%9 := by unfold prior;omega
    have endBlock : x/1000 = prior z/1000 := by rw [prev];omega
    have label : z%9 = prior z%9 := by unfold prior;omega
    exact sameBlock (by rw [prev];omega) (same.trans label) endBlock
  have := (show D.s x≤45 from D.lowDigits 5 _ (by change _<100000;omega))
  omega

theorem attained (z : Nat) (small : z<20000) :
    ∃ x ≤ z, x%9 = z%9 ∧ x+D.s x = score z := by
  have low : prior z ≤ z := Nat.sub_le _ _
  rw [score,← digEq z (by omega),← digEq (prior z) (by omega)]
  by_cases e : prior z+D.s (prior z) ≤ z+D.s z
  · exact ⟨z,Nat.le_refl _,rfl,(Nat.max_eq_left e).symm⟩
  have large : 1000 ≤ z := by
    by_cases h : z<1000
    · rw [show prior z=0 by unfold prior;omega,D.s_zero] at e
      omega
    omega
  exact ⟨prior z,low,by unfold prior;omega,(Nat.max_eq_right (by omega)).symm⟩

theorem boundStepSpec (small : max H v<20000) (le : x ≤ max H v) (hi : i<10000)
    (ph : phase c 0 i x = q) (step : y+D.s i ≤ x+D.s x+c) :
    y ≤ boundStep c H i q v := by
  let z := cut (max H v) c i q
  have h : z ≤ max H v := Nat.sub_le _ _
  have exactCut : x ≤ z ∧ x%9 = z%9 := by
    unfold z cut
    unfold phase at ph
    omega
  have up := dominates exactCut.1 exactCut.2 (by omega)
  unfold boundStep
  rw [← digEq i (by omega)]
  unfold z at up
  omega

theorem shiftPhase (le : d%9 ≤ x) :
    phase c (k+d) i x = phase c k i (x-d%9) := by
  unfold phase;omega

theorem shiftPath (hc : c≤1) (p : Track c (k+d) i x j y) (last : d%9 ≤ y) :
    d%9 ≤ x ∧ Track c k i (x-d%9) j (y-d%9) := by
  induction p with
  | start => exact ⟨last,.start⟩
  | @step t v w prev le e ih =>
    have below : d%9 ≤ d := Nat.mod_le _ _
    have input : d%9 ≤ v := by have := D.s_self v;omega
    have digits := D.addSmall (v-d%9) (d%9)
    rw [Nat.sub_add_cancel input] at digits
    obtain ⟨bound,path⟩ := ih input
    rw [shiftPhase last,shiftPhase input] at e
    exact ⟨bound,.step path (by omega) e⟩

end Classification.Decimal.Envelope

-- Classification.Decimal.Highest
namespace Classification.Decimal.Ascend

variable {C i x : Nat}

private theorem divMono {u v : Nat} (g : u ≤ v) (m : Nat) : u/10^m ≤ v/10^m := by
  apply (Nat.le_div_iff_mul_le (by exact D.pow_pos m : 0<10^m)).mpr
  exact Nat.le_trans (Nat.div_mul_le_self _ _) g

theorem highest {i x k : Nat} (gap : i/10^k < x/10^k) :
    ∃ m ≥ k, i/10^m < x/10^m ∧ i/10^(m+1) = x/10^(m+1) := by
  have pos : 0<10^k := D.pow_pos _
  have small : 10^k ≤ x := by
    have := (Nat.le_div_iff_mul_le pos).mp (Nat.lt_of_le_of_lt (Nat.zero_le _) gap)
    rwa [Nat.one_mul] at this
  have less : i < x := by
    by_cases h : x ≤ i
    · have := divMono h k;omega
    omega
  by_cases e : i/10^(k+1) = x/10^(k+1)
  · exact ⟨k,Nat.le_refl _,gap,e⟩
  have g := divMono (Nat.le_of_lt less) (k+1)
  obtain ⟨m,h,l,r⟩ := highest (k:= k+1) (i:= i) (x:= x) (by omega)
  exact ⟨m,by omega,l,r⟩
termination_by x-k
decreasing_by
  have : k<10^k := D.grows k
  omega

theorem digitBetween {p q : Nat} (lt : p < q) (same : p/10 = q/10) :
    D.s (p+1) = D.s p+1 ∧ D.s (p+1) ≤ D.s q := by
  have step : p%10+1<10 := by omega
  have f : D.s (p+1) = D.s (p/10)+(p%10+1) := by
    rw [show p+1=10*(p/10)+(p%10+1) by omega]
    exact D.digit _ _ step
  have g : D.s p = D.s (p/10)+p%10 := D.s_div _
  have l : D.s q = D.s (q/10)+q%10 := D.s_div _
  rw [same] at f g
  omega

theorem chooseBoundary (align : 100 ∣ C) (early : i < C) (top : C ≤ x) :
    ∃ m≥2, ∃ B j, 10^m ∣ B ∧ D.s (B-1)+1 = D.s B+9*m ∧
      i+1+j = B ∧ j<10^m ∧ B ≤ x ∧ D.s B ≤ D.s x := by
  have gap : i/10^2 < x/10^2 := by
    obtain ⟨q,eq⟩ := align
    change i/100 < x/100
    omega
  obtain ⟨m,hm,lt,same⟩ := highest gap
  rw [Nat.pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at same
  let Q := 10^m
  let p := i/Q
  have pos : 0 < Q := D.pow_pos m
  obtain ⟨add,upper⟩ := digitBetween lt same
  have d : i = p*Q+i%Q := by unfold p;rw [Nat.mul_comm,Nat.div_add_mod]
  have lo := Nat.mod_lt i pos
  have e : (p+1)*Q ≤ x := (Nat.le_div_iff_mul_le pos).mp lt
  have f : D.s ((p+1)*Q) = D.s (p+1) := by
    have g : D.s ((p+1)*Q+0) = D.s (p+1)+D.s 0 := D.prefixSum _ m _ pos
    simpa only [Nat.add_zero,D.s_zero] using g
  refine ⟨m,hm,(p+1)*Q,Q-1-i%Q,⟨p+1,Nat.mul_comm _ _⟩,?_,?_,?_,e,?_⟩
  · have g : D.s (p*Q+(Q-1)) = D.s p+D.s (Q-1) :=
      D.prefixSum _ m _ (by change Q-1 < Q;omega)
    have h : D.s (Q-1-0)+D.s 0=9*m := D.complement m 0 pos
    rw [Nat.sub_zero,D.s_zero] at h
    rw [f,Nat.succ_mul,show p*Q+Q-1 = p*Q+(Q-1) by omega,g]
    change D.s (p+1) = D.s p+1 at add
    omega
  · rw [Nat.succ_mul];omega
  · change Q-1-i%Q < Q;omega
  rw [f]
  have h : D.s x = D.s (x/Q)+D.s (x%Q) := D.splitDigit x m
  change D.s (p+1) ≤ D.s (x/Q) at upper
  omega

end Classification.Decimal.Ascend

-- Classification.Decimal.Boundary
namespace Classification.Decimal.Ascend
variable {c C K i x y r : Nat}

structure Boundary (C K : Nat) : Prop where
  above : ∀ x<100, D.s (C+x) = D.s C+D.s x
  room : 18 ≤ K → 100 ≤ C
  below : 18 ≤ K → ∀ r<100, D.s (C-1-r)+D.s r+1 = D.s C+K
  multiple : K%9=0

theorem zero : Boundary 0 0 := by
  refine ⟨?_,by omega,by intro;omega,by decide⟩
  intro x _
  rw [Nat.zero_add,D.s_zero,Nat.zero_add]

theorem boundary (align : 100 ∣ C) (pos : 0 < C) (drop : D.s (C-1)+1 = D.s C+K) :
    Boundary C K := by
  obtain ⟨q,eq⟩ := align
  have high : 100 ≤ C := by omega
  refine ⟨?_,fun _ => high,?_,?_⟩
  · intro x hx
    have g : D.s (q*100+x) = D.s q+D.s x := D.prefixSum q 2 _ hx
    have h : D.s (q*100+0) = D.s q+D.s 0 := D.prefixSum q 2 _ (by decide)
    rw [Nat.add_zero,D.s_zero,Nat.add_zero] at h
    rw [show C = q*100 by omega,h,g]
  · intro _ r hr
    have h (z : Nat) (hz : z<100) : D.s (C-1-z)+D.s z = D.s (q-1)+18 := by
      have g : D.s (99-z)+D.s z=18 := D.complement 2 _ hz
      have f : D.s ((q-1)*100+(99-z)) = D.s (q-1)+D.s (99-z) :=
        D.prefixSum (q-1) 2 _ (by change _<100;omega)
      rw [show C-1-z=(q-1)*100+(99-z) by omega,f,Nat.add_assoc,g]
    have e := h 0 (by decide)
    rw [Nat.sub_zero,D.s_zero] at e
    have := h r hr
    omega
  have := residue C
  have := residue (C-1)
  omega

theorem repairPhase (ph : allowed c i x = true)
    (eq : x+D.s x+c+1+r = D.s i) (carry : K%9=0)
    (e : y+r+D.s r+D.s (i+1)+2 = K+c) : allowed c (i+2) y = true := by
  have := residue x
  have := residue i
  have := residue r
  have := residue (i+1)
  simp only [allowed,decide_eq_true_eq] at *
  omega

end Classification.Decimal.Ascend

namespace Classification.Decimal.Ascend
variable {a c C K k i x y : Nat}

theorem finish (time : i≤100) (high : 100 ≤ x) : Reaches100 c C i x :=
  ⟨C+i,C+x,by omega,by omega,.refl _ _⟩

end Classification.Decimal.Ascend

-- Classification.Decimal.Fall
namespace Classification.Decimal.Ascend

variable {C K c i x y j n m V N : Nat} {f : Nat → Nat}

theorem leftDigits (align : 10^m ∣ C) (pos : 0 < C) (small : x<10^m) :
    D.s (C-1-x)+D.s x = D.s (C-1) := by
  obtain ⟨q,eq⟩ := align
  have qp : 0 < q := by
    by_cases z : q=0
    · rw [z,Nat.mul_zero] at eq;omega
    omega
  have b : C=(q-1)*10^m+10^m := by
    rw [← Nat.succ_mul,show (q-1).succ = q by omega,Nat.mul_comm];exact eq
  have g (r : Nat) (hr : r<10^m) : D.s (C-1-r)+D.s r = D.s (q-1)+9*m := by
    have t : D.s (10^m-1-r)+D.s r=9*m := D.complement m r hr
    have f : D.s ((q-1)*10^m+(10^m-1-r)) = D.s (q-1)+D.s (10^m-1-r) :=
      D.prefixSum (q-1) m _ (by change _<10^m;omega)
    rw [show C-1-r=(q-1)*10^m+(10^m-1-r) by omega,f,Nat.add_assoc,t]
  have e := g 0 (Nat.pow_pos (by decide))
  rw [Nat.sub_zero,D.s_zero,Nat.add_zero] at e
  exact (g x small).trans e.symm

end Classification.Decimal.Ascend

namespace Classification.Decimal.Speed
open Ascend

theorem prefixDigits {n J u : Nat} (div : 10^n ∣ J) (lt : u<10^n) :
    D.s (J+u) = D.s J+D.s u := by
  obtain ⟨q,h⟩ := div
  have g : D.s (q*10^n+0) = D.s q+D.s 0 := D.prefixSum q n 0 (D.pow_pos _)
  rw [D.s_zero,Nat.add_zero,Nat.add_zero] at g
  rw [h,Nat.mul_comm _ q,g];exact D.prefixSum q n _ lt

end Classification.Decimal.Speed

-- Classification.Decimal.Reverse
namespace Classification.Decimal.Ascend

def fullRow (q : Nat) := 10*q+dig q+18

def cap (x : Nat) :=
  max (x+dig x) (max (fullRow (x/10-1)) (max (fullRow (x/10-2)) (fullRow (x/10-3))))

variable {x v H V L N y : Nat}

theorem capBound (le : x ≤ v) (lim : v<2000) : x+D.s x ≤ cap v := by
  have h : D.s x = D.s (x/10)+x%10 := D.s_div _
  have k : D.s v = D.s (v/10)+v%10 := D.s_div _
  have full : x+D.s x ≤ fullRow (x/10) := by
    unfold fullRow
    rw [← digEq (x/10) (by omega)]
    omega
  have g : D.s x≤28 := by
    have e : D.s x = D.s (x/1000)+D.s (x%1000) := D.splitDigit x 3
    rw [D.small (x/1000) (by change _<10;omega)] at e
    have : D.s (x%1000)≤27 := D.lowDigits 3 _ (by change _<1000;omega)
    omega
  unfold cap
  rw [← digEq v (by omega)]
  by_cases small : x+D.s x ≤ v+D.s v
  · exact Nat.le_trans small (Nat.le_max_left _ _)
  have sep : x/10 = v/10-1 ∨ x/10 = v/10-2 ∨ x/10 = v/10-3 := by
    by_cases eq : x/10 = v/10
    · rw [eq] at h;omega
    omega
  rcases sep with e|e|e <;> rw [e] at full <;> omega

end Classification.Decimal.Ascend

-- Classification.Decimal.Peak
namespace Classification.Decimal.Envelope

variable {c d i j x y H V W n m k q : Nat}

def Delay (c d H P T : Nat) :=
  ∀ ⦃i j x y⦄, j ≤ T → x ≤ H → Tagged c d i x → Track c d i x j y → y < P

theorem basicDelay (room : H+(9*k+c)*q<10^k) : Delay c d H (10^k) q := by
  intro i j x y early hx _ path
  suffices y ≤ H+(9*k+c)*j by
    have := Nat.mul_le_mul_left (9*k+c) early
    omega
  induction path with
  | start => omega
  | @step t v w past le _ ih =>
    have b := ih (by omega)
    have := Nat.mul_le_mul_left (9*k+c) (show t ≤ q by omega)
    have : D.s v≤9*k := D.lowDigits k v (by change v<10^k;omega)
    rw [Nat.mul_succ]
    omega

theorem peak (_hc : c≤2)
    (len : n ≤ m) (later : q<10^(m-n)) (initial : H≤10^k)
    (floor : 9*k ≤ W)
    (wait : Delay c d H (10^k) (q*10^n))
    (charge : ∀ t, q ≤ t → t<10^(m-n) → c+1≤1+d+D.s t)
    (bound : ∀ b, Bound 1 b (10^n) W V W)
    (time : j≤10^m) (small : x ≤ H) (tag : Tagged c d i x) (p : Track c d i x j y) :
    y≤10^k+V := by
  let z := 10^(m-n)-q-1
  have span : q*10^n+(z+1)*10^n=10^m := by
    rw [← Nat.add_mul,show q+(z+1)=10^(m-n) by unfold z;omega,← Nat.pow_add,Nat.sub_add_cancel len]
  have family (t : Nat) (ht : t ≤ z) :
      Block c d (q*10^n+t*10^n) (10^n) (10^k+t*0) W V W := by
    rw [Nat.mul_zero,Nat.add_zero,← Nat.add_mul]
    have ch := charge (q+t) (by omega) (by unfold z at ht;omega)
    let cost := 1+d+D.s (q+t)-(c+1)
    apply translate (c':=1) (d':= cost) _ _ (bound cost)
    · rw [show D.s (10^k)=1 from D.powSum k];unfold cost;omega
    intro v hv
    have : D.s v≤9*k := D.lowDigits k v hv
    omega
  have r := concat (R:=0) (by omega) family
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at r
  by_cases late : q*10^n ≤ i
  · exact (r late (by omega) (by omega) tag p).1
  by_cases early : j ≤ q*10^n
  · have := wait early small tag p;omega
  obtain ⟨v,l,u⟩ := p.cutAt (by omega : i ≤ q*10^n) (by omega)
  have lim := wait (Nat.le_refl _) small tag l
  exact (r (Nat.le_refl _) (by omega) (by omega) (l.tagged tag) u).1

theorem drain {B N : Nat}
    (initial : H ≤ B+W)
    (cap : ∀ ⦃i j x y⦄, j ≤ N → x ≤ H → Tagged c d i x → Track c d i x j y → y ≤ B+V)
    (fall : ∀ t v z, t < N → N ≤ t+V → v ≤ B+V → B+W < z →
      z+D.s t+d ≤ v+D.s v+c → z < v)
    (small : x ≤ H) (tag : Tagged c d i x) (p : Track c d i x N y) :
    y ≤ B+W := by
  suffices g : ∀ k z, k ≤ N → Track c d i x k z → B+W < z →
      z+k ≤ B+N from by
    by_cases e : B+W < y
    · have := g N y (Nat.le_refl _) p e
      omega
    omega
  intro k
  induction k with
  | zero =>
    intro z _ path hi
    have e := path.time
    have := path.same (by omega)
    omega
  | succ k ih =>
    intro z time path high
    have e := path.time
    by_cases eq : k+1 = i
    · have := path.same eq;omega
    obtain ⟨v,t,le,_⟩ := previous path rfl (by omega)
    have top := cap (by omega) small tag t
    by_cases endPart : N ≤ k+V
    · have less := fall k v z time endPart top high le
      have := ih v (by omega) t (by omega)
      omega
    have := cap time small tag path
    omega

end Classification.Decimal.Envelope

-- Classification.Decimal.Floors
namespace Classification.Decimal.Envelope
variable {d p n H V : Nat}

private theorem lastDigits {t m k : Nat} (time : t<10^m) (late : 10^m ≤ t+10^k) :
    9*m ≤ D.s t+9*k := by
  have e : D.s (10^m-1-t)+D.s t=9*m := D.complement m t time
  have : D.s (10^m-1-t)≤9*k := D.lowDigits k _ (by change _<10^k;omega)
  omega

theorem growth (p : Nat) (g : 3 ≤ p) : 27*p+130≤10^p := by
  induction p with
  | zero => omega
  | succ p ih =>
    by_cases h : 3 ≤ p
    · have := ih h
      rw [Nat.pow_succ];omega
    rw [show p=2 by omega];decide

end Classification.Decimal.Envelope

-- Classification.Decimal.PairCycle.Defs
namespace Classification.Decimal.Speed
open Ascend

variable {C B c b i x j y k h T E : Nat}

theorem nineSum (p : Nat) : D.s (9*10^p)=9 := by
  have g : D.s (9*10^p+0) = D.s 9+D.s 0 := D.prefixSum 9 p 0 (D.pow_pos p)
  simpa only [Nat.add_zero,D.s_zero,show D.s 9=9 from D.small 9 (by decide)] using g

theorem beforeNine (p : Nat) : D.s (9*10^p-1)=9*p+8 := by
  have s : 0<10^p := D.pow_pos _
  have f : D.s (8*10^p+(10^p-1)) = D.s 8+D.s (10^p-1) :=
    D.prefixSum 8 p _ (by change _<10^p;omega)
  have g : D.s (10^p-1-0)+D.s 0=9*p := D.complement p 0 s
  rw [Nat.sub_zero,D.s_zero,Nat.add_zero] at g
  rw [show 9*10^p-1=8*10^p+(10^p-1) by omega,f,g,show D.s 8=8 from D.small 8 (by decide)]
  omega

theorem shortDigits (hh : 64 ≤ h) (small : x≤81*h) : D.s x ≤ h := by
  let p := h/9-1
  have g : 300*p+600<10^p := Reverse.growth D p (by unfold p;omega)
  have bound : x<10^(p+1) := by rw [Nat.pow_succ];unfold p at *;omega
  have low : D.s x≤9*(p+1) := D.lowDigits (p+1) x bound
  unfold p at *;omega

end Classification.Decimal.Speed

namespace Classification.Decimal.Lag
open Envelope

variable {n i j x y : Nat}

theorem charge {q m : Nat} (lo : 10^m < q) (hi : q<10*10^m) : 2 ≤ D.s q := by
  have div : q/10^m<10 := (Nat.div_lt_iff_lt_mul (D.pow_pos m)).mpr hi
  have split : D.s q = D.s (q/10^m)+D.s (q%10^m) := D.splitDigit q m
  rw [D.small _ div] at split
  have low : 1 ≤ q/10^m := (Nat.le_div_iff_mul_le (show 0<10^m from D.pow_pos m)).mpr (by rw [Nat.one_mul];omega)
  by_cases high : 2 ≤ q/10^m
  · omega
  have eq := Nat.div_add_mod q (10^m)
  rw [show q/10^m=1 by omega,Nat.mul_one] at eq
  have := D.s_pos (q%10^m) (by omega);omega

end Classification.Decimal.Lag

namespace Classification.Decimal.PairCycle
open Ascend

def Mode (c p : Nat) := (c=0 ∧ p=6) ∨ (c=1 ∧ (p=3 ∨ p=6))

def Tag (c p i x : Nat) :=
  (x+c+8*(i+1))%9 = if i%2=0 then p else 9-p

def Deficit (c p j x : Nat) :=
  (j+c+8*(x+2))%9 = if j%2=0 then p else 9-p

def Ready (c p i x : Nat) :=
  i+1 ≤ x+c ∧ (c=0 → i%10≤2) ∧ (c=1 → p=6 → i≤2 ∨ 8 ≤ i)

def Limit (m : Nat) := if m≤13 then 10 else 21
def Cap (m : Nat) := if m=2 then 36 else if m=3 then 90 else if m≤13 then 180
  else if m≤111 then 1839 else 12*(9*m)

def Boundary (C m : Nat) :=
  2 ≤ m ∧ 10^m ∣ C ∧ 0 < C ∧ D.s (C-1)+1 = D.s C+9*m

variable {c p i x j y C m : Nat}

theorem Tag.shift (align : 100 ∣ C) (h : Tag c p (C+i) (C+x)) :
    Tag c p i x := by
  unfold Tag at *
  split at h <;> split <;> omega

theorem Tag.step (a : Mode c p) (h : Tag c p i x) (step : y+D.s i = x+D.s x+c) :
    Tag c p (i+1) y := by
  have := residue i
  have := residue x
  unfold Tag at *
  unfold Mode at a
  split at h <;> split <;> omega

theorem Tag.path (a : Mode c p) (h : Tag c p i x) (q : Path c i x j y) : Tag c p j y := by
  induction q with
  | refl => exact h
  | step e _ ih => exact ih (h.step a e)

end Classification.Decimal.PairCycle

-- Classification.Decimal.PairCycle.Short
namespace Classification.Decimal.PairCycle

structure Ceiling (c p m : Nat) (f : Nat → Nat) : Prop where
  bound : ∀ i, f i ≤ Cap m
  fall : ∀ i, 9*m ≤ f i+2+c+D.s i
  stay : ∀ i x, x ≤ f (i+1) → Deficit c p (i+1) x → x+D.s x ≤ f i+c+D.s i

namespace Short

def round (c p d i v : Nat) :=
  v-(v+1+8*(i+d+c)+(if i%2=0 then 9-p else p))%9

def next (c p H d i v : Nat) :=
  let z := round c p d i v
  max (H-2) (z+dig z)-(c+d+dig i)

def scan (c p H V d : Nat) : Nat → Nat → Bool
  | 0,v => decide (v ≤ V)
  | i+1,v => decide (v ≤ V) && scan c p H V d i (next c p H d i v)

def test (H V : Nat) := (List.range 9).all fun d =>
  scan 0 6 H V d 100 V && scan 1 3 H V d 100 V && scan 1 6 H V d 100 V

set_option maxHeartbeats 3000000 in
theorem checks : test 18 36 = true ∧ test 27 90 = true ∧ test 117 180 = true := by
  decide +kernel

variable {c p H V d i j v x n : Nat}

theorem sound (ok : scan c p H V d n v = true) :
    ∃ f : Nat → Nat, f n = v ∧ (∀ i ≤ n, f i ≤ V) ∧
      ∀ i < n, f i = next c p H d i (f (i+1)) := by
  induction n generalizing v with
  | zero =>
    rw [scan,decide_eq_true_eq] at ok
    exact ⟨fun _ => v,rfl,fun _ _ => ok,by intro;omega⟩
  | succ n ih =>
    rw [scan,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨f,last,bd,step⟩ := ih ok.2
    let g := fun i => if i ≤ n then f i else v
    refine ⟨g,by unfold g;rw [if_neg (by omega)],?_,?_⟩
    · intro i _
      unfold g;split
      next a => exact bd _ a
      exact ok.1
    intro i hi
    rw [show g i = f i by unfold g;rw [if_pos (by omega)]]
    by_cases eq : i = n
    · subst i;rw [last,show g (n+1) = v by unfold g;rw [if_neg (by omega)]]
    rw [show g (i+1) = f (i+1) by unfold g;rw [if_pos (by omega)]]
    exact step _ (by omega)

theorem rounded (small : v<1000) (le : x ≤ v)
    (tag : Deficit c p (j+1) x) :
    let z := round c p (j/100%9) (j%100) v
    x+D.s x ≤ z+dig z := by
  intro z
  have g : x ≤ z ∧ x%9 = z%9 := by
    unfold z round
    unfold Deficit at tag
    split at tag <;> split <;> omega
  have low : z ≤ v := Nat.sub_le _ _
  rw [← digEq _ (by omega)]
  exact Envelope.sameBlock g.1 g.2 (by omega)

theorem ceiling {m : Nat} (mode : Mode c p) (ok : test H (Cap m) = true)
    (hi : Cap m<1000) (le : 9*m ≤ H) : ∃ f, Ceiling c p m f := by
  have words (d : Nat) : ∃ f : Nat → Nat, f 100 = Cap m ∧ (∀ i≤100, f i ≤ Cap m) ∧
      ∀ i<100, f i = next c p H (d%9) i (f (i+1)) := by
    apply sound
    have check := List.all_eq_true.mp ok (d%9) (List.mem_range.mpr (by omega))
    rw [Bool.and_eq_true,Bool.and_eq_true] at check
    rcases mode with ⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩
    · exact check.1.1
    · exact check.1.2
    exact check.2
  let f := fun d => Classical.choose (words d)
  have spec (d : Nat) : f d 100 = Cap m ∧ (∀ i≤100, f d i ≤ Cap m) ∧
      ∀ i<100, f d i = next c p H (d%9) i (f d (i+1)) := Classical.choose_spec (words d)
  let b := fun j => f (j/100) (j%100)
  have bd (j : Nat) : b j ≤ Cap m := (spec _).2.1 _ (by omega)
  have digit (j : Nat) : j/100%9+dig (j%100) ≤ D.s j := by
    have a : D.s j = D.s (j/100)+D.s (j%100) := D.splitDigit j 2
    rw [a,← digEq _ (by omega),residue (j/100)]
    exact Nat.add_le_add_right (Nat.mod_le _ _) _
  refine ⟨b,bd,?_,?_⟩
  · intro j
    have eq : b j=_ := (spec (j/100)).2.2 (j%100) (by omega)
    have := digit j
    dsimp only [next] at eq;omega
  intro j x hx phase
  have same : b (j+1) ≤ f (j/100) (j%100+1) := by
    by_cases last : j%100+1=100
    · rw [last,(spec _).1];exact bd _
    unfold b
    rw [show (j+1)/100 = j/100 by omega,show (j+1)%100 = j%100+1 by omega]
  have eq : b j=_ := (spec (j/100)).2.2 (j%100) (by omega)
  have g := rounded (Nat.lt_of_le_of_lt ((spec (j/100)).2.1 (j%100+1) (by omega)) hi)
    (Nat.le_trans hx same) phase
  have := digit j
  dsimp only [next] at eq;dsimp only at g;omega

theorem small {m : Nat} (mode : Mode c p) (hm : 2 ≤ m) (small : m≤13) :
    Cap m<10^m ∧ ∃ f, Ceiling c p m f := by
  obtain ⟨a,b,g⟩ := checks
  by_cases two : m=2
  · subst m;exact ⟨by decide,ceiling mode a (by decide) (by decide)⟩
  by_cases three : m=3
  · subst m;exact ⟨by decide,ceiling mode b (by decide) (by decide)⟩
  have lim : 10000≤10^m := D.pow_mono (by omega : 4 ≤ m)
  have eq : Cap m=180 := by rw [Cap,if_neg two,if_neg three,if_pos small]
  exact ⟨by omega,ceiling (H:=117) mode (by rw [eq];exact g) (by omega) (by omega)⟩

end Short
end Classification.Decimal.PairCycle

-- Classification.Decimal.PairCycle.After
namespace Classification.Decimal.PairCycle
open Ascend

variable {C c m x n t H v : Nat}

private def upper (v : Nat) := if v<10 then 2*v else Ascend.cap v

private theorem upperBound {r : Nat} (le : r ≤ v) (small : v<2000) :
    r+D.s r ≤ upper v := by
  unfold upper
  split
  · rw [D.small r (by change _<10;omega)]
    omega
  exact capBound le small

private def clear (H : Nat) : Nat → Nat → Nat → Bool
  | 0,_,_ => false
  | n+1,t,v =>
    let r := upper v+1+dig t
    decide (v<2000) && (decide (r < H) ||
      (decide (r-H ≤ v) && clear H n (t+1) (r-H)))

private theorem smallChecks :
    clear 18 5 0 36 = true ∧ clear 27 10 0 90 = true ∧
    clear 36 10 0 180 = true ∧ clear 126 19 0 1839 = true := by
  decide +kernel

private theorem next (bd : PairCycle.Boundary C m) (time : t<21)
    (neg : x < C) (room : C-1-x+12≤10^m) (c : Nat) :
    ∃ y, y+D.s (C+t) = x+D.s x+c ∧
      (y < C → C-1-y+9*m+c = C-1-x+D.s (C-1-x)+1+D.s t) := by
  obtain ⟨order,div,pos,drop⟩ := bd
  have below := leftDigits div pos (by omega : C-1-x<10^m)
  rw [show C-1-(C-1-x) = x by omega] at below
  have high : 100≤10^m := D.pow_mono order
  have above := Speed.prefixDigits div (by omega : t<10^m)
  have dx : D.s (C-1-x)≤9*m := D.lowDigits m _ (by change _<10^m;omega)
  have dt : D.s t≤10 := by rw [digit (by omega),sum];omega
  have := Nat.le_of_dvd pos div
  have enough : D.s (C+t) ≤ x+D.s x+c := by omega
  refine ⟨x+D.s x+c-D.s (C+t),by omega,?_⟩
  intro h
  omega

private def ReturnBy (C c x t n : Nat) :=
  ∃ j y, j ≤ t+n ∧ C ≤ y ∧ Path c (C+t) x (C+j) y

private theorem checkedReturn (bd : PairCycle.Boundary C m) (time : t+n≤21)
    (weight : H≤9*m) (size : v+12≤10^m) (low : C ≤ x+1+v)
    (test : clear H n t v = true) : ReturnBy C c x t n := by
  induction n generalizing x t v with
  | zero => rw [clear] at test;contradiction
  | succ n ih =>
    by_cases hit : C ≤ x
    · exact ⟨t,x,by omega,hit,.refl _ _⟩
    simp only [clear,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at test
    obtain ⟨y,step,nextDef⟩ := next bd (by omega : t<21) (by omega : x < C) (by omega) c
    by_cases enough : C ≤ y
    · exact ⟨t+1,y,by omega,enough,.step step (.refl _ _)⟩
    have eq := nextDef (by omega)
    have := upperBound (by omega : C-1-x ≤ v) test.1
    have := digEq t (by omega)
    obtain ⟨smaller,more⟩ := test.2.resolve_left (by omega)
    obtain ⟨j,z,lim,top,p⟩ := ih (x:= y) (by omega) (by omega) (by omega) more
    exact ⟨j,z,by omega,top,.step step p⟩

private theorem largeReturn (bd : PairCycle.Boundary C m) (big : 112 ≤ m)
    (time : t+n≤21) (low : C ≤ x+n*(6*m)) : ReturnBy C c x t n := by
  induction n generalizing x t with
  | zero =>
    rw [Nat.zero_mul] at low
    by_cases high : C ≤ x
    · exact ⟨t,x,by omega,high,.refl _ _⟩
    omega
  | succ n ih =>
    by_cases high : C ≤ x
    · exact ⟨t,x,by omega,high,.refl _ _⟩
    have room : 300*m+600<10^m := Reverse.growth D _ (by omega)
    have bound := Nat.mul_le_mul_right (6*m) (by omega : n+1≤21)
    rw [Nat.succ_mul] at low bound
    obtain ⟨y,step,nextDef⟩ := next bd (by omega : t<21) (by omega : x < C) (by omega) c
    by_cases done : C ≤ y
    · exact ⟨t+1,y,by omega,done,.step step (.refl _ _)⟩
    have := nextDef (by omega)
    have := Speed.shortDigits (by omega : 64≤2*m) (by omega : C-1-x≤81*(2*m))
    have : D.s t≤10 := by rw [digit (by omega),sum];omega
    obtain ⟨j,z,lim,top,p⟩ := ih (x:= y) (t:= t+1) (by omega) (by omega)
    exact ⟨j,z,by omega,top,.step step p⟩

theorem after {C c m x : Nat} (bd : PairCycle.Boundary C m) (cap : Cap m<10^m)
    (low : C ≤ x+1+Cap m) (neg : x < C) :
    ∃ t y, t ≤ Limit m ∧ C ≤ y ∧ Path c C x (C+t) y := by
  have order := bd.1
  have enough : C-1-x ≤ Cap m ∧ C-1-x<10^m := by omega
  obtain ⟨two,three,four,more⟩ := smallChecks
  suffices endAt : ∃ n ≤ Limit m, ReturnBy C c x 0 n by
    obtain ⟨n,le,t,y,lim,high,p⟩ := endAt
    rw [Nat.add_zero] at p
    exact ⟨t,y,by omega,high,p⟩
  unfold Cap at enough
  unfold Limit
  by_cases m2 : m=2
  · subst m
    rw [if_pos rfl] at enough
    exact ⟨5,by decide,checkedReturn bd (by decide) (by decide) (by decide) (by omega) two⟩
  rw [if_neg m2] at enough
  by_cases m3 : m=3
  · subst m
    rw [if_pos rfl] at enough
    exact ⟨10,by decide,checkedReturn bd (by decide) (by decide) (by decide) (by omega) three⟩
  rw [if_neg m3] at enough
  by_cases m13 : m≤13
  · rw [if_pos m13] at enough ⊢
    have : 10000≤10^m := D.pow_mono (by omega : 4 ≤ m)
    exact ⟨10,by decide,checkedReturn bd (by decide) (by omega) (by omega) (by omega) four⟩
  rw [if_neg m13] at enough ⊢
  by_cases m111 : m≤111
  · rw [if_pos m111] at enough
    have : 10000≤10^m := D.pow_mono (by omega : 4 ≤ m)
    exact ⟨19,by decide,checkedReturn bd (by decide) (by omega) (by omega) (by omega) more⟩
  rw [if_neg m111] at enough
  exact ⟨21,by decide,largeReturn bd (by omega) (by decide) (by omega)⟩

end Classification.Decimal.PairCycle

-- Classification.Decimal.PairCycle.Large
namespace Classification.Decimal.PairCycle

open Ascend (cap capBound)

private def test (H V L : Nat) : Nat → Nat → Bool
  | 0,y => decide (y ≤ V)
  | i+1,y => decide (y ≤ V) && test H V L i (max H (cap y+L-dig i))

variable {H V L N y : Nat}

private theorem revSound (small : V<2000) (floor : H ≤ y) (len : N≤10000)
    (check : test H V L N y = true) :
    ∃ f : Nat → Nat, f N = y ∧ (∀ i ≤ N, H ≤ f i ∧ f i ≤ V) ∧
      ∀ i < N, ∀ x ≤ f (i+1), x+D.s x+L ≤ f i+D.s i := by
  induction N generalizing y with
  | zero =>
    rw [test] at check
    exact ⟨fun _ => y,rfl,fun _ _ => ⟨floor,of_decide_eq_true check⟩,by intro;omega⟩
  | succ j ih =>
    rw [test,Bool.and_eq_true,decide_eq_true_eq] at check
    obtain ⟨f,e,h,g⟩ := ih (Nat.le_max_left _ _) (by omega) check.2
    let F := fun i => if i ≤ j then f i else y
    refine ⟨F,by unfold F;rw [if_neg (by omega)],?_,?_⟩
    · intro i _
      unfold F;split
      next l => exact h i l
      exact ⟨floor,check.1⟩
    intro i hi x hx
    rw [show F i = f i by unfold F;rw [if_pos (by omega)]]
    by_cases eq : i = j
    · subst i
      rw [show F (j+1) = y by unfold F;rw [if_neg (by omega)]] at hx
      have := capBound hx (by omega)
      rw [digEq j (by omega)]
      omega
    rw [show F (i+1) = f (i+1) by unfold F;rw [if_pos (by omega)]] at hx
    exact g i (by omega) x hx

private theorem cyclic (small : V<2000) (floor : H ≤ V)
    (check : test H V L 10000 V = true) : D.Rev (L:Int) H V false := by
  obtain ⟨f,e,h,g⟩ := revSound small floor (Nat.le_refl _) check
  intro c hc
  refine ⟨fun i => f (i%10000),?_⟩
  intro i
  have li : i%10000<10000 := by omega
  refine ⟨(h _ (Nat.le_of_lt li)).1,(h _ (Nat.le_of_lt li)).2,?_⟩
  intro x hx _
  have upper : x ≤ f (i%10000+1) := by
    by_cases last : i%10000+1=10000
    · rw [last,e];exact Nat.le_trans hx (h ((i+1)%10000) (by omega)).2
    rw [show i%10000+1=(i+1)%10000 by omega];exact hx
  have t := g _ li x upper
  have digitEq : D.s i = D.s (i/10000)+D.s (i%10000) := D.splitDigit i 4
  change ((x+D.s x:Nat):Int)+c≤(f (i%10000):Int)+D.s i
  omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem zeroWord : D.Rev 0 1000 1839 false :=
  cyclic (L:=0) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem oneWord : D.Rev 1 108 1177 false :=
  cyclic (L:=1) (by decide) (by decide) (by decide +kernel)

private theorem raised : D.Rev 1 1000 (10^12) false := by
  apply D.boost (C:=1) (u:=4) (j:=9) (v:=12)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact D.revMono zeroWord (by decide) (by decide) (by decide)

private theorem unbounded (m : Nat) (hm : 112 ≤ m) :
    D.Rev 0 (9*m) (12*(9*m)) false := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    obtain ⟨q,lo,hi⟩ := D.ilog (9*m) (by omega)
    change 10^q≤9*m at lo
    change 9*m<10^(q+1) at hi
    let p := q+1
    have top : 10^p≤10*(9*m) := by unfold p;rw [Nat.pow_succ];omega
    have extra : D.Rev 1 (9*p) (2*(9*m)) false := by
      by_cases short : p≤12
      · exact D.revMono oneWord (by omega) (by omega) (by omega)
      by_cases mid : p≤111
      · have : 10^12≤10^q := D.pow_mono (by unfold p at short;omega : 12 ≤ q)
        exact D.revMono raised (by omega) (by omega) (by omega)
      have growth : 300*q+600<10^q := Reverse.growth D _ (by unfold p at mid;omega)
      have prev := ih p (by unfold p;omega) (by omega)
      let t := q/4
      have ht : 4 ≤ t ∧ 4*t ≤ q ∧ q<4*(t+1) ∧ 5 ≤ t-1 := by
        unfold p at mid;unfold t;omega
      have size : 12*(9*p)≤10^t := by
        have g : 300*(t-1)+600<10^(t-1) := Reverse.growth D _ ht.2.2.2
        have eq : 10^t=10*10^(t-1) := by rw [← Nat.pow_succ',show (t-1).succ = t by omega]
        unfold p;omega
      have base : D.Rev 0 (9*p) (10^t) false :=
        D.revMono prev (by omega) (Nat.le_refl _) size
      have rise : D.Rev 1 (9*p) (10^(4*t)) false :=
        D.boostFour (u:= t) (c:=1) ht.1 (by decide) base
      have : 10^(4*t)≤10^q := D.pow_mono ht.2.1
      exact D.revMono rise (by omega) (Nat.le_refl _) (by omega)
    have start : 9*m≤10^p+9*p := by unfold p;omega
    have pivot : D.Rev 0 (9*m) (10^p+2*(9*m)) false :=
      D.powPivot (C:=0) (L:=9*p) p start (by change ((9*p:Nat):Int)+0≤(9*p:Nat);omega) extra
    exact D.revMono pivot (by omega) (Nat.le_refl _) (by omega)

theorem large {m : Nat} (hm : 14 ≤ m) : D.Rev 0 (9*m) (Cap m) false ∧ Cap m<10^m := by
  have size : 300*m+600<10^m := Reverse.growth D m (by omega)
  rw [Cap,if_neg (by omega : m≠2),if_neg (by omega : m≠3),if_neg (by omega : ¬m≤13)]
  split
  · exact ⟨D.revMono zeroWord (by omega) (by omega) (Nat.le_refl _),by omega⟩
  exact ⟨unbounded m (by omega),by omega⟩

end Classification.Decimal.PairCycle

-- Classification.Decimal.PairCycle.Before
namespace Classification.Decimal.PairCycle
open Ascend (Path Return leftDigits)

variable {m c p i j x y v C : Nat} {f : Nat → Nat}

theorem Boundary.aligned (g : Boundary C m) : 100 ∣ C :=
  Nat.dvd_trans (Nat.pow_dvd_pow 10 g.1) g.2.1

theorem Deficit.ofTag (bd : Boundary C m) (time : i+j = C) (low : x < C)
    (tag : Tag c p i x) : Deficit c p j (C-1-x) := by
  have := bd.aligned
  unfold Tag at tag
  unfold Deficit
  split at tag <;> split <;> omega

theorem control (mode : Mode c p) (hm : 2 ≤ m) : Cap m<10^m ∧ ∃ f, Ceiling c p m f := by
  by_cases sm : m≤13
  · exact Short.small mode hm sm
  obtain ⟨rev,room⟩ := large (by omega : 14 ≤ m)
  obtain ⟨f,g⟩ := rev 0 (by decide)
  refine ⟨room,f,fun i => (g i).2.1,fun i => ?_,?_⟩
  · have := (g i).1;omega
  intro i x hx _
  have h := (g i).2.2 x hx (by intro a;cases a)
  unfold ZeroCycle.Short.Radix.F at h;omega

theorem before (mode : Mode c p) (bd : Boundary C m) (small : Cap m<10^m)
    (rev : Ceiling c p m f) (time : i+j = C) (room : j≤10^m)
    (tag : Tag c p i x) (low : x < C) (bound : C-1-x ≤ f j) :
    Return C c (Limit m) i x := by
  induction j generalizing i x with
  | zero =>
    rw [Nat.add_zero] at time
    subst i
    have := rev.bound 0
    obtain ⟨t,y,b,h,g⟩ := after (c:= c) bd small (by omega : C ≤ x+1+Cap m) low
    exact ⟨C+t,y,g.strict (by omega),by omega,h,g⟩
  | succ j ih =>
    have cap := rev.bound (j+1)
    have cur := rev.bound j
    have prev := rev.stay j _ bound (Deficit.ofTag bd time low tag)
    obtain ⟨_,div,pos,eq⟩ := bd
    have large := Nat.le_of_dvd pos div
    have d := leftDigits div pos (by omega : C-1-x<10^m)
    rw [show C-1-(C-1-x) = x by omega] at d
    have cost := leftDigits div pos (by omega : j<10^m)
    rw [show C-1-j = i by omega] at cost
    let z := x+D.s x+c-D.s i
    have step : z+D.s i = x+D.s x+c := by unfold z;omega
    by_cases done : C ≤ z
    · exact ⟨i+1,z,by omega,by omega,done,.step step (.refl _ _)⟩
    obtain ⟨t,y,g,l,b,pth⟩ := ih (i:= i+1) (by omega) (by omega)
      (tag.step mode step) (by omega) (by omega)
    exact ⟨t,y,by omega,l,b,.step step pth⟩

theorem returnAt (mode : Mode c p) (bd : Boundary C m) (tag : Tag c p i x)
    (time : i+1+j = C) (room : j<10^m) (high : C ≤ x) (digit : D.s C ≤ D.s x) :
    Return C c (Limit m) i x := by
  obtain ⟨small,f,rev⟩ := control mode bd.1
  have pos := bd.2.2.1
  have div := bd.2.1
  have eq := bd.2.2.2
  have size := Nat.le_of_dvd pos div
  have := rev.bound j
  have fall := rev.fall j
  have cost := leftDigits div pos room
  rw [show C-1-j = i by omega] at cost
  let z := x+D.s x+c-D.s i
  have step : z+D.s i = x+D.s x+c := by unfold z;omega
  by_cases done : C ≤ z
  · exact ⟨i+1,z,by omega,by omega,done,.step step (.refl _ _)⟩
  obtain ⟨t,y,g,l,b,pth⟩ := before mode bd small rev time (Nat.le_of_lt room)
    (tag.step mode step) (by omega) (by omega)
  exact ⟨t,y,by omega,l,b,.step step pth⟩

end Classification.Decimal.PairCycle

-- Classification.Decimal.PairCycle.Local
namespace Classification.Decimal.PairCycle
open Ascend

private def localTrial (c m : Nat) : Nat → Nat → Nat → Bool
  | 0,_,x => decide (100 ≤ x)
  | n+1,i,x =>
    if 100 ≤ x then true
    else decide (i<100) &&
      (if sum i ≤ x+sum x+c then localTrial c m n (i+1) (x+sum x+c-sum i)
       else
         let r := sum i-(x+sum x+c)-1
         let cost := r+sum r+sum (i+1)+2
         decide (2 ≤ m) && decide (i+2≤100) && decide (r<100) &&
         decide (cost≤9*m+c) &&
         (if m=14 then decide (100+cost≤9*m+c)
          else localTrial c m n (i+2) (9*m+c-cost)))

private def first (c p i : Nat) :=
  (i+1+9+(if i%2=0 then p else 9-p)-c)%9

private instance {c p i x : Nat} : Decidable (PairCycle.Ready c p i x) := by
  unfold PairCycle.Ready
  infer_instance

private def rows (c p m : Nat) :=
  (List.range (if m=0 then 100 else Limit m+1)).all fun i =>
    (List.range 12).all fun k =>
      let x := first c p i+9*k
      (m==0 && !decide (PairCycle.Ready c p i x)) || localTrial c m 100 i x

private def tests (c p : Nat) :=
  rows c p 0 && (List.range' 2 13).all (fun m => rows c p m)

section

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 4096 in
private theorem test06 : tests 0 6 = true := by decide +kernel
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 4096 in
private theorem test13 : tests 1 3 = true := by decide +kernel
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 4096 in
private theorem test16 : tests 1 6 = true := by decide +kernel

end

variable {c p C i x m n : Nat}

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 4096 in
private theorem tested (mode : Mode c p) (ord : m=0 ∨ (2 ≤ m ∧ m≤14))
    (tag : Tag c p i x) (time : i<(if m=0 then 100 else Limit m+1))
    (small : x<100) (ok : m=0 → PairCycle.Ready c p i x) :
    localTrial c m 100 i x = true := by
  have suite : tests c p = true := by
    rcases mode with ⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩
    · exact test06
    · exact test13
    exact test16
  rw [tests,Bool.and_eq_true,List.all_eq_true] at suite
  have h : rows c p m = true := by
    rcases ord with rfl|bounds
    · exact suite.1
    exact suite.2 m (List.mem_range'_1.mpr (by omega))
  have shift : first c p i+9*(x/9) = x := by
    unfold first
    unfold Tag at tag
    unfold Mode at mode
    split at tag <;> split <;> omega
  simp only [rows,List.all_eq_true,List.mem_range] at h
  have g := h i time (x/9) (by omega)
  rw [shift,Bool.or_eq_true] at g
  apply g.resolve_left
  intro bad
  rw [Bool.and_eq_true,beq_iff_eq] at bad
  have e := bad.2
  rw [decide_eq_true (ok bad.1)] at e
  contradiction

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 4096 in
private theorem sound (align : 100 ∣ C)
    (bd : 2 ≤ m → ∃ M, PairCycle.Boundary C M ∧ (M = m ∨ m=14 ∧ 14 ≤ M))
    (time : i≤100) (g : localTrial c m n i x = true) : Reaches100 c C i x := by
  induction n generalizing i x with
  | zero =>
    rw [localTrial,decide_eq_true_eq] at g
    exact finish time g
  | succ n ih =>
    by_cases top : 100 ≤ x
    · exact finish time top
    rw [localTrial,if_neg top,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨ht,check⟩ := g
    have hx : x<100 := by omega
    have clock := Speed.prefixDigits (n:=2) align ht
    have value := Speed.prefixDigits (n:=2) align hx
    rw [digit ht] at clock
    rw [digit hx] at value
    split at check
    next pos =>
      obtain ⟨j,y,h,b,path⟩ := ih (by omega) check
      exact ⟨j,y,h,b,.step (by omega) path⟩
    next neg =>
      let r := sum i-(x+sum x+c)-1
      let cost := r+sum r+sum (i+1)+2
      change (decide (2 ≤ m) && decide (i+2≤100) && decide (r<100) &&
        decide (cost≤9*m+c) && (if m=14 then decide (100+cost≤9*m+c)
          else localTrial c m n (i+2) (9*m+c-cost))) = true at check
      simp only [Bool.and_eq_true,decide_eq_true_eq] at check
      obtain ⟨⟨⟨⟨hm,t⟩,hr⟩,pay⟩,later⟩ := check
      obtain ⟨M,⟨_,_,pos,drop⟩,matchM⟩ := bd hm
      have a := Ascend.boundary align pos drop
      have room := a.room (by omega)
      have below := a.below (by omega) r hr
      rw [digit hr] at below
      have clk := a.above (i+1) (by omega)
      rw [digit (by omega : i+1<100)] at clk
      have tail : Reaches100 c C (i+2) (9*M+c-cost) := by
        split at later
        next last =>
          rw [decide_eq_true_eq] at later
          exact finish t (by omega)
        next small =>
          rw [show M = m by omega]
          exact ih t later
      obtain ⟨j,y,h,b,path⟩ := tail
      refine ⟨j,y,h,b,.step (y:= C-1-r) ?_ (.step ?_ path)⟩
      · unfold r;omega
      rw [Nat.add_assoc C i 1]
      unfold cost at *;omega

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 4096 in
theorem start100 {C c p i x : Nat} (mode : Mode c p) (align : 100 ∣ C)
    (tag : Tag c p i x) (lim : i<100) (good : PairCycle.Ready c p i x) :
    Reaches100 c C i x := by
  by_cases top : 100 ≤ x
  · exact finish (by omega) top
  exact sound align (by intro;omega) (by omega)
    (tested mode (m:=0) (.inl rfl) tag lim (by omega) (fun _ => good))

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 4096 in
theorem return100 {C c p i x m : Nat} (mode : Mode c p) (bd : PairCycle.Boundary C m)
    (tag : Tag c p i x) (lim : i ≤ Limit m) : Reaches100 c C i x := by
  have hm := bd.1
  have align : 100 ∣ C := Nat.dvd_trans (Nat.pow_dvd_pow 10 hm) bd.2.1
  have hi : i≤100 := by unfold Limit at lim;split at lim <;> omega
  by_cases top : 100 ≤ x
  · exact finish hi top
  have time : i<(if min m 14=0 then 100 else Limit (min m 14)+1) := by
    rw [if_neg (by omega : min m 14≠0)]
    unfold Limit at *
    split at lim <;> split <;> omega
  have g := tested mode (m:= min m 14) (by omega) tag time (by omega) (by intro;omega)
  exact sound align (fun _ => ⟨m,bd,by omega⟩) hi g

end Classification.Decimal.PairCycle

-- Classification.Decimal.PairCycle.Exit
namespace Classification.Decimal.PairCycle
open Ascend (Path Reaches100 chooseBoundary)

variable {m c p i j x y C E : Nat}

def Reached (C i x : Nat) := 100 ∣ C ∧ C ≤ x ∧
  (i ≤ C ∨ ∃ m, Boundary C m ∧ i ≤ C+Limit m)

theorem wait (mode : Mode c p) (tag : Tag c p i x) (align : 100 ∣ C) (early : i < C)
    (top : C ≤ x) : ∃ B j y, B ≤ x ∧ i < j ∧ Path c i x j y ∧ Reached B j y := by
  obtain ⟨m,hm,B,t,div,drop,eq,lt,high,dig⟩ := chooseBoundary align early top
  have bd : Boundary B m := ⟨hm,div,by omega,drop⟩
  obtain ⟨j,y,prog,lim,up,path⟩ := returnAt mode bd tag eq lt high dig
  exact ⟨B,j,y,high,prog,path,bd.aligned,up,.inr ⟨m,bd,lim⟩⟩

theorem nextBlock (mode : Mode c p) (tag : Tag c p i x)
    (reached : Reached C i x) (now : C ≤ i) :
    ∃ j y, j ≤ C+100 ∧ C+100 ≤ y ∧ Path c i x j y := by
  obtain ⟨align,high,delay⟩ := reached
  have ti := Nat.add_sub_of_le now
  have vx := Nat.add_sub_of_le high
  have localTag := Tag.shift (c:= c) (p:= p) (i:= i-C) (x:= x-C) align (by rw [ti,vx];exact tag)
  have hit : Reaches100 c C (i-C) (x-C) := by
    rcases delay with a|⟨m,bd,late⟩
    · apply start100 mode align localTag (by omega)
      have e : i-C=0 := by omega
      rw [e] at localTag ⊢
      unfold Tag at localTag
      rw [if_pos (by decide)] at localTag
      unfold Mode at mode
      unfold Ready;omega
    exact return100 mode bd localTag (by omega)
  unfold Reaches100 at hit
  rwa [ti,vx] at hit

theorem reach {i x C : Nat} (mode : Mode c p) (tag : Tag c p i x) (align : 100 ∣ E)
    (time : i ≤ E) (r : Reached C i x) : ∃ j y, j ≤ E ∧ E ≤ y ∧ Path c i x j y := by
  by_cases done : E ≤ x
  · exact ⟨i,x,time,done,.refl _ _⟩
  have bound {B : Nat} (b : 100 ∣ B) (low : B ≤ x) : B+100 ≤ E := by omega
  have prog : ∃ B j y, i < j ∧ j ≤ E ∧ Path c i x j y ∧ Reached B j y := by
    by_cases early : i < C
    · obtain ⟨B,j,y,lo,lt,q,g⟩ := wait mode tag r.1 early r.2.1
      have := bound g.1 lo
      refine ⟨B,j,y,lt,?_,q,g⟩
      rcases g.2.2 with t|⟨m,_,t⟩
      · omega
      unfold Limit at t;split at t <;> omega
    have le := bound r.1 r.2.1
    by_cases front : C+100 ≤ x
    · have g : i < C+100 := by
        rcases r.2.2 with t|⟨m,_,t⟩
        · omega
        unfold Limit at t;split at t <;> omega
      obtain ⟨B,j,y,lo,lt,q,h⟩ := wait mode tag
        (Nat.dvd_add r.1 (Nat.dvd_refl _)) g front
      have := bound h.1 lo
      refine ⟨B,j,y,lt,?_,q,h⟩
      rcases h.2.2 with t|⟨m,_,t⟩
      · omega
      unfold Limit at t;split at t <;> omega
    obtain ⟨j,y,t,top,q⟩ := nextBlock mode tag r (by omega)
    exact ⟨C+100,j,y,q.strict (by omega),by omega,q,Nat.dvd_add r.1 (Nat.dvd_refl _),top,.inl t⟩
  obtain ⟨B,j,y,lt,hi,path,next⟩ := prog
  obtain ⟨k,z,lim,up,last⟩ := reach (i:= j) (x:= y) (C:= B) mode (tag.path mode path) align hi next
  exact ⟨k,z,lim,up,path.trans last⟩
termination_by E-i
decreasing_by omega

theorem existsBoundary (align : 100 ∣ C) (pos : 0 < C) : ∃ m, Boundary C m := by
  obtain ⟨m,hm,B,t,div,drop,eq,_,high,_⟩ :=
    chooseBoundary (x:= C) align (by omega : C-1 < C) (Nat.le_refl _)
  rw [show B = C by omega] at div drop
  exact ⟨m,hm,div,pos,drop⟩

theorem exit (mode : Mode c p) (tag : Tag c p i x) (align : 100 ∣ E)
    (time : i ≤ E) (good : Ready c p i x) :
    ∃ j y, j ≤ E ∧ E ≤ y ∧ Path c i x j y := by
  have ge : i ≤ x := by have := good.1;unfold Mode at mode;omega
  by_cases done : E ≤ x
  · exact ⟨i,x,time,done,.refl _ _⟩
  let C := 100*(i/100)
  have div : 100 ∣ C := Nat.dvd_mul_right _ _
  have t : C ≤ i ∧ i < C+100 := by unfold C;omega
  have top : C+100 ≤ E := by omega
  have ti := Nat.add_sub_of_le t.1
  have vx := Nat.add_sub_of_le (Nat.le_trans t.1 ge)
  have ph := Tag.shift (c:= c) (p:= p) (i:= i-C) (x:= x-C) div (by rw [ti,vx];exact tag)
  have block : Reaches100 c C (i-C) (x-C) := by
    by_cases late : 0 < C ∧ i-C≤10
    · obtain ⟨m,bd⟩ := existsBoundary div late.1
      exact return100 mode bd ph (by unfold Limit;split <;> omega)
    apply start100 mode div ph (by omega)
    unfold Ready at *;omega
  unfold Reaches100 at block
  rw [ti,vx] at block
  obtain ⟨j,y,lim,high,q⟩ := block
  have next : Reached (C+100) j y := ⟨Nat.dvd_add div (Nat.dvd_refl _),high,.inl lim⟩
  obtain ⟨k,z,stop,up,r⟩ := reach mode (tag.path mode q) align (by omega) next
  exact ⟨k,z,stop,up,q.trans r⟩

end Classification.Decimal.PairCycle

-- Classification.Decimal.PairCycle.Track
namespace Classification.Decimal.PairCycle
open Envelope

def Stamp (p c d i x : Nat) :=
  (p=3 ∨ p=6) ∧ phase c d i x=(if i%2=0 then 9-p else p)

def Weak (p d : Nat) := p=3 ∨ (p=6 ∧ 1 ≤ d)

def Bound (p c d N H V W : Nat) :=
  ∀ {i j x y}, j ≤ N → x ≤ H → Stamp p c d i x → Track c d i x j y →
    y ≤ V ∧ (j = N → y ≤ W)

def Block (p c d J L B H V W : Nat) :=
  ∀ ⦃i j x y⦄, J ≤ i → j ≤ J+L → x ≤ B+H → Stamp p c d i x → Track c d i x j y →
    y ≤ B+V ∧ (j = J+L → y ≤ B+W)

variable {p c d i j x y : Nat}

theorem Stamp.step (g : Stamp p c d i x)
    (eq : phase c d (i+1) y=2*phase c d i x%9) : Stamp p c d (i+1) y := by
  obtain ⟨s,a⟩ := g
  refine ⟨s,?_⟩
  rw [eq,a]
  split <;> split <;> omega

theorem Stamp.last (g : Stamp p c d i x) (t : Track c d i x j y) : Stamp p c d j y := by
  induction t with
  | start => exact g
  | step _ _ eq ih => exact ih.step eq

theorem Stamp.tag (g : Stamp p c 0 i x) : Tag c p i x := by
  obtain ⟨a,b⟩ := g
  unfold Tag
  unfold phase at b
  split at b <;> split <;> omega

theorem ofTag (a : p=3 ∨ p=6) (g : Tag c p i x) : Stamp p c 0 i x := by
  unfold Tag at g
  refine ⟨a,?_⟩
  unfold phase
  split at g <;> split <;> omega

end Classification.Decimal.PairCycle

-- Classification.Decimal.PairCycle.Blocks
namespace Classification.Decimal.PairCycle
open Envelope (Track excessPhase originPhase removeClock)

variable {p c d i j x y c' d' B H V W n Q J L R : Nat}

theorem Stamp.removeClock (tag : Stamp p c d (Q*10^n+i) x) (hn : 1 ≤ n) :
    Stamp p c (d+D.s Q) i x := by
  have even : 2 ∣ Q*10^n :=
    Nat.dvd_mul_left_of_dvd (Nat.dvd_trans (by decide : 2 ∣ 10^1)
      (Nat.pow_dvd_pow 10 hn)) Q
  unfold Stamp at tag
  rw [originPhase,show (Q*10^n+i)%2 = i%2 by omega] at tag
  exact tag

theorem Stamp.excess (tag : Stamp p c d i x) (balance : c'+d = c+D.s B+d')
    (top : B ≤ x) : Stamp p c' d' i (x-B) := by
  unfold Stamp at tag
  rw [excessPhase balance top] at tag
  exact tag

theorem excess (balance : c'+d = c+D.s B+d')
    (inject : ∀ z < B, z+D.s z+c ≤ B+H+d)
    (small : x ≤ B+H) (tag : Stamp p c d i x)
    (path : Track c d i x j y) (top : B ≤ y) :
    ∃ k v, v ≤ H ∧ Stamp p c' d' k v ∧ Track c' d' k v j (y-B) := by
  induction path with
  | start =>
    exact ⟨i,x-B,by omega,tag.excess balance top,.start⟩
  | @step t v w past step e ih =>
    by_cases before : v < B
    · have b := inject v before
      have g := tag.last (Track.step past step e)
      exact ⟨t+1,w-B,by omega,g.excess balance top,.start⟩
    have low : B ≤ v := by omega
    obtain ⟨k,z,sz,h,r⟩ := ih low
    have b := D.subadd B (v-B)
    rw [Nat.add_sub_of_le low] at b
    rw [excessPhase balance top,excessPhase balance low] at e
    exact ⟨k,z,sz,h,.step r (by omega) e⟩

theorem translate (hn : 1 ≤ n) (balance : c'+(d+D.s Q) = c+D.s B+d')
    (inject : ∀ z < B, z+D.s z+c ≤ B+H+(d+D.s Q))
    (g : Bound p c' d' (10^n) H V W) :
    Block p c d (Q*10^n) (10^n) B H V W := by
  intro i j x y hi hj small tag path
  by_cases top : B ≤ y
  · have lo := path.time
    have hp : Track c d (Q*10^n+(i-Q*10^n)) x (Q*10^n+(j-Q*10^n)) y := by
      rw [Nat.add_sub_of_le hi,Nat.add_sub_of_le (by omega)]
      exact path
    have tagged : Stamp p c (d+D.s Q) (i-Q*10^n) x := by
      apply Stamp.removeClock (Q:= Q) (n:= n) _ hn
      rw [Nat.add_sub_of_le hi];exact tag
    obtain ⟨k,z,sz,t,r⟩ := excess balance inject small tagged (removeClock hp (by omega)) top
    have b := g (by omega) sz t r
    exact ⟨by omega,fun e => by have := b.2 (by omega);omega⟩
  omega

theorem concat (step : W ≤ R+H)
    (blocks : ∀ t ≤ n, Block p c d (J+t*L) L (B+t*R) H V W) :
    Block p c d J ((n+1)*L) B H (n*R+V) (n*R+W) := by
  induction n with
  | zero =>
    simpa only [Nat.zero_mul,Nat.add_zero,Nat.zero_add,Nat.one_mul] using
      blocks 0 (Nat.le_refl _)
  | succ n ih =>
    have left := ih (fun t ht => blocks t (by omega))
    have right := blocks (n+1) (by omega)
    intro i j x y hi hj hx tag path
    rw [Nat.succ_mul (n+1),← Nat.add_assoc J] at hj ⊢
    by_cases late : J+(n+1)*L ≤ i
    · have u := right late hj (by omega) tag path
      rw [Nat.add_assoc B,Nat.add_assoc B] at u
      exact u
    by_cases early : j < J+(n+1)*L
    · have b := left hi (by omega) hx tag path
      rw [Nat.succ_mul n R]
      omega
    obtain ⟨z,l,r⟩ := path.cutAt (by omega : i ≤ J+(n+1)*L) (by omega)
    have lim := (left hi (Nat.le_refl _) hx tag l).2 rfl
    have u := right (Nat.le_refl _) hj (by rw [Nat.succ_mul n R];omega) (tag.last l) r
    rw [Nat.add_assoc B,Nat.add_assoc B] at u
    exact u

theorem extendPower {m : Nat} (pos : 1 ≤ n) (hm : n ≤ m)
    (localRule : ∀ b, Bound p c (d+b) (10^n) H V H) :
    Bound p c d (10^m) H V H := by
  let t := 10^(m-n)-1
  have size : (t+1)*10^n=10^m := by
    unfold t
    rw [Nat.sub_add_cancel (Nat.pow_pos (by decide : 0<10)),← Nat.pow_add,
      Nat.sub_add_cancel hm]
  have blocks (q : Nat) (_ : q ≤ t) :
      Block p c d (0+q*10^n) (10^n) (0+q*0) H V H := by
    rw [Nat.zero_add,Nat.mul_zero,Nat.zero_add]
    apply translate (c':= c) (d':= d+D.s q) pos _ _ (localRule _)
    · rw [D.s_zero];omega
    intro;omega
  have g := concat (R:=0) (by omega) blocks
  rw [size,Nat.mul_zero,Nat.zero_add,Nat.zero_add] at g
  intro i j x y time hx tag path
  have e := g (Nat.zero_le i) (by omega) (by omega) tag path
  simpa only [Nat.zero_add] using e

end Classification.Decimal.PairCycle

-- Classification.Decimal.PairCycle.Peak
namespace Classification.Decimal.PairCycle
open Envelope (Track previous)

variable {a c d i j x y H V W k q n m : Nat}

theorem Weak.add (w : Weak a d) (b : Nat) : Weak a (d+b) := by
  unfold Weak at *;omega

theorem suffix {B : Nat} (pos : 1 ≤ n) (len : n ≤ m) (later : q<10^(m-n))
    (inject : ∀ u < B, u+D.s u+c ≤ B+H+d)
    (charge : ∀ t, q ≤ t → t<10^(m-n) →
      ∃ b, b+(c+D.s B) = d+D.s t ∧ Weak a b)
    (bound : ∀ b, Weak a b → Bound a 0 b (10^n) H V H) :
    Block a c d (q*10^n) (10^m-q*10^n) B H V H := by
  let z := 10^(m-n)-q-1
  have span : q*10^n+(z+1)*10^n=10^m := by
    rw [← Nat.add_mul,show q+(z+1)=10^(m-n) by unfold z;omega,← Nat.pow_add,Nat.sub_add_cancel len]
  have family (t : Nat) (ht : t ≤ z) :
      Block a c d (q*10^n+t*10^n) (10^n) (B+t*0) H V H := by
    rw [Nat.mul_zero,Nat.add_zero,← Nat.add_mul]
    obtain ⟨b,e,w⟩ := charge (q+t) (by omega) (by unfold z at ht;omega)
    apply translate pos _ _ (bound b w)
    · omega
    intro u hu;have := inject u hu;omega
  have r := concat (R:=0) (by omega) family
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at r
  rw [show 10^m-q*10^n=(z+1)*10^n by omega]
  exact r

theorem peak {B : Nat} (pivot : x ≤ B) (time : j≤10^m)
    (tag : Stamp a c d i x) (path : Track c d i x j y)
    (early : ∀ t v, Track c d i x t v → t ≤ q → v ≤ B)
    (tail : Block a c d (q) (10^m-(q)) B H V H) :
    y ≤ B+V := by
  by_cases late : q ≤ i
  · exact (tail late (by omega) (by omega) tag path).1
  by_cases stop : j ≤ q
  · have := early _ _ path stop;omega
  obtain ⟨v,l,r⟩ := path.cutAt (by omega : i ≤ q) (by omega)
  have := early _ _ l (Nat.le_refl _)
  exact (tail (Nat.le_refl _) (by omega) (by omega) (tag.last l) r).1

theorem drain {B N : Nat}
    (initial : H ≤ B+W)
    (cap : ∀ ⦃i j x y⦄, j ≤ N → x ≤ H → Stamp a c d i x → Track c d i x j y → y ≤ B+V)
    (fall : ∀ t v z, t < N → N ≤ t+V → v ≤ B+V → B+W < z →
      z+D.s t+d ≤ v+D.s v+c → z < v)
    (small : x ≤ H) (tag : Stamp a c d i x) (p : Track c d i x N y) :
    y ≤ B+W := by
  suffices g : ∀ k z, k ≤ N → Track c d i x k z → B+W < z →
      z+k ≤ B+N from by
    by_cases e : B+W < y
    · have := g N y (Nat.le_refl _) p e
      omega
    omega
  intro k
  induction k with
  | zero =>
    intro z _ path hi
    have e := path.time
    have := path.same (by omega)
    omega
  | succ k ih =>
    intro z time path high
    have e := path.time
    by_cases eq : k+1 = i
    · have := path.same eq;omega
    obtain ⟨v,t,le,_⟩ := previous path rfl (by omega)
    have top := cap (by omega) small tag t
    by_cases endPart : N ≤ k+V
    · have less := fall k v z time endPart top high le
      have := ih v (by omega) t (by omega)
      omega
    have := cap time small tag path
    omega

end Classification.Decimal.PairCycle

-- Classification.Decimal.PairCycle.Floors
namespace Classification.Decimal.PairCycle
open Envelope (Track growth)
variable {a d p n H V : Nat}

private theorem lastDigits {t m k : Nat} (time : t<10^m) (late : 10^m ≤ t+10^k) :
    9*m ≤ D.s t+9*k := by
  have e : D.s (10^m-1-t)+D.s t=9*m := D.complement m t time
  have : D.s (10^m-1-t)≤9*k := D.lowDigits k _ (by change _<10^k;omega)
  omega

theorem floorStep (w : Weak a d) (pos : 1 ≤ n)
    (size : n≤2*p+9) (low : 9*(p+4) ≤ H) (peakSize : V≤10^(p+4))
    (early : 10^p+(9*(p+4)+1)*10^n<10^(p+4))
    (b : ∀ cost, Weak a cost → Bound a 0 cost (10^n) H V H) :
    Bound a 0 d (10^(2*p+10)) (10^p) (2*10^(p+4)) (10^p) := by
  have cap : ∀ ⦃i j x y⦄, j≤10^(2*p+10) → x≤10^p → Stamp a 0 d i x →
      Track 0 d i x j y → y≤0+2*10^(p+4) := by
    intro i j x y time hx tag path
    have enough : 1<10^(2*p+10-n) := by
      have : 10^1≤10^(2*p+10-n) := D.pow_mono (by omega : 1≤2*p+10-n)
      omega
    have g := suffix (q:=1) (B:=10^(p+4)) (c:=0) (d:= d) pos
      (by omega : n≤2*p+10) enough (by
        intro u hu
        have : D.s u≤9*(p+4) := D.lowDigits _ _ hu
        omega) (by
        intro t ht _
        have := D.s_pos t ht
        rw [show D.s (10^(p+4))=1 from D.powSum _]
        exact ⟨d+(D.s t-1),by omega,w.add _⟩) b
    have start : x≤10^(p+4) := Nat.le_trans hx (D.pow_mono (by omega : p ≤ p+4))
    have t := peak start time tag path (by
      intro t z r hr
      rw [Nat.one_mul] at hr
      suffices z≤10^p+(9*(p+4)+1)*t by
        have := Nat.mul_le_mul_left (9*(p+4)+1) hr
        omega
      induction r with
      | start => omega
      | @step i v v' past le _ ih =>
        have := ih (by omega)
        have := Nat.mul_le_mul_left (9*(p+4)+1) (by omega : i≤10^n)
        have : D.s v≤9*(p+4) := D.lowDigits _ _ (by change v<10^(p+4);omega)
        rw [Nat.mul_succ];omega) g
    omega
  intro i j x y time hx tag path
  refine ⟨by have := cap time hx tag path;omega,?_⟩
  intro endTime
  subst j
  rw [← Nat.zero_add (10^p)]
  apply drain (B:=0) (W:=10^p) (by omega) cap _ hx tag path
  intro t v z lt late hv _ step
  have g : 2*10^(p+4)<10^(p+5) := D.double (by omega : p+4 < p+5)
  have lo := lastDigits lt (by omega : 10^(2*p+10) ≤ t+10^(p+5))
  have q : v/10^(p+4)≤2 := by
    have e : v/10^(p+4)<3 := (Nat.div_lt_iff_lt_mul
      (show 0<10^(p+4) from D.pow_pos _)).mpr (by have : 0<10^(p+4) := D.pow_pos _;omega)
    omega
  have split : D.s v = D.s (v/10^(p+4))+D.s (v%10^(p+4)) := D.splitDigit v (p+4)
  rw [D.small (v/10^(p+4)) (by change _<10;omega)] at split
  have : D.s (v%10^(p+4))≤9*(p+4) := D.lowDigits _ _ (Nat.mod_lt _ (D.pow_pos _))
  omega

theorem floors (weakWord : ∀ d, Weak a d → Bound a 0 d 10000 240 1330 240)
    (hp : 3 ≤ p) (d : Nat) (w : Weak a d) :
    Bound a 0 d (10^(2*p+10)) (10^p) (2*10^(p+4)) (10^p) := by
  induction p using Nat.strongRecOn generalizing d with
  | ind p ih =>
    by_cases small : p≤15
    · apply floorStep (n:=4) (H:=240) (V:=1330) w (by omega) (by omega) (by omega) _ _ weakWord
      · have : 10^7≤10^(p+4) := D.pow_mono (by omega : 7 ≤ p+4)
        omega
      rw [Nat.pow_add]
      have big : 10^3≤10^p := D.pow_mono hp
      omega
    let t := (p-7)/3
    have ht : 3 ≤ t ∧ t < p ∧ p≤3*t+9 ∧ 3*t+10 ≤ p+3 := by unfold t;omega
    have budget : 9*(p+4)+1≤10^t := by have := growth t ht.1;omega
    apply floorStep (n:=2*t+10) (H:=10^t) (V:=2*10^(t+4)) w (by omega) (by omega) (by omega)
      (Nat.le_of_lt (D.double (by omega : t+4 < p+4))) _ (ih t ht.2.1 ht.1)
    have u := Nat.mul_le_mul_right (10^(2*t+10)) budget
    rw [← Nat.pow_add] at u
    have : 10^(t+(2*t+10))≤10^(p+3) := D.pow_mono (by omega : t+(2*t+10) ≤ p+3)
    have : 10^p≤10^(p+3) := D.pow_mono (by omega : p ≤ p+3)
    have : 2*10^(p+3)<10^(p+4) := D.double (by omega : p+3 < p+4)
    omega

theorem floorAt (weakWord : ∀ d, Weak a d → Bound a 0 d 10000 240 1330 240)
    (hp : 3 ≤ p) (hn : 2*p+10 ≤ n) (w : Weak a d) :
    Bound a 0 d (10^n) (10^p) (2*10^(p+4)) (10^p) :=
  extendPower (by omega) hn (fun b => floors weakWord hp _ (w.add b))

end Classification.Decimal.PairCycle

-- Classification.Decimal.PairCycle.LagDefs
namespace Classification.Decimal.PairCycle

inductive Lag : Nat → Nat → Nat → Nat → Prop
  | start {i x} (tag : Stamp 3 1 0 i x) : Lag i x i x
  | step {i x j y z} (past : Lag i x j y) (lag : j%10=2 → y < j)
      (le : z+D.s j ≤ y+D.s y+1)
      (update : Envelope.phase 1 0 (j+1) z=2*Envelope.phase 1 0 j y%9) :
      Lag i x (j+1) z

end Classification.Decimal.PairCycle

-- Classification.Decimal.PairCycle.Scan
namespace Classification.Decimal.PairCycle
open Envelope

private def cap (c i v : Nat) :=
  if c=1 ∧ i%10=2 then min (i-1) (max 240 v) else max 240 v

private def label (p d i : Nat) :=
  ((if i%2=0 then 9-p else p)+9-d)%9

private def scan (p c d : Nat) : Nat → Nat → Nat → Bool
  | 0,_,v => decide (v≤232)
  | n+1,i,v => decide (v≤1322) && scan p c d n (i+1)
      (boundStep c 0 i (label p d i) (cap c i v)-d)

section

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem firstScanCheck : scan 3 0 0 10000 0 240 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem second : scan 6 0 1 10000 0 240 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem third : scan 3 1 0 10000 0 240 = true := by decide +kernel

end

variable {p c d i j k x y : Nat}

private def Covered (p c d k i x : Nat) :=
  Stamp p c d i x ∧ ∃ v, scan p c d (10000-i) i v = true ∧ x ≤ max 240 v ∧ (k < i → x ≤ v)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem seed (test : scan p c d 10000 0 240 = true)
    (tag : Stamp p c d i x) (time : i≤10000) (low : x≤240) : Covered p c d i i x := by
  suffices suffix : ∀ k≤10000, ∃ v, scan p c d (10000-k) k v = true by
    obtain ⟨v,g⟩ := suffix i time
    exact ⟨tag,v,g,by omega,by omega⟩
  intro k
  induction k with
  | zero => intro _;exact ⟨240,test⟩
  | succ k ih =>
    intro lim
    obtain ⟨v,g⟩ := ih (by omega)
    rw [show 10000-k=10000-(k+1)+1 by omega,scan,Bool.and_eq_true] at g
    exact ⟨_,g.2⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem Covered.next (g : Covered p c d k i x) (time : i<10000) (cost : d≤1)
    (lag : c=1 → i%10=2 → x < i) (le : y+D.s i+d ≤ x+D.s x+c)
    (update : phase c d (i+1) y=2*phase c d i x%9) : Covered p c d k (i+1) y := by
  obtain ⟨tag,v,check,low,_⟩ := g
  rw [show 10000-i=10000-(i+1)+1 by omega,scan,Bool.and_eq_true,decide_eq_true_eq] at check
  have eq : phase c 0 i x = label p d i := by
    unfold label
    rw [← tag.2]
    unfold phase;omega
  have room : x ≤ cap c i v ∧ cap c i v≤1322 := by
    unfold cap
    split
    next h => have := lag h.1 h.2;omega
    omega
  have top := boundStepSpec (H:=0) (v:= cap c i v) (by omega) (by omega) time eq
    (by omega : y+d+D.s i ≤ x+D.s x+c)
  have raw : y ≤ boundStep c 0 i (label p d i) (cap c i v)-d := by omega
  exact ⟨tag.step update,_,check.2,Nat.le_trans raw (Nat.le_max_right _ _),fun _ => raw⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem Covered.bound (g : Covered p c d i j y) (time : j≤10000) :
    y≤1322 ∧ (j=10000 → i < j → y≤232) := by
  obtain ⟨_,v,check,low,last⟩ := g
  by_cases e : j=10000
  · rw [show 10000-j=0 by omega,scan,decide_eq_true_eq] at check
    exact ⟨by omega,fun _ a => Nat.le_trans (last a) check⟩
  rw [show 10000-j=10000-(j+1)+1 by omega,scan,Bool.and_eq_true,decide_eq_true_eq] at check
  exact ⟨by omega,by omega⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem basic (test : scan p 0 d 10000 0 240 = true) (cost : d≤1)
    (time : j≤10000) (low : x≤240) (tag : Stamp p 0 d i x) (path : Track 0 d i x j y) :
    Covered p 0 d i j y := by
  induction path with
  | start => exact seed test tag time low
  | step _ le eq ih => exact (ih (by omega)).next time cost (by intro;omega) le eq

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem weak {p d : Nat} (h : Weak p d) : PairCycle.Bound p 0 d 10000 240 1330 240 := by
  obtain ⟨k,e,hk,test⟩ : ∃ k e, d = k+e ∧ k≤1 ∧ scan p 0 k 10000 0 240 = true := by
    rcases h with rfl|⟨rfl,hd⟩
    · exact ⟨0,d,by omega,by decide,firstScanCheck⟩
    exact ⟨1,d-1,by omega,by decide,second⟩
  obtain ⟨small,check⟩ := test
  subst d
  intro i j x y time low tag path
  by_cases tiny : y < e%9
  · omega
  have order := path.time
  by_cases same : j = i
  · rw [path.same same];omega
  obtain ⟨le,q⟩ := shiftPath (by decide : 0≤1) path (by omega)
  have st : Stamp p 0 k i (x-e%9) := by
    refine ⟨tag.1,?_⟩
    rw [← shiftPhase le]
    exact tag.2
  have b := (basic check small time (by omega) st q).bound time
  exact ⟨by omega,fun last => by have := b.2 last (by omega);omega⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem lagShort {i x y : Nat} (hx : x≤240) (p : Lag i x 10000 y) : y≤240 := by
  suffices follow : ∀ j z, j≤10000 → Lag i x j z → Covered 3 1 0 i j z by
    have g := follow 10000 y (Nat.le_refl _) p
    obtain ⟨_,v,check,low,_⟩ := g
    rw [Nat.sub_self,scan,decide_eq_true_eq] at check
    omega
  intro j z time path
  induction path with
  | start tag => exact seed third tag time hx
  | step _ lag le eq ih =>
    exact (ih (by omega)).next time (by decide) (fun _ => lag) le eq

end Classification.Decimal.PairCycle

-- Classification.Decimal.PairCycle.Late
namespace Classification.Decimal.PairCycle
open Envelope (Track growth)

variable {a c d n m i j x y p : Nat}

theorem longFloor (hp : 3 ≤ p) (hn : 2*p+10 ≤ n) (w : Weak a d) :
    Bound a 0 d (10^n) (10^p) (2*10^(p+4)) (10^p) :=
  floorAt (fun _ => weak) hp hn w

theorem late (hp : 3 ≤ p) (hn : 2*p+10 ≤ n) (hm : n < m)
    (cost : (a=3 ∧ c≤1+d) ∨ (a=6 ∧ c ≤ d)) (lo : 10^n ≤ i) (hi : j≤10^m)
    (small : x≤10^p) (tag : Stamp a c d i x) (path : Track c d i x j y) :
    y≤2*10^(p+4) ∧ (j=10^m → y≤10^p) := by
  have t : 10≤10^(m-n) := D.pow_mono (by omega : 1 ≤ m-n)
  have g := suffix (a:= a) (c:= c) (d:= d) (B:=0) (q:=1) (n:= n) (m:= m)
    (by omega) (by omega) (by omega) (by intro;omega) (by
      intro v hv _
      have := D.s_pos v hv
      rw [D.s_zero]
      exact ⟨d+D.s v-c,by omega,by unfold Weak;omega⟩)
    (fun _ h => longFloor hp hn h)
  rw [Nat.one_mul] at g
  have := path.time
  have h := g lo (by omega) (by omega) tag path
  exact ⟨by omega,fun e => by have := h.2 (by omega);omega⟩

theorem waitBelow (room : x+(9*n+c)*(j-i)<10^n)
    (path : Track c d i x j y) : y<10^n := by
  suffices y ≤ x+(9*n+c)*(j-i) by omega
  induction path with
  | start => simp
  | @step t v w past le _ ih =>
    have := past.time
    rw [show t+1-i = t-i+1 by omega,Nat.mul_succ] at room ⊢
    have a := ih (by omega)
    have : D.s v≤9*n := D.lowDigits n _ (by change v<10^n;omega)
    omega

theorem afterGap (hn : 22 ≤ n) (lo : 10^n ≤ i) (hi : j≤10^(n+1))
    (gap : 40*x≤37*10^n) (cost : (a=3 ∧ c=1) ∨ (a=6 ∧ c=0))
    (tag : Stamp a c 0 i x) (path : Track c 0 i x j y) :
    y≤10^n+10^(n-1) := by
  let p := (n-12)/3
  let b := 2*p+10
  let q := 10^(n-b)
  let L := 10^b
  let T := 10^n+L
  have sizes : 3 ≤ p ∧ p+5 ≤ n-1 ∧ p+b ≤ n-2 ∧ n≤3*p+14 := by unfold b p;omega
  have room : 9*n+c≤10^p := by
    have := growth p sizes.1
    omega
  have early (t z : Nat) (p' : Track c 0 i x t z) (ht : t ≤ T) : z<10^n := by
    have pos : 0<10^b := D.pow_pos _
    have dt : t-i≤10^b := by change t≤10^n+10^b at ht;omega
    have bound := Nat.mul_le_mul room dt
    rw [← Nat.pow_add] at bound
    have : 10^(p+b)≤10^(n-2) := D.pow_mono (by omega : p+b ≤ n-2)
    have positive : 0<10^(n-2) := D.pow_pos _
    have : 10^n=100*10^(n-2) := by
      change _=10^2*10^(n-2)
      rw [← Nat.pow_add,Nat.add_sub_of_le (by omega : 2 ≤ n)]
    exact waitBelow (by omega) p'
  by_cases short : j ≤ T
  · exact Nat.le_trans (Nat.le_of_lt (early j y path short)) (Nat.le_add_right _ _)
  have power : q*L=10^n := by unfold q L;rw [← Nat.pow_add,Nat.sub_add_cancel (by omega)]
  have pos : 0 < q := D.pow_pos _
  have endAt : 10^(n+1-b)=10*q := by
    unfold q;rw [← Nat.pow_succ',show (n-b).succ = n+1-b by omega]
  have lim : q+1<10^(n+1-b) := by omega
  have g := suffix (B:=10^n) (c:= c) (a:= a) (d:=0) (by unfold b;omega : 1 ≤ b)
    (by omega : b ≤ n+1) lim (by
      intro v hv
      have : D.s v≤9*n := D.lowDigits n v hv
      omega) (by
      intro t ht lt
      have := Decimal.Lag.charge (show 10^(n-b) < t from ht) (by change t<10*q;omega)
      rw [show D.s (10^n)=1 from D.powSum n]
      exact ⟨D.s t-(c+1),by omega,by unfold Weak;omega⟩)
    (fun _ h => longFloor sizes.1 (Nat.le_refl b) h)
  rw [show (q+1)*10^b = T by change (q+1)*L=10^n+L;rw [Nat.succ_mul,power]] at g
  have t := peak (by omega) hi tag path (fun t z r b => Nat.le_of_lt (early t z r b)) g
  have : 2*10^(p+4)<10^(n-1) := D.double (by omega : p+4 < n-1)
  omega

end Classification.Decimal.PairCycle

-- Classification.Decimal.PairCycle.LagShift
namespace Classification.Decimal.PairCycle
open Envelope

variable {i x j y : Nat}

theorem Lag.track (p : Lag i x j y) : Track 1 0 i x j y := by
  induction p with
  | start => exact .start
  | step _ _ le e ih => exact .step ih le e

theorem Lag.tag (p : Lag i x j y) : Stamp 3 1 0 i x := by
  induction p with
  | start t => exact t
  | step _ _ _ _ ih => exact ih

theorem Lag.last (p : Lag i x j y) : Stamp 3 1 0 j y := p.tag.last p.track

theorem Lag.cut {b : Nat} (p : Lag i x j y) (lo : i ≤ b) (hi : b < j) :
    ∃ z, Lag i x b z ∧ Lag b z j y ∧ (b%10=2 → z < b) := by
  induction p with
  | start => omega
  | @step t v w past lag le e ih =>
    by_cases eq : b = t
    · subst b;exact ⟨v,past,.step (.start past.last) lag le e,lag⟩
    obtain ⟨z,l,r,a⟩ := ih (by omega)
    exact ⟨z,l,.step r lag le e,a⟩

private theorem removePhase {B j y : Nat} (time : B ≤ j) (top : B ≤ y) :
    phase 1 0 j y = phase 1 0 (j-B) (y-B) := by
  unfold phase;omega

private theorem removeStamp {B j y : Nat} (ten : 10 ∣ B) (time : B ≤ j) (top : B ≤ y)
    (tag : Stamp 3 1 0 j y) : Stamp 3 1 0 (j-B) (y-B) := by
  unfold Stamp at tag ⊢
  rw [removePhase time top,show j%2=(j-B)%2 by omega] at tag
  exact tag

private theorem strip {m B i x j y : Nat} (align : 10^m ∣ B) (ten : 10 ∣ B)
    (room : B≤9*10^m) (start : B ≤ i) (small : x ≤ B+9*m+40)
    (path : Lag i x j y) (stop : j ≤ B+10^m) (top : B ≤ y) :
    ∃ a b, b≤9*m+40 ∧ Lag a b (j-B) (y-B) := by
  induction path with
  | start tag =>
    exact ⟨_,_,by omega,.start (removeStamp ten start top tag)⟩
  | @step t v w past lag le update ih =>
    have time : B ≤ t := Nat.le_trans start past.track.time
    by_cases low : v < B
    · have bound : D.s v≤9*(m+1) :=
        D.lowDigits (m+1) v (by change v<10^(m+1);rw [Nat.pow_succ];omega)
      have tag := (Lag.step past lag le update).last
      exact ⟨_,_,by omega,.start (removeStamp ten (by omega) top tag)⟩
    have above : B ≤ v := by omega
    obtain ⟨a,b,h,r⟩ := ih (by omega) above
    have digits := Speed.prefixDigits align (by omega : t-B<10^m)
    rw [Nat.add_sub_of_le time] at digits
    have bound := D.subadd B (v-B)
    rw [Nat.add_sub_of_le above] at bound
    rw [removePhase (by omega : B ≤ t+1) top,removePhase time above,
      show t+1-B = t-B+1 by omega] at update
    rw [show t+1-B = t-B+1 by omega]
    exact ⟨a,b,h,.step r (by omega) (by omega) update⟩

theorem lastTenth {m i x y : Nat} (big : 4 ≤ m) (low : x≤9*(m+2)+40)
    (path : Lag i x (10^(m+1)) y)
    (ih : ∀ {a b z}, b≤9*m+40 → Lag a b (10^m) z → 4*z≤10^m) :
    4*y≤37*10^m := by
  let B := 9*10^m
  have size : 10000≤10^m := D.pow_mono big
  have align : 10^m ∣ B := Nat.dvd_mul_left _ _
  have ten : 10 ∣ B := Nat.dvd_trans (Nat.pow_dvd_pow 10 (by omega : 1 ≤ m)) align
  have eq : 10^(m+1) = B+10^m := by unfold B;rw [Nat.pow_succ];omega
  rw [eq] at path
  by_cases early : y < B
  · unfold B at early;omega
  have segment : ∃ t v, B ≤ t ∧ v ≤ B+9*m+40 ∧ Lag t v (B+10^m) y := by
    by_cases late : B+2 ≤ i
    · exact ⟨i,x,by omega,by unfold B;omega,path⟩
    obtain ⟨z,l,r,h⟩ := path.cut (by omega : i ≤ B+2) (by omega)
    have below : z < B := by
      have lag := h (by omega)
      have label := l.last.2
      rw [if_pos (by omega : (B+2)%2=0)] at label
      unfold phase at label;omega
    exact ⟨B+2,z,by omega,by omega,r⟩
  obtain ⟨t,v,time,small,q⟩ := segment
  obtain ⟨a,b,h,r⟩ := strip align ten (Nat.le_refl _) time small q (Nat.le_refl _) (by omega)
  rw [Nat.add_sub_cancel_left] at r
  have := ih h r
  unfold B at *;omega

end Classification.Decimal.PairCycle

-- Classification.Decimal.PairCycle.LagBound
namespace Classification.Decimal.PairCycle

variable {n i x y : Nat}

theorem smallEnd (hn : 4 ≤ n) (low : x≤240) (p : Lag i x (10^n) y) : y≤240 := by
  by_cases eq : n=4
  · subst n;exact lagShort low p
  let a := 10^(n-4)-2
  have g : 10≤10^(n-4) := D.pow_mono (by omega : 1 ≤ n-4)
  have span : 10000+(a+1)*10000=10^n := by
    rw [Nat.add_comm 10000,← Nat.succ_mul,show (a+1).succ=10^(n-4) by unfold a;omega,
        show 10000=10^4 by decide,← Nat.pow_add,Nat.sub_add_cancel hn]
  have blocks (t : Nat) (ht : t ≤ a) :
      Block 3 1 0 (10000+t*10000) 10000 (0+t*0) 240 1330 240 := by
    rw [Nat.add_comm 10000,← Nat.succ_mul,Nat.mul_zero,Nat.zero_add]
    have dig : 0 < D.s (t+1) := D.s_pos (t+1) (by omega)
    apply translate (n:=4) (c':=0) (d':= D.s (t+1)-1) (by decide) _ _ (weak (.inl rfl))
    · rw [D.s_zero,Nat.succ_eq_add_one];omega
    intro;omega
  have b := concat (R:=0) (by omega) blocks
  simp only [Nat.mul_zero,Nat.zero_add] at b
  by_cases late : 10000 ≤ i
  · exact (b late (by omega) low p.tag p.track).2 span.symm
  obtain ⟨z,l,r,_⟩ := p.cut (by omega : i≤10000) (by omega)
  exact (b (Nat.le_refl _) (by omega) (lagShort low l) r.tag r.track).2 span.symm

theorem quarter (hn : 4 ≤ n) (low : x≤9*n+40) (p : Lag i x (10^n) y) :
    4*y≤10^n := by
  induction n using Nat.strongRecOn generalizing i x y with
  | ind n ih =>
    by_cases small : n≤22
    · have t := smallEnd hn (by omega) p
      have : 10000≤10^n := D.pow_mono hn
      omega
    let m := n-2
    have eq : n = m+2 := by unfold m;omega
    have big : 300*(m+1)+600<10^(m+1) := Reverse.growth D _ (by omega)
    have a : ∃ t v, 10^(m+1) ≤ t ∧ 40*v≤37*10^(m+1) ∧ Lag t v (10^n) y := by
      by_cases late : 10^(m+1) ≤ i
      · exact ⟨i,x,late,by omega,p⟩
      have lt : 10^(m+1)<10^n := D.powStrict (by omega : m+1 < n)
      obtain ⟨z,b,r,_⟩ := p.cut (by omega : i≤10^(m+1)) lt
      have t := lastTenth (by omega : 4 ≤ m) (by omega) b
        (fun l q => ih m (by omega) (by omega) l q)
      refine ⟨_,z,Nat.le_refl _,?_,r⟩
      rw [Nat.pow_succ];omega
    obtain ⟨t,v,lo,gap,q⟩ := a
    have v := afterGap (by omega : 22 ≤ m+1) lo (by rw [eq]) gap (by decide) q.tag q.track
    rw [eq,Nat.pow_succ',Nat.pow_succ']
    rw [Nat.add_sub_cancel,Nat.pow_succ'] at v
    omega

end Classification.Decimal.PairCycle

-- Classification.Decimal.PairCycle.Strip
namespace Classification.Decimal.PairCycle
open Ascend (Path)
open Envelope (Track phase)

variable {n i j k x y z : Nat}

inductive Strip (n : Nat) : Nat → Nat → Nat → Nat → Prop
  | start {i x : Nat} (small : x<3*10^n) : Strip n i x i x
  | step {i x j y z : Nat} (past : Strip n i x j y) (eq : z+D.s j = y+D.s y)
      (small : z<3*10^n) : Strip n i x (j+1) z

theorem Strip.path (g : Strip n i x j y) : Path 0 i x j y := by
  induction g with
  | start => exact .refl _ _
  | step _ eq _ ih => exact ih.trans (.step (by rw [Nat.add_zero];exact eq) (.refl _ _))

theorem Strip.top (g : Strip n i x j y) : y<3*10^n := by
  cases g <;> assumption

theorem Strip.cut (g : Strip n i x j y) (lo : i ≤ k) (hi : k ≤ j) :
    ∃ z, Strip n i x k z ∧ Strip n k z j y := by
  induction g with
  | start h =>
    rw [show k = i by omega]
    exact ⟨x,.start h,.start h⟩
  | @step t v u past eq h ih =>
    by_cases e : k = t+1
    · subst k;exact ⟨u,.step past eq h,.start h⟩
    obtain ⟨z,b,r⟩ := ih (by omega)
    exact ⟨z,b,.step r eq h⟩

theorem Strip.unique (g : Strip n i x j y) (p : Path 0 i x j z) : y = z := by
  induction p generalizing y with
  | refl =>
    cases g with
    | start => rfl
    | step past _ _ => have := past.path.order;omega
  | @step t v w l u eq r ih =>
    have := r.order
    obtain ⟨a,b,d⟩ := g.cut (Nat.le_succ t) (by omega : t+1 ≤ l)
    have same : a = w := by
      cases b with
      | step past e _ =>
        have h := Envelope.fromPath past.path
        rw [h.same rfl] at e;omega
    subst a
    exact ih d

theorem Strip.noHit (g : Strip n i x j y) (tag : Tag 0 6 i x) (big : 2 ≤ n)
    (finish : 3*10^n ≤ j) (time : i≤3*10^n) (good : i%10≤2) : x ≤ i := by
  by_cases low : x ≤ i
  · exact low
  have align : 100 ∣ 3*10^n := Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 10 big) _
  obtain ⟨t,v,lim,hit,p⟩ := exit (by unfold Mode;decide : Mode 0 6) tag align time
    (by unfold Ready;omega)
  obtain ⟨z,b,_⟩ := g.cut p.order (by omega)
  have := b.unique p
  have := b.top
  omega

theorem Strip.append (g : Strip n i x j y) (r : Strip n j y k z) : Strip n i x k z := by
  induction r with
  | start => exact g
  | step _ eq sm ih => exact .step ih eq sm

theorem Strip.lag (g : Strip n i x j y) (tag : Tag 0 6 i x) (big : 2 ≤ n)
    (time : j<10^n) (tail : Strip n j y k z) (finish : 3*10^n ≤ k) :
    Lag (i+1) x (j+1) y := by
  induction g with
  | start =>
    apply Lag.start
    unfold Tag at tag
    unfold Stamp phase
    split at tag <;> split <;> omega
  | @step t v w past eq sm ih =>
    have full : Strip n t v k z := by
      have b : Strip n t v (t+1) w := .step (.start past.top) eq sm
      exact b.append tail
    have test := full.noHit (tag.path (by unfold Mode;decide) past.path) big finish (by omega)
    apply Lag.step (ih (by omega) full) (by intro a;have := test (by omega);omega)
    · have := D.nextDigit t;omega
    have := residue t
    have := residue v
    unfold phase;omega

theorem oneStep (p : Path 0 i x (i+1) y) : y+D.s i = x+D.s x := by
  cases p with
  | step e path =>
    rw [(Envelope.fromPath path).same rfl]
    exact e

theorem Strip.squeeze (big : 22 ≤ n) (g : Strip n i x (10^(n+1)) y)
    (tag : Tag 0 6 i x) (init : i=0 ∨ x≤9*n+40) :
    y≤10^n+10^(n-1) := by
  have grow : 300*n+600<10^n := Reverse.growth D _ (by omega)
  have finish : 3*10^n≤10^(n+1) := by rw [Nat.pow_succ'];omega
  have small : x≤9*n+40 := by
    rcases init with e|e
    · subst i;have := g.noHit tag (by omega) finish (by omega) (by decide)
      omega
    exact e
  have close : ∃ t v, 10^n ≤ t ∧ 40*v≤37*10^n ∧ Stamp 6 0 0 t v ∧
      Track 0 0 t v (10^(n+1)) y := by
    by_cases late : 10^n ≤ i
    · exact ⟨i,x,late,by omega,ofTag (.inr rfl) tag,Envelope.fromPath g.path⟩
    obtain ⟨z,b,r⟩ := g.cut (by omega : i≤10^n-1) (by omega)
    have trail := b.lag tag (by omega) (by omega) r finish
    rw [Nat.sub_add_cancel (by omega : 1≤10^n)] at trail
    have gap := quarter (by omega) small trail
    obtain ⟨v,l,a⟩ := r.cut (by omega : 10^n-1≤10^n) (by omega)
    have eq : v+D.s (10^n-1) = z+D.s z := by
      have p : Path 0 (10^n-1) z ((10^n-1)+1) v := by
        rw [Nat.sub_add_cancel (by omega : 1≤10^n)];exact l.path
      exact oneStep p
    have : D.s z≤9*n := D.lowDigits _ _ (by change _<10^n;omega)
    have ph := tag.path (by unfold Mode;decide) (b.path.trans l.path)
    exact ⟨10^n,v,Nat.le_refl _,by omega,ofTag (.inr rfl) ph,Envelope.fromPath a.path⟩
  obtain ⟨t,v,lo,gap,ph,p⟩ := close
  exact afterGap big lo (Nat.le_refl _) gap (by decide) ph p

end Classification.Decimal.PairCycle

-- Classification.Decimal.PairCycle.Front
namespace Classification.Decimal.PairCycle
open ZeroCycle.Short

/- Write A=10^(n+1), Q=10^n. At the front of a row a small
    offset follows the reverse ceiling. The alternative tracks
    its distance from 3Q in a nonnegative comparison. -/
namespace Front

def drift (n : Nat) := 10^(n+1)-9*(n+1)+7

structure Roof (n : Nat) (f : Nat → Nat) : Prop where
  low : ∀ t, 9*(n+1)+7 ≤ f t
  high : ∀ t, f t≤11*(n+1)
  next : ∀ t x, x ≤ f (t+1) → x+D.s x+7 ≤ f t+D.s t

theorem roofs : ∃ L, ∀ n ≥ L, ∃ f, Roof n f := by
  obtain ⟨T,est⟩ := Reverse.sharp D 7 1
  refine ⟨T+64,?_⟩
  intro n hn
  obtain ⟨E,lim,rev⟩ := est (9*(n+1)+7) (by omega)
  change 10*E≤9*(n+1)+7 at lim
  obtain ⟨f,g⟩ := rev 7 (by decide)
  refine ⟨f,fun t => (g t).1,fun t => ?_,?_⟩
  · have := (g t).2.1;omega
  intro t x hx
  have b := (g t).2.2 x hx (by intro bad;cases bad)
  unfold Radix.F at b;omega

def History (n : Nat) (f : Nat → Nat) (i u : Nat) :=
  u ≤ f (10^(n+1)-i) ∨
    ∃ j z, (j=0 ∨ z≤9*n+40) ∧ Strip n j z i (3*10^n-1-u)

variable {n u v i j a b x y : Nat} {f : Nat → Nat}

theorem digits (low : u<3*10^n) : D.s (3*10^n-1-u)+D.s u+7=9*(n+1) := by
  have h : D.s (10^(n+1)-1-u)+D.s u=9*(n+1) :=
    D.complement _ _ (by change u<10^(n+1);rw [Nat.pow_succ'];omega)
  let z := 3*10^n-1-u
  have lt : z<3*10^n := by unfold z;omega
  have d : D.s (7*10^n+z)=7+D.s z := by
    have cap : z/10^n<3 := (Nat.div_lt_iff_lt_mul (show 0<10^n from D.pow_pos _)).mpr lt
    have split : D.s z = D.s (z/10^n)+D.s (z%10^n) := D.splitDigit z n
    have eq : D.s ((7+z/10^n)*10^n+z%10^n) = D.s (7+z/10^n)+D.s (z%10^n) :=
      D.prefixSum _ _ _ (Nat.mod_lt _ (D.pow_pos _))
    rw [Nat.add_mul,Nat.add_assoc,Nat.mul_comm (z/10^n),Nat.div_add_mod,
      D.small (7+z/10^n) (by change _<10;omega)] at eq
    rw [D.small (z/10^n) (by change _<10;omega)] at split
    omega
  rw [Nat.pow_succ',show 10*10^n-1-u=7*10^n+z by unfold z;omega,d] at h
  change D.s z+D.s u+7=_
  omega

theorem along (roof : Roof n f) (time : i<10^(n+1))
    (old : u<3*10^n → History n f i u) (low : v<3*10^n)
    (rule : v+9*(n+1) = u+D.s u+7+D.s i) : History n f (i+1) v := by
  by_cases start : u<3*10^n
  · rcases old start with h|⟨t,z,e,p⟩
    · let j := 10^(n+1)-(i+1)
      have g : D.s (10^(n+1)-1-i)+D.s i=9*(n+1) := D.complement _ _ time
      rw [show 10^(n+1)-1-i = j by unfold j;omega] at g
      have b := roof.next j u (by rw [show j+1=10^(n+1)-i by unfold j;omega];exact h)
      left;change v ≤ f j;omega
    have d := digits start
    exact .inr ⟨t,z,e,.step p (by omega) (by omega)⟩
  exact .inr ⟨i+1,_,.inr (by omega),.start (by omega)⟩

theorem transfer (hn : 22 ≤ n) (roof : Roof n f) (time : i≤10^(n+1))
    (low : v<3*10^n) (start : b<10^(n+1))
    (old : b<3*10^n → History n f a b)
    (hit : D.T (drift n) (a*10^(n+1)+b) = i*10^(n+1)+v) : History n f i v := by
  have big : 300*n+600<10^n := Reverse.growth D _ (by omega)
  have pow : 10^(n+1)=10*10^n := Nat.pow_succ'
  have step : a*10^(n+1)+b+D.s a+D.s b+drift n = i*10^(n+1)+v := by
    have d : D.s (a*10^(n+1)+b) = D.s a+D.s b := D.prefixSum a _ _ start
    unfold Radix.T Radix.F at hit
    rw [d,← Nat.add_assoc] at hit
    exact hit
  unfold drift at step
  have lt : a < i := by
    by_cases front : i ≤ a
    · have := Nat.mul_le_mul_right (10^(n+1)) front;omega
    omega
  by_cases next : i = a+1
  · subst i;rw [Nat.succ_mul a] at step
    exact along roof (by omega) old low (by omega)
  have mul := Nat.mul_le_mul_right (10^(n+1)) (show a+1+1 ≤ i by omega)
  rw [Nat.succ_mul,Nat.succ_mul] at mul
  have da : D.s a≤9*(n+1) := D.lowDigits _ a (by change a<10^(n+1);omega)
  have db : D.s b≤9*(n+1) := D.lowDigits _ b start
  have := roof.low (10^(n+1)-i)
  left;omega

theorem follow (hn : 22 ≤ n) (roof : Roof n f) (start : u≤10^(n+1)+9*(n+1)+7)
    (time : i≤10^(n+1)) (low : v<3*10^n)
    (hit : D.Reaches (drift n) u (i*10^(n+1)+v)) : History n f i v := by
  obtain ⟨k,g⟩ := hit
  induction k generalizing i v with
  | zero =>
    change u = i*10^(n+1)+v at g
    by_cases first : i=0
    · exact .inr ⟨i,_,.inl first,.start (by omega)⟩
    have := Nat.le_mul_of_pos_left (10^(n+1)) (by omega : 0 < i)
    have := roof.low (10^(n+1)-i)
    left;omega
  | succ k ih =>
    rw [Radix.iter_add _ k 1] at g
    let z := Radix.iter (D.T (drift n)) k u
    let a := z/10^(n+1)
    let b := z%10^(n+1)
    have pos : 0<10^(n+1) := D.pow_pos _
    have e : z = a*10^(n+1)+b := by unfold a b;rw [Nat.mul_comm,Nat.div_add_mod]
    have cap : b<10^(n+1) := Nat.mod_lt _ pos
    change D.T (drift n) z=_ at g
    rw [e] at g
    apply transfer hn roof time low cap _ g
    intro small
    have le : a ≤ i := by
      by_cases bad : i < a
      · have := Nat.mul_le_mul_right (10^(n+1)) bad
        rw [Nat.succ_mul] at this
        have pow : 10^(n+1)=10*10^n := Nat.pow_succ'
        unfold Radix.T Radix.F at g;omega
      omega
    exact ih (by omega) small e

theorem backTag (p : Strip n i x j y) (tag : Tag 0 6 j y) : Tag 0 6 i x := by
  induction p with
  | start => exact tag
  | @step t v z past eq _ ih =>
    apply ih
    have := residue v
    have := residue t
    unfold Tag at *
    split at tag <;> split <;> omega

theorem separation : ∃ L, ∀ n ≥ L, ∀ u v, u≤10^(n+1)+9*(n+1)+7 →
    D.Reaches (drift n) u (10^(n+1)*10^(n+1)+v) → v%9=3 →
    v≤11*(n+1) ∨ 10^n ≤ v := by
  obtain ⟨L,g⟩ := roofs
  refine ⟨L+22,?_⟩
  intro n hn u v low path lab
  by_cases ok : 10^n ≤ v
  · exact .inr ok
  obtain ⟨f,roof⟩ := g n (by omega)
  rcases follow (by omega) roof low (Nat.le_refl _) (by omega) path with
    small|⟨j,z,init,p⟩
  · exact .inl (Nat.le_trans small (roof.high _))
  have tag : Tag 0 6 (10^(n+1)) (3*10^n-1-v) := by
    have := power n
    rw [Tag,Nat.pow_succ',if_pos (by omega : 10*10^n%2=0)];omega
  have b := p.squeeze (by omega) (backTag p tag) init
  have : 10^n=10*10^(n-1) := by rw [← Nat.pow_succ',show (n-1).succ = n by omega]
  omega

end Front
end Classification.Decimal.PairCycle

-- Classification.Decimal.PairCycle.Sort.Defs
namespace Classification.Decimal.PairCycle.Sort
open Clock

def Signed (c p i : Nat) (w : Int) :=
  (p=3 ∨ p=6) ∧ (w-(i:Int)+c-1)%9 = if i%2=0 then (p:Int) else 9-(p:Int)

structure Scale (h : Nat) (f : Nat → Nat) : Prop where
  big : 96 ≤ h
  low : ∀ t, 9*h+7 ≤ f t
  high : ∀ t, f t≤11*h
  next : ∀ t x, x ≤ f (t+1) → x+D.s x+7 ≤ f t+D.s t

structure State (h : Nat) (f : Nat → Nat) (c p i : Nat) (w : Int) : Prop where
  coeff : c≤1
  time : i≤10^h
  top : w<((10^h:Nat):Int)
  floor : -1-w≤(f (10^h-1-i):Int)
  endFloor : i=10^h → -1-w≤((9*h+7:Nat):Int)
  tag : Signed c p i w

def point (h c i : Nat) (w : Int) :=
  (11-c)*10^(h+h)+pos D h i w

def Walk (h c i : Nat) (w : Int) (j : Nat) (z : Int) :=
  D.Reaches (10^h-9*h-2) (point h c i w) (point h c j z)

variable {h c p i j k : Nat} {w z v : Int} {f : Nat → Nat}

theorem Walk.refl (h c i w) : Walk h c i w i w := D.reachRefl _ _

theorem Walk.trans (a : Walk h c i w j z) (b : Walk h c j z k v) :
    Walk h c i w k v := D.reachTrans a b

theorem State.valid (s : Scale h f) (g : State h f c p i w) : Valid D h w := by
  have := s.high (10^h-1-i)
  have := g.floor
  have : 300*h+600<10^h := Reverse.growth D _ (by have := s.big;omega)
  exact ⟨by change -((10^h:Nat):Int) ≤ w;omega,g.top⟩

theorem Signed.tag (a : Signed c p i w) (pos : 0 ≤ w) : Tag c p i w.toNat := by
  unfold Tag
  obtain ⟨_,t⟩ := a
  split at t <;> split <;> omega

theorem scales : ∃ L, ∀ h ≥ L, ∃ f, Scale h f := by
  obtain ⟨T,g⟩ := Front.roofs
  refine ⟨T+96,?_⟩
  intro h hh
  obtain ⟨n,rfl⟩ : ∃ n, h = n+1 := ⟨h-1,by omega⟩
  obtain ⟨f,b⟩ := g n (by omega)
  exact ⟨f,by omega,b.low,b.high,b.next⟩

end Classification.Decimal.PairCycle.Sort

-- Classification.Decimal.PairCycle.Sort.Early
namespace Classification.Decimal.PairCycle.Sort
open Clock

def Advance (h : Nat) (f : Nat → Nat) :=
  ∀ {c p i : Nat} {w : Int}, State h f c p i w → i<10^h →
    trial D h c i w<((10^h:Nat):Int) →
    State h f c p (i+1) (trial D h c i w) ∧ Walk h c i w (i+1) (trial D h c i w)

private theorem initialReady {c p i : Nat} {w : Int} (mode : Mode c p)
    (tag : Signed c p i w) (nonneg : 0 ≤ w) (time : i≤1) :
    PairCycle.Ready c p i w.toNat := by
  have t := tag.tag nonneg
  unfold PairCycle.Ready
  unfold Tag at t
  unfold Mode at mode
  split at t <;> omega

theorem early {h c p : Nat} {w : Int} {f : Nat → Nat} (s : Scale h f)
    (adv : Advance h f) (g : State h f c p 0 w) (mode : Mode c p) :
    ∃ i x : Nat, i≤2 ∧ x ≤ w.toNat+9*h+1 ∧ State h f c p i (x:Nat) ∧ Walk h c 0 w i (x:Nat) ∧
      PairCycle.Ready c p i x := by
  by_cases ok : 0 ≤ w
  · refine ⟨0,w.toNat,by decide,by omega,?_,?_,initialReady mode g.tag ok (by decide)⟩
    · rw [Int.toNat_of_nonneg ok];exact g
    rw [Int.toNat_of_nonneg ok];exact Walk.refl _ _ _ _
  have hh := s.big
  have big : 300*h+600<10^h := Reverse.growth D _ (by omega)
  have := g.floor
  have := s.high (10^h-1-0)
  have coeff := g.coeff
  have d := Speed.shortDigits (by omega : 64 ≤ h) (by omega : (-1-w).toNat≤81*h)
  let z := trial D h c 0 w
  have eq : z = w+(9*h:Nat)+(c:Nat)-D.s (-1-w).toNat-1 := by
    unfold z
    rw [trial,if_neg ok,show D.s (0+1)=1 from D.small 1 (by decide)]
    rfl
  obtain ⟨gs,path⟩ := adv g (by omega) (by change z<((10^h:Nat):Int);omega)
  by_cases next : 0 ≤ z
  · refine ⟨1,z.toNat,by decide,by omega,?_,?_,initialReady mode gs.tag next (by decide)⟩
    · rw [Int.toNat_of_nonneg next];exact gs
    rw [Int.toNat_of_nonneg next];exact path
  have d' := Speed.shortDigits (by omega : 64 ≤ h) (by omega : (-1-z).toNat≤81*h)
  let y := trial D h c 1 z
  have eq' : y = z+(9*h:Nat)+(c:Nat)-D.s (-1-z).toNat-2 := by
    unfold y
    rw [trial,if_neg next,show D.s (1+1)=2 from D.small 2 (by decide)]
    rfl
  obtain ⟨last,past⟩ := adv gs (by omega) (by change y<((10^h:Nat):Int);omega)
  refine ⟨2,y.toNat,by decide,by omega,?_,?_,by unfold PairCycle.Ready;omega⟩
  · rw [Int.toNat_of_nonneg (by omega : 0 ≤ y)];exact last
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ y)]
  exact path.trans past

theorem earlyHit {h v : Nat} {f : Nat → Nat} (s : Scale h f) (adv : Advance h f)
    (g : State h f 1 6 0 ((10^h:Nat)-1-(v:Int))) (small : v≤11*h) :
    ∃ i w, i≤1 ∧ State h f 1 6 i w ∧ Walk h 1 0 ((10^h:Nat)-1-(v:Int)) i w ∧
      (10^h:Nat) ≤ trial D h 1 i w := by
  have hh := s.big
  have big : 300*h+600<10^h := Reverse.growth D _ (by omega)
  have gain (x : Int) (top : x<((10^h:Nat):Int))
      (near : ((10^h:Nat):Int) ≤ x+((12*h:Nat):Int)) : 8*h ≤ D.s x.toNat := by
    let r := 10^h-1-x.toNat
    have d := Speed.shortDigits (by omega : 64 ≤ h) (by unfold r;omega : r≤81*h)
    have e : D.s (10^h-1-r)+D.s r=9*h := D.complement h r (by change r<10^h;unfold r;omega)
    rw [show 10^h-1-r = x.toNat by unfold r;omega] at e
    omega
  let w : Int := (10^h:Nat)-1-(v:Int)
  have d := gain w g.top (by unfold w;omega)
  let z := trial D h 1 0 w
  by_cases hit : ((10^h:Nat):Int) ≤ z
  · exact ⟨0,w,by decide,g,Walk.refl _ _ _ _,hit⟩
  obtain ⟨next,path⟩ := adv g (by omega) (by change z<((10^h:Nat):Int);omega)
  have e : z = w+D.s w.toNat+1 := by
    unfold z
    rw [trial,if_pos (by unfold w;omega),D.s_zero]
    omega
  have upper : z<((10^h:Nat):Int) := by omega
  have near : ((10^h:Nat):Int) ≤ z+((3*h:Nat):Int) := by unfold w at e d;omega
  have d' := gain z upper (by omega)
  refine ⟨1,z,by decide,next,path,?_⟩
  rw [trial,if_pos (by omega),show D.s 1=1 from D.small 1 (by decide)]
  omega

end Classification.Decimal.PairCycle.Sort

-- Classification.Decimal.PairCycle.Sort.Move
namespace Classification.Decimal.PairCycle.Sort
open Clock

private theorem prefixGain {c n x : Nat} (hc : c≤1) (lim : x<2*10^n) :
    D.s ((11-c)*10^n+x)+c = D.s x+2 := by
  by_cases small : x<10^n
  · have digits : D.s ((11-c)*10^n+x) = D.s (11-c)+D.s x := D.prefixSum _ n _ small
    rw [digits,Ascend.digit (by omega : 11-c<100)]
    unfold Ascend.sum;omega
  let r := x-10^n
  have rem : r<10^n := by unfold r;omega
  have split : x=1*10^n+r := by unfold r;omega
  have next : (11-c)*10^n+x=(11-c+1)*10^n+r := by rw [Nat.succ_mul];omega
  have digits : D.s ((11-c+1)*10^n+r) = D.s (11-c+1)+D.s r := D.prefixSum _ n _ rem
  have localSum : D.s (1*10^n+r) = D.s 1+D.s r := D.prefixSum _ n _ rem
  rw [next,digits,split,localSum,D.small 1 (by decide),Ascend.digit (by omega : 11-c+1<100)]
  unfold Ascend.sum;omega

theorem walkMove {h c p i j : Nat} {w z : Int} {f : Nat → Nat}
    (s : Scale h f) (g : State h f c p i w) (lt : i<10^h)
    (a : Move D h c i w j z) : Walk h c i w j z := by
  have hc := g.coeff
  have big : 300*h+600<10^h := Reverse.growth D _ (by have := s.big;omega)
  have eq : (pos D h i w:Int)=((i+1)*10^h:Nat)-1-w := posEq D i g.top
  have low : -((10^h:Nat):Int) ≤ w := (g.valid s).1
  have lim : pos D h i w<2*10^(h+h) := by
    have bound : (i+1)*10^h≤10^h*10^h := Nat.mul_le_mul_right (10^h) lt
    have := Nat.le_mul_of_pos_left (10^h) (by omega : 0<10^h)
    rw [Nat.pow_add];omega
  have gain := prefixGain hc lim
  have rule := moveStep D (by change 9*h+c≤10^h;omega) a
  refine ⟨1,?_⟩
  change D.T _ (point h c i w) = point h c j z
  unfold point
  rw [← rule]
  unfold ZeroCycle.Short.Radix.T ZeroCycle.Short.Radix.F
  change _=_+(pos D h i w+D.s (pos D h i w)+(10^h-9*h-c))
  omega

theorem boundaryPoint {h c : Nat} {w : Int} (pos : 1 ≤ c) (top : w<((10^h:Nat):Int))
    (hc : c≤1) : point h c (10^h) w = point h (c-1) 0 w := by
  have left : (Clock.pos D h (10^h) w:Int)=((10^h+1)*10^h:Nat)-1-w := posEq D _ top
  have right : (Clock.pos D h 0 w:Int)=((0+1)*10^h:Nat)-1-w := posEq D _ top
  rw [Nat.succ_mul] at left
  rw [show 0+1=1 from rfl,Nat.one_mul] at right
  unfold point
  rw [show 11-(c-1)=11-c+1 by omega,Nat.succ_mul,Nat.pow_add]
  omega

end Classification.Decimal.PairCycle.Sort

-- Classification.Decimal.PairCycle.Sort.Step
namespace Classification.Decimal.PairCycle.Sort
open Clock

variable {h c p i : Nat} {w : Int} {f : Nat → Nat}

private theorem signedTrial (tag : Signed c p i w) :
    Signed c p (i+1) (trial D h c i w) := by
  have e : (trial D h c i w-((i+1:Nat):Int)+c-1)%9=
      2*((w-i+c-1)%9)%9 := by
    rw [trial]
    split
    · have := residue w.toNat
      have := residue i
      omega
    change (w+(9*h:Nat)+c-D.s (-1-w).toNat-D.s (i+1)-((i+1:Nat):Int)+c-1)%9=_
    have := residue (-1-w).toNat
    have := residue (i+1)
    omega
  obtain ⟨mode,a⟩ := tag
  refine ⟨mode,?_⟩
  rw [e,a]
  split <;> split <;> omega

private theorem floorTrial (s : Scale h f) (g : State h f c p i w) (lt : i<10^h) :
    -1-trial D h c i w≤(f (10^h-1-(i+1)):Int) ∧
    (i+1=10^h → -1-trial D h c i w≤((9*h+7:Nat):Int)) := by
  have low := s.low (10^h-1-(i+1))
  by_cases pos : 0 ≤ w
  · rw [trial,if_pos pos]
    have : D.s i≤9*h := D.lowDigits h _ lt
    omega
  have bound := g.floor
  let x := (-1-w).toNat
  have hx : x ≤ f (10^h-1-i) := by unfold x;omega
  have eq : -1-trial D h c i w=(x:Int)+D.s x+D.s (i+1)-(9*h:Nat)-c := by
    rw [trial,if_neg pos]
    change -1-(w+(9*h:Nat)+c-D.s x-D.s (i+1))=_
    unfold x;omega
  rw [eq]
  by_cases last : i+1=10^h
  · have := s.high (10^h-1-i)
    have small := Speed.shortDigits (by have := s.big;omega : 64 ≤ h) (by omega : x≤81*h)
    have cost : D.s (i+1)=1 := by rw [last];exact D.powSum _
    omega
  let t := 10^h-1-(i+1)
  have clock : D.s t+D.s (i+1)=9*h := D.complement h _ (by change i+1<10^h;omega)
  rw [show 10^h-1-i = t+1 by unfold t;omega] at hx
  have := s.next t x hx
  change _≤(f t:Int) ∧ _
  omega

theorem advance (s : Scale h f) (g : State h f c p i w) (lt : i<10^h)
    (small : trial D h c i w<((10^h:Nat):Int)) :
    State h f c p (i+1) (trial D h c i w) := by
  have b := floorTrial s g lt
  exact ⟨g.coeff,lt,small,b.1,b.2,signedTrial g.tag⟩

theorem repeatRow (s : Scale h f) (g : State h f c p i w) (lt : i<10^h)
    (hit : (10^h:Nat) ≤ trial D h c i w) :
    State h f c (9-p) i (trial D h c i w-(10^h:Nat)) := by
  have big : 300*h+600<10^h := Reverse.growth D _ (by have := s.big;omega)
  have fit : 9*h+c≤10^h := by have := g.coeff;omega
  have small := (repeatSmall D fit (State.valid s g) hit).2.2.2.2
  refine ⟨g.coeff,g.time,small,by omega,by intro;omega,?_⟩
  obtain ⟨a,b⟩ := signedTrial (h:= h) g.tag
  have := power h
  refine ⟨by omega,?_⟩
  split at b <;> split <;> omega

theorem switch {h p : Nat} {w : Int} {f : Nat → Nat} (s : Scale h f)
    (g : State h f 1 p (10^h) w) : State h f 0 p 0 w := by
  have endp := g.endFloor rfl
  have := s.low (10^h-1-0)
  have pos : 0<10^h := D.pow_pos _
  refine ⟨by decide,Nat.zero_le _,g.top,by omega,by intro;omega,?_⟩
  have even : 10^h%2=0 := by
    rw [show 10^h=10*10^(h-1) by rw [← Nat.pow_succ',show (h-1).succ = h by have := s.big;omega]]
    omega
  obtain ⟨a,b⟩ := g.tag
  rw [if_pos even] at b
  have := power h
  exact ⟨a,by rw [if_pos (by decide : 0%2=0)];omega⟩

end Classification.Decimal.PairCycle.Sort

-- Classification.Decimal.PairCycle.Sort.Size
namespace Classification.Decimal.PairCycle.Sort
open Clock
open Envelope (Track)

def floor (h : Nat) := 10^(h/10)
def cut (h : Nat) := 10^(2*(h/10)+10)
def peak (h : Nat) := 2*10^(h/10+4)

variable {h c p i j x y : Nat} {w : Int} {f : Nat → Nat}

theorem ample (s : Scale h f) :
    11*h+10 ≤ floor h ∧ floor h ≤ peak h ∧ peak h<10^(h/5) ∧ 10^(h/5)<10^h ∧
    2*floor h+(9*h+1)*cut h<10^(h-1) := by
  have hh := s.big
  let b := h/10
  have fit : 9 ≤ b ∧ h≤10*b+9 ∧ b+4 < h/5 ∧ 3*b+11 ≤ h-1 := by unfold b;omega
  have size : 300*b+600<10^b := Reverse.growth D _ (by omega)
  have bigger : 10^b≤10^(b+4) := D.pow_mono (by omega : b ≤ b+4)
  have small : 2*10^(b+4)<10^(h/5) := D.double (by omega : b+4 < h/5)
  have big : 10^(h/5)<10^h := D.powStrict (by omega : h/5 < h)
  have count := Nat.mul_le_mul_right (cut h) (by omega : 9*h+1≤10^b)
  have e : 10^b*cut h=10^(3*b+10) := by
    unfold cut;rw [← Nat.pow_add,show b+(2*(h/10)+10)=3*b+10 by unfold b;omega]
  rw [e] at count
  have : 10^b≤10^(3*b+10) := D.pow_mono (by omega : b≤3*b+10)
  have lim : 10^(3*b+11)≤10^(h-1) := D.pow_mono (by omega : 3*b+11 ≤ h-1)
  rw [show 10^(3*b+11)=10*10^(3*b+10) from Nat.pow_succ'] at lim
  change 11*h+10≤10^b ∧ 10^b≤2*10^(b+4) ∧ 2*10^(b+4)<10^(h/5) ∧
    10^(h/5)<10^h ∧ 2*10^b+(9*h+1)*cut h<10^(h-1)
  omega

theorem gain (g : State h f c p i w) :
    (trial D h c i w).toNat ≤ w.toNat+(9*h+1) := by
  have top := g.top
  have := g.coeff
  have pos : 0<10^h := D.pow_pos _
  have : D.s w.toNat≤9*h := D.lowDigits h _ (by change _<10^h;omega)
  rw [trial];split
  · omega
  change (w+(9*h:Nat)+c-D.s (-1-w).toNat-D.s (i+1)).toNat≤_
  omega

def OnTime (h c i : Nat) := c=0 ∨ cut h ≤ i

theorem bounded (s : Scale h f) (hc : c≤1) (t : OnTime h c i) (hi : j≤10^h)
    (low : x ≤ floor h) (tag : Stamp 3 c 0 i x) (q : Track c 0 i x j y) :
    y ≤ peak h ∧ (j=10^h → y ≤ floor h) := by
  have hh := s.big
  rcases t with e|e
  · subst c
    exact longFloor (by omega : 3 ≤ h/10) (by omega : 2*(h/10)+10 ≤ h) (.inl rfl) hi low tag q
  exact late (by omega : 3 ≤ h/10) (Nat.le_refl (2*(h/10)+10)) (by omega)
    (.inl ⟨rfl,by omega⟩) e hi low tag q

end Classification.Decimal.PairCycle.Sort

-- Classification.Decimal.PairCycle.Sort.Repeat
namespace Classification.Decimal.PairCycle.Sort
open Clock

variable {h c p i j k x y : Nat} {w z v : Int} {f : Nat → Nat}

theorem advancing (s : Scale h f) : Advance h f := by
  intro c p i w g lt small
  exact ⟨advance s g lt small,walkMove s g lt (.advance (g.valid s) small)⟩

def Reset (h : Nat) (f : Nat → Nat) (c p i : Nat) (w : Int) (j : Nat) :=
  j<10^h ∧ ∃ x : Nat, x≤9*h+1 ∧ State h f c (9-p) j (x:Nat) ∧ Walk h c i w j (x:Nat)

theorem reset (s : Scale h f) (g : State h f c p i w) (lt : i<10^h)
    (hit : (10^h:Nat) ≤ trial D h c i w) : Reset h f c p i w i := by
  have co := g.coeff
  have := ample s
  have fit : 9*h+c≤10^h := by omega
  have small := repeatSmall D fit (g.valid s) hit
  let v := trial D h c i w-(10^h:Nat)
  have low : 0 ≤ v := small.2.1
  have hi : v<((9*h+c:Nat):Int) := small.2.2.1
  refine ⟨lt,v.toNat,by omega,?_⟩
  rw [Int.toNat_of_nonneg low]
  exact ⟨repeatRow s g lt hit,walkMove s g lt (.repeatRow (g.valid s) hit)⟩

theorem Reset.prepend (path : Walk h c i w j z) (a : Reset h f c p j z k) :
    Reset h f c p i w k := by
  obtain ⟨lt,x,sm,b,r⟩ := a
  exact ⟨lt,x,sm,b,path.trans r⟩

def Delayed (h i : Nat) (w : Int) := 10^h ≤ w.toNat+(9*h+1)+(i+1)*(9*h+1)

theorem slow (s : Scale h f) (room : w.toNat+10^(h-1)≤10^h) (g : Delayed h i w) :
    cut h ≤ i := by
  by_cases early : i < cut h
  · have := Nat.mul_le_mul_left (9*h+1) early
    rw [Nat.mul_comm (9*h+1) (i+1)] at this
    have := ample s
    unfold Delayed at g
    omega
  omega

theorem force (s : Scale h f) (g : State h f c p i (x:Nat))
    (mode : Mode c p) (ready : PairCycle.Ready c p i x)
    (small : x ≤ w.toNat+(9*h+1)+i*(9*h+1)) :
    ∃ t, Reset h f c p i (x:Nat) t ∧ Delayed h t w := by
  have tag := g.tag.tag (by omega)
  rw [Int.toNat_natCast] at tag
  have div : 100 ∣ 10^h := Nat.pow_dvd_pow 10 (by have := s.big;omega : 2 ≤ h)
  obtain ⟨j,y,time,high,path⟩ := PairCycle.exit mode tag div g.time ready
  clear tag ready
  induction path with
  | refl => have := g.top;omega
  | @step t a b k z eq tail ih =>
    have := tail.order
    have lt : t<10^h := by omega
    have rule : trial D h c t a=(b:Int) := by
      rw [trial,if_pos (by omega),Int.toNat_natCast];omega
    have step := gain g
    rw [rule,Int.toNat_natCast,Int.toNat_natCast] at step
    have bound : b ≤ w.toNat+(9*h+1)+(t+1)*(9*h+1) := by rw [Nat.succ_mul t];omega
    by_cases hit : 10^h ≤ b
    · exact ⟨t,reset s g lt (by rw [rule];omega),by unfold Delayed;omega⟩
    obtain ⟨next,q⟩ := advancing s g lt (by rw [rule];omega)
    rw [rule] at next q
    obtain ⟨i,r,d⟩ := ih next bound time high
    exact ⟨i,r.prepend q,d⟩

theorem firstReset (s : Scale h f) (g : State h f c p 0 w) (mode : Mode c p) :
    ∃ j, Reset h f c p 0 w j ∧ Delayed h j w := by
  obtain ⟨i,x,_,cap,a,path,ready⟩ := early s (advancing s) g mode
  obtain ⟨j,r,d⟩ := force (w:= w) s a mode ready (by omega)
  exact ⟨j,r.prepend path,d⟩

theorem finishOrReset {i : Nat} {z : Int} (s : Scale h f) (g : State h f c p i z)
    (low : z.toNat ≤ w.toNat+(9*h+1)+i*(9*h+1)) :
    (∃ y, State h f c p (10^h) y ∧ Walk h c i z (10^h) y) ∨
    (∃ j, Reset h f c p i z j ∧ Delayed h j w) := by
  by_cases e : i=10^h
  · subst i;exact .inl ⟨z,g,Walk.refl _ _ _ _⟩
  have lt : i<10^h := by have := g.time;omega
  have := gain g
  have cap : (trial D h c i z).toNat ≤ w.toNat+(9*h+1)+(i+1)*(9*h+1) := by
    rw [Nat.succ_mul i];omega
  by_cases hit : (10^h:Nat) ≤ trial D h c i z
  · exact .inr ⟨i,reset s g lt hit,by unfold Delayed;omega⟩
  obtain ⟨b,q⟩ := advancing s g lt (by omega)
  rcases finishOrReset s b cap with ⟨y,next,r⟩|⟨j,r,d⟩
  · exact .inl ⟨y,next,q.trans r⟩
  exact .inr ⟨j,r.prepend q,d⟩
termination_by 10^h-i
decreasing_by omega

end Classification.Decimal.PairCycle.Sort

-- Classification.Decimal.PairCycle.Sort.Calm
namespace Classification.Decimal.PairCycle.Sort
open Clock
open Envelope (Track)

variable {h c p i j x y : Nat} {w z : Int} {f : Nat → Nat}

def Small (h c i : Nat) (w : Int) :=
  0 ≤ w → ∃ k x, OnTime h c k ∧ x ≤ floor h ∧ Stamp 3 c 0 k x ∧ Track c 0 k x i w.toNat

theorem beginSmall (g : State h f c 3 i w) (ready : OnTime h c i) (lo : w.toNat ≤ floor h) :
    Small h c i w := by
  intro pos
  exact ⟨i,w.toNat,ready,lo,ofTag (.inl rfl) (g.tag.tag pos),.start⟩

theorem nextSmall (s : Scale h f) (g : State h f c 3 i w)
    (ready : OnTime h c i) (low : Small h c i w) (lt : i<10^h) :
    ∃ z, State h f c 3 (i+1) z ∧ Walk h c i w (i+1) z ∧ Small h c (i+1) z := by
  let z := trial D h c i w
  have size := ample s
  by_cases good : 0 ≤ w
  · obtain ⟨k,x,t,a,b,p⟩ := low good
    have eq : z = w+D.s w.toNat+(c:Nat)-D.s i := by
      unfold z;rw [trial,if_pos good]
    have path (high : 0 ≤ z) : Track c 0 k x (i+1) z.toNat := by
      apply Track.step p (by omega)
      have := residue w.toNat
      have := residue i
      unfold Envelope.phase;omega
    have lim : z<((10^h:Nat):Int) := by
      by_cases high : 0 ≤ z
      · have := (bounded s g.coeff t lt a b (path high)).1;omega
      omega
    obtain ⟨h',q⟩ := advancing s g lt lim
    exact ⟨z,h',q,fun high => ⟨k,x,t,a,b,path high⟩⟩
  have := gain g
  have cap : z.toNat ≤ floor h := by unfold z;omega
  obtain ⟨h',q⟩ := advancing s g lt (by change z<((10^h:Nat):Int);omega)
  exact ⟨z,h',q,beginSmall h' (by unfold OnTime at *;omega) cap⟩

theorem finishSmall {i : Nat} {w : Int} (s : Scale h f) (g : State h f c 3 i w)
    (ready : OnTime h c i) (low : Small h c i w) :
    ∃ z, State h f c 3 (10^h) z ∧ Walk h c i w (10^h) z ∧ z.toNat ≤ floor h := by
  by_cases e : i=10^h
  · subst i
    refine ⟨w,g,Walk.refl _ _ _ _,?_⟩
    by_cases pos : 0 ≤ w
    · obtain ⟨k,x,t,a,b,p⟩ := low pos
      exact (bounded s g.coeff t (Nat.le_refl _) a b p).2 rfl
    omega
  have lt : i<10^h := by have := g.time;omega
  obtain ⟨z,h',r,b⟩ := nextSmall s g ready low lt
  obtain ⟨v,t,q,lim⟩ := finishSmall s h' (by unfold OnTime at *;omega) b
  exact ⟨v,t,r.trans q,lim⟩
termination_by 10^h-i
decreasing_by omega

theorem zero (s : Scale h f) (g : State h f 0 p 0 w) (entry : p=3 → w.toNat ≤ floor h) :
    ∃ z, State h f 0 3 (10^h) z ∧ Walk h 0 0 w (10^h) z ∧ z.toNat ≤ floor h := by
  rcases g.tag.1 with e|e
  · subst p
    exact finishSmall s g (.inl rfl) (beginSmall g (.inl rfl) (entry rfl))
  subst p
  obtain ⟨j,⟨_,x,lo,h',path⟩,_⟩ := firstReset s g (by unfold Mode;decide)
  have b : (x:Nat) ≤ floor h := by have := ample s;omega
  obtain ⟨z,v,r,cap⟩ := finishSmall s h' (.inl rfl) (beginSmall h' (.inl rfl) b)
  exact ⟨z,v,path.trans r,cap⟩

end Classification.Decimal.PairCycle.Sort

-- Classification.Decimal.PairCycle.Sort.One
namespace Classification.Decimal.PairCycle.Sort
open Clock

variable {h p i j x y v : Nat} {w z : Int} {f : Nat → Nat}

def Arrive (h : Nat) (f : Nat → Nat) (i : Nat) (w : Int) :=
  ∃ p z, State h f 1 p (10^h) z ∧ Walk h 1 i w (10^h) z ∧ (p=3 → z.toNat ≤ floor h)

theorem Arrive.prepend (q : Walk h 1 i w j z) (g : Arrive h f j z) :
    Arrive h f i w := by
  obtain ⟨p,v,a,r,c⟩ := g
  exact ⟨p,v,a,q.trans r,c⟩

theorem lateThree (s : Scale h f) (g : State h f 1 3 i (x:Nat))
    (late : cut h ≤ i) (lo : x≤9*h+1) : Arrive h f i x := by
  have low : Small h 1 i (x:Nat) := beginSmall g (.inr late) (by have := ample s;omega)
  obtain ⟨z,a,r,lim⟩ := finishSmall s g (.inr late) low
  exact ⟨3,z,a,r,fun _ => lim⟩

theorem six (s : Scale h f) (g : State h f 1 6 i (x:Nat)) (lo : x≤9*h+1) :
    Arrive h f i x := by
  rcases finishOrReset (w:=(x:Int)) s g (by omega) with ⟨z,a,q⟩|⟨j,⟨_,v,b,c,r⟩,d⟩
  · exact ⟨6,z,a,q,by omega⟩
  have gap : (x:Int).toNat+10^(h-1)≤10^h := by
    have := ample s
    rw [show 10^h=10*10^(h-1) by rw [← Nat.pow_succ',show (h-1).succ = h by have := s.big;omega]]
    omega
  exact (lateThree s c (slow s gap d) b).prepend r

theorem earlyThree (s : Scale h f) (g : State h f 1 3 i (x:Nat))
    (time : i≤1) : Arrive h f i x := by
  have a := g.tag.tag (by omega)
  rw [Int.toNat_natCast] at a
  have ready : Ready 1 3 i x := by
    unfold Ready Tag at *
    split at a <;> omega
  obtain ⟨_,⟨_,y,low,t,path⟩,_⟩ := force (w:=(x:Int)) s g (by unfold Mode;decide) ready (by omega)
  exact (six s t low).prepend path

theorem one (s : Scale h f) (g : State h f 1 p 0 ((10^h:Nat)-1-(v:Int)))
    (sep : p=6 → v≤11*h ∨ 10^(h-1) ≤ v) :
    Arrive h f 0 ((10^h:Nat)-1-(v:Int)) := by
  rcases g.tag.1 with e|e
  · subst p
    obtain ⟨j,⟨_,x,lo,a,q⟩,_⟩ := firstReset s g (by unfold Mode;decide)
    exact (six s a lo).prepend q
  subst p
  rcases sep rfl with small|far
  · obtain ⟨i,z,time,t,q,b⟩ := earlyHit s (advancing s) g small
    have lt : i<10^h := by have := ample s;omega
    obtain ⟨_,x,_,a,r⟩ := reset s t lt b
    exact (earlyThree s a time).prepend (q.trans r)
  obtain ⟨j,⟨_,x,lo,a,q⟩,d⟩ := firstReset s g (by unfold Mode;decide)
  have large : 10^(h-1)≤10^h := D.pow_mono (Nat.sub_le h 1)
  exact (lateThree s a (slow s (by omega) d) lo).prepend q

end Classification.Decimal.PairCycle.Sort

-- Classification.Decimal.PairCycle.Sort.First
namespace Classification.Decimal.PairCycle.Sort
open ZeroCycle.Short

private theorem crossing {d k u v : Nat} (small : u<10^k)
    (hit : D.Reaches d u v) (high : 10^k ≤ v) :
    ∃ w, 10^k+w ≤ v ∧ Gate.Cross D k d u w := by
  obtain ⟨n,h⟩ := hit
  induction n generalizing u with
  | zero => change u = v at h;omega
  | succ n ih =>
    let t := D.T d u
    change Radix.iter (D.T d) n t = v at h
    by_cases stay : t<10^k
    · obtain ⟨w,le,x,p,lt,eq⟩ := ih stay h
      exact ⟨w,le,x,D.reachTrans (D.reachStep _ _) p,lt,eq⟩
    have := D.iterLower d t n
    rw [h] at this
    exact ⟨t-10^k,by omega,u,D.reachRefl _ _,small,
      (Nat.add_sub_of_le (show 10^k ≤ t by omega)).symm⟩

private theorem pairLabel {x d y : Nat}
    (label : (x+d)%9=3 ∨ (x+d)%9=6) (hit : D.Reaches d x y) :
    (y+d)%9=3 ∨ (y+d)%9=6 := by
  obtain ⟨n,e⟩ := hit
  have g := table10.invariant D.nontriv (by decide) (by decide) d x n
  rw [Gate.termIter,e] at g
  have key : ∀ r : Fin 9, decLabel r.val=3 ↔ r.val=3 ∨ r.val=6 := by decide
  have iff (t : Nat) : decLabel (t%9)=3 ↔ t%9=3 ∨ t%9=6 :=
    key ⟨_,Nat.mod_lt _ (by decide)⟩
  exact (iff _).mp (g.trans ((iff _).mpr label))

theorem first : ∃ L, ∀ h ≥ L, ∀ x≤9*10^(h+h),
    ((x+(10^h-9*h-2))%9=3 ∨ (x+(10^h-9*h-2))%9=6) →
    ∃ v, v≤10^h+9*h+7 ∧ (v%9=3 ∨ v%9=6) ∧
      (v%9=3 → v≤11*h ∨ 10^(h-1) ≤ v) ∧
      D.Reaches (10^h-9*h-2) x (10*10^(h+h)+v) := by
  obtain ⟨L,sep⟩ := Front.separation
  refine ⟨L+10,?_⟩
  intro h hh x small label
  let d := 10^h-9*h-2
  let H := 10^h+9*h+7
  have grow : 300*h+600<10^h := Reverse.growth D h (by omega)
  have room : H<10^(h+h) := by
    have : 10^(h+1)≤10^(h+h) := D.pow_mono (by omega : h+1 ≤ h+h)
    rw [Nat.pow_succ] at this
    unfold H;omega
  have positive : 0 < d := by unfold d;omega
  obtain ⟨u,low,left⟩ := D.entry (d:= d) (B:= H) (.inl positive) small (by
    intro t ht
    have : D.s t≤9*(h+h+1) := D.lowDigits _ _ (by
      change t<10^(h+h+1);rw [Nat.pow_succ];omega)
    unfold H d;omega)
  have hu := Nat.lt_of_le_of_lt low room
  have nine : D.s 9=9 := D.small _ (by decide)
  obtain ⟨v,lim,right⟩ := D.entry (d:= d+D.s 9) (B:= H) (.inl (by omega))
    (Nat.le_of_lt hu) (by
      intro t ht
      have : D.s t≤9*(h+h) := D.lowDigits _ _ ht
      unfold H d;omega)
  obtain ⟨w,le,cross⟩ := crossing hu right (Nat.le_add_right _ _)
  have reach : D.Reaches d x (10*10^(h+h)+w) := D.reachTrans left (Gate.crossLift D cross)
  have stamp := pairLabel label reach
  have wt := power (h+h)
  have wp := power h
  refine ⟨w,by change w ≤ H;omega,by unfold d at *;omega,?_,reach⟩
  intro lab
  obtain ⟨t,g,_,e⟩ := cross
  have localHit : D.Reaches (d+D.s 9) u (10^(h+h)+w) :=
    D.reachTrans g ⟨1,e⟩
  obtain ⟨n,rfl⟩ : ∃ n, h = n+1 := ⟨h-1,by omega⟩
  rw [show d+D.s 9 = Front.drift n by unfold d Front.drift;omega,Nat.pow_add] at localHit
  exact sep n (by omega) u w low localHit lab

end Classification.Decimal.PairCycle.Sort

-- Classification.Decimal.PairCycle.Sort.Outer
namespace Classification.Decimal.PairCycle.Sort

def LocalMeeting (h : Nat) := ∃ z, z<10^(h+h+2) ∧
  ∀ x≤9*10^(h+h), ((x+(10^h-9*h-2))%9=3 ∨ (x+(10^h-9*h-2))%9=6) →
    D.Reaches (10^h-9*h-2) x z

theorem outer (g : ∀ L, ∃ h ≥ L, LocalMeeting h) (e : Nat) :
    OneLabel 10 e 9 decLabel 3 := by
  intro x y hx hy lx ly
  obtain ⟨h,large,z,small,meet⟩ := g (x+y+e+96)
  let d := 10^h-9*h-2
  let k := h+h+2
  let P := D.ones (d-e)
  let N := P*10^k
  have grow : 300*h+600<10^h := Reverse.growth D h (by omega)
  have drift : d+9*h+2=10^h := by unfold d;omega
  obtain ⟨weight,size,lo⟩ := D.onesSpec (d-e)
  have pe : e+D.s P = d := by unfold P;rw [weight];omega
  have lim : x+y ≤ N := by
    have positive : 0 < P := by unfold P;omega
    have := Nat.le_mul_of_pos_left (10^k) positive
    have : k<10^k := D.grows k
    unfold N k at *;omega
  have budget (i : Nat) (hi : i < N) : D.s i+e≤9*10^(h+h)+1 := by
    have len : i<10^(d-e+k) := by
      rw [Nat.pow_add]
      exact Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_right _ (Nat.le_of_lt size))
    have : D.s i≤9*(d-e+k) := D.lowDigits _ _ len
    have : 10^h≤10^(h+h) := D.pow_mono (by omega : h ≤ h+h)
    unfold k at *;omega
  have reach (u : Nat) (hu : Permitted e u) (le : u ≤ x+y) (label : decLabel ((u+e)%9)=3) :
      ∃ j, term 10 e u j = N+z := by
    obtain ⟨v,hv,path⟩ := D.entry hu (Nat.le_trans le lim) budget
    have mark : decLabel ((v+d)%9)=3 := by
      have place : (N+v+e)%9=(v+(e+D.s P))%9 := Gate.labelPrefix D (by decide) e P k v
      obtain ⟨j,eq⟩ := path
      rw [← pe,← place,← eq,← Gate.termIter,table10.invariant (by decide : 2 ≤ D.b)
        (by decide) (by decide : 9 ∣ D.b-1)]
      exact label
    have cases9 : ∀ r : Fin 9, decLabel r.val=3 → r.val=3 ∨ r.val=6 := by decide
    have localPath := meet v hv (cases9 ⟨(v+d)%9,Nat.mod_lt _ (by decide)⟩ mark)
    change D.Reaches d v z at localPath
    rw [← pe] at localPath
    have lifted : D.Reaches e (N+v) (N+z) := D.prefixReach (L:= k) localPath small
    obtain ⟨j,t⟩ := D.reachTrans path lifted
    exact ⟨j,(Gate.termIter D e u j).trans t⟩
  obtain ⟨j,a⟩ := reach x hx (by omega) lx
  obtain ⟨l,b⟩ := reach y hy (by omega) ly
  exact ⟨j,l,a.trans b.symm⟩

end Classification.Decimal.PairCycle.Sort

-- Classification.Decimal.PairCycle.Sort.FinalStep
namespace Classification.Decimal.PairCycle.Sort

def tick (K e t : Nat) (y : Int) : Int :=
  if 0 ≤ y then y+D.s y.toNat+1-D.s (t-1)
  else y+K+1-D.s (-1-y).toNat-D.s (t-1+e)

def loc (h t : Nat) (y : Int) :=
  (((13*10^(h+h):Nat):Int)-((t*10^h:Nat):Int)+y).toNat

private theorem wordSum {h z v : Nat} (hz : z<10^h) (hv : v<10^h) :
    D.s ((12*10^h+(10^h-1-z))*10^h+v)+D.s z=3+9*h+D.s v := by
  have a : D.s ((12*10^h+(10^h-1-z))*10^h+v) = D.s (12*10^h+(10^h-1-z))+D.s v :=
    D.prefixSum _ h _ hv
  have b : D.s (12*10^h+(10^h-1-z)) = D.s 12+D.s (10^h-1-z) :=
    D.prefixSum _ h _ (by change _<10^h;omega)
  have d : D.s (10^h-1-z)+D.s z=9*h := D.complement h z hz
  have prefixSum : D.s 12=3 := by rw [digEq 12 (by decide)];rfl
  omega

theorem tickStep {h t : Nat} {y : Int} (hh : 96 ≤ h) (lo : 0 < t) (hi : t<10^h)
    (lb : -((10^h:Nat):Int) ≤ y) (ub : y<((10^h:Nat):Int)) :
    D.T (10^h-9*h-2) (loc h t y) = loc h (t-1) (tick (9*h) 1 t y) := by
  have size : 300*h+600<10^h := Reverse.growth D _ (by omega)
  have step : (t-1)*10^h+10^h = t*10^h := by
    rw [← Nat.succ_mul,show (t-1).succ = t by omega]
  have room := Nat.mul_le_mul_right (10^h) hi
  rw [Nat.succ_mul] at room
  have fit : 10^h≤10^h*10^h := Nat.le_mul_of_pos_left _ (by omega)
  have pos : (loc h t y:Int)=((13*10^(h+h):Nat):Int)-((t*10^h:Nat):Int)+y := by
    unfold loc
    rw [Nat.pow_add]
    omega
  unfold ZeroCycle.Short.Radix.T ZeroCycle.Short.Radix.F
  rw [tick]
  split
  next nonneg =>
    have eq : (12*10^h+(10^h-1-(t-1)))*10^h+y.toNat = loc h t y := by
      rw [show 10^h-1-(t-1)=10^h-t by omega,Nat.add_mul,Nat.sub_mul,Nat.mul_assoc]
      rw [Nat.pow_add] at pos
      omega
    have digit := wordSum (by omega : t-1<10^h) (by omega : y.toNat<10^h)
    rw [eq] at digit
    conv => rhs;unfold loc
    omega
  next neg =>
    let z := (-1-y).toNat
    have hz : z<10^h := by unfold z;omega
    have eq : (12*10^h+(10^h-1-t))*10^h+(10^h-1-z) = loc h t y := by
      rw [show 10^h-1-t=10^h-t-1 by omega,Nat.add_mul,Nat.sub_mul,Nat.sub_mul,
        Nat.one_mul,Nat.mul_assoc]
      rw [Nat.pow_add] at pos
      unfold z;omega
    have digit := wordSum hi (by omega : 10^h-1-z<10^h)
    rw [eq] at digit
    have rem : D.s (10^h-1-z)+D.s z=9*h := D.complement h z hz
    rw [show t-1+1 = t by omega]
    conv => rhs;unfold loc
    change D.s (10^h-1-z)+D.s (-1-y).toNat=9*h at rem
    omega

theorem startLoc {h : Nat} {w : Int} (top : w<((10^h:Nat):Int)) :
    point h 0 (10^h) w = loc h (10^h-1) (-1-w) := by
  have p : (Clock.pos D h (10^h) w:Int)=(((10^h+1)*10^h:Nat):Int)-1-w :=
    Clock.posEq D _ top
  rw [Nat.succ_mul] at p
  have pos : 0<10^h := D.pow_pos _
  have fit : 10^h≤10^h*10^h := Nat.le_mul_of_pos_left _ pos
  unfold point loc
  rw [Nat.pow_add,Nat.sub_mul (10^h),Nat.one_mul]
  omega

end Classification.Decimal.PairCycle.Sort

-- Classification.Decimal.PairCycle.Sort.Both
namespace Classification.Decimal.PairCycle.Sort
open Clock

variable {h v x : Nat} {w : Int} {f : Nat → Nat}

theorem entrance (s : Scale h f) (lo : v≤10^h+9*h+7)
    (phase : v%9=3 ∨ v%9=6) (sep : v%9=3 → v≤11*h ∨ 10^(h-1) ≤ v) :
    Arrive h f 0 ((10^h:Nat)-1-(v:Int)) := by
  let p := 9-v%9
  have g : State h f 1 p 0 ((10^h:Nat)-1-(v:Int)) := by
    have := s.low (10^h-1-0)
    have pos : 0<10^h := D.pow_pos _
    refine ⟨by decide,Nat.zero_le _,by omega,by omega,by intro;omega,?_⟩
    have := power h
    unfold Signed p;rw [if_pos (by decide : 0%2=0)];omega
  exact one s g (fun e => sep (by unfold p at e;omega))

theorem align (s : Scale h f) (lo : v≤10^h+9*h+7)
    (phase : v%9=3 ∨ v%9=6) (sep : v%9=3 → v≤11*h ∨ 10^(h-1) ≤ v)
    (hit : D.Reaches (10^h-9*h-2) x (10*10^(h+h)+v)) :
    ∃ z, State h f 0 3 (10^h) z ∧ z.toNat ≤ floor h ∧
      D.Reaches (10^h-9*h-2) x (loc h (10^h-1) (-1-z)) := by
  obtain ⟨p,w,a,r,b⟩ := entrance s lo phase sep
  obtain ⟨z,g,t,cap⟩ := zero s (switch s a) b
  unfold Walk at r t
  rw [boundaryPoint (by decide : 1≤1) a.top (by decide)] at r
  have start : point h 1 0 ((10^h:Nat)-1-(v:Int))=10*10^(h+h)+v := by
    rw [point,show 11-1=10 by decide]
    exact congrArg _ (Clock.start D h v)
  rw [start] at r
  refine ⟨z,g,cap,?_⟩
  rw [← startLoc g.top]
  exact D.reachTrans hit (D.reachTrans r t)

theorem sorted : ∃ L, ∀ h ≥ L, ∀ f, Scale h f → ∀ x≤9*10^(h+h),
    ((x+(10^h-9*h-2))%9=3 ∨ (x+(10^h-9*h-2))%9=6) →
    ∃ z, State h f 0 3 (10^h) z ∧ z.toNat ≤ floor h ∧
      D.Reaches (10^h-9*h-2) x (loc h (10^h-1) (-1-z)) := by
  obtain ⟨L,g⟩ := first
  refine ⟨L,?_⟩
  intro h hh f s x hx lab
  obtain ⟨v,a,b,c,hit⟩ := g h hh x hx lab
  exact align s a b c hit

end Classification.Decimal.PairCycle.Sort

-- Classification.Decimal.PairCycle.Sort.Position
namespace Classification.Decimal.PairCycle.Sort

theorem locBound {h t : Nat} {y : Int} (hh : 96 ≤ h) (hi : t<10^h)
    (lb : -((10^h:Nat):Int) ≤ y) (ub : y<((10^h:Nat):Int)) :
    12*10^(h+h) ≤ loc h t y ∧ loc h t y<10^(h+h+2) := by
  have size : 300*h+600<10^h := Reverse.growth D _ (by omega)
  have room := Nat.mul_le_mul_right (10^h) hi
  rw [Nat.succ_mul,← Nat.pow_add] at room
  unfold loc
  rw [Nat.pow_add 10 (h+h) 2]
  omega

def Phase (t : Nat) (y : Int) :=
  (y-(t:Int)+3)%9 = if t%2=0 then (3:Int) else 6

theorem tickPhase {K e t : Nat} {y : Int} (balance : K%9+1 = e ∨ K%9+1 = e+9)
    (pos : 0 < t) (g : Phase t y) : Phase (t-1) (tick K e t y) := by
  unfold Phase at g ⊢
  rw [tick]
  split
  · have := residue y.toNat
    have := residue (t-1)
    split at g <;> split <;> omega
  have := residue (-1-y).toNat
  have := residue (t-1+e)
  split at g <;> split <;> omega

theorem stampFinal {h t : Nat} {y : Int} (hh : 96 ≤ h) (hi : t<10^h)
    (neg : y<0) (g : Phase t y) :
    Stamp 3 0 1 (10^h-1-t) (-1-y).toNat := by
  have even : 2 ∣ 10^h :=
    Nat.dvd_trans (by decide : 2 ∣ 10^1) (Nat.pow_dvd_pow 10 (by omega))
  have := power h
  refine ⟨.inl rfl,?_⟩
  unfold Phase at g
  unfold Envelope.phase
  split at g <;> split <;> omega

end Classification.Decimal.PairCycle.Sort

-- Classification.Decimal.PairCycle.Sort.Stable
namespace Classification.Decimal.PairCycle.Sort
open Envelope (Track)

def finish (K e : Nat) : Nat → Int → Int
  | 0,y => y
  | t+1,y => finish K e t (tick K e (t+1) y)

structure Stable (h : Nat) (f : Nat → Nat) (t : Nat) (y : Int) : Prop where
  time : t<10^h
  phase : Phase t y
  top : y≤(f t:Int)
  below : y<0 → ∃ i x, x ≤ floor h ∧ Stamp 3 0 1 i x ∧
    Track 0 1 i x (10^h-1-t) (-1-y).toNat

variable {h t u : Nat} {y z : Int} {f : Nat → Nat}

theorem Stable.band (s : Scale h f) (g : Stable h f t y) :
    -((10^(h/5):Nat):Int) ≤ y ∧ y≤((11*h:Nat):Int) := by
  have := s.big
  have := s.high t
  have := g.top
  have size := ample s
  by_cases neg : y<0
  · obtain ⟨i,x,hx,tag,path⟩ := g.below neg
    have lim : (-1-y).toNat ≤ peak h :=
      (longFloor (by omega : 3 ≤ h/10) (by omega : 2*(h/10)+10 ≤ h)
        (.inl rfl) (by omega : 10^h-1-t≤10^h) hx tag path).1
    omega
  omega

theorem Stable.fit (s : Scale h f) (g : Stable h f t y) :
    -((10^h:Nat):Int) ≤ y ∧ y<((10^h:Nat):Int) := by
  have := g.band s
  have := ample s
  omega

theorem startStable (s : Scale h f) (g : State h f 0 3 (10^h) z) (small : z.toNat ≤ floor h) :
    Stable h f (10^h-1) (-1-z) := by
  have top := g.endFloor rfl
  have := s.low (10^h-1)
  have pos : 0<10^h := D.pow_pos _
  have tag := g.tag.2
  have even : 2 ∣ 10^h := Nat.dvd_trans (by decide : 2 ∣ 10^1)
    (Nat.pow_dvd_pow 10 (by have := s.big;omega))
  have ph : Phase (10^h-1) (-1-z) := by
    have := power h
    unfold Phase
    rw [if_pos (by omega : 10^h%2=0)] at tag
    rw [if_neg (by omega : ¬(10^h-1)%2=0)]
    omega
  refine ⟨by omega,ph,by omega,?_⟩
  intro neg
  exact ⟨_,_,by omega,stampFinal s.big (by omega) neg ph,.start⟩

theorem Stable.step (s : Scale h f) (g : Stable h f (t+1) y) :
    Stable h f t (tick (9*h) 1 (t+1) y) := by
  let z := tick (9*h) 1 (t+1) y
  have hi := g.time
  have ph : Phase t z := tickPhase (K:=9*h) (e:=1) (t:= t+1) (by omega) (by omega) g.phase
  have lo := s.low t
  have dig : D.s t≤9*h := D.lowDigits _ _ (by change t<10^h;omega)
  by_cases pos : 0 ≤ y
  · have eq : z = y+D.s y.toNat+1-D.s t := by
      unfold z;rw [tick,if_pos pos,Nat.add_sub_cancel]
    have := g.top
    have := s.next t y.toNat (by omega)
    refine ⟨by omega,ph,by change z≤_;omega,?_⟩
    intro neg
    have := ample s
    change z<0 at neg
    exact ⟨_,_,by omega,stampFinal s.big (by omega) neg ph,.start⟩
  have eq : z = y+(9*h:Nat)+1-D.s (-1-y).toNat-D.s (t+1) := by
    unfold z;rw [tick,if_neg pos,Nat.add_sub_cancel]
  refine ⟨by omega,ph,by change z≤_;omega,?_⟩
  intro neg
  change z<0 at neg
  obtain ⟨i,x,hx,tag,path⟩ := g.below (by omega)
  have clock : D.s (10^h-1-(t+1))+D.s (t+1)=9*h := D.complement _ _ hi
  refine ⟨i,x,hx,tag,?_⟩
  rw [show 10^h-1-t=10^h-1-(t+1)+1 by omega]
  change Track 0 1 i x _ (-1-z).toNat
  apply Track.step path (by omega)
  have prev := (tag.last path).2
  have next := (stampFinal s.big (by omega) neg ph).2
  rw [show 10^h-1-t=10^h-1-(t+1)+1 by omega] at next
  rw [prev,next]
  split <;> split <;> omega

end Classification.Decimal.PairCycle.Sort

-- Classification.Decimal.PairCycle.Sort.Result
-- 在同一尺度上把所有入口送入具有相同相位的有符号递推。
namespace Classification.Decimal.PairCycle.Sort

def U (K : Nat) := 10^(K/18)
def W (K : Nat) := 10^(K/45)

def Sync (K e : Nat) := ∃ z, ∀ y : Int, -(W K:Int) ≤ y → y≤(W K:Int) →
    Phase (U K) y → finish K e (U K) y = z

def Cofinal := ∀ L, ∃ h ≥ L, Sync (9*h) 1

variable {h t u x : Nat} {y z : Int} {f : Nat → Nat}

theorem Stable.run (s : Scale h f) (g : Stable h f t y) (lim : u ≤ t) :
    ∃ v, Stable h f u v ∧ D.Reaches (10^h-9*h-2) (loc h t y) (loc h u v) ∧
      finish (9*h) 1 t y = finish (9*h) 1 u v := by
  induction t generalizing y with
  | zero =>
    rw [show u=0 by omega]
    exact ⟨y,g,D.reachRefl _ _,rfl⟩
  | succ t ih =>
    by_cases e : u = t+1
    · subst u;exact ⟨y,g,D.reachRefl _ _,rfl⟩
    obtain ⟨a,b⟩ := g.fit s
    have step := tickStep s.big (by omega : 0 < t+1) g.time a b
    rw [Nat.add_sub_cancel] at step
    obtain ⟨v,hv,q,last⟩ := ih (g.step s) (by omega)
    exact ⟨v,hv,D.reachTrans ⟨1,step⟩ q,last⟩

theorem commonClock : ∃ L, ∀ h ≥ L, ∀ f, Scale h f → ∀ x≤9*10^(h+h),
    ((x+(10^h-9*h-2))%9=3 ∨ (x+(10^h-9*h-2))%9=6) →
    ∃ y, Stable h f (U (9*h)) y ∧ -(W (9*h):Int) ≤ y ∧ y≤(W (9*h):Int) ∧
      D.Reaches (10^h-9*h-2) x (loc h (U (9*h)) y) := by
  obtain ⟨L,g⟩ := sorted
  refine ⟨L,?_⟩
  intro h hh f s x hx label
  obtain ⟨w,a,b,r⟩ := g h hh f s x hx label
  have lt : U (9*h)<10^h := D.powStrict (by have := s.big;omega : 9*h/18 < h)
  obtain ⟨y,t,q,_⟩ := (startStable s a b).run s (by omega : U (9*h)≤10^h-1)
  have := t.band s
  have := ample s
  have eq : W (9*h)=10^(h/5) := by rw [W,show 9*h/45 = h/5 by omega]
  exact ⟨y,t,by rw [eq];omega,by rw [eq];omega,D.reachTrans r q⟩

theorem meetings (law : Cofinal) : ∀ L, ∃ h ≥ L, LocalMeeting h := by
  obtain ⟨T,g⟩ := commonClock
  obtain ⟨S,e⟩ := scales
  intro L
  obtain ⟨h,hh,z,test⟩ := law (L+S+T)
  obtain ⟨f,s⟩ := e h (by omega)
  have reach (x : Nat) (hx : x≤9*10^(h+h))
      (lab : (x+(10^h-9*h-2))%9=3 ∨ (x+(10^h-9*h-2))%9=6) :
      Stable h f 0 z ∧ D.Reaches (10^h-9*h-2) x (loc h 0 z) := by
    obtain ⟨y,a,lo,hi,p⟩ := g h (by omega) f s x hx lab
    have goal := test y lo hi a.phase
    obtain ⟨v,b,q,last⟩ := a.run s (Nat.zero_le _)
    rw [finish] at last
    rw [← goal,last]
    exact ⟨b,D.reachTrans p q⟩
  have size : 300*h+600<10^h := Reverse.growth D _ (by have := s.big;omega)
  have big : 10^h≤10^(h+h) := D.pow_mono (Nat.le_add_right _ _)
  have start := (reach 4 (by omega) (by have := power h;omega)).1
  have fit := start.fit s
  exact ⟨h,by omega,loc h 0 z,(locBound s.big start.time fit.1 fit.2).2,fun x a b => (reach x a b).2⟩

theorem pair (law : Cofinal) (e : Nat) : OneLabel 10 e 9 decLabel 3 :=
  outer (meetings law) e

end Classification.Decimal.PairCycle.Sort

-- Classification.Decimal.PairCycle.Sync.Bulk
namespace Classification.Decimal.PairCycle.Sync
open PairCycle.Sort

def size (K : Nat) := 10^(K/36)

variable {K e i : Nat} {y : Int}

private theorem room (big : 9998 ≤ K) : K+1 ≤ W K ∧ W K < size K ∧ size K < U K := by
  have grow : 300*(K/45)+600<10^(K/45) := Reverse.growth D _ (by omega)
  exact ⟨by unfold W;omega,D.powStrict (by omega : K/45 < K/36),
    D.powStrict (by omega : K/36 < K/18)⟩

private def Band (K i : Nat) (y : Int) :=
  (-(K:Int)≤2*y ∨ (i:Int)-(W K:Int) ≤ y) ∧
  (y≤(K:Int)+1 ∨ y+i≤(W K:Int))

private theorem bandStep (big : 9998 ≤ K) (small : e≤1)
    (hi : i < size K) (b : Band K i y) :
    Band K (i+1) (tick K e (U K-i) y) := by
  obtain ⟨enough,_,more⟩ := room big
  have iy : i < U K := by omega
  have bound (v : Nat) (le : v ≤ W K) : D.s v≤9*(K/45) :=
    D.lowInclusive (u:= K/45) (by omega) le
  have clk : D.s (U K-i-1)≤9*(K/18) :=
    D.lowInclusive (u:= K/18) (by omega) (by change _ ≤ U K;omega)
  have negClk : D.s (U K-i-1+e)≤9*(K/18) :=
    D.lowInclusive (u:= K/18) (by omega) (by change _ ≤ U K;omega)
  have add : D.s (U K-i-1)+D.s i=9*(K/18) := by
    rw [show U K-i-1 = U K-1-i by omega]
    exact D.complement (K/18) _ iy
  have short : D.s i≤9*(K/36) := D.lowDigits (K/36) _ hi
  unfold Band at b ⊢
  rw [tick]
  split
  · have := bound y.toNat (by omega)
    omega
  have := bound (-1-y).toNat (by omega)
  omega

theorem bulk {K e : Nat} {y : Int} (big : 9998 ≤ K) (small : e≤1)
    (balance : K%9+1 = e ∨ K%9+1 = e+9) (lo : -(W K:Int) ≤ y) (hi : y≤(W K:Int))
    (ph : Phase (U K) y) :
    ∃ z : Int, -(K:Int)≤2*z ∧ z≤(K:Int)+1 ∧ Phase (U K-size K) z ∧
      finish K e (U K) y = finish K e (U K-size K) z := by
  obtain ⟨_,wide,more⟩ := room big
  have go (i : Nat) (limit : i ≤ size K) :
      ∃ z, Band K i z ∧ Phase (U K-i) z ∧ finish K e (U K) y = finish K e (U K-i) z := by
    induction i with
    | zero => exact ⟨y,by unfold Band;omega,ph,rfl⟩
    | succ i ih =>
      obtain ⟨z,b,g,eq⟩ := ih (by omega)
      have pos : 0 < U K-i := by omega
      refine ⟨_,bandStep big small limit b,?_,?_⟩
      · rw [show U K-i.succ = U K-i-1 by omega]
        exact tickPhase balance pos g
      rw [eq,show U K-i=(U K-i.succ)+1 by omega,finish]
  obtain ⟨z,b,g,eq⟩ := go (size K) (Nat.le_refl _)
  unfold Band at b
  exact ⟨z,by omega,by omega,g,eq⟩

end Classification.Decimal.PairCycle.Sync

-- Classification.Decimal.PairCycle.Sync.Roof
namespace Classification.Decimal.PairCycle.Sync

open Ascend (fullRow)

def roof (x : Nat) :=
  max (x+dig x) (max (fullRow (x/10-1)) (max (fullRow (x/10-2)) (max (fullRow (x/10-3)) (fullRow (x/10-4)))))

theorem roofBound {x v : Nat} (le : x ≤ v) (lim : v<20000) : x+D.s x ≤ roof v := by
  have h : D.s x = D.s (x/10)+x%10 := D.s_div _
  have k : D.s v = D.s (v/10)+v%10 := D.s_div _
  have full : x+D.s x ≤ fullRow (x/10) := by
    unfold fullRow
    rw [← digEq (x/10) (by omega)]
    omega
  have g : D.s x≤37 := by
    have e : D.s x = D.s (x/10000)+D.s (x%10000) := D.splitDigit x 4
    rw [D.small (x/10000) (by change _<10;omega)] at e
    have : D.s (x%10000)≤36 := D.lowDigits 4 _ (by change _<10000;omega)
    omega
  unfold roof
  rw [← digEq v (by omega)]
  by_cases small : x+D.s x ≤ v+D.s v
  · exact Nat.le_trans small (Nat.le_max_left _ _)
  have sep : x/10 = v/10-1 ∨ x/10 = v/10-2 ∨ x/10 = v/10-3 ∨ x/10 = v/10-4 := by
    by_cases eq : x/10 = v/10
    · rw [eq] at h;omega
    omega
  rcases sep with e|e|e|e <;> rw [e] at full <;> omega

private def test (H V L : Nat) : Nat → Nat → Bool
  | 0,y => decide (y ≤ V)
  | i+1,y => decide (y ≤ V) && test H V L i (max H (roof y+L-dig i))

variable {H V L N y : Nat}

private theorem revSound (small : V<20000) (floor : H ≤ y) (len : N≤10000)
    (check : test H V L N y = true) :
    ∃ f : Nat → Nat, f N = y ∧ (∀ i ≤ N, H ≤ f i ∧ f i ≤ V) ∧
      ∀ i < N, ∀ x ≤ f (i+1), x+D.s x+L ≤ f i+D.s i := by
  induction N generalizing y with
  | zero =>
    rw [test] at check
    exact ⟨fun _ => y,rfl,fun _ _ => ⟨floor,of_decide_eq_true check⟩,by intro;omega⟩
  | succ j ih =>
    rw [test,Bool.and_eq_true,decide_eq_true_eq] at check
    obtain ⟨f,e,h,g⟩ := ih (Nat.le_max_left _ _) (by omega) check.2
    let F := fun i => if i ≤ j then f i else y
    refine ⟨F,by unfold F;rw [if_neg (by omega)],?_,?_⟩
    · intro i _
      unfold F;split
      next l => exact h i l
      exact ⟨floor,check.1⟩
    intro i hi x hx
    rw [show F i = f i by unfold F;rw [if_pos (by omega)]]
    by_cases eq : i = j
    · subst i
      rw [show F (j+1) = y by unfold F;rw [if_neg (by omega)]] at hx
      have := roofBound hx (by omega)
      rw [digEq j (by omega)]
      omega
    rw [show F (i+1) = f (i+1) by unfold F;rw [if_pos (by omega)]] at hx
    exact g i (by omega) x hx

private theorem cyclic (small : V<20000) (floor : H ≤ V)
    (check : test H V L 10000 V = true) : D.Rev (L:Int) H V false := by
  obtain ⟨f,e,h,g⟩ := revSound small floor (Nat.le_refl _) check
  intro c hc
  refine ⟨fun i => f (i%10000),?_⟩
  intro i
  have li : i%10000<10000 := by omega
  refine ⟨(h _ (Nat.le_of_lt li)).1,(h _ (Nat.le_of_lt li)).2,?_⟩
  intro x hx _
  have upper : x ≤ f (i%10000+1) := by
    by_cases last : i%10000+1=10000
    · rw [last,e];exact Nat.le_trans hx (h ((i+1)%10000) (by omega)).2
    rw [show i%10000+1=(i+1)%10000 by omega];exact hx
  have t := g _ li x upper
  have digitEq : D.s i = D.s (i/10000)+D.s (i%10000) := D.splitDigit i 4
  change ((x+D.s x:Nat):Int)+c≤(f (i%10000):Int)+D.s i
  omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem seedRev : D.Rev 1 10100 13526 false :=
  cyclic (L:=1) (by decide) (by decide) (by decide +kernel)

theorem initialRev : D.Rev 1 10100 (10^5) false :=
  D.revMono seedRev (by decide) (by decide) (by decide)

end Classification.Decimal.PairCycle.Sync

-- Classification.Decimal.PairCycle.Sync.Initial
namespace Classification.Decimal.PairCycle.Sync
open PairCycle.Sort

theorem initialWindow {K e H V t : Nat} {y : Int}
    (big : 9998 ≤ K) (small : e≤1) (balance : K%9+1 = e ∨ K%9+1 = e+9)
    (rev : D.Rev 1 H V false) (floor : K+1 ≤ H) (time : t ≤ U K-size K)
    (lo : -(W K:Int) ≤ y) (hi : y≤(W K:Int)) (ph : Phase (U K) y) :
    ∃ z : Int, -(K:Int)≤2*z ∧ z≤(V:Int) ∧ Phase t z ∧
      finish K e (U K) y = finish K e t z := by
  obtain ⟨z,l,u,p,f⟩ := bulk big small balance lo hi ph
  obtain ⟨g,b⟩ := rev 1 (by decide)
  have go (n : Nat) (x : Int) (lim : n ≤ U K) (stop : t ≤ n)
      (low : -(K:Int)≤2*x) (top : x≤(g n:Int)) (tag : Phase n x) :
      ∃ w : Int, -(K:Int)≤2*w ∧ w≤(V:Int) ∧ Phase t w ∧ finish K e n x = finish K e t w := by
    induction n generalizing x with
    | zero =>
      have := (b 0).2.1
      rw [show t=0 by omega]
      exact ⟨x,low,by omega,tag,rfl⟩
    | succ n ih =>
      by_cases last : t = n+1
      · have := (b (n+1)).2.1
        rw [last]
        exact ⟨x,low,by omega,tag,rfl⟩
      have bound (i : Nat) (h : i ≤ U K) : D.s i≤9*(K/18) :=
        D.lowInclusive (u:= K/18) (by omega) h
      have next : Phase n (tick K e (n+1) x) := tickPhase balance (by omega) tag
      rw [finish]
      apply ih _ (by omega) (by omega) _ _ next
      · rw [tick,Nat.add_sub_cancel]
        split
        · have := bound n (by omega)
          omega
        have := bound (n+e) (by omega)
        have := Speed.shortDigits (by omega : 64 ≤ K/18)
          (by omega : (-1-x).toNat≤81*(K/18))
        omega
      rw [tick,Nat.add_sub_cancel]
      split
      · have := (b n).2.2 x.toNat (by omega) (by intro;contradiction)
        unfold ZeroCycle.Short.Radix.F at this
        omega
      have := (b n).1
      omega
  rw [f]
  have := (b (U K-size K)).1
  exact go _ _ (Nat.sub_le _ _) time l (by omega) p

private theorem largeTime {K : Nat} (big : 9998 ≤ K) : 10950 ≤ U K-size K := by
  have a : 10^5 ≤ size K := D.pow_mono (by omega : 5 ≤ K/36)
  have b : 2*size K < U K := D.double (by omega : K/36 < K/18)
  omega

theorem seedInput {y : Int} (lo : -(W 9998:Int) ≤ y) (hi : y≤(W 9998:Int))
    (ph : Phase (U 9998) y) :
    ∃ z : Int, -4999 ≤ z ∧ z≤13526 ∧ Phase 10950 z ∧
      finish 9998 0 (U 9998) y = finish 9998 0 10950 z := by
  obtain ⟨z,l,u,tag,f⟩ := initialWindow (e:=0) (by decide : 9998≤9998) (by decide)
    (by decide) seedRev (by decide) (largeTime (by decide)) lo hi ph
  exact ⟨z,by omega,u,tag,f⟩

end Classification.Decimal.PairCycle.Sync

-- Classification.Decimal.PairCycle.Sync.SeedCode
-- 用 5000 加上有符号偏移量来编码状态。有限计算给出归纳的起始尺度。
namespace Classification.Decimal.PairCycle.Sync

def code (j r : Nat) :=
  if r=0 ∨ 50000 ≤ r then 0
  else if 5000 ≤ r then r+dig (r-5000)+1-dig j
  else r+9999-dig (4999-r)-dig j

def collect (j prev : Nat) : List Nat → List Nat
  | [] => [prev]
  | r::xs =>
    let v := code j r
    if prev = v then collect j v xs else prev::collect j v xs

def image (j : Nat) : List Nat → List Nat
  | [] => []
  | r::xs => collect j (code j r) xs

def run : Nat → Nat → List Nat → List Nat
  | 0,_,xs => xs
  | n+1,t,xs => run n (t-1) (image (t-1) xs)

def starts := (List.range 2059).map fun r => 2+9*r

theorem runAdd (m n t : Nat) (xs : List Nat) :
    run (m+n) t xs = run n (t-m) (run m t xs) := by
  induction m generalizing t xs with
  | zero => rw [Nat.zero_add,Nat.sub_zero,run]
  | succ m ih =>
    rw [Nat.succ_add,run,ih,show run (m+1) t xs = run m (t-1) (image (t-1) xs) by rw [run],show t-1-m = t-(m+1) by omega]

end Classification.Decimal.PairCycle.Sync

-- Classification.Decimal.PairCycle.Sync.SeedSound
namespace Classification.Decimal.PairCycle.Sync
open PairCycle.Sort (tick finish Phase)

private theorem collectMem {v j a : Nat} {xs : List Nat}
    (h : v = a ∨ ∃ r∈xs, v = code j r) : v∈collect j a xs := by
  induction xs generalizing a with
  | nil => simpa [collect] using h
  | cons r xs ih =>
    have step : v = a ∨ v = code j r ∨ ∃ b∈xs, v = code j b := by
      rcases h with e|⟨b,q,e⟩
      · exact .inl e
      rw [List.mem_cons] at q
      rcases q with rfl|q
      · exact .inr (.inl e)
      exact .inr (.inr ⟨b,q,e⟩)
    rw [collect]
    split
    next eq =>
      rw [eq] at step
      exact ih (step.elim Or.inl id)
    rw [List.mem_cons]
    exact step.imp_right ih

private theorem imageMem {r j : Nat} {xs : List Nat} (h : r∈xs) :
    code j r ∈ image j xs := by
  cases xs with
  | nil => contradiction
  | cons a xs =>
    rw [image]
    apply collectMem
    rw [List.mem_cons] at h
    rcases h with rfl|h
    · exact .inl rfl
    exact .inr ⟨_,h,rfl⟩

private theorem codeStep {j r : Nat} {y : Int} (small : j<100000)
    (enc : r=0 ∨ (r:Int)=5000+y) :
    code j r=0 ∨ (code j r:Int)=5000+tick 9998 0 (j+1) y := by
  unfold code
  split
  · exact .inl rfl
  next ok =>
    have e := enc.resolve_left (by omega)
    rw [tick,Nat.add_sub_cancel,Nat.add_zero j,digEq j small]
    by_cases pos : 5000 ≤ r
    · rw [if_pos pos,if_pos (by omega : 0 ≤ y),
        show y.toNat = r-5000 by omega,digEq _ (by omega)]
      omega
    rw [if_neg pos,if_neg (by omega : ¬0 ≤ y),
      show (-1-y).toNat=4999-r by omega,digEq _ (by omega)]
    omega

private theorem follow {n t r : Nat} {y : Int} {xs : List Nat}
    (test : run n t xs=[14993]) (room : n ≤ t) (time : t≤100000)
    (mem : r∈xs) (enc : r=0 ∨ (r:Int)=5000+y) :
    finish 9998 0 t y = finish 9998 0 (t-n) 9993 := by
  induction n generalizing t r y xs with
  | zero =>
    rw [run] at test
    rw [test,List.mem_singleton] at mem
    rw [Nat.sub_zero,show y=9993 by omega]
  | succ n ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [run,Nat.add_sub_cancel] at test
      rw [finish,Nat.succ_sub_succ_eq_sub]
      exact ih test (by omega) (by omega)
        (imageMem mem) (codeStep (by omega) enc)

theorem seedSound (test : run 4101 10950 starts=[14993]) {y : Int} (lo : -4999 ≤ y)
    (hi : y≤13526) (g : Phase 10950 y) :
    finish 9998 0 10950 y = finish 9998 0 6849 9993 := by
  let r := (5000+y).toNat
  change (y-10950+3)%9=3 at g
  have mem : r∈starts := by
    rw [starts,List.mem_map]
    refine ⟨r/9,List.mem_range.mpr ?_,?_⟩ <;> unfold r <;> omega
  have u := follow (y := y) (r := r) (xs := starts) (n := 4101) (t := 10950) test (by decide) (by decide) mem (.inr (by unfold r;omega))
  rw [show (10950 : Nat) - 4101 = 6849 by decide] at u
  exact u

end Classification.Decimal.PairCycle.Sync

-- Classification.Decimal.PairCycle.Sync.SeedRows
namespace Classification.Decimal.PairCycle.Sync

def row10944 : List Nat := [
  9968,9977,9995,10004,10013,10004,10013,10022,10031,10049,10067,10094,10103,10112,10121,10139,
  10157,10184,10193,10202,10211,10220,10247,10274,10283,10301,10310,10337,10364,10373,10391,10400,
  10427,10454,10463,10481,10490,10499,10517,10544,10553,10571,10580,10598,10607,10634,10643,10661,
  10670,10688,10697,10706,10724,10733,10751,10760,10778,10787,10796,10814,10823,10841,10850,10868,
  10877,10895,10913,10931,10940,10958,10967,10985,10967,10985,11012,11003,11012,11021,11039,11057,
  11084,11093,11102,11111,11120,11147,11174,11183,11201,11210,11237,11264,11273,11291,11300,11327,
  11354,11363,11381,11390,11399,11417,11444,11453,11471,11480,11498,11507,11534,11543,11561,11570,
  11588,11597,11606,11624,11633,11651,11660,11678,11687,11696,11714,11723,11741,11750,11768,11777,
  11795,11813,11831,11840,11858,11867,11885,11903,11912,11921,11930,11948,11957,11975,11993,11975,
  12002,12011,12002,12011,12002,12011,12020,12047,12074,12083,12101,12110,12137,12164,12173,12191,
  12200,12227,12254,12263,12281,12290,12299,12317,12344,12353,12371,12380,12398,12407,12434,12443,
  12461,12470,12488,12497,12506,12524,12533,12551,12560,12578,12587,12596,12614,12623,12641,12650,
  12668,12677,12695,12713,12731,12740,12758,12767,12785,12803,12812,12821,12830,12848,12857,12875,
  12893,12911,12920,12938,12947,12965,12983,12992,13010,13001,13010,13001,13010,13001,13010,13037,
  13064,13073,13091,13100,13127,13154,13163,13181,13190,13199,13217,13244,13253,13271,13280,13298,
  13307,13334,13343,13361,13370,13388,13397,13406,13424,13433,13451,13460,13478,13487,13496,13514,
  13523,13541,13550,13568,13577,13595,13613,13631,13640,13658,13667,13685,13703,13712,13721,13730,
  13748,13757,13775,13793,13811,13820,13838,13847,13865,13883,13892,13910,13919,13928,13937,13955,
  13973,13982,14000,14009,14000,14009,14000,14009,14000,14009,14000,14027,14054,14063,14081,14090,
  14099,14117,14144,14153,14171,14180,14198,14207,14234,14243,14261,14270,14288,14297,14306,14324,
  14333,14351,14360,14378,14387,14396,14414,14423,14441,14450,14468,14477,14495,14513,14531,14540,
  14558,14567,14585,14603,14612,14621,14630,14648,14657,14675,14693,14711,14720,14738,14747,14765,
  14783,14792,14810,14819,14828,14837,14855,14873,14882,14909,14918,14927,14945,14963,14972,15008,
  14990,14999,15008,14999,15008,14990,14999,14981,14963,5009,5018,5027,5063,5072,5081,5099,
  5108,5117,5153,5162,5171,5180,5189,5198,5207,5243,5252,5261,5270,5288,5297,5333,
  5342,5351,5360,5369,5387,5423,5432,5441,5450,5459,5477,5486,5504,5513,5522,5531,
  5540,5549,5567,5594,5603,5612,5621,5630,5639,5657,5684,5693,5702,5711,5720,5729,
  5747,5774,5801,5810,5819,5837,5864,5891,5900,5909,5927,5954,5981,5990,5999,5990,
  5999,5990,5999,5990,5999,6008,6017,6053,6062,6071,6080,6089,6098,6107,6143,6152,
  6161,6170,6188,6197,6233,6242,6251,6260,6269,6287,6323,6332,6341,6350,6359,6377,
  6386,6404,6413,6422,6431,6440,6449,6467,6494,6503,6512,6521,6530,6539,6557,6584,
  6593,6602,6611,6620,6629,6647,6674,6701,6710,6719,6737,6764,6791,6800,6809,6827,
  6854,6881,6890,6899,6917,6944,6971,6980,6998,6989,6998,6989,6998,6989,6998,6989,
  6998,7007,7043,7052,7061,7070,7088,7097,7133,7142,7151,7160,7169,7187,7223,7232,
  7241,7250,7259,7277,7286,7304,7313,7322,7331,7340,7349,7367,7394,7403,7412,7421,
  7430,7439,7457,7484,7493,7502,7511,7520,7529,7547,7574,7601,7610,7619,7637,7664,
  7691,7700,7709,7727,7754,7781,7790,7799,7817,7844,7871,7880,7898,7907,7934,7961,
  7970,7988,7997,7988,7997,8033,8042,8051,8060,8069,8087,8123,8132,8141,8150,8159,
  8177,8186,8204,8213,8222,8231,8240,8249,8267,8294,8303,8312,8321,8330,8339,8357,
  8384,8393,8402,8411,8420,8429,8447,8474,8501,8510,8519,8537,8564,8591,8600,8609,
  8627,8654,8681,8690,8699,8717,8744,8771,8780,8798,8807,8834,8861,8870,8888,8897,
  8906,8924,8951,8960,8978,8987,9005,8987,9005,8987,9005,8987,9005,8987,9023,9032,
  9041,9050,9059,9077,9086,9104,9113,9122,9131,9140,9149,9167,9194,9203,9212,9221,
  9230,9239,9257,9284,9293,9302,9311,9320,9329,9347,9374,9401,9410,9419,9437,9464,
  9491,9500,9509,9527,9554,9581,9590,9599,9617,9644,9671,9680,9698,9707,9734,9761,
  9770,9788,9797,9806,9824,9851,9860,9878,9887,9896,9914,9941,9950,9968,9977,9995,
  10013,10004,10013,10004,10013,10022,10031,10040,10049,10067,10094,10103,10112,10121,10130,10139,
  10157,10184,10193,10202,10211,10220,10229,10247,10274,10301,10310,10319,10337,10364,10391,10400,
  10409,10427,10454,10481,10490,10499,10517,10544,10571,10580,10598,10607,10634,10661,10670,10688,
  10697,10706,10724,10751,10760,10778,10787,10796,10814,10841,10850,10868,10877,10895,10913,10931,
  10940,10958,10967,10985,11003,11012,11003,11012,11021,11030,11039,11057,11084,11093,11102,11111,
  11120,11129,11147,11174,11201,11210,11219,11237,11264,11291,11300,11309,11327,11354,11381,11390,
  11399,11417,11444,11471,11480,11498,11507,11534,11561,11570,11588,11597,11606,11624,11651,11660,
  11678,11687,11696,11714,11741,11750,11768,11777,11795,11813,11831,11840,11858,11867,11885,11903,
  11912,11921,11930,11948,11957,11975,11993,12002,12011,12002,12011,12002,12011,12020,12029,12047,
  12074,12101,12110,12119,12137,12164,12191,12200,12209,12227,12254,12281,12290,12299,12317,12344,
  12371,12380,12398,12407,12434,12461,12470,12488,12497,12506,12524,12551,12560,12578,12587,12596,
  12614,12641,12650,12668,12677,12695,12713,12731,12740,12758,12767,12785,12803,12812,12821,12830,
  12848,12857,12875,12893,12902,12911,12920,12938,12947,12965,12983,12992,13010,13001,13010,13001,
  13010,13019,13037,13064,13091,13100,13109,13127,13154,13181,13190,13199,13217,13244,13271,13280,
  13298,13307,13334,13361,13370,13388,13397,13406,13424,13451,13460,13478,13487,13496,13514,13541,
  13550,13568,13577,13595,13613,13631,13640,13658,13667,13685,13703,13712,13721,13730,13748,13757,
  13775,13793,13802,13811,13820,13838,13847,13865,13883,13892,13910,13919,13928,13937,13955,13973,
  13982,14000,14009,14000,14009,14000,14009,14000,14009,14027,14054,14081,14090,14099,14117,14144,
  14171,14180,14198,14207,14234,14261,14270,14288,14297,14306,14324,14351,14360,14378,14387,14396,
  14414,14441,14450,14468,14477,14495,14513,14531,14540,14558,14567,14585,14603,14612,14621,14630,
  14648,14657,14675,14693,14702,14711,14720,14738,14747,14765,14783,14792,14810,14819,14828,14837,
  14855,14873,14882,14900,14909,14918,14927,14945,14963,14972,14990,15008,14990,15008,14999,15008,
  14990,14999,15008,14990,14999,15008,14990,14999,15008,15017,15053,15062,15071,15080,15089,15098,
  15107,15143,15152,15161,15170,15188,15197,15233,15242,15251,15260,15269,15287,15323,15332,15341,
  15350,15359,15377,15386,15404,15413,15422,15431,15440,15449,15467,15494,15503,15512,15521,15530,
  15539,15557,15584,15593,15602,15611,15620,15629,15647,15674,15701,15710,15719,15737,15764,15791,
  15800,15809,15827,15854,15881,15890,15899,15917,15944,15971,15980,15998,15989,15998,15989,15998,
  15989,15998,15989,15998,16007,16043,16052,16061,16070,16088,16097,16133,16142,16151,16160,16169,
  16187,16223,16232,16241,16250,16259,16277,16286,16304,16313,16322,16331,16340,16349,16367,16394,
  16403,16412,16421,16430,16439,16457,16484,16493,16502,16511,16520,16529,16547,16574,16601,16610,
  16619,16637,16664,16691,16700,16709,16727,16754,16781,16790,16799,16817,16844,16871,16880,16898,
  16907,16934,16961,16970,16988,16997,16988,16997,17033,17042,17051,17060,17069,17087,17123,17132,
  17141,17150,17159,17177,17186,17204,17213,17222,17231,17240,17249,17267,17294,17303,17312,17321,
  17330,17339,17357,17384,17393,17402,17411,17420,17429,17447,17474,17501,17510,17519,17537,17564,
  17591,17600,17609,17627,17654,17681,17690,17699,17717,17744,17771,17780,17798,17807,17834,17861,
  17870,17888,17897,17906,17924,17951,17960,17978,17987,18005,17987,18005,17987,18005,17987,18005,
  17987,18023,18032,18041,18050,18059,18077,18086,18104,18113,18122,18131,18140,18149,18167,18194,
  18203,18212,18221,18230,18239,18257,18284,18293,18302,18311,18320,18329,18347,18374,18401,18410,
  18419,18437,18464,18491,18500]

def row10930 : List Nat := [
  10008,9999,10071,10098,10161,10206,10251,10314,10341,10413,10431,10512,10521,10602,10620,10692,
  10710,10728,10782,10809,10827,10863,10872,10908,10935,10953,10962,10998,11007,11061,11106,11151,
  11214,11241,11313,11331,11412,11421,11502,11520,11592,11610,11628,11682,11709,11727,11763,11772,
  11808,11835,11853,11862,11898,11925,11943,11952,11988,11997,12024,12006,12051,12114,12141,12213,
  12231,12312,12321,12402,12420,12492,12510,12528,12582,12609,12627,12663,12672,12708,12735,12753,
  12762,12798,12825,12843,12852,12888,12906,12933,12942,12978,13005,13014,13041,13113,13131,13212,
  13221,13302,13320,13392,13410,13428,13482,13509,13527,13563,13572,13608,13635,13653,13662,13698,
  13725,13743,13752,13788,13806,13833,13842,13878,13905,13932,13977,14022,14031,14013,14031,14112,
  14121,14202,14220,14292,14310,14328,14382,14409,14427,14463,14472,14508,14535,14553,14562,14598,
  14625,14643,14652,14688,14706,14733,14742,14778,14805,14832,14877,14931,14958,14967,14985,15021,
  15003,15021,15003,15021,15003,15021,15003,15021,15003,15021,15003,15021,15012,5031,5040,5049,
  5067,5094,5139,5157,5193,5202,5247,5274,5301,5319,5364,5391,5400,5409,5481,5499,
  5571,5598,5661,5706,5751,5814,5841,5913,5931,6012,6039,6057,6093,6102,6147,6174,
  6201,6219,6264,6291,6300,6309,6381,6399,6471,6498,6561,6606,6651,6714,6741,6813,
  6831,6912,6921,7002,7011,7047,7074,7101,7119,7164,7191,7200,7209,7281,7299,7371,
  7398,7461,7506,7551,7614,7641,7713,7731,7812,7821,7902,7920,7992,8001,8019,8064,
  8091,8100,8109,8181,8199,8271,8298,8361,8406,8451,8514,8541,8613,8631,8712,8721,
  8802,8820,8892,8928,8982,9000,9009,9081,9099,9171,9198,9261,9306,9351,9414,9441,
  9513,9531,9612,9621,9702,9720,9792,9828,9882,9927,9963,9972,10008,9999,10071,10098,
  10161,10206,10251,10314,10341,10413,10431,10512,10521,10602,10620,10692,10728,10782,10827,10863,
  10872,10935,10953,10962,10998,11007,11061,11106,11151,11214,11241,11313,11331,11412,11421,11502,
  11520,11592,11628,11682,11727,11763,11772,11835,11853,11862,11898,11925,11943,11952,11988,11997,
  12024,12006,12051,12114,12141,12213,12231,12312,12321,12402,12420,12492,12528,12582,12627,12663,
  12672,12735,12753,12762,12798,12825,12843,12852,12888,12906,12933,12942,12978,13005,13014,13041,
  13113,13131,13212,13221,13302,13320,13392,13428,13482,13527,13563,13572,13635,13653,13662,13698,
  13725,13743,13752,13788,13806,13833,13842,13878,13905,13932,13977,14022,14031,14013,14031,14112,
  14121,14202,14220,14292,14328,14382,14427,14463,14472,14535,14553,14562,14598,14625,14643,14652,
  14688,14706,14733,14742,14778,14805,14832,14877,14931,14958,14967,14985,15021,15003,15021,15003,
  15021,15003,15021,15003,15021,15003,15021,15003,15039,15057,15093,15102,15147,15174,15201,15219,
  15264,15291,15300,15309,15381,15399,15471,15498,15561,15606,15651,15714,15741,15813,15831,15912,
  15921,16002,16011,16047,16074,16101,16119,16164,16191,16200,16209,16281,16299,16371,16398,16461,
  16506,16551,16614,16641,16713,16731,16812,16821,16902,16920,16992,17001,17019,17064,17091,17100,
  17109,17181,17199,17271,17298,17361,17406,17451,17514,17541,17613,17631,17712,17721,17802,17820,
  17892,17928,17982,18000,18009,18081,18099,18171,18198,18261,18306,18351,18414,18441,18513]

def row10900 : List Nat := [
  10014,10041,10113,10131,10221,10320,10428,10572,10743,10878,10932,10977,11022,11031,11013,11031,
  11121,11220,11328,11472,11643,11778,11832,11877,11931,11967,11985,12012,12021,12120,12228,12372,
  12543,12678,12732,12777,12831,12867,12885,12930,12975,13020,13038,13020,13038,13128,13272,13443,
  13578,13632,13677,13731,13767,13785,13830,13875,13947,14001,14010,14019,14028,14082,14028,14082,
  14172,14343,14478,14532,14577,14631,14667,14685,14730,14775,14847,14901,14910,14946,15000,15018,
  15009,15000,5064,5109,5181,5199,5271,5298,5361,5406,5451,5514,5541,5613,5631,5721,
  5820,5928,6000,6009,6081,6099,6171,6198,6261,6306,6351,6414,6441,6513,6531,6621,
  6720,6828,6972,7008,7071,7098,7161,7206,7251,7314,7341,7413,7431,7521,7620,7728,
  7872,8007,8061,8106,8151,8214,8241,8313,8331,8421,8520,8628,8772,8943,9006,9051,
  9114,9141,9213,9231,9321,9420,9528,9672,9843,9978,10014,10041,10113,10131,10221,10320,
  10428,10572,10743,10878,10932,10977,11031,11013,11031,11121,11220,11328,11472,11643,11778,11832,
  11877,11967,11985,12012,12021,12120,12228,12372,12543,12678,12732,12777,12867,12885,12930,12975,
  13020,13038,13020,13038,13128,13272,13443,13578,13632,13677,13767,13785,13830,13875,13947,14001,
  14010,14019,14028,14082,14028,14082,14172,14343,14478,14532,14577,14667,14685,14730,14775,14847,
  14901,14910,14946,15000,15018,15009,15081,15099,15171,15198,15261,15306,15351,15414,15441,15513,
  15531,15621,15720,15828,15972,16008,16071,16098,16161,16206,16251,16314,16341,16413,16431,16521,
  16620,16728,16872,17007,17061,17106,17151,17214,17241,17313,17331,17421,17520,17628,17772,17943,
  18006,18051,18114,18141,18213,18231,18321,18420,18528]

def row10800 : List Nat := [
  10031,10121,10328,10643,11012,11021,11228,11543,11930,12038,12128,12443,12830,13028,13082,13343,
  13730,14063,14072,14135,14243,14630,15017,14999,15017,5198,5414,5621,5828,5972,6008,6098,
  6314,6521,6728,7007,7214,7421,7628,7943,8006,8114,8321,8528,8843,9014,9221,9428,
  9743,10031,10121,10328,10643,11012,11021,11228,11543,11930,12038,12128,12443,12830,13028,13082,
  13343,13730,14063,14072,14135,14243,14630,15017,14999,15098,15314,15521,15728,16007,16214,16421,
  16628,16943,17006,17114,17321,17528,17843,18014,18221,18428]

def row10500 : List Nat := [
  10082,11135,12332,13646,13898,14798,15023,5528,6014,6428,7031,7328,8021,8228,9038,9128,
  10082,11135,12332,13646,13898,14798,15023,15428,16031,16328,17021,17228,18038,18128]

def row10000 : List Nat := [
  12525,14757,15243,15072,6135,7332,8898,10500,12525,14757,15243,16332,17898,19500]

def row8500 : List Nat := [
  9000,14031,15003,9000,14031,15003]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at10944 : run 6 10950 starts = row10944 := by
  exact eq_of_beq (Eq.refl true)

end Classification.Decimal.PairCycle.Sync

-- Classification.Decimal.PairCycle.Sync.SeedPart1
namespace Classification.Decimal.PairCycle.Sync

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at10930 : run 14 10944 row10944 = row10930 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at10900 : run 30 10930 row10930 = row10900 := by decide +kernel

end Classification.Decimal.PairCycle.Sync

-- Classification.Decimal.PairCycle.Sync.SeedPart2
namespace Classification.Decimal.PairCycle.Sync

def row10672 : List Nat := [
  10011,10164,11001,11064,11919,12000,12819,13098,13719,14214,14313,14619,15015,5088,5664,5997,
  6564,6987,7464,8004,8364,9012,9264,10011,10164,11001,11064,11919,12000,12819,13098,13719,
  14214,14313,14619,15015,15564,15987,16464,17004,17364,18012,18264]

def row10544 : List Nat := [
  10009,10027,10999,12106,13240,13411,14311,15004,5527,6004,6427,7012,7327,8002,8227,9001,
  9127,10009,10027,10999,12106,13240,13411,14311,15004,15427,16012,16327,17002,17227,18001,18127]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at10800 : run 100 10900 row10900 = row10800 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at10672 : run 128 10800 row10800 = row10672 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at10544 : run 128 10672 row10672 = row10544 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at10500 : run 44 10544 row10544 = row10500 := by decide +kernel

end Classification.Decimal.PairCycle.Sync

-- Classification.Decimal.PairCycle.Sync.SeedPart3
namespace Classification.Decimal.PairCycle.Sync

def row10372 : List Nat := [
  10098,11313,13014,14553,14697,15021,5364,6012,6264,7011,7164,8001,8064,9000,10098,11313,
  13014,14553,14697,15021,15264,16011,16164,17001,17064,18000]

def row10244 : List Nat := [
  10411,12112,14038,15019,5227,6001,6127,7009,7027,7999,9106,10411,12112,14038,15019,15127,
  16009,16027,16999,18106]

def row10116 : List Nat := [
  11309,13307,14999,5099,5999,7043,8195,9662,11309,13307,14999,16043,17195,18662]

def row9872 : List Nat := [
  11857,14350,14980,14899,5818,7717,9688,11857,14350,14980,16717,18688]

def row9744 : List Nat := [
  11531,13997,14996,14987,6437,8831,11531,13997,14996,15437,17831]

def row9616 : List Nat := [
  10989,14013,15003,5157,8271,10989,14013,15003,17271]

def row9488 : List Nat := [
  10933,13993,15001,7729,10933,13993,15001,16729]

def row9360 : List Nat := [
  11012,14000,14990,6998,11012,14000,14990,15998]

def row9232 : List Nat := [
  11001,14007,15015,6834,11001,14007,15015,15834]

def row9104 : List Nat := [
  10999,14050,15004,6607,10999,14050,15004,15607]

def row8976 : List Nat := [
  10871,13976,14939,5912,10871,13976,14939,14984]

def row8848 : List Nat := [
  10329,14001,14991,14910,10329,14001,14991]

def row8720 : List Nat := [
  9841,14008,14989,9841,14008,14989]

def row8592 : List Nat := [
  9461,13997,14996,9461,13997,14996]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at10372 : run 128 10500 row10500 = row10372 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at10244 : run 128 10372 row10372 = row10244 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at10116 : run 128 10244 row10244 = row10116 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at10000 : run 116 10116 row10116 = row10000 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at9872 : run 128 10000 row10000 = row9872 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at9744 : run 128 9872 row9872 = row9744 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at9616 : run 128 9744 row9744 = row9616 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at9488 : run 128 9616 row9616 = row9488 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at9360 : run 128 9488 row9488 = row9360 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at9232 : run 128 9360 row9360 = row9232 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at9104 : run 128 9232 row9232 = row9104 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at8976 : run 128 9104 row9104 = row8976 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at8848 : run 128 8976 row8976 = row8848 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at8720 : run 128 8848 row8848 = row8720 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at8592 : run 128 8720 row8720 = row8592 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at8500 : run 92 8592 row8592 = row8500 := by decide +kernel

end Classification.Decimal.PairCycle.Sync

-- Classification.Decimal.PairCycle.Sync.SeedPart4
namespace Classification.Decimal.PairCycle.Sync

def row8372 : List Nat := [
  8899,14011,14992,8899,14011,14992]

def row8244 : List Nat := [
  8987,14009,14999,8987,14009,14999]

def row8116 : List Nat := [
  9012,14043,14988,9012,14043,14988]

def row7988 : List Nat := [
  8911,14221,15004,8911,14221,15004]

def row7860 : List Nat := [
  8099,14012,15011,8099,14012,15011]

def row7732 : List Nat := [
  7701,14001,14991,7701,14001,14991]

def row7604 : List Nat := [
  7087,13999,14998,7087,13999,14998]

def row7476 : List Nat := [
  6671,13997,14996,6671,13997,14996]

def row7348 : List Nat := [
  6129,14013,15003,6129,14013,15003]

def row7220 : List Nat := [
  5920,14038,15010,5920,14038,15010]

def row7092 : List Nat := [
  5990,14306,14990,5990,14306,14990]

def row6964 : List Nat := [
  5628,14898,14997,5628,14898,14997]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at8372 : run 128 8500 row8500 = row8372 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at8244 : run 128 8372 row8372 = row8244 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at8116 : run 128 8244 row8244 = row8116 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at7988 : run 128 8116 row8116 = row7988 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at7860 : run 128 7988 row7988 = row7860 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at7732 : run 128 7860 row7860 = row7732 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at7604 : run 128 7732 row7732 = row7604 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at7476 : run 128 7604 row7604 = row7476 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at7348 : run 128 7476 row7476 = row7348 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at7220 : run 128 7348 row7348 = row7220 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at7092 : run 128 7220 row7220 = row7092 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at6964 : run 128 7092 row7092 = row6964 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at6849 : run 115 6964 row6964=[14993] := by decide +kernel

end Classification.Decimal.PairCycle.Sync

-- Classification.Decimal.PairCycle.Sync.Seed
namespace Classification.Decimal.PairCycle.Sync
open PairCycle.Sort (finish)

theorem joinRun {m n t : Nat} {xs ys zs : List Nat} (a : run m t xs = ys)
    (b : run n (t-m) ys = zs) : run (m+n) t xs = zs := by
  rw [runAdd,a];exact b

theorem checked : run 4101 10950 starts=[14993] :=
  joinRun (m:=6) (n:=4095) (t:=10950) at10944
    (joinRun (m:=14) (n:=4081) (t:=10944) at10930
    (joinRun (m:=30) (n:=4051) (t:=10930) at10900
    (joinRun (m:=100) (n:=3951) (t:=10900) at10800
    (joinRun (m:=128) (n:=3823) (t:=10800) at10672
    (joinRun (m:=128) (n:=3695) (t:=10672) at10544
    (joinRun (m:=44) (n:=3651) (t:=10544) at10500
    (joinRun (m:=128) (n:=3523) (t:=10500) at10372
    (joinRun (m:=128) (n:=3395) (t:=10372) at10244
    (joinRun (m:=128) (n:=3267) (t:=10244) at10116
    (joinRun (m:=116) (n:=3151) (t:=10116) at10000
    (joinRun (m:=128) (n:=3023) (t:=10000) at9872
    (joinRun (m:=128) (n:=2895) (t:=9872) at9744
    (joinRun (m:=128) (n:=2767) (t:=9744) at9616
    (joinRun (m:=128) (n:=2639) (t:=9616) at9488
    (joinRun (m:=128) (n:=2511) (t:=9488) at9360
    (joinRun (m:=128) (n:=2383) (t:=9360) at9232
    (joinRun (m:=128) (n:=2255) (t:=9232) at9104
    (joinRun (m:=128) (n:=2127) (t:=9104) at8976
    (joinRun (m:=128) (n:=1999) (t:=8976) at8848
    (joinRun (m:=128) (n:=1871) (t:=8848) at8720
    (joinRun (m:=128) (n:=1743) (t:=8720) at8592
    (joinRun (m:=92) (n:=1651) (t:=8592) at8500
    (joinRun (m:=128) (n:=1523) (t:=8500) at8372
    (joinRun (m:=128) (n:=1395) (t:=8372) at8244
    (joinRun (m:=128) (n:=1267) (t:=8244) at8116
    (joinRun (m:=128) (n:=1139) (t:=8116) at7988
    (joinRun (m:=128) (n:=1011) (t:=7988) at7860
    (joinRun (m:=128) (n:=883) (t:=7860) at7732
    (joinRun (m:=128) (n:=755) (t:=7732) at7604
    (joinRun (m:=128) (n:=627) (t:=7604) at7476
    (joinRun (m:=128) (n:=499) (t:=7476) at7348
    (joinRun (m:=128) (n:=371) (t:=7348) at7220
    (joinRun (m:=128) (n:=243) (t:=7220) at7092
    (joinRun (m:=128) (n:=115) (t:=7092) at6964
    (at6849)))))))))))))))))))))))))))))))))))

theorem seed : PairCycle.Sort.Sync 9998 0 := by
  refine ⟨finish 9998 0 6849 9993,?_⟩
  intro y lo hi ph
  obtain ⟨z,l,u,g,e⟩ := seedInput lo hi ph
  exact e.trans (seedSound checked l u g)

end Classification.Decimal.PairCycle.Sync

-- Classification.Decimal.PairCycle.Sync.Average
namespace Classification.Decimal.PairCycle.Sync

def digitTotal : Nat → Nat
  | 0 => 0
  | i+1 => digitTotal i + D.s i

theorem digitTail (q r : Nat) (hr : r≤10) :
    2*digitTotal (10*q+r)+r=2*digitTotal (10*q)+r*(2*D.s q)+r*r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have e : D.s (10*q+r) = D.s q+r := D.digit q r hr
    have := ih (by omega)
    rw [← Nat.add_assoc (10*q) r 1,digitTotal,e,Nat.succ_mul r,Nat.succ_mul r,
      Nat.mul_succ r]
    omega

theorem digitDecade (q : Nat) :
    2*digitTotal (10*q)=10*(2*digitTotal q)+90*q := by
  induction q with
  | zero => simp [digitTotal]
  | succ q ih =>
    have := digitTail q 10 (Nat.le_refl _)
    rw [Nat.mul_succ 10 q,Nat.mul_succ 90 q,show digitTotal (q+1) = digitTotal q+D.s q from rfl]
    omega

private theorem interpolate {u q r : Nat} (hr : r≤10)
    (left : 2*digitTotal q≤9*u*q)
    (right : 0 < r → 2*digitTotal (q+1)≤9*u*(q+1)) :
    10*(2*digitTotal q)+r*(2*D.s q)≤10*(9*u*q)+r*(9*u) := by
  by_cases zero : r=0
  · rw [zero,Nat.zero_mul,Nat.zero_mul];omega
  have a := Nat.mul_le_mul_left (10-r) left
  have b := Nat.mul_le_mul_left r (right (by omega))
  have := Nat.mul_le_mul_right (9*u*q) hr
  rw [Nat.sub_mul,Nat.sub_mul] at a
  rw [digitTotal,Nat.mul_add 2,Nat.mul_succ (9*u),Nat.mul_add r,Nat.mul_add r] at b
  omega

theorem average {u t : Nat} (lt : t≤10^u) : 2*digitTotal t≤9*u*t := by
  induction u generalizing t with
  | zero =>
    rcases (show t=0 ∨ t=1 by omega) with rfl|rfl
    · exact Nat.le_refl _
    rw [digitTotal,digitTotal,D.s_zero]
  | succ u ih =>
    rw [Nat.pow_succ] at lt
    let q := t/10
    let r := t%10
    have eq : 10*q+r = t := Nat.div_add_mod t 10
    have rem : r≤10 := by unfold r;omega
    have line := interpolate (q:= q) rem (ih (by omega)) (fun h => ih (by omega))
    have tail := digitTail q r rem
    rw [digitDecade] at tail
    have := Nat.mul_le_mul_right r rem
    rw [← eq,Nat.mul_succ 9,Nat.add_mul,Nat.mul_add (9*u),Nat.mul_left_comm (9*u) 10 q,
      Nat.mul_comm (9*u) r]
    omega

end Classification.Decimal.PairCycle.Sync

-- Classification.Decimal.PairCycle.Sync.Boost
namespace Classification.Decimal.PairCycle.Sync

private def reset (C : Int) (u j t : Nat) :=
  if t≤10^u then 10^u+digitTotal t-(9*(j:Int)-9*(u:Int)-C).toNat*t else 0

variable {C : Int} {u j t : Nat}

private theorem resetBound (h : 27*(u:Int)+2*C+2≤18*(j:Int)) (t : Nat) :
    reset C u j t≤10^u-t := by
  unfold reset
  split
  next ht =>
    have a := average ht
    have rate : 9*u+2≤2*(9*(j:Int)-9*(u:Int)-C).toNat := by omega
    have g := Nat.mul_le_mul_right t rate
    rw [Nat.add_mul,Nat.mul_assoc 2] at g
    omega
  omega

private theorem resetStep (h : 27*(u:Int)+2*C+2≤18*(j:Int))
    (pos : 0 < reset C u j t) :
    (reset C u j t:Int)+D.s t+9*u+C≤(reset C u j (t+1):Int)+9*j := by
  have bound := resetBound h t
  have lt : t+1≤10^u := by omega
  unfold reset at pos ⊢
  rw [if_pos (Nat.le_of_lt lt)] at pos ⊢
  rw [if_pos lt,digitTotal,Nat.mul_succ]
  omega

theorem boost {C : Int} {H u j v : Nat} (hu : 1 ≤ u) (hj : u < j) (hv : j ≤ v)
    (h : 27*(u:Int)+2*C+2 ≤ 18*(j:Int))
    (size : 9*v+C.toNat+2 < 10^(v-j))
    (r : D.Rev (C-1) H (10^u) false) : D.Rev C H (10^v) false := by
  intro c hc
  let Q := 10^u
  let N := 10^j
  let L := 9*v+C.toNat
  have pos : 0 < N := D.pow_pos j
  have fit : Q ≤ N := D.pow_mono (Nat.le_of_lt hj)
  have r' (a : Nat) := r (c-(a+1:Nat)) (by omega)
  let f (a : Nat) := Classical.choose (r' a)
  have hf (a i : Nat) := Classical.choose_spec (r' a) i
  let k := fun i => D.s (i/N)-1
  let g := fun i => if i < N then Q+(N-i)*L else max (f (k i) (i%N)) (reset C u j (N-i%N))
  have m (i : Nat) : i%N < N := Nat.mod_lt _ pos
  have top (i : Nat) : g i ≤ Q+(N-i)*L := by
    have cap : f (k i) (i%N) ≤ Q := (hf (k i) (i%N)).2.1
    have : reset C u j (N-i%N) ≤ Q := Nat.le_trans (resetBound h _) (Nat.sub_le _ _)
    unfold g
    split <;> omega
  have bound (i : Nat) : g i ≤ 10^v := by
    have d := Nat.mul_le_mul_left N (Nat.le_of_lt size)
    rw [show 9*v+C.toNat+2 = L+2 by rfl,Nat.mul_add,Nat.mul_comm N L] at d
    have e : N*10^(v-j)=10^v := by unfold N;rw [← Nat.pow_add,Nat.add_sub_of_le hv]
    rw [e] at d
    have l := Nat.mul_le_mul_right L (Nat.sub_le N i)
    rw [Nat.mul_comm N L] at l
    have := top i
    omega
  refine ⟨g,fun i => ⟨?_,bound i,?_⟩⟩
  · have a := hf (k i) (i%N)
    have t : H ≤ f (k i) (i%N) := a.1
    have y : H ≤ Q := Nat.le_trans a.1 a.2.1
    unfold g
    split <;> omega
  intro x hx _
  by_cases early : i < N
  · have a := top (i+1)
    have l : D.s x≤9*v := D.lowInclusive (by omega : 1 ≤ v) (Nat.le_trans hx (bound _))
    unfold g
    rw [if_pos early,show N-i = N-(i+1)+1 by omega,Nat.succ_mul]
    unfold L ZeroCycle.Short.Radix.F at *
    omega
  have xq : x ≤ Q := by
    have := top (i+1)
    rw [Nat.sub_eq_zero_of_le (by omega : N ≤ i+1),Nat.zero_mul] at this
    omega
  have small (t : Nat) (ht : i%N+t+1 = N) (xt : x ≤ reset C u j t) (rt : 0 < reset C u j t) :
      (D.F x:Int)+c ≤ (g i:Int)+D.s i := by
    have step := resetStep h rt
    have cost : 1+D.s (i%N) ≤ D.s i := D.costMod (p:= j) (by change N ≤ i;omega)
    have eq : D.s (N-1-i%N)+D.s (i%N)=9*j := D.complement j _ (m i)
    rw [show N-1-i%N = t by omega] at eq
    have dx : D.s x≤9*u := D.lowInclusive hu xq
    unfold g ZeroCycle.Short.Radix.F
    rw [if_neg early,show N-i%N = t+1 by omega]
    omega
  by_cases last : i%N+1 = N
  · have q : reset C u j 0 = Q := by simp [reset,digitTotal,Q]
    have positive : 0 < Q := D.pow_pos _
    exact small 0 (by omega) (by omega) (by omega)
  have dv : (i+1)/N = i/N := by
    have e := Nat.div_add_mod i N
    have := m i
    apply Nat.le_antisymm _ ((Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.mul_comm];omega))
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [Nat.succ_mul,Nat.mul_comm (i/N)]
    omega
  have rem : (i+1)%N = i%N+1 := by
    have := m i
    rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt (by omega : i%N+1 < N)]
  have a : k (i+1) = k i := by unfold k;rw [dv]
  unfold g at hx
  rw [if_neg (by omega : ¬i+1 < N),rem,a] at hx
  by_cases sm : x ≤ f (k i) (i%N+1)
  · have e := D.s_pos (i/N) ((Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.one_mul];omega))
    have d : k i+1 = D.s (i/N) := by unfold k;omega
    have q := (hf (k i) (i%N)).2.2 _ sm (by intro;contradiction)
    change (D.F x:Int)+(c-((k i+1:Nat):Int)) ≤ (f (k i) (i%N):Int)+D.s (i%N) at q
    have eq : D.s i = D.s (i/N)+D.s (i%N) := D.splitDigit i j
    unfold g
    rw [if_neg early]
    omega
  have := m i
  exact small (N-(i%N+1)) (by omega) (by omega) (by omega)

end Classification.Decimal.PairCycle.Sync

-- Classification.Decimal.PairCycle.Sync.Tower
namespace Classification.Decimal.PairCycle.Sync

theorem secondRev : D.Rev 2 10100 (10^11) false :=
  boost (u:=5) (j:=8) (by decide) (by decide) (by decide)
    (by decide) (by decide) initialRev

private theorem firstRoof : D.Rev 11 10100 (10^740) false := by
  have r3 : D.Rev 3 10100 (10^20) false :=
    boost (u:=11) (j:=17) (by decide) (by decide) (by decide)
      (by decide) (by decide) secondRev
  have r4 : D.Rev 4 10100 (10^34) false :=
    boost (u:=20) (j:=31) (by decide) (by decide) (by decide)
      (by decide) (by decide) r3
  have r5 : D.Rev 5 10100 (10^55) false :=
    boost (u:=34) (j:=52) (by decide) (by decide) (by decide)
      (by decide) (by decide) r4
  have r6 : D.Rev 6 10100 (10^88) false :=
    boost (u:=55) (j:=84) (by decide) (by decide) (by decide)
      (by decide) (by decide) r5
  have r7 : D.Rev 7 10100 (10^137) false :=
    boost (u:=88) (j:=133) (by decide) (by decide) (by decide)
      (by decide) (by decide) r6
  have r8 : D.Rev 8 10100 (10^211) false :=
    boost (u:=137) (j:=207) (by decide) (by decide) (by decide)
      (by decide) (by decide) r7
  have r9 : D.Rev 9 10100 (10^322) false :=
    boost (u:=211) (j:=318) (v:=322) (by decide) (by decide) (by decide)
      (by decide) (by decide) r8
  have r10 : D.Rev 10 10100 (10^489) false :=
    boost (u:=322) (j:=485) (v:=489) (by decide) (by decide) (by decide)
      (by decide) (by decide) r9
  have r11 : D.Rev 11 10100 (10^740) false :=
    boost (u:=489) (j:=735) (v:=740) (by decide) (by decide) (by decide)
      (by decide) (by decide) r10
  exact r11

private theorem firstSize {p q k : Nat} (eq : 9*k+1=10^p) (gap : q+2 ≤ p) :
    2*(10^p+10^q)≤19*k := by
  have g : 10^(q+2)≤10^p := D.pow_mono gap
  have : 0<10^q := D.pow_pos _
  rw [Nat.pow_add] at g
  omega

private theorem raises {H u : Nat} (hu : 21 ≤ u) (base : D.Rev 0 H (10^u) false)
    (c : Nat) (hc : c≤19) : D.Rev c H (10^(4^c*u)) false := by
  induction c with
  | zero => rw [Nat.pow_zero,Nat.one_mul];exact base
  | succ c ih =>
    have floor : u≤4^c*u := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact Reverse.raise D (u:=4^c*u) (C:= c) (by omega) (by omega) (ih (by omega))

private theorem laterRoof {a : Nat} (ha : 10^100 ≤ a) :
    ∃ W, D.Rev 19 (9*a+19) W false ∧ 2*W≤10^a := by
  let u := (a-1)/4^19
  have hu : 21 ≤ u ∧ 4^19*u < a ∧ a≤4^19*(u+1) := by unfold u;omega
  have size : 12*(9*(a+3))≤10^u := by
    have g : 300*(u-14)+600<10^(u-14) := Reverse.growth D _ (by omega)
    have e : 10^u=10^(u-14)*10^14 := by
      rw [← Nat.pow_add,Nat.sub_add_cancel (by omega : 14 ≤ u)]
    omega
  have small := (PairCycle.large (by omega : 14 ≤ a+3)).1
  rw [Cap,if_neg (by omega : a+3≠2),if_neg (by omega : a+3≠3),
    if_neg (by omega : ¬a+3≤13),if_neg (by omega : ¬a+3≤111)] at small
  have base : D.Rev 0 (9*a+19) (10^u) false :=
    D.revMono small (by omega) (by omega) size
  exact ⟨_,raises hu.1 base 19 (by decide),Nat.le_of_lt (D.double hu.2.1)⟩

private theorem initialPivot {p q k : Nat} (eq : 9*k+1=10^p) (cap : 9*p+10≤10100)
    (roof : D.Rev 11 10100 (10^q) false) : D.Rev 10 (9*k+8) (10^p+10^q) false := by
  apply D.powPivot (C:=10) (L:=10100) p
  · change 9*k+8≤10^p+10100
    rw [← eq];omega
  · change ((9*p:Nat):Int)+10≤(10100:Nat);omega
  exact roof

theorem reverseTower {k : Nat} (shape : 9*k+1=10^1111 ∨ ∃ a≥10^100, k=10^a) :
    ∃ V, D.Rev 10 (9*k+8) V false ∧ 2*V≤19*k := by
  rcases shape with eq | ⟨a,ha,rfl⟩
  · exact ⟨_,initialPivot (p:=1111) (q:=740) eq (by decide) firstRoof,
      firstSize (p:=1111) (q:=740) eq (by decide)⟩
  obtain ⟨W,roof,size⟩ := laterRoof ha
  refine ⟨9*10^a+W,?_,by omega⟩
  apply D.pivotRev (C:=10) (P:=9*10^a) (L:=9*a+19) (by omega)
  · intro x hx
    have bound : D.s x≤9*(a+1) :=
      D.lowDigits (a+1) _ (by change x<10^(a+1);rw [Nat.pow_succ];omega)
    unfold ZeroCycle.Short.Radix.F;omega
  rw [Speed.nineSum]
  exact roof

end Classification.Decimal.PairCycle.Sync

-- Classification.Decimal.PairCycle.Sync.Repair
namespace Classification.Decimal.PairCycle.Sync
open Envelope (Track prior sameBlock)

private def digits7 (x : Nat) := dig (x/1000)+dig (x%1000)

private theorem digits7Eq {x : Nat} (hx : x<10^7) : digits7 x = D.s x := by
  have e : D.s x = D.s (x/1000)+D.s (x%1000) := D.splitDigit _ 3
  rw [e,digits7,digEq _ (by omega),digEq _ (by omega)]

private def best (z : Nat) := max (z+digits7 z) (prior z+digits7 (prior z))

private theorem bestBound {x z : Nat} (le : x ≤ z) (same : x%9 = z%9)
    (small : z<10^7) : x+D.s x ≤ best z := by
  have low : prior z ≤ z := Nat.sub_le _ _
  rw [best,digits7Eq small,digits7Eq (by omega : prior z<10^7)]
  by_cases h : x/1000 = z/1000
  · exact Nat.le_trans (sameBlock le same h) (Nat.le_max_left _ _)
  by_cases t : x/1000+1 = z/1000
  · apply Nat.le_trans _ (Nat.le_max_right _ _)
    have prev : prior z=1000*(z/1000)-9+(z%1000)%9 := by unfold prior;omega
    have endBlock : x/1000 = prior z/1000 := by rw [prev];omega
    have label : z%9 = prior z%9 := by unfold prior;omega
    exact sameBlock (by rw [prev];omega) (same.trans label) endBlock
  have : D.s x≤63 := D.lowDigits 7 _ (by change x<10^7;omega)
  omega

private def rounded (u b : Nat) := b-(b+u+(if u%2=0 then 3 else 6))%9

private def update (u b : Nat) := max 40000 (best (rounded u b)+dig u-62)

private def verify : Nat → Nat → Bool
  | 0,b => decide (b≤992911)
  | u+1,b => decide (b<10^7) && verify u (update u b)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem terminal : verify 1000 1001330 = true := by decide +kernel

private theorem restart {n b : Nat} (test : verify n b = true) (large : 40000 ≤ b)
    {r : Nat} (le : r ≤ n) : ∃ v, 40000 ≤ v ∧ verify r v = true := by
  induction n generalizing b with
  | zero => rw [show r=0 by omega];exact ⟨b,large,test⟩
  | succ n ih =>
    by_cases e : r = n+1
    · rw [e];exact ⟨b,large,test⟩
    rw [verify,Bool.and_eq_true] at test
    exact ih test.2 (Nat.le_max_left _ _) (by omega)

private theorem next {m t x y u b : Nat} (hm : 7 ≤ m) (time : t+1+u=10^m) (small : u<1000)
    (tag : Stamp 3 1 0 t x) (le : x ≤ b) (cap : b<10^7)
    (step : y+D.s t+0 ≤ x+D.s x+1) : y ≤ update u b := by
  have even : 10^m%2=0 := by
    rw [show 10^m=10*10^(m-1) by rw [← Nat.pow_succ',show (m-1).succ = m by omega]]
    omega
  have := power m
  have good : x ≤ rounded u b ∧ x%9 = rounded u b%9 := by
    have e := tag.2
    unfold Envelope.phase at e
    unfold rounded
    split at e <;> split <;> omega
  have high : rounded u b ≤ b := Nat.sub_le _ _
  have := bestBound good.1 good.2 (by omega)
  have clock : D.s (10^m-1-u)+D.s u=9*m := D.complement m u (by change u<10^m;omega)
  rw [show 10^m-1-u = t by omega,digEq u (by omega)] at clock
  unfold update;omega

theorem repair {m i x y : Nat} (hm : 7 ≤ m) (lo : 10^m ≤ i+1000)
    (start : x≤40000 ∨ (i+1000=10^m ∧ x≤1001330))
    (tag : Stamp 3 1 0 i x) (p : Track 1 0 i x (10^m) y) : y+6500≤1000000 := by
  suffices follow : ∀ j z, Track 1 0 i x j z → j≤10^m →
      ∃ b, z ≤ b ∧ verify (10^m-j) b = true by
    obtain ⟨b,le,g⟩ := follow _ _ p (Nat.le_refl _)
    rw [Nat.sub_self,verify,decide_eq_true_eq] at g
    omega
  intro j z path time
  induction path with
  | start =>
    rcases start with low|⟨eq,low⟩
    · obtain ⟨b,a,g⟩ := restart terminal (by decide) (by omega : 10^m-i≤1000)
      exact ⟨b,by omega,g⟩
    rw [show 10^m-i=1000 by omega]
    exact ⟨_,low,terminal⟩
  | @step t v w past step _ ih =>
    obtain ⟨b,le,g⟩ := ih (by omega)
    have := past.time
    rw [show 10^m-t=10^m-(t+1)+1 by omega,verify,Bool.and_eq_true,decide_eq_true_eq] at g
    exact ⟨_,next hm (by omega) (by omega) (tag.last past) le g.1 step,g.2⟩

end Classification.Decimal.PairCycle.Sync

-- Classification.Decimal.PairCycle.Sync.Delay
namespace Classification.Decimal.PairCycle.Sync
open Envelope (Track phase boundStep boundStepSpec)

private def firstScan : Nat → Nat → Nat → Bool
  | 0,_,v => decide (v≤22)
  | n+1,i,v => decide (v≤1122) && firstScan n (i+1)
      (boundStep 1 54 i (if i%2=0 then 6 else 3) v)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem firstChecked : firstScan 9880 120 54 = true := by decide +kernel

variable {m i j x y : Nat}

private theorem startScan (lo : 120 ≤ i) (hi : i≤10000) :
    ∃ v, firstScan (10000-i) i v = true := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases e : i+1=120
    · rw [e];exact ⟨54,firstChecked⟩
    obtain ⟨v,g⟩ := ih (by omega) (by omega)
    rw [show 10000-i=10000-(i+1)+1 by omega,firstScan,Bool.and_eq_true] at g
    exact ⟨_,g.2⟩

private theorem delayFirstWord (lo : 120 ≤ i) (hi : j≤10000) (low : x≤54)
    (tag : Stamp 3 2 1 i x) (p : Track 2 1 i x j y) :
    y≤1122 ∧ (j=10000 → y≤54) := by
  suffices run : ∃ v, firstScan (10000-j) j v = true ∧ y ≤ max 54 v by
    obtain ⟨v,test,h⟩ := run
    by_cases last : j=10000
    · rw [show 10000-j=0 by omega,firstScan,decide_eq_true_eq] at test
      omega
    rw [show 10000-j=10000-(j+1)+1 by omega,firstScan,Bool.and_eq_true,
      decide_eq_true_eq] at test
    omega
  induction p with
  | start =>
    obtain ⟨v,test⟩ := startScan lo hi
    exact ⟨v,test,by omega⟩
  | @step t v z past le _ ih =>
    obtain ⟨b,test,small⟩ := ih (by omega)
    rw [show 10000-t=10000-(t+1)+1 by omega,firstScan,Bool.and_eq_true,
      decide_eq_true_eq] at test
    have lab : phase 1 0 t v=(if t%2=0 then 6 else 3) := by
      have old := (tag.last past).2
      unfold phase at old ⊢
      split at old <;> split <;> omega
    have top := boundStepSpec (by omega : max 54 b<20000) small hi lab
      (by omega : z+D.s t ≤ v+D.s v+1)
    exact ⟨_,test.2,Nat.le_trans top (Nat.le_max_right _ _)⟩

private theorem firstPart (hm : 6 ≤ m) (time : 10^m+120 ≤ i)
    (stop : j≤10^m+10000) (low : x≤54)
    (tag : Stamp 3 2 0 i x) (path : Track 2 0 i x j y) :
    y≤1122 ∧ (j=10^m+10000 → y≤54) := by
  have size : 10000≤10^m := D.pow_mono (by omega : 4 ≤ m)
  have := path.time
  have a : 1*10^m+(i-10^m) = i := by omega
  have b : 1*10^m+(j-10^m) = j := by omega
  have g := Stamp.removeClock (Q:=1) (n:= m) (i:= i-10^m)
    (by rw [a];exact tag : Stamp 3 2 0 _ x) (by omega)
  have t := Envelope.removeClock (Q:=1) (n:= m) (i:= i-10^m) (j:= j-10^m)
    (by rw [a,b];exact path : Track 2 0 _ x _ y) (by omega)
  rw [D.small 1 (by decide)] at g t
  have h := delayFirstWord (by omega) (by omega) low g t
  exact ⟨h.1,fun _ => h.2 (by omega)⟩

private theorem laterWords (hm : 6 ≤ m) :
    Block 3 2 0 (10^m+10000) (10^(m+1)-(10^m+10000)) 0 240 1330 240 := by
  let q := 10^(m-4)+1
  have start : 10^m+10000 = q*10^4 := by
    unfold q;rw [Nat.succ_mul,← Nat.pow_add,Nat.sub_add_cancel (by omega : 4 ≤ m)]; rfl
  have span : 10^(m+1-4)=10*10^(m-4) := by
    rw [← Nat.pow_succ',show (m-4).succ = m+1-4 by omega]
  have pos : 0<10^(m-4) := D.pow_pos _
  have later : q<10^(m+1-4) := by rw [span];unfold q;omega
  rw [start]
  apply suffix (by decide : 1≤4) (by omega : 4 ≤ m+1) later (by intro;omega) _
    (fun _ h => weak h)
  intro t lo hi
  rw [span] at hi
  have top : t/10^(m-4)<10 := (Nat.div_lt_iff_lt_mul pos).mpr hi
  have first : 1 ≤ t/10^(m-4) := (Nat.le_div_iff_mul_le pos).mpr (by unfold q at lo;omega)
  have e : D.s t = D.s (t/10^(m-4))+D.s (t%10^(m-4)) := D.splitDigit t (m-4)
  rw [D.small _ top] at e
  have paid : 2 ≤ D.s t := by
    by_cases eq : t/10^(m-4)=1
    · have rem := Nat.div_add_mod t (10^(m-4))
      rw [eq,Nat.mul_one] at rem
      have := D.s_pos (t%10^(m-4)) (by unfold q at lo;omega)
      omega
    omega
  exact ⟨D.s t-2,by rw [D.s_zero];omega,.inl rfl⟩

theorem delay {m i j x y : Nat} (hm : 6 ≤ m) (time : 10^m+120 ≤ i)
    (endAt : j≤10^(m+1)) (low : x≤54) (tag : Stamp 3 2 0 i x)
    (path : Track 2 0 i x j y) : y≤1330 := by
  by_cases early : j≤10^m+10000
  · have := (firstPart hm time early low tag path).1;omega
  have later := laterWords hm
  by_cases late : 10^m+10000 ≤ i
  · exact (later late (by omega) (by omega) tag path).1
  obtain ⟨v,left,right⟩ := path.cutAt (by omega : i≤10^m+10000) (by omega)
  have := (firstPart hm time (Nat.le_refl _) low tag left).2 rfl
  exact (later (Nat.le_refl _) (by omega) (by omega) (tag.last left) right).1

end Classification.Decimal.PairCycle.Sync

-- Classification.Decimal.PairCycle.Sync.GapStart
namespace Classification.Decimal.PairCycle.Sync
open Envelope

private theorem removePhase {B j y : Nat} (time : B ≤ j) (top : B ≤ y) :
    phase 1 0 j y = phase 1 0 (j-B) (y-B) := by
  unfold phase;omega

private theorem removeStamp {B j y : Nat} (ten : 10 ∣ B) (time : B ≤ j) (top : B ≤ y)
    (tag : Stamp 3 1 0 j y) : Stamp 3 1 0 (j-B) (y-B) := by
  unfold Stamp at tag ⊢
  rw [removePhase time top,show j%2=(j-B)%2 by omega] at tag
  exact tag

theorem strip {m B i x j y : Nat} (align : 10^m ∣ B) (ten : 10 ∣ B)
    (room : B≤100*10^m) (start : B ≤ i) (small : x ≤ B+9*m+40)
    (path : Lag i x j y) (stop : j ≤ B+10^m) (top : B ≤ y) :
    ∃ a b, b≤9*m+40 ∧ Lag a b (j-B) (y-B) := by
  induction path with
  | start tag =>
    exact ⟨_,_,by omega,.start (removeStamp ten start top tag)⟩
  | @step t v w past lag le update ih =>
    have time : B ≤ t := Nat.le_trans start past.track.time
    by_cases low : v < B
    · have bound : D.s v≤9*(m+2) :=
        D.lowDigits (m+2) v (by change v<10^(m+2);rw [Nat.pow_add];omega)
      have tag := (Lag.step past lag le update).last
      exact ⟨_,_,by omega,.start (removeStamp ten (by omega) top tag)⟩
    have above : B ≤ v := by omega
    obtain ⟨a,b,h,r⟩ := ih (by omega) above
    have digits := Speed.prefixDigits align (by omega : t-B<10^m)
    rw [Nat.add_sub_of_le time] at digits
    have bound := D.subadd B (v-B)
    rw [Nat.add_sub_of_le above] at bound
    rw [removePhase (by omega : B ≤ t+1) top,removePhase time above,
      show t+1-B = t-B+1 by omega] at update
    rw [show t+1-B = t-B+1 by omega]
    exact ⟨a,b,h,.step r (by omega) (by omega) update⟩

theorem tailQuarter {m B i x y : Nat} (big : 4 ≤ m) (align : 10^m ∣ B)
    (room : B≤100*10^m) (small : x ≤ B) (path : Lag i x (B+10^m) y) :
    4*y≤4*B+10^m := by
  have size : 10000≤10^m := D.pow_mono big
  have ten : 10 ∣ B := Nat.dvd_trans (Nat.pow_dvd_pow 10 (by omega : 1 ≤ m)) align
  by_cases early : y < B
  · omega
  have segment : ∃ t v, B ≤ t ∧ v ≤ B+9*m+40 ∧ Lag t v (B+10^m) y := by
    by_cases late : B+2 ≤ i
    · exact ⟨i,x,by omega,by omega,path⟩
    obtain ⟨z,_,r,h⟩ := path.cut (by omega : i ≤ B+2) (by omega)
    have := h (by omega)
    exact ⟨B+2,z,by omega,by omega,r⟩
  obtain ⟨t,v,time,low,q⟩ := segment
  obtain ⟨a,b,h,r⟩ := strip align ten room time low q (Nat.le_refl _) (by omega)
  rw [Nat.add_sub_cancel_left] at r
  have := PairCycle.quarter big h r
  omega

theorem gapStart {i x y : Nat} (low : x≤40000) (path : Lag i x 1000000 y) :
    y+6500≤1000000 := by
  have := tailQuarter (m:=5) (B:=900000) (by decide) (by decide)
    (by decide) (by omega : x≤900000) path
  omega

theorem endLag {k i x y : Nat} (hk : 96 ≤ k) (top : x≤9*10^k-10^(k-1))
    (path : Lag i x (9*10^k) y) : 4*y+3*10^(k-1)≤4*(9*10^k) := by
  have scale : 10^k=10*10^(k-1) := by
    rw [← Nat.pow_succ',show (k-1).succ = k by omega]
  have endTime : 9*10^k=89*10^(k-1)+10^(k-1) := by omega
  rw [endTime] at path
  have := tailQuarter (by omega : 4 ≤ k-1) (Nat.dvd_mul_left (10^(k-1)) 89)
    (by omega) (by omega : x≤89*10^(k-1)) path
  omega

end Classification.Decimal.PairCycle.Sync

-- Classification.Decimal.PairCycle.Sync.Gap
namespace Classification.Decimal.PairCycle.Sync
open Envelope (Track)

variable {i j m x y : Nat}

theorem wait120 (pos : 0 < i) (low : x+6500≤1000000) (time : j ≤ i+120)
    (q : Track 1 0 i x j y) : y<1000000 := by
  suffices y ≤ x+54*(j-i) by omega
  induction q with
  | start => omega
  | @step t v w past le _ ih =>
    have := past.time
    have := ih (by omega)
    have := D.s_pos t (by omega)
    have : D.s v≤54 := D.lowDigits 6 _ (by change v<1000000;omega)
    omega

theorem narrow (hm : 6 ≤ m) (lo : 10^m ≤ i) (hi : j≤10^(m+1))
    (low : x+6500≤1000000) (tag : Stamp 3 1 0 i x) (q : Track 1 0 i x j y) :
    y≤1001330 := by
  by_cases top : y<1000000
  · omega
  have pos : 0<10^m := D.pow_pos _
  have eq : 2+0=1+D.s 1000000+0 := by rw [show D.s 1000000=1 from D.powSum 6]
  suffices g : ∃ t v, 10^m+120 ≤ t ∧ v≤54 ∧ Stamp 3 2 0 t v ∧
      Track 2 0 t v j (y-1000000) by
    obtain ⟨t,v,time,b,h,p⟩ := g
    have := delay hm time hi b h p;omega
  induction q with
  | start => omega
  | @step t v w past le e ih =>
    have a := past.time
    have full := Track.step past le e
    by_cases belowLimit : v<1000000
    · have after : 10^m+120 ≤ t+1 := by
        by_cases early : t+1 ≤ i+120
        · have := wait120 (by omega) low early full;omega
        omega
      have : D.s v≤54 := D.lowDigits 6 _ (by change v<1000000;omega)
      exact ⟨t+1,_,after,by omega,(tag.last full).excess eq (by omega),.start⟩
    obtain ⟨u,b,lim,small,r,h⟩ := ih (by omega) belowLimit
    have d := D.subadd 1000000 (v-1000000)
    rw [Nat.add_sub_of_le (by omega : 1000000 ≤ v)] at d
    rw [Envelope.excessPhase eq (by omega : 1000000 ≤ v),
        Envelope.excessPhase eq (by omega : 1000000 ≤ w)] at e
    exact ⟨u,b,lim,small,r,.step h (by omega) e⟩

theorem renew (hm : 6 ≤ m) (lo : 10^m ≤ i) (small : x+6500≤1000000)
    (late : 10^m < i → x≤40000) (tag : Stamp 3 1 0 i x)
    (q : Track 1 0 i x (10^(m+1)) y) : y+6500≤1000000 := by
  have scale : 10^(m+1)=10*10^m := Nat.pow_succ'
  have size : 1000000≤10^m := D.pow_mono hm
  by_cases last : 10^(m+1) ≤ i+1000
  · exact repair (by omega) last (.inl (late (by omega))) tag q
  obtain ⟨z,l,r⟩ := q.cutAt (by omega : i≤10^(m+1)-1000) (by omega)
  have h := narrow hm lo (by omega) small tag l
  exact repair (by omega) (by omega) (.inr ⟨by omega,h⟩) (tag.last l) r

theorem fixedGap (hm : 6 ≤ m) (small : x≤40000) (p : Lag i x (10^m) y) :
    y+6500≤1000000 := by
  induction m generalizing y with
  | zero => omega
  | succ m ih =>
    by_cases base : m=5
    · subst m;exact gapStart small p
    by_cases late : 10^m ≤ i
    · exact renew (by omega) late (by omega) (fun _ => small) p.tag p.track
    obtain ⟨z,b,r,_⟩ := p.cut (by omega : i≤10^m) (D.powStrict (by omega : m < m+1))
    exact renew (by omega) (Nat.le_refl _) (ih (by omega) b) (by intro;omega) r.tag r.track

end Classification.Decimal.PairCycle.Sync

-- Classification.Decimal.PairCycle.Sync.Data
namespace Classification.Decimal.PairCycle.Sync
open PairCycle.Sort (Phase tick U W)

def Shape (k : Nat) := 9*k+1=10^1111 ∨ ∃ a≥10^100, k=10^a

structure Data (k T K e : Nat) : Prop where
  big : 1111 ≤ k
  kind : (k=1111 ∧ T=10^k ∧ K+2 = T ∧ e=0) ∨
    (Shape k ∧ T=9*10^k ∧ K+1 = T+e ∧ e≤1)

def width (k : Nat) := 10^(k/40)
def start (k : Nat) := 10^(2*(k/40)+10)
def cap (k : Nat) := 2*10^(k/40+4)
def dist (T : Nat) (y : Int) := ((T:Int)-1-y).toNat

structure Ribbon (k T K e : Nat) (y : Nat → Int) : Prop where
  data : Data k T K e
  step : ∀ t, t<19*10^k → y t = tick K e (t+1) (y (t+1))
  phase : ∀ t≤19*10^k, Phase t (y t)
  low : ∀ t≤19*10^k, -((9*k+18:Nat):Int) ≤ y t
  high : ∀ t≤19*10^k, y t≤((T+width k:Nat):Int)
  tight : T=9*10^k → ∀ t≤19*10^k, 2*y t≤((2*T+19*k:Nat):Int)

variable {k T K e : Nat}

theorem Data.range (g : Data k T K e) :
    10^k ≤ T ∧ T≤9*10^k ∧ K ≤ T ∧ T ≤ K+2 ∧ e≤1 := by
  have := g.kind;omega

theorem Data.balance (g : Data k T K e) : K%9+1 = e ∨ K%9+1 = e+9 := by
  have := power k
  have := g.kind;omega

theorem Data.grow (g : Data k T K e) : 300*k+600<10^k :=
  Reverse.growth D _ (by have := g.big;omega)

end Classification.Decimal.PairCycle.Sync

-- Classification.Decimal.PairCycle.Sync.Word
namespace Classification.Decimal.PairCycle.Sync
open PairCycle.Sort (Phase tick)

structure Word (k T K e B : Nat) (y : Nat → Int) extends Ribbon k T K e y where
  row : (T=10^k ∧ B=2*10^k) ∨ (T=9*10^k ∧ (B=19*10^k ∨ B=10*10^k))

def inside (T : Nat) (y : Int) := 0 ≤ y ∧ y<(T:Int)

variable {k T K e B i j x u : Nat} {y : Nat → Int}

theorem Word.bounds (g : Word k T K e B y) :
    10^k ≤ T ∧ T ≤ B ∧ B≤19*10^k ∧ B-T≥10^k := by have := g.row;omega

theorem Word.cost (g : Word k T K e B y) (time : i < T) :
    D.s (B-1-i)+D.s i=9*k+(if T=10^k then 1 else 9) := by
  let P := 10^k
  have pos : 0 < P := D.pow_pos _
  let a := i/P
  let v := i%P
  have low : v < P := Nat.mod_lt _ pos
  have eq : a*P+v = i := by unfold a v;rw [Nat.mul_comm,Nat.div_add_mod]
  have d : D.s i = D.s a+D.s v := by rw [← eq];exact D.prefixSum a k _ low
  have comp : D.s (P-1-v)+D.s v=9*k := D.complement _ _ low
  have one (q : Nat) (top : B = q*P) :
      D.s (B-1-i)+D.s i = D.s (q-1-a)+D.s a+9*k := by
    have room := g.bounds
    have lt : a < q := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
    have split : D.s ((q-1-a)*P+(P-1-v)) = D.s (q-1-a)+D.s (P-1-v) :=
      D.prefixSum _ k _ (by change P-1-v < P;omega)
    have rel : (q-1-a)*P+a*P+P = q*P := by rw [← Nat.add_mul,← Nat.succ_mul,
      show (q-1-a+a).succ = q by omega]
    rw [show B-1-i=(q-1-a)*P+(P-1-v) by omega,split,d];omega
  have := Nat.zero_le a
  rcases g.row with ⟨rfl,eqB⟩|⟨rfl,eqB|eqB⟩
  · have zero : a=0 := Nat.div_eq_of_lt time
    rw [one 2 eqB,zero,if_pos rfl,D.s_zero,show D.s (2-1-0)=1 from D.small 1 (by decide)]
    omega
  · have h : a<9 := (Nat.div_lt_iff_lt_mul pos).mpr time
    rw [one 19 eqB,Ascend.digit (by omega),D.small a (by change a<10;omega),
      if_neg (by change ¬9*P = P;omega)]
    unfold Ascend.sum;omega
  · have h : a<9 := (Nat.div_lt_iff_lt_mul pos).mpr time
    rw [one 10 eqB,D.small (10-1-a) (by change _<10;omega),
      D.small a (by change a<10;omega),if_neg (by change ¬9*P = P;omega)]
    omega

theorem Word.complement (g : Word k T K e B y) (lo : x < T) :
    D.s (T-1-x)+D.s x+1=9*k+(if T=10^k then 1 else 9) := by
  rcases g.row with ⟨rfl,_⟩|⟨rfl,_⟩
  · rw [if_pos rfl]
    have : D.s (10^k-1-x)+D.s x=9*k := D.complement _ _ lo
    omega
  have pos : 0<10^k := D.pow_pos _
  let a := x/10^k
  let v := x%10^k
  have small : a<9 := (Nat.div_lt_iff_lt_mul pos).mpr lo
  have low : v<10^k := Nat.mod_lt _ pos
  have split : a*10^k+v = x := by unfold a v;rw [Nat.mul_comm,Nat.div_add_mod]
  have d : D.s x = D.s a+D.s v := by rw [← split];exact D.prefixSum a _ _ low
  have b : D.s ((8-a)*10^k+(10^k-1-v)) = D.s (8-a)+D.s (10^k-1-v) :=
    D.prefixSum _ _ _ (by change _<10^k;omega)
  have h : D.s (10^k-1-v)+D.s v=9*k := D.complement _ _ low
  have z : (8-a)*10^k+a*10^k=8*10^k := by rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
  have := Nat.zero_le a
  rw [show 9*10^k-1-x=(8-a)*10^k+(10^k-1-v) by omega,b,d,
    D.small a (by change a<10;omega),D.small (8-a) (by change _<10;omega),if_neg (by omega)]
  omega

theorem Word.rule (g : Word k T K e B y) (time : i < T) (h : inside T (y (B-i))) :
    (T:Int)-1-y (B-(i+1))+(D.s i:Int)=
    (dist T (y (B-i)):Int)+D.s (dist T (y (B-i))) := by
  have := g.bounds
  have eq := g.step (B-(i+1)) (by omega)
  rw [tick,Nat.add_sub_cancel,show B-(i+1)+1 = B-i by omega,if_pos h.1,
    show B-(i+1) = B-1-i by omega] at eq
  unfold inside at h
  have := g.cost time
  have := g.complement (by omega : (y (B-i)).toNat < T)
  rw [show B-(i+1) = B-1-i by omega]
  rw [show dist T (y (B-i)) = T-1-(y (B-i)).toNat by unfold dist;omega];omega

theorem Word.tag (g : Word k T K e B y) (time : i ≤ T) (h : inside T (y (B-i))) :
    Tag 0 6 i (dist T (y (B-i))) := by
  have := g.bounds
  have ph := g.phase (B-i) (by omega)
  have := g.row
  have := power k
  have even : 2 ∣ 10^k := Nat.dvd_trans (by decide : 2 ∣ 10^1)
    (Nat.pow_dvd_pow 10 (by have := g.data.big;omega))
  unfold inside at h
  unfold Phase at ph
  unfold Tag dist
  split at ph <;> split <;> omega

end Classification.Decimal.PairCycle.Sync

-- Classification.Decimal.PairCycle.Sync.Interior
namespace Classification.Decimal.PairCycle.Sync
open PairCycle.Sort (tick)
open Envelope (Track)
open Ascend (Path)

variable {k T K e B i j t x u : Nat} {y : Nat → Int}

def Interior (T B : Nat) (y : Nat → Int) (i j : Nat) :=
  ∀ t, i ≤ t → t ≤ j → inside T (y (B-t))

theorem Word.negStep (g : Word k T K e B y) (time : i < T) (neg : y (B-i)<0) :
    0 ≤ y (B-(i+1)) ∧ dist T (y (B-(i+1)))≤30*k := by
  have := g.data.range
  have := g.data.big
  have := g.data.grow
  have := g.bounds
  have := g.low (B-i) (by omega)
  have clk : D.s (B-(i+1)+e)≤9*(k+2) :=
    D.lowDigits _ _ (by change _<10^(k+2);rw [Nat.pow_add];omega)
  have short := D.s_self (-1-y (B-i)).toNat
  have eq := g.step (B-(i+1)) (by omega)
  rw [tick,Nat.add_sub_cancel,show B-(i+1)+1 = B-i by omega,if_neg (by omega)] at eq
  unfold dist;omega

theorem Word.fresh (g : Word k T K e B y) (time : i < T) (out : ¬inside T (y (B-i))) :
    dist T (y (B-(i+1)))≤30*k := by
  have := g.data.big
  have := g.bounds
  by_cases neg : y (B-i)<0
  · exact (g.negStep time neg).2
  have clk : D.s (B-(i+1))≤9*(k+2) :=
    D.lowDigits _ _ (by change _<10^(k+2);rw [Nat.pow_add];omega)
  have eq := g.step (B-(i+1)) (by omega)
  rw [tick,Nat.add_sub_cancel,show B-(i+1)+1 = B-i by omega,if_pos (by omega)] at eq
  unfold inside at out
  unfold dist;omega

theorem Word.nonnegative (g : Word k T K e B y) : 0 ≤ y (B-T) := by
  have := g.bounds
  have := g.data.grow
  have cost : D.s (B-T)=1 := by
    have eq : B-T=10^k ∨ B-T=10^(k+1) := by
      have := g.row;rw [Nat.pow_succ'];omega
    rcases eq with a|a <;> rw [a] <;> exact D.powSum _
  by_cases neg : y (B-T+1)<0
  · have v := g.negStep (by omega : T-1 < T) (by rw [show B-(T-1) = B-T+1 by omega];exact neg)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ T)] at v
    exact v.1
  have h := g.step (B-T) (by omega)
  rw [tick,if_pos (by omega),Nat.add_sub_cancel,cost] at h;omega

theorem Word.portion (g : Word k T K e B y) (time : j ≤ T) (mid : inside T (y (B-j))) :
    ∃ i, i ≤ j ∧ Interior T B y i j ∧ (i=0 ∨ dist T (y (B-i))≤30*k) := by
  induction j with
  | zero =>
    exact ⟨0,Nat.le_refl _,fun t a b => by rw [show t=0 by omega];exact mid,.inl rfl⟩
  | succ j ih =>
    by_cases prev : inside T (y (B-j))
    · obtain ⟨i,lo,p,small⟩ := ih (by omega) prev
      refine ⟨i,by omega,?_,small⟩
      intro t a b
      by_cases last : t = j+1
      · rw [last];exact mid
      exact p t a (by omega)
    exact ⟨j+1,Nat.le_refl _,fun t a b => by rw [show t = j+1 by omega];exact mid,
      .inr (g.fresh time prev)⟩

theorem Word.follow (g : Word k T K e B y) (p : Path 0 i x j u) (hi : j ≤ T)
    (q : Interior T B y i T) (eq : x = dist T (y (B-i))) :
    u = dist T (y (B-j)) := by
  induction p with
  | refl => exact eq
  | @step t v w m z e tail ih =>
    have := tail.order
    have next := q (t+1) (by omega) (by omega)
    have rule := g.rule (by omega : t < T) (q t (by omega) (by omega))
    rw [eq] at e
    apply ih hi (fun r l u => q r (by omega) u)
    unfold inside at next
    unfold dist at *;omega

theorem Word.lags (g : Word k T K e B y) (q : Interior T B y i T)
    (lo : i ≤ j) (hi : j ≤ T) (unit : j%10≤2) : dist T (y (B-j)) ≤ j := by
  have := g.data.big
  have div : 100 ∣ 10^k := Nat.pow_dvd_pow 10 (by omega : 2 ≤ k)
  have align : 100 ∣ T := by
    rcases g.data.kind with ⟨_,eq,_⟩|⟨_,eq,_⟩
    · rw [eq];exact div
    rw [eq];exact Nat.dvd_mul_left_of_dvd div _
  by_cases ready : j+1 ≤ dist T (y (B-j))
  · obtain ⟨t,z,lim,top,p⟩ := PairCycle.exit (by unfold Mode;decide)
      (g.tag hi (q j lo hi)) align hi (by unfold Ready;omega)
    have eq := g.follow p lim (fun r a b => q r (by omega) b) rfl
    have := p.order
    have a := q t (by omega) lim
    unfold inside at a;unfold dist at eq;omega
  omega

theorem Word.part (g : Word k T K e B y) (q : Interior T B y i T)
    (lo : i ≤ j) (hi : j ≤ T) : Path 0 i (dist T (y (B-i))) j (dist T (y (B-j))) := by
  induction j with
  | zero => rw [show i=0 by omega];exact .refl _ _
  | succ j ih =>
    by_cases eq : i = j+1
    · rw [eq];exact .refl _ _
    have b := q (j+1) lo hi
    have r := g.rule hi (q j (by omega) (by omega))
    apply (ih (by omega) (by omega)).trans
    apply Path.step _ (.refl _ _)
    unfold inside at b;unfold dist at *;omega

end Classification.Decimal.PairCycle.Sync

-- Classification.Decimal.PairCycle.Sync.Lag
namespace Classification.Decimal.PairCycle.Sync
open Envelope (Track)
open Ascend (Path)

variable {k T K e B i j : Nat} {y : Nat → Int}

theorem Word.smallStart (g : Word k T K e B y) (q : Interior T B y i T) (lo : i ≤ T)
    (sm : i=0 ∨ dist T (y (B-i))≤30*k) : dist T (y (B-i))≤30*k := by
  rcases sm with a|a
  · subst i;have := g.lags q (Nat.le_refl _) lo (by decide);omega
  exact a

theorem Word.shift (g : Word k T K e B y) (q : Interior T B y i T)
    (lo : i ≤ j) (hi : j ≤ T) :
    Lag (i+1) (dist T (y (B-i))) (j+1) (dist T (y (B-j))) := by
  induction j with
  | zero =>
    have e : i=0 := by omega
    subst i
    have tag := g.tag hi (q 0 (Nat.le_refl _) hi)
    apply Lag.start
    unfold Tag at tag
    unfold Stamp Envelope.phase
    simp only [Nat.zero_mod,if_true] at tag
    rw [if_neg (by decide : ¬(0+1)%2=0)];omega
  | succ j ih =>
    by_cases eq : i = j+1
    · subst i
      have tag := g.tag hi (q (j+1) (Nat.le_refl _) hi)
      apply Lag.start
      unfold Tag at tag
      unfold Stamp Envelope.phase
      split at tag <;> split <;> omega
    have old := ih (by omega) (by omega)
    have a := q (j+1) lo hi
    have step : dist T (y (B-(j+1)))+D.s j=
        dist T (y (B-j))+D.s (dist T (y (B-j))) := by
      have r := g.rule hi (q j (by omega) (by omega))
      unfold inside at a
      unfold dist at *;omega
    apply Lag.step old
    · intro h
      have := g.lags q (by omega : i ≤ j) (by omega) (by omega);omega
    · have := D.nextDigit j;omega
    have := residue j
    have := residue (dist T (y (B-j)))
    unfold Envelope.phase;omega

theorem Word.terminal (g : Word k T K e B y) (q : Interior T B y i T)
    (lo : i < T) : dist T (y (B-T)) ≤ dist T (y (B-(T-1))) := by
  have prev := q (T-1) (by omega) (by omega)
  have r := g.rule (by omega : T-1 < T) prev
  rw [Nat.sub_add_cancel (by omega : 1 ≤ T)] at r
  have last := q T (by omega) (Nat.le_refl _)
  have d := g.complement (by omega : 0 < T)
  rw [Nat.sub_zero,D.s_zero] at d
  unfold inside at prev last
  have b := g.complement (by omega : (y (B-(T-1))).toNat < T)
  rw [show T-1-(y (B-(T-1))).toNat = dist T (y (B-(T-1))) by unfold dist;omega] at b
  unfold dist at *;omega

theorem Word.lastLag (g : Word k T K e B y) (q : Interior T B y i T) (lo : i < T) :
    Lag (i+1) (dist T (y (B-i))) T (dist T (y (B-(T-1)))) := by
  have p := g.shift q (by omega : i ≤ T-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ T)] at p
  exact p

end Classification.Decimal.PairCycle.Sync

-- Classification.Decimal.PairCycle.Sync.Hit
namespace Classification.Decimal.PairCycle.Sync
open Ascend (Path)

variable {k T K e B i : Nat} {y : Nat → Int}

private theorem lengthBound (hk : 1111 ≤ k) :
    start k*(20*(9*k+9))≤10^k := by
  have high : 300*(k/40)+600<10^(k/40) := Reverse.growth D _ (by omega)
  have cost : 20*(9*k+9)≤10^(k/40+2) := by rw [Nat.pow_add];omega
  apply Nat.le_trans (Nat.mul_le_mul_left (start k) cost)
  unfold start
  rw [← Nat.pow_add]
  exact D.pow_mono (by omega)

private theorem untilHit {x j z : Nat} (g : Word k T K e B y)
    (p : Path 0 i x j z) (lim : j ≤ T) (top : T ≤ z)
    (state : (x:Int)=(T:Int)-1-y (B-i))
    (gap : 20*x+10^k≤20*T+i*(20*(9*k+9))) :
    ∃ t, start k ≤ t ∧ t ≤ T ∧ y (B-t)<0 := by
  have late (t v : Nat) (high : T ≤ v) (bound : 20*v+10^k≤20*T+t*(20*(9*k+9))) :
      start k ≤ t := by
    by_cases early : t < start k
    · have := Nat.mul_lt_mul_of_pos_right early (by omega : 0<20*(9*k+9))
      have := lengthBound g.data.big
      omega
    omega
  induction p with
  | refl i x =>
    exact ⟨i,late i x top gap,lim,by omega⟩
  | @step i x v j z step rest ih =>
    have order := rest.order
    by_cases done : T ≤ x
    · exact ⟨i,late i x done gap,by omega,by omega⟩
    have mid : inside T (y (B-i)) := by unfold inside;omega
    have rule := g.rule (by omega : i < T) mid
    rw [show dist T (y (B-i)) = x by unfold dist;omega] at rule
    have digits : D.s x≤9*k+9 := by
      have := g.complement (by omega : x < T)
      split at this <;> omega
    apply ih lim top (by omega)
    rw [Nat.succ_mul i];omega

theorem hit (g : Word k T K e B y) (time : i≤2)
    (mid : inside T (y (B-i))) (ready : i+1 ≤ dist T (y (B-i)))
    (gap : 20*dist T (y (B-i))+10^k≤20*T) :
    ∃ j, start k ≤ j ∧ j ≤ T ∧ y (B-j)<0 := by
  have align : 100 ∣ T := by
    have d : 100 ∣ 10^k := Nat.pow_dvd_pow 10 (by have := g.data.big;omega : 2 ≤ k)
    rcases g.row with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact d
    exact Nat.dvd_mul_left_of_dvd d _
  have bound : i ≤ T := by have := g.bounds;have := g.data.grow;omega
  have good : PairCycle.Ready 0 6 i (dist T (y (B-i))) := by
    unfold PairCycle.Ready;omega
  obtain ⟨j,z,lim,high,path⟩ :=
    PairCycle.exit (.inl ⟨rfl,rfl⟩) (g.tag bound mid) align bound good
  apply untilHit g path lim high
  · unfold inside at mid;unfold dist;omega
  omega

end Classification.Decimal.PairCycle.Sync

-- Classification.Decimal.PairCycle.Sync.Launch
namespace Classification.Decimal.PairCycle.Sync
open PairCycle.Sort (tick)

private theorem aboveStep {k T K e B i : Nat} {y : Nat → Int}
    (g : Word k T K e B y) (nine : T=9*10^k) (time : i≤1)
    (top : (T:Int) ≤ y (B-i)) :
    (T:Int)-9*k ≤ y (B-(i+1)) ∧ y (B-(i+1))+8*k ≤ y (B-i)+2 := by
  have big := g.data.big
  have size := g.data.grow
  have side := g.bounds
  have tight := g.tight nine (B-i) (by omega)
  let z := (y (B-i)).toNat-T
  have small : z≤81*k := by unfold z;omega
  have short := Speed.shortDigits (by omega : 64 ≤ k) small
  have digits : D.s (y (B-i)).toNat=9+D.s z := by
    have sum : D.s (9*10^k+z) = D.s 9+D.s z := D.prefixSum 9 k _ (by change z<10^k;omega)
    rw [show 9*10^k+z=(y (B-i)).toNat by unfold z;omega,D.small 9 (by decide)] at sum
    exact sum
  have cost := g.cost (by omega : i < T)
  rw [if_neg (by omega : T≠10^k),D.small i (by change i<10;omega)] at cost
  have step := g.step (B-(i+1)) (by omega)
  rw [tick,Nat.add_sub_cancel,show B-(i+1)+1 = B-i by omega,if_pos (by omega : 0 ≤ y (B-i)),
    show B-(i+1) = B-1-i by omega] at step
  rw [show B-(i+1) = B-1-i by omega]
  omega

theorem launch {k T K e B : Nat} {y : Nat → Int} (g : Word k T K e B y)
    (typeB : T=9*10^k ∧ B=10*10^k) (nonneg : 0 ≤ y B)
    (gap : 20*dist T (y B)+10^k≤20*T) :
    ∃ i, i≤2 ∧ inside T (y (B-i)) ∧ i+1 ≤ dist T (y (B-i)) ∧
      20*dist T (y (B-i))+10^k≤20*T := by
  have size := g.data.grow
  have big := g.data.big
  by_cases first : y B<(T:Int)
  · have h : inside T (y (B-0)) := ⟨nonneg,first⟩
    have tag := g.tag (Nat.zero_le T) h
    refine ⟨0,by decide,h,?_,gap⟩
    rw [Tag,if_pos (by decide : 0%2=0)] at tag
    omega
  have one := aboveStep g typeB.1 (by decide : 0≤1) (by rw [Nat.sub_zero];omega)
  rw [Nat.sub_zero,show 0+1=1 by rfl] at one
  by_cases second : y (B-1)<(T:Int)
  · have h : inside T (y (B-1)) := ⟨by omega,second⟩
    have tag := g.tag (by omega : 1 ≤ T) h
    refine ⟨1,by decide,h,?_,by unfold dist;omega⟩
    rw [Tag,if_neg (by decide : ¬1%2=0)] at tag
    omega
  have two := aboveStep g typeB.1 (by decide : 1≤1) (by omega)
  rw [show 1+1=2 by rfl] at two
  have := g.tight typeB.1 B (by omega)
  refine ⟨2,by decide,?_,?_,?_⟩
  · unfold inside;omega
  · unfold dist;omega
  unfold dist;omega

end Classification.Decimal.PairCycle.Sync

-- Classification.Decimal.PairCycle.Sync.Copy
namespace Classification.Decimal.PairCycle.Sync
open PairCycle.Sort (Phase U tick finish)

def offset (k T : Nat) := if T=10^k then 10^(k-1) else 9*10^(k-2)

variable {k T K e : Nat} {y : Nat → Int}

private theorem origins (g : Data k T K e) :
    10^k ∣ T ∧ 10^(k-2) ∣ offset k T ∧ D.s (offset k T) = D.s T ∧
    D.s (T-1)+1 = D.s T+9*k ∧ offset k T+10^(k-2)≤10^k := by
  have hk := g.big
  have a : 10^(k-1)=10*10^(k-2) := by rw [← Nat.pow_succ',show (k-2).succ = k-1 by omega]
  have b : 10^k=10*10^(k-1) := by rw [← Nat.pow_succ',show (k-1).succ = k by omega]
  have pos : 0<10^k := D.pow_pos _
  unfold offset
  split
  next eq =>
    subst T
    have z : D.s (10^k-1-0)+D.s 0=9*k := D.complement k 0 pos
    rw [Nat.sub_zero,D.s_zero,Nat.add_zero] at z
    rw [show D.s (10^k)=1 from D.powSum _,show D.s (10^(k-1))=1 from D.powSum _]
    exact ⟨Nat.dvd_refl _,Nat.pow_dvd_pow _ (by omega),rfl,by omega,by omega⟩
  next ne =>
    have eq : T=9*10^k := by have := g.kind;omega
    rw [eq,Speed.nineSum,Speed.nineSum,Speed.beforeNine]
    exact ⟨Nat.dvd_mul_left _ _,Nat.dvd_mul_left _ _,rfl,by omega,by omega⟩

private theorem widthBound (g : Data k T K e) : U (9*k-1)≤10^(k-2) :=
  D.pow_mono (by have := g.big;omega : (9*k-1)/18 ≤ k-2)

theorem offsetTime (g : Data k T K e) : offset k T+U (9*k-1)≤10^k := by
  have := (origins g).2.2.2.2
  have := widthBound g
  omega

private theorem copyPhase {t : Nat} {w : Int} (g : Data k T K e)
    (phase : Phase (offset k T+t) w) : Phase t (w-(T:Int)) := by
  obtain ⟨_,div,eq,_,_⟩ := origins g
  have even : 2 ∣ offset k T :=
    Nat.dvd_trans (by decide : 2 ∣ 10^1)
      (Nat.dvd_trans (Nat.pow_dvd_pow _ (by have := g.big;omega)) div)
  have modEq : offset k T%9 = T%9 := by rw [residue,eq,← residue]
  unfold Phase at *
  split at phase <;> split <;> omega

private theorem copyTick {t : Nat} {w : Int} (g : Data k T K e)
    (time : t < U (9*k-1))
    (near : -((10^k:Nat):Int) < w-(T:Int) ∧ w-(T:Int)<((10^k:Nat):Int)) :
    tick K e (offset k T+(t+1)) w-(T:Int) = tick (9*k-1) 0 (t+1) (w-(T:Int)) := by
  obtain ⟨db,dc,eq,drop,_⟩ := origins g
  have ht := g.range.1
  have hk := g.big
  have cost := Speed.prefixDigits dc (Nat.lt_of_lt_of_le time (widthBound g))
  rw [eq] at cost
  rw [tick,if_pos (by omega : 0 ≤ w),← Nat.add_assoc,Nat.add_sub_cancel,cost,tick,
    Nat.add_sub_cancel,Nat.add_zero t]
  split
  next pos =>
    have d := Speed.prefixDigits db (by omega : (w-(T:Int)).toNat<10^k)
    rw [show T+(w-(T:Int)).toNat = w.toNat by omega] at d
    omega
  next neg =>
    have pos : 0<10^k := D.pow_pos _
    have d := Ascend.leftDigits db (by omega) (by omega : (-1-(w-(T:Int))).toNat<10^k)
    rw [show T-1-(-1-(w-(T:Int))).toNat = w.toNat by omega] at d
    omega

private theorem finishAt (r : Ribbon k T K e y) {j : Nat} (time : j≤19*10^k) :
    finish K e (19*10^k) (y (19*10^k)) = finish K e j (y j) := by
  suffices go : ∀ n, j ≤ n → n≤19*10^k → finish K e n (y n) = finish K e j (y j) from
    go _ time (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro lo _;rw [show j=0 by omega]
  | succ n ih =>
    intro lo hi
    by_cases same : j = n+1
    · rw [same]
    rw [finish,← r.step n hi]
    exact ih (by omega) (by omega)

theorem copy (r : Ribbon k T K e y)
    (near : ∀ t≤10^k, -((10^k:Nat):Int) < y t-(T:Int) ∧ y t-(T:Int)<((10^k:Nat):Int)) :
    ∃ z, Phase (U (9*k-1)) z ∧
      finish K e (19*10^k) (y (19*10^k))=
        finish K e (offset k T) ((T:Int)+finish (9*k-1) 0 (U (9*k-1)) z) ∧
      z = y (offset k T+U (9*k-1))-(T:Int) := by
  let A := offset k T
  let N := U (9*k-1)
  have cap : A+N≤10^k := offsetTime r.data
  have exactCopy : ∀ t ≤ N, finish (9*k-1) 0 t (y (A+t)-(T:Int)) = y A-(T:Int) := by
    intro t
    induction t with
    | zero => intro _;rw [finish,Nat.add_zero]
    | succ t ih =>
      intro time
      have step : y (A+t)-(T:Int) = tick (9*k-1) 0 (t+1) (y (A+(t+1))-(T:Int)) := by
        rw [r.step (A+t) (by omega),Nat.add_assoc A t 1]
        exact copyTick r.data time (near _ (by omega))
      rw [finish,← step]
      exact ih (by omega)
  refine ⟨y (A+N)-(T:Int),copyPhase r.data (r.phase _ (by change A+N≤_;omega)),?_,rfl⟩
  rw [exactCopy N (Nat.le_refl _),show (T:Int)+(y A-(T:Int)) = y A by omega]
  exact finishAt r (by change A≤_;omega)

end Classification.Decimal.PairCycle.Sync

-- Classification.Decimal.PairCycle.Sync.Orbit
namespace Classification.Decimal.PairCycle.Sync
open PairCycle.Sort (tick finish U W Phase tickPhase)

variable {k T K e : Nat}

private theorem widthRoom (hk : 1111 ≤ k) : 40*k ≤ width k := by
  let p := k/40
  have g : 300*(p-1)+600<10^(p-1) := Reverse.growth D _ (by unfold p;omega)
  have eq : width k=10*10^(p-1) := by
    rw [← Nat.pow_succ',show (p-1).succ = p by unfold p;omega]
    rfl
  have : k<40*(p+1) := by unfold p;omega
  omega

private theorem window (g : Data k T K e) :
    ∃ V, D.Rev 1 (K+1) (T+V) false ∧ V ≤ width k ∧ (T=9*10^k → 2*V≤19*k) := by
  have side := g.range
  have grow := g.grow
  rcases g.kind with ⟨small,eq,_,_⟩ | ⟨shape,eq,_,_⟩
  · refine ⟨10^11,?_,D.pow_mono (by omega : 11 ≤ k/40),by omega⟩
    rw [eq]
    apply D.powPivot (C:=1) (L:=10100) k
    · change K+1≤10^k+10100;omega
    · change ((9*k:Nat):Int)+1≤(10100:Nat);omega
    exact secondRev
  obtain ⟨V,b,lim⟩ := reverseTower shape
  have := widthRoom g.big
  refine ⟨V,?_,by omega,fun _ => lim⟩
  rw [eq]
  apply D.pivotRev (P:=9*10^k) (C:=1) (L:=9*k+8) (by omega)
  · intro x hx
    have hi : x/10^k<9 := (Nat.div_lt_iff_lt_mul (D.pow_pos k)).mpr hx
    have digits : D.s x = D.s (x/10^k)+D.s (x%10^k) := D.splitDigit x k
    rw [D.small (x/10^k) (by change x/10^k<10;omega)] at digits
    have : D.s (x%10^k)≤9*k := D.lowDigits k _ (Nat.mod_lt _ (D.pow_pos k))
    unfold ZeroCycle.Short.Radix.F;omega
  rw [Speed.nineSum]
  exact b

private theorem history (K e : Nat) (ok : Nat → Int → Prop) (N : Nat)
    (next : ∀ n < N, ∀ x, ok (n+1) x → ok n (tick K e (n+1) x))
    {n : Nat} {x : Int} (lim : n ≤ N) (init : ok n x) :
    ∃ y : Nat → Int, y n = x ∧ (∀ t < n, y t = tick K e (t+1) (y (t+1))) ∧
      ∀ t ≤ n, ok t (y t) ∧ finish K e n x = finish K e t (y t) := by
  induction n generalizing x with
  | zero =>
    refine ⟨fun _ => x,rfl,by intro;omega,?_⟩
    intro t ht
    rw [show t=0 by omega]
    exact ⟨init,rfl⟩
  | succ n ih =>
    obtain ⟨y,eq,step,safe⟩ := ih (by omega) (next n lim x init)
    let z := fun t => if t ≤ n then y t else x
    have top : z (n+1) = x := if_neg (by omega)
    have keep (t : Nat) (ht : t ≤ n) : z t = y t := if_pos ht
    refine ⟨z,top,?_,?_⟩
    · intro t ht
      rw [keep t (by omega)]
      by_cases last : t = n
      · rw [last,top,eq]
      rw [keep (t+1) (by omega)]
      exact step t (by omega)
    intro t ht
    by_cases last : t = n+1
    · rw [last,top]
      exact ⟨init,rfl⟩
    rw [keep t (by omega),finish]
    exact safe t (by omega)

private theorem lastLow (g : Data k T K e) {t : Nat} (lim : t≤19*10^k)
    {v : Int} (low : -(K:Int)≤2*v) : -((9*k+18:Nat):Int) ≤ tick K e (t+1) v := by
  have := g.range
  have := g.grow
  have digits (i : Nat) (hi : i≤19*10^k+1) : D.s i≤9*(k+2) :=
    D.lowDigits (k+2) i (by change i<10^(k+2);rw [Nat.pow_add];omega)
  rw [tick,Nat.add_sub_cancel]
  split
  · have := digits t (by omega)
    omega
  have := digits (t+e) (by omega)
  have := digits (-1-v).toNat (by omega)
  omega

theorem ribbon {k T K e : Nat} (g : Data k T K e) {x : Int}
    (lo : -(W K:Int) ≤ x) (hi : x≤(W K:Int)) (ph : Phase (U K) x) :
    ∃ y, Ribbon k T K e y ∧ finish K e (U K) x = finish K e (19*10^k) (y (19*10^k)) := by
  have := g.big
  have := g.range
  have := g.grow
  have big : 9998 ≤ K := by omega
  have time : 19*10^k < U K-size K := by
    have a : 10^(k+2) ≤ size K := D.pow_mono (by omega : k+2 ≤ K/36)
    have b : 2*size K < U K := D.double (by omega : K/36 < K/18)
    rw [Nat.pow_add] at a
    omega
  obtain ⟨z,l,u,p,output⟩ := bulk big (by omega : e≤1) g.balance lo hi ph
  obtain ⟨V,rev,wide,tight⟩ := window g
  obtain ⟨f,b⟩ := rev 1 (by decide)
  let ok := fun t v => -(K:Int)≤2*v ∧ v≤(f t:Int) ∧ Phase t v
  have next (n : Nat) (lim : n < U K) (v : Int) (old : ok (n+1) v) :
      ok n (tick K e (n+1) v) := by
    obtain ⟨low,top,tag⟩ := old
    have bound (i : Nat) (h : i ≤ U K) : D.s i≤9*(K/18) :=
      D.lowInclusive (u:= K/18) (by omega) h
    refine ⟨?_,?_,tickPhase g.balance (by omega) tag⟩
    · rw [tick,Nat.add_sub_cancel]
      split
      · have := bound n (by omega)
        omega
      have := bound (n+e) (by omega)
      have := Speed.shortDigits (by omega : 64 ≤ K/18)
        (by omega : (-1-v).toNat≤81*(K/18))
      omega
    rw [tick,Nat.add_sub_cancel]
    split
    · have := (b n).2.2 v.toNat (by omega) (by intro;contradiction)
      unfold ZeroCycle.Short.Radix.F at this
      omega
    have := (b n).1
    omega
  have start : ok (U K-size K) z := ⟨l,by have := (b (U K-size K)).1;omega,p⟩
  obtain ⟨y,_,step,safe⟩ := history K e ok (U K) next (Nat.sub_le _ _) start
  have bound (t : Nat) (ht : t≤19*10^k) : y t≤((T+V:Nat):Int) := by
    have h := (safe t (by omega)).1.2.1
    have := (b t).2.1
    omega
  refine ⟨y,⟨g,fun t ht => step t (by omega),fun t ht => (safe t (by omega)).1.2.2,
    ?_,?_,?_⟩,output.trans (safe _ (by omega)).2⟩
  · intro t ht
    rw [step t (by omega)]
    exact lastLow g ht (safe (t+1) (by omega)).1.1
  · intro t ht
    have := bound t ht
    omega
  intro eq t ht
  have := tight eq
  have := bound t ht
  omega

end Classification.Decimal.PairCycle.Sync

-- Classification.Decimal.PairCycle.Sync.Last
namespace Classification.Decimal.PairCycle.Sync
open PairCycle.Sort (Phase tick W)
open Envelope (Track phase)

variable {a k T K e i : Nat} {y : Nat → Int}

private theorem lastRoom (big : 1111 ≤ k) :
    9*k ≤ width k ∧ width k ≤ cap k ∧ cap k < W (9*k-1) ∧ W (9*k-1)<10^k := by
  have grow : 300*(k/40-1)+600<10^(k/40-1) := Reverse.growth D _ (by omega)
  have scale : 10^(k/40)=10*10^(k/40-1) := by
    rw [← Nat.pow_succ',show (k/40-1).succ = k/40 by omega]
  have up : 10^(k/40)≤10^(k/40+4) := D.pow_mono (by omega : k/40 ≤ k/40+4)
  unfold width cap W
  exact ⟨by omega,by omega,D.double (by omega : k/40+4<(9*k-1)/45),
    D.powStrict (by omega : (9*k-1)/45 < k)⟩

private theorem lastStamp (r : Ribbon k T K e y) (shape : T = a*10^k)
    (time : i≤10^k) (below : y (10^k-i)<(T:Int)) :
    Stamp 6 0 a i (dist T (y (10^k-i))) := by
  have pos := r.data.big
  have even : 2 ∣ 10^k :=
    Nat.dvd_trans (by decide : 2 ∣ 10^1) (Nat.pow_dvd_pow 10 (by omega))
  have mod : T%9 = a%9 := by rw [shape,Nat.mul_mod,power,Nat.mul_one,Nat.mod_mod]
  have := power k
  have ph := r.phase (10^k-i) (by omega)
  refine ⟨.inr rfl,?_⟩
  unfold phase dist
  unfold Phase at ph
  split at ph <;> split <;> omega

private theorem lastDigits {z : Int} (shape : T = a*10^k) (digit : 1 ≤ a ∧ a≤9)
    (below : z<(T:Int)) (fit : dist T z<10^k) :
    D.s z.toNat+D.s (dist T z)+1 = a+9*k := by
  let v := dist T z
  have split : D.s ((a-1)*10^k+(10^k-1-v)) = D.s (a-1)+D.s (10^k-1-v) :=
    D.prefixSum _ k _ (by change 10^k-1-v<10^k;unfold v;omega)
  have comp : D.s (10^k-1-v)+D.s v=9*k := D.complement k v fit
  have first : (a-1)*10^k+10^k = T := by
    rw [← Nat.succ_mul,show (a-1).succ = a by omega,← shape]
  have eq : (a-1)*10^k+(10^k-1-v) = z.toNat := by
    unfold v dist at *
    omega
  rw [eq,D.small (a-1) (by change _<10;omega)] at split
  change D.s z.toNat+D.s v+1 = a+9*k
  omega

private def LastTrack (k T a i : Nat) (z : Int) :=
  z<(T:Int) → ∃ j x, x ≤ width k ∧ Stamp 6 0 a j x ∧ Track 0 a j x i (dist T z)

private theorem lastPeak (big : 1111 ≤ k) (pos : 1 ≤ a) (time : i≤10^k) {z : Int}
    (track : LastTrack k T a i z) : dist T z ≤ cap k := by
  by_cases below : z<(T:Int)
  · obtain ⟨j,x,low,tag,p⟩ := track below
    exact (PairCycle.longFloor (by omega : 3 ≤ k/40) (by omega : 2*(k/40)+10 ≤ k)
      (.inr ⟨rfl,pos⟩) time low tag p).1
  unfold dist;omega

private theorem lastTrack (r : Ribbon k T K e y) (shape : T = a*10^k)
    (digit : 1 ≤ a ∧ a≤9) (small : dist T (y (10^k)) ≤ width k) (time : i≤10^k) :
    LastTrack k T a i (y (10^k-i)) := by
  have big := r.data.big
  obtain ⟨room,_,peak,fit⟩ := lastRoom big
  induction i with
  | zero =>
    intro below
    exact ⟨_,_,small,lastStamp r shape time below,.start⟩
  | succ i ih =>
    have old := ih (by omega)
    have bound := lastPeak big digit.1 (by omega : i≤10^k) old
    have pivot := r.data.range.1
    let z := y (10^k-i)
    let w := y (10^k-(i+1))
    have pos : 0 ≤ z := by unfold z;unfold dist at bound;omega
    have step : w = z+D.s z.toNat+1-D.s (10^k-(i+1)) := by
      have h := r.step (10^k-(i+1)) (by omega)
      rw [tick,Nat.add_sub_cancel,show 10^k-(i+1)+1=10^k-i by omega,if_pos pos] at h
      exact h
    have cost : D.s (10^k-(i+1))+D.s i=9*k := by
      rw [show 10^k-(i+1)=10^k-1-i by omega]
      exact D.complement k i time
    intro below
    change w<(T:Int) at below
    by_cases high : (T:Int) ≤ z
    · refine ⟨_,_,?_,lastStamp r shape time below,.start⟩
      change dist T w ≤ width k
      unfold dist;omega
    have low : z<(T:Int) := by omega
    obtain ⟨j,x,hx,tag,p⟩ := old low
    have d := lastDigits shape digit low (by unfold z;omega)
    have eq : dist T w+D.s i+a = dist T z+D.s (dist T z) := by
      unfold dist at d ⊢
      omega
    refine ⟨j,x,hx,tag,.step p ?_ ?_⟩
    · change dist T w+D.s i+a ≤ dist T z+D.s (dist T z)+0
      omega
    change phase 0 a (i+1) (dist T w)=2*phase 0 a i (dist T z)%9
    have := residue i
    have := residue (dist T z)
    unfold phase;omega

theorem last {k T K e : Nat} {y : Nat → Int} (r : Ribbon k T K e y)
    (small : dist T (y (10^k)) ≤ width k) :
    ∀ t≤10^k, -(W (9*k-1):Int) ≤ y t-(T:Int) ∧ y t-(T:Int)≤(W (9*k-1):Int) := by
  intro t ht
  obtain ⟨a,shape,digit⟩ : ∃ a, T = a*10^k ∧ 1 ≤ a ∧ a≤9 := by
    rcases r.data.kind with h|h
    · exact ⟨1,by rw [Nat.one_mul];exact h.2.1,by decide⟩
    exact ⟨9,h.2.1,by decide⟩
  have track := lastTrack r shape digit small (by omega : 10^k-t≤10^k)
  rw [Nat.sub_sub_self ht] at track
  have bound := lastPeak r.data.big digit.1 (by omega : 10^k-t≤10^k) track
  have := lastRoom r.data.big
  have := r.high t (by omega)
  unfold dist at bound
  omega

end Classification.Decimal.PairCycle.Sync

-- Classification.Decimal.PairCycle.Sync.Replay
-- 把已验证的起始尺度提升到任意大的尺度，从而消除对起点大小的限制。
namespace Classification.Decimal.PairCycle.Sync
open PairCycle.Sort (U W finish)

def SmallFinish := ∀ {k T K e : Nat} {y : Nat → Int},
  Ribbon k T K e y → dist T (y (10^k)) ≤ width k

theorem replay (small : SmallFinish) {k T K e : Nat} (g : Data k T K e)
    (old : PairCycle.Sort.Sync (9*k-1) 0) : PairCycle.Sort.Sync K e := by
  obtain ⟨v,join⟩ := old
  refine ⟨finish K e (offset k T) ((T:Int)+v),?_⟩
  intro x lo hi ph
  obtain ⟨y,r,eq⟩ := ribbon g lo hi ph
  have bounds := last r (small r)
  have room : W (9*k-1)<10^k := D.powStrict (by have := g.big;omega : (9*k-1)/45 < k)
  obtain ⟨z,phase,output,whereZ⟩ := copy r (fun t ht => by have := bounds t ht;omega)
  have band := bounds _ (offsetTime g)
  have common := join z (by omega) (by omega) phase
  rw [eq,output,common]

private theorem firstIndex {m : Nat} (hm : 1111 ≤ m) :
    ∃ k, 10^100 ≤ k ∧ 9*k+1=10^m := by
  have := power m
  have : 10^102≤10^m := D.pow_mono (by omega : 102 ≤ m)
  exact ⟨10^m/9,by omega,by omega⟩

private theorem tower (small : SmallFinish) (n : Nat) :
    ∃ k, n ≤ k ∧ 10^100 ≤ k ∧ Shape k ∧ PairCycle.Sort.Sync (9*k-1) 0 := by
  induction n with
  | zero =>
    obtain ⟨k,large,eq⟩ := firstIndex (by decide : 1111≤1111)
    have t : Data 1111 (10^1111) (9*k-1) 0 := by
      refine ⟨Nat.le_refl _,.inl ⟨rfl,rfl,?_,rfl⟩⟩
      rw [← eq]
      omega
    exact ⟨k,Nat.zero_le _,large,.inl eq,replay small t seed⟩
  | succ n ih =>
    obtain ⟨k,lo,large,shape,old⟩ := ih
    have big : 1111 ≤ k := by omega
    have grow : k<10^k := D.grows k
    have t : Data k (9*10^k) (9*10^k-1) 0 :=
      ⟨big,.inr ⟨shape,rfl,by omega,by decide⟩⟩
    exact ⟨10^k,by omega,by omega,.inr ⟨k,large,rfl⟩,replay small t old⟩

theorem cofinal (small : SmallFinish) : PairCycle.Sort.Cofinal := by
  intro L
  obtain ⟨k,lo,large,shape,old⟩ := tower small L
  have grow : k<10^k := D.grows k
  have t : Data k (9*10^k) (9*10^k) 1 :=
    ⟨by omega,.inr ⟨shape,rfl,rfl,by decide⟩⟩
  exact ⟨10^k,by omega,replay small t old⟩

end Classification.Decimal.PairCycle.Sync

-- Classification.Decimal.PairCycle.Sync.Small
namespace Classification.Decimal.PairCycle.Sync
open Envelope (Track)

variable {k T K e B i x z : Nat} {y : Nat → Int}

theorem sizeWidth (hk : 1111 ≤ k) : 40*k ≤ width k ∧ 1000000 ≤ width k := by
  let p := k/40
  have big : 300*(p-1)+600<10^(p-1) := Reverse.growth D _ (by unfold p;omega)
  have d : 10^p=10^(p-1)*10 := by rw [← Nat.pow_succ,show (p-1).succ = p by unfold p;omega]
  have large : 1000000≤10^p := D.pow_mono (by unfold p;omega : 6 ≤ p)
  change 40*k≤10^p ∧ 1000000≤10^p
  have : k≤40*p+39 := by unfold p;omega
  omega

theorem lateEnd (hk : 1111 ≤ k) (low : x≤40*k) (lo : start k ≤ i)
    (tag : Stamp 6 0 0 i x) (path : Track 0 0 i x (9*10^k) z) : z ≤ width k := by
  let b := 2*(k/40)+10
  let n := 9*10^(k-b)-2
  have size : 3 ≤ k/40 ∧ 1 ≤ b ∧ b ≤ k := by unfold b;omega
  have pos : 0<10^(k-b) := D.pow_pos _
  have eq : start k+(n+1)*10^b=9*10^k := by
    change 10^b+_=_
    rw [Nat.add_comm,← Nat.succ_mul,show (n+1).succ=9*10^(k-b) by unfold n;omega,
      Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel size.2.2]
  have blocks (t : Nat) (_ht : t ≤ n) :
      Block 6 0 0 (start k+t*10^b) (10^b) (0+t*0) (width k) (cap k) (width k) := by
    change Block 6 0 0 (10^b+t*10^b) _ _ _ _ _
    rw [Nat.add_comm (10^b),← Nat.succ_mul,Nat.mul_zero,Nat.zero_add]
    apply translate (n:= b) (c':=0) (d':= D.s (t+1)) size.2.1 _ _
      (longFloor size.1 (Nat.le_refl b) (.inr ⟨rfl,D.s_pos _ (by omega)⟩))
    · rw [D.s_zero,Nat.succ_eq_add_one];omega
    intro;omega
  have g := concat (R:=0) (by omega) blocks
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at g
  have := sizeWidth hk
  simpa only [Nat.zero_add] using (g lo (Nat.le_of_eq eq.symm) (by omega) tag path).2 eq.symm

theorem firstWord (g : Word k T K e B y) (typeB : T=9*10^k) :
    20*dist T (y (B-T))+10^k≤20*T := by
  have hk := g.data.big
  have big := g.data.grow
  have pow : 10^k=10*10^(k-1) := by rw [← Nat.pow_succ',show (k-1).succ = k by omega]
  by_cases top : (T:Int) ≤ y (B-T)
  · unfold dist;omega
  have mid : inside T (y (B-T)) := ⟨g.nonnegative,by omega⟩
  obtain ⟨i,le,q,sm⟩ := g.portion (Nat.le_refl _) mid
  have small := g.smallStart q le sm
  by_cases done : i = T
  · subst i;omega
  have prev := g.terminal q (by omega)
  have lag := g.lastLag q (by omega)
  rw [typeB] at lag
  have lt : dist (9*10^k) (y (B-i))≤9*10^k-10^(k-1) := by rw [← typeB];omega
  have b := endLag (by omega : 96 ≤ k) lt lag
  rw [← typeB] at b
  omega

theorem secondWord (g : Word k T K e B y) (typeB : T=9*10^k ∧ B=10*10^k)
    (nonneg : 0 ≤ y B) (gap : 20*dist T (y B)+10^k≤20*T) :
    dist T (y (B-T)) ≤ width k := by
  obtain ⟨i,t,a,b,c⟩ := launch g typeB nonneg gap
  obtain ⟨j,time,lim,neg⟩ := hit g t a b c
  by_cases top : (T:Int) ≤ y (B-T)
  · unfold dist;omega
  have mid : inside T (y (B-T)) := ⟨g.nonnegative,by omega⟩
  obtain ⟨l,le,q,sm⟩ := g.portion (Nat.le_refl _) mid
  have late : j < l := by
    by_cases early : l ≤ j
    · have := (q j early lim).1;omega
    omega
  have small := g.smallStart q le sm
  have path := Envelope.fromPath (g.part q le (Nat.le_refl _))
  have tag := ofTag (.inr rfl) (g.tag le (q _ (Nat.le_refl _) le))
  rw [typeB.1] at path tag small ⊢
  exact lateEnd g.data.big (by omega : dist (9*10^k) (y (B-l))≤40*k) (by omega) tag path

theorem shortWord (g : Word k T K e B y) (typeB : T=10^k) :
    dist T (y (B-T)) ≤ width k := by
  have hk := g.data.big
  have size := sizeWidth hk
  have kEq : k=1111 := by have := g.data.kind;have := g.data.grow;omega
  by_cases top : (T:Int) ≤ y (B-T)
  · unfold dist;omega
  have mid : inside T (y (B-T)) := ⟨g.nonnegative,by omega⟩
  obtain ⟨i,le,q,sm⟩ := g.portion (Nat.le_refl _) mid
  have small := g.smallStart q le sm
  by_cases done : i = T
  · subst i;omega
  have prev := g.terminal q (by omega)
  have lag := g.lastLag q (by omega)
  rw [typeB] at lag small
  have actual : dist (10^k) (y (B-i))≤40000 := by omega
  have b := fixedGap (by omega : 6 ≤ k) actual lag
  rw [← typeB] at b
  omega

theorem smallFinish : SmallFinish := by
  intro k T K e y r
  rcases r.data.kind with a|a
  · have g : Word k T K e (2*10^k) y := ⟨r,.inl ⟨a.2.1,rfl⟩⟩
    have b := shortWord g a.2.1
    rwa [show 2*10^k-T=10^k by have := a.2.1;omega] at b
  have eq := a.2.1
  have first : Word k T K e (19*10^k) y := ⟨r,.inr ⟨eq,.inl rfl⟩⟩
  have second : Word k T K e (10*10^k) y := ⟨r,.inr ⟨eq,.inr rfl⟩⟩
  have b := firstWord first eq
  have nonneg := first.nonnegative
  rw [show 19*10^k-T=10*10^k by omega] at b nonneg
  have h := secondWord second ⟨eq,rfl⟩ nonneg b
  rwa [show 10*10^k-T=10^k by omega] at h

end Classification.Decimal.PairCycle.Sync

open OMA.S_oeis_a230107

private theorem digitRec (x : ℕ) :
    (Nat.digits 10 x).sum = (Nat.digits 10 (x / 10)).sum + x % 10 := by
  by_cases h : x = 0
  · simp [h]
  rw [Nat.digits_def' (by decide : 2 ≤ 10) (Nat.pos_of_ne_zero h), List.sum_cons, Nat.add_comm]

private theorem termIsIterate (n k : ℕ) :
    Classification.term 10 0 n k = step^[k] n := by
  have eq := Classification.digits_unique (b:=10) (by decide)
    (s:=fun x => (Nat.digits 10 x).sum) (by simp) digitRec
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Classification.term, Classification.step, ih, eq,
      Function.iterate_succ_apply', Nat.add_zero]
    rfl

private theorem liftMeeting {n c : ℕ} (h : Classification.Meet 10 0 n c) :
    ∃ i j : ℕ, step^[i] n = step^[j] c := by
  obtain ⟨i,j,e⟩ := h
  exact ⟨i,j,by rw [← termIsIterate, ← termIsIterate c, e]⟩

open Classification.Decimal

theorem OMA.solution : OMA.R_oeis_a230107_R3.H2 := by
  intro n hn
  apply liftMeeting
  apply PairCycle.Sort.pair (PairCycle.Sync.cofinal PairCycle.Sync.smallFinish)
    0 n 3 (.inr (by omega)) (.inr (by decide)) _ (by decide)
  rw [Nat.add_zero]
  rcases hn with h|h <;> rw [h] <;> decide
